import OMAReductions.R_arxiv_2401_00270_R3_H3_R1
import Mathlib

noncomputable section
open Finset in
private theorem Finset.sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (u : α → β)
    (hi : Set.InjOn u ↑s) (hs : s.image u ⊆ t) (h : ∀ x ∈ s, f x ≤ g (u x))
    (hn : ∀ y ∈ t, y ∉ s.image u →0 ≤ g y) : ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  apply le_trans (sum_le_sum h)
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg hs hn
/- Mathlib 4.35 GeneralLinearGroup.Defs 和 Card 中的基数公式，Apache 2.0。
Copyright (c) 2021 Chris Birkbeck, 2024 Thomas Lanard.
Authors: Chris Birkbeck, Inna Capdeboscq, Johan Commelin, Thomas Lanard, Peiran Wu. -/
namespace Matrix
section
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {R : Type*} [CommRing R]
private def SpecialLinearGroup.toGLKerEquiv : SpecialLinearGroup n R ≃ (GeneralLinearGroup.det : GL n R →* Rˣ).ker where
  toFun g := ⟨SpecialLinearGroup.toGL g, SpecialLinearGroup.coeToGL_det g⟩
  invFun A := ⟨A.val.val, by simpa using congrArg Units.val A.2⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl
private theorem card_SL_mul_card_units :
    Nat.card (SpecialLinearGroup n R) * Nat.card Rˣ = Nat.card (GL n R) := by
  simpa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr GeneralLinearGroup.det_surjective,
    Subgroup.card_top, Nat.card_congr SpecialLinearGroup.toGLKerEquiv]
    using Subgroup.card_mul_index (GeneralLinearGroup.det : GL n R →* Rˣ).ker
private theorem card_SL [Finite Rˣ] :
    Nat.card (SpecialLinearGroup n R) = Nat.card (GL n R) / Nat.card Rˣ :=
  Nat.eq_div_of_mul_eq_right Nat.card_pos.ne'
    (by simpa [mul_comm] using card_SL_mul_card_units)
end
private theorem card_SL_field {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] (n : ℕ) [NeZero n] :
    Nat.card (SpecialLinearGroup (Fin n) 𝔽) =
      (∏ i : Fin n, (Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^(i : ℕ))) / (Fintype.card 𝔽 - 1) := by
  simp [card_SL, card_GL_field, Nat.card_units]
end Matrix
/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
section
open Matrix
noncomputable def Kl (m:ℕ) [NeZero m] (h k:ℤ):ℂ:=∑ y:(ZMod m)ˣ,ZMod.stdAddChar ((h:ZMod m)*(y:ZMod m)+(k:ZMod m)*((y⁻¹:(ZMod m)ˣ):ZMod m))
def tau3 (m:ℕ):ℕ:=∑ d∈ m.divisors,(m / d).divisors.card
def RootSet (A B:ℝ) (S:ℕ) (g0:Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (I1 I2 I3:Set ℝ):Set (ℤ × ℤ × ℤ × ℤ):={q | 1≤ q.1∧1≤ q.2.2.1∧0≤ q.2.1∧ q.2.1 < q.1∧ q.1* q.2.2.2 - q.2.1* q.2.2.1= 1∧(q.1:ℝ) / A∈ I1∧(q.2.2.1:ℝ) / B∈ I2∧(q.2.1:ℝ) / (q.1:ℝ)∈ I3∧(q.1:ZMod S)= g0 0 0∧(q.2.1:ZMod S)= g0 0 1∧(q.2.2.1:ZMod S)= g0 1 0∧(q.2.2.2:ZMod S)= g0 1 1}
namespace Rootcount
def Ru (u S:ℕ) (c0 v0 d0:ℤ):Set (ℤ × ℤ) :=
  {q | 0≤ q.1∧ q.1 < (u* S:ℕ)∧0≤ q.2∧ q.2 < (u* S:ℕ) ∧
    Int.ModEq S q.1 c0∧ Int.ModEq S q.2 v0 ∧
    Int.ModEq (u* S) (q.1* q.2) ((u:ℤ)* d0 - 1)}
noncomputable def primeWeight (u S:ℕ):ℝ :=
  ∏ p∈ u.primeFactors.filter (fun p => ¬p∣ S),(1 - 1 / (p:ℝ))
noncomputable def slFactor (S:ℕ):ℝ :=
  ∏ p∈ S.primeFactors,(1 - ((p:ℝ)^2)⁻¹)
noncomputable def Tm (m:ℕ):ℕ :=
  Nat.card {q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ //
    (q.1:ZMod m)+(q.2.1:ZMod m)= (q.2.2.1:ZMod m)+(q.2.2.2:ZMod m) ∧
    ((q.1⁻¹:(ZMod m)ˣ):ZMod m)+((q.2.1⁻¹:(ZMod m)ˣ):ZMod m) =
    ((q.2.2.1⁻¹:(ZMod m)ˣ):ZMod m)+((q.2.2.2⁻¹:(ZMod m)ˣ):ZMod m)}
noncomputable def progressionSum (A:ℝ) (S:ℕ) (u0:ZMod S) (I:Set ℝ):ℝ:=by
  classical
  exact ∑ u∈(Finset.Icc 1 ⌊16* A⌋₊).filter
    (fun (u:ℕ) => (u:ZMod S)= u0∧(u:ℝ) / A∈ I),primeWeight u S
end Rootcount
end
section
namespace Rootcount
def Na:Prop :=
  (∀ (u S:ℕ),1≤ u→ Squarefree S→ ∀ u0 c0 v0 d0:ℤ,
    Int.ModEq S (u:ℤ) u0→ Int.ModEq S (u0*d0-c0*v0) 1 →
    (Ru u S c0 v0 d0).Finite ∧
      (Nat.card (Ru u S c0 v0 d0):ℝ)= (u:ℝ)* primeWeight u S) ∧
  (∀ (u S:ℕ),1≤ u→ Squarefree S→ ∀ c0 v0 d0 c v:ℤ,
    (Int.ModEq S c c0∧ Int.ModEq S v v0 ∧
      Int.ModEq (u*S) (c*v) ((u:ℤ)*d0-1)) ↔
    ((u:ℤ)*((1+c*v)/(u:ℤ))-c*v=1 ∧
      Int.ModEq S c c0∧ Int.ModEq S v v0∧ Int.ModEq S ((1+c*v)/(u:ℤ)) d0))
def Nb:Prop:=∃ C:ℝ,∀ A:ℝ,2≤ A →
  ∀ S:ℕ,Squarefree S→ ∀ (u0:ZMod S) (a b:ℝ),
    1≤ a→ a≤ b→ b≤16→ ∀ I:Set ℝ,
    Set.Ioo a b ⊆ I→ I ⊆ Set.Icc a b →
    |progressionSum A S u0 I -
      A*(b-a) / ((S:ℝ)*(Real.pi^2 / 6))*(slFactor S)⁻¹| ≤
      C* Real.log (2*A)
def SLCard:Prop:=∀ S:ℕ,Squarefree S →
  (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)):ℝ) =
    (S:ℝ)^3* slFactor S
end Rootcount
end
section
namespace RootcountCPlan
open scoped BigOperators
abbrev Quad:=ℤ × ℤ × ℤ × ℤ
abbrev SL (S:ℕ):=Matrix.SpecialLinearGroup (Fin 2) (ZMod S)
def Between (a b:ℝ) (I:Set ℝ):Prop:=Set.Ioo a b ⊆ I∧ I ⊆ Set.Icc a b
def Interval (a b:ℝ) (J:Set ℝ):Prop :=
  0≤ a∧ a≤ b∧ b≤1∧ Set.Ioo a b ⊆ J ∧
    J ⊆ Set.Icc a b∧ J ⊆ Set.Ico 0 1
structure Data where
  A:ℝ
  B:ℝ
  hA:2≤ A
  hB:2≤ B
  S:ℕ
  hS:Squarefree S
  g0:SL S
  a1:ℝ
  b1:ℝ
  a2:ℝ
  b2:ℝ
  a3:ℝ
  b3:ℝ
  ha1:1≤ a1
  hab1:a1≤ b1
  hb1:b1≤16
  ha2:1≤ a2
  hab2:a2≤ b2
  hb2:b2≤16
  ha3:0≤ a3
  hab3:a3≤ b3
  hb3:b3≤1
  I1:Set ℝ
  I2:Set ℝ
  I3:Set ℝ
  hI1:Between a1 b1 I1
  hI2:Between a2 b2 I2
  hI3:Between a3 b3 I3
  hI3unit:I3 ⊆ Set.Ico 0 1
noncomputable def mainTerm (D:Data):ℝ :=
  D.A*D.B*(D.b1-D.a1)*(D.b2-D.a2)*(D.b3-D.a3) /
    (Real.pi^2/6*(Nat.card (SL D.S):ℝ))
noncomputable def errorScale (D:Data):ℝ :=
  D.A*D.B*(D.S:ℝ)^2*(min D.A D.B)^(-(1/100:ℝ))
def roots (D:Data):Set Quad:=RootSet D.A D.B D.S D.g0 D.I1 D.I2 D.I3
def fiber (B:ℝ) (u S:ℕ) (g0:SL S) (I2 I3:Set ℝ):Set (ℤ × ℤ × ℤ) :=
  {q | ((u:ℤ),q.1,q.2.1,q.2.2)∈ RootSet 1 B S g0 Set.univ I2 I3}
noncomputable def uRange (D:Data):Finset ℕ:=by
  classical
  exact (Finset.Icc 1 ⌊16*D.A⌋₊).filter
    (fun u => (u:ZMod D.S)= D.g0 0 0∧(u:ℝ)/D.A∈ D.I1)
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def swapTuple (q:Quad):Quad:=(q.2.2.1,q.2.2.1-q.2.2.2,q.1,q.1-q.2.1)
def SwappedClass {S:ℕ} (g0 g1:SL S):Prop :=
  g1 0 0= g0 1 0∧ g1 0 1= g0 1 0-g0 1 1 ∧
  g1 1 0= g0 0 0∧ g1 1 1= g0 0 0-g0 0 1
def innerLeft (_a b _δ:ℝ):ℝ:=1-b
def innerRight (a b δ:ℝ):ℝ:=max (1-b) (1-a-δ)
def outerLeft (_a b δ:ℝ):ℝ:=max 0 (1-b-δ)
def outerRight (a _b _δ:ℝ):ℝ:=1-a
def inner (a b δ:ℝ):Set ℝ:=Set.Ioo (innerLeft a b δ) (innerRight a b δ)
def outer (a b δ:ℝ):Set ℝ:=Set.Icc (outerLeft a b δ) (outerRight a b δ) ∩ Set.Ico 0 1
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
noncomputable def ruPairs (u S:ℕ) (c0 v0 d0:ℤ):Finset (ℤ × ℤ):=by
  classical
  exact ((Finset.Ico 0 (u*S:ℤ)) ×ˢ (Finset.Ico 0 (u*S:ℤ))).filter
    (fun q => q∈ Rootcount.Ru u S c0 v0 d0)
noncomputable def ruExp (u S:ℕ) (c0 v0 d0 h k:ℤ):ℂ :=
  ∑ q∈ ruPairs u S c0 v0 d0,Complex.exp (2*(Real.pi:ℂ)*Complex.I*
    (((h:ℝ)*q.1+(k:ℝ)*q.2)/((u*S:ℕ):ℝ):ℂ))
noncomputable def ruModPairs (u S:ℕ) (c0 v0 d0:ℤ):Finset (ZMod (u*S) × ZMod (u*S)):=by
  classical
  exact (ruPairs u S c0 v0 d0).image (fun q => ((q.1:ZMod (u*S)),(q.2:ZMod (u*S))))
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def RuBridge:Prop:=∀ u S:ℕ,∀ c0 v0 d0:ℤ,
  (ruPairs u S c0 v0 d0:Set (ℤ × ℤ))= Rootcount.Ru u S c0 v0 d0
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def CanonicalRu:Prop:=∀ u S:ℕ,∀ [NeZero (u*S)],1≤ u→1≤ S →
  ∀ c0 v0 d0:ℤ,
  (ruPairs u S c0 v0 d0).card= Nat.card (Rootcount.Ru u S c0 v0 d0) ∧
  (ruModPairs u S c0 v0 d0).card= (ruPairs u S c0 v0 d0).card ∧
  ∀ h k:ℤ,ruExp u S c0 v0 d0 h k =
    ∑ q∈ ruModPairs u S c0 v0 d0,
      ZMod.stdAddChar ((h:ZMod (u*S))*q.1+(k:ZMod (u*S))*q.2)
end RootcountCPlan
end
section
namespace Rootcount
def K:Prop:=∀ (m:ℕ) [NeZero m],1≤ m→ ∀ h k:ℤ,
  ‖Kl m h k‖ ^4*(Nat.totient (m / Nat.gcd (Int.gcd h k) m):ℝ) ≤
    2*(m:ℝ)^4* tau3 m
def Orthogonality:Prop:=∀ (m:ℕ) [NeZero m],1≤ m →
  (∑ h:ZMod m,∑ k:ZMod m,‖Kl m (h.val:ℤ) (k.val:ℤ)‖ ^4) =
    (m:ℝ)^2*(Tm m:ℝ)
def UnitInvariance:Prop:=∀ (m:ℕ) [NeZero m],1≤ m →
  ∀ (h k:ℤ) (s:(ZMod m)ˣ),
    Kl m (h*((s:ZMod m).val:ℤ)) (k*(((s⁻¹:(ZMod m)ˣ):ZMod m).val:ℤ))= Kl m h k
def TmBound:Prop:=∀ m:ℕ,1≤ m→ Tm m≤2* m^2* tau3 m
end Rootcount
end
section
open scoped BigOperators
section CopiedSLCardProof
open Matrix
namespace RootcountSL
def slCongr {R S:Type*} [CommRing R] [CommRing S] (e:R ≃+* S) :
    SpecialLinearGroup (Fin 2) R ≃ SpecialLinearGroup (Fin 2) S where
  toFun A:=SpecialLinearGroup.map e.toRingHom A
  invFun B:=SpecialLinearGroup.map e.symm.toRingHom B
  left_inv A:=by
    ext i j
    simp
  right_inv B:=by
    ext i j
    simp
theorem det_pair {R S:Type*} [CommRing R] [CommRing S]
    (B:SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S) :
    (Matrix.of fun i j => ((B.1:Matrix (Fin 2) (Fin 2) R) i j,
      (B.2:Matrix (Fin 2) (Fin 2) S) i j)).det= 1:=by
  have h1:=B.1.2
  have h2:=B.2.2
  rw [Matrix.det_fin_two] at h1 h2 ⊢
  ext
  · simpa using h1
  · simpa using h2
def slProd (R S:Type*) [CommRing R] [CommRing S] :
    SpecialLinearGroup (Fin 2) (R × S) ≃
      SpecialLinearGroup (Fin 2) R × SpecialLinearGroup (Fin 2) S where
  toFun A:=(SpecialLinearGroup.map (RingHom.fst R S) A,
    SpecialLinearGroup.map (RingHom.snd R S) A)
  invFun B:=⟨Matrix.of fun i j => ((B.1:Matrix (Fin 2) (Fin 2) R) i j,
      (B.2:Matrix (Fin 2) (Fin 2) S) i j),det_pair B⟩
  left_inv A:=by
    ext i j <;> simp
  right_inv B:=by
    rcases B with ⟨B1,B2⟩
    ext i j <;> rfl
theorem card_sl_mul {m n:ℕ} (h:m.Coprime n) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod (m* n))) =
      Nat.card (SpecialLinearGroup (Fin 2) (ZMod m)) *
        Nat.card (SpecialLinearGroup (Fin 2) (ZMod n)):=by
  rw [Nat.card_congr (slCongr (ZMod.chineseRemainder h)),Nat.card_congr (slProd _ _),
    Nat.card_prod]
theorem card_sl_prime {p:ℕ} (hp:p.Prime) :
    Nat.card (SpecialLinearGroup (Fin 2) (ZMod p))= p*(p^2 - 1):=by
  have:=Fact.mk hp
  have:NeZero p:=⟨hp.ne_zero⟩
  rw [Matrix.card_SL_field,ZMod.card,Fin.prod_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one]
  have hp2:=hp.two_le
  have hp1:0 < p - 1:=by omega
  apply Nat.div_eq_of_eq_mul_left hp1
  have hsub:p^2 - p= p*(p - 1):=by
    rw [Nat.mul_sub,mul_one,sq]
  rw [hsub]
  ring
theorem card_sl_prime_real {p:ℕ} (hp:p.Prime) :
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)):ℝ) =
      (p:ℝ)^3*(1 - ((p:ℝ)^2)⁻¹):=by
  rw [card_sl_prime hp]
  have h1:1≤ p^2:=Nat.one_le_pow _ _ hp.pos
  have hp0:(p:ℝ)≠ 0:=by exact_mod_cast hp.ne_zero
  push_cast [Nat.cast_sub h1]
  field_simp
theorem card_sl_one:Nat.card (SpecialLinearGroup (Fin 2) (ZMod 1))= 1:=by
  let _:Unique (SpecialLinearGroup (Fin 2) (ZMod 1)) :=
    { default:=1,uniq:=fun a => Subtype.ext (Subsingleton.elim _ _) }
  simp
theorem slFactor_one:Rootcount.slFactor 1= 1:=by
  simp [Rootcount.slFactor]
theorem slFactor_prime_mul {p a:ℕ} (hp:p.Prime) (ha:a≠ 0) (hpa:¬p∣ a) :
    Rootcount.slFactor (p* a)= (1 - ((p:ℝ)^2)⁻¹)* Rootcount.slFactor a:=by
  unfold Rootcount.slFactor
  rw [Nat.primeFactors_mul hp.ne_zero ha,hp.primeFactors,Finset.prod_union,Finset.prod_singleton]
  rw [Finset.disjoint_singleton_left]
  intro hmem
  exact hpa (Nat.dvd_of_mem_primeFactors hmem)
theorem slCard_aux (S:ℕ):Squarefree S →
    (Nat.card (SpecialLinearGroup (Fin 2) (ZMod S)):ℝ)= (S:ℝ)^3* Rootcount.slFactor S:=by
  induction S using Nat.recOnPrimePow with
  | zero =>
    intro h
    exact absurd h not_squarefree_zero
  | one =>
    intro _
    rw [card_sl_one,slFactor_one]
    norm_num
  | prime_pow_mul a p n hp hpa hn ih =>
    intro hsq
    have hn1:n= 1:=by
      by_contra hne
      have h2:2≤ n:=by omega
      have hdvd:p* p∣ p^ n* a:=by
        refine Dvd.dvd.mul_right ?_ a
        rw [← sq]
        exact pow_dvd_pow p h2
      exact hp.not_isUnit (hsq p hdvd)
    subst hn1
    rw [pow_one] at hsq ⊢
    have ha:Squarefree a:=Squarefree.of_mul_right hsq
    have ha0:a≠ 0:=by
      rintro rfl
      exact not_squarefree_zero ha
    have hcop:p.Coprime a:=(Nat.Prime.coprime_iff_not_dvd hp).2 hpa
    have hp0:(p:ℝ)≠ 0:=by exact_mod_cast hp.ne_zero
    rw [card_sl_mul hcop,Nat.cast_mul,card_sl_prime_real hp,ih ha,
      slFactor_prime_mul hp ha0 hpa]
    push_cast
    ring
theorem slCard:Rootcount.SLCard:=fun S hS => slCard_aux S hS
end RootcountSL
end CopiedSLCardProof
section CopiedFiniteRootsProof455
namespace RootcountCPlan
theorem finiteRoots_proof:(∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite):=by
  intro A B hA hB S g0 I1 I2 I3 hI1 hI2
  have finiteBox :=
    (Set.finite_Icc (1:ℤ) ⌈16* A⌉).prod
      ((Set.finite_Icc (0:ℤ) ⌈16* A⌉).prod
        ((Set.finite_Icc (1:ℤ) ⌈16* B⌉).prod
          (Set.finite_Icc (1:ℤ) ⌈16* B⌉)))
  refine finiteBox.subset ?_
  rintro ⟨u,c,v,d⟩ hroot
  obtain ⟨hu,hv,hc,hcu,hdet,huI,hvI,-,-,-,-,-⟩:=hroot
  dsimp only at hu hv hc hcu hdet huI hvI
  have huR:(u:ℝ)≤16* A:=(div_le_iff₀ hA).mp (hI1 huI).2
  have hvR:(v:ℝ)≤16* B:=(div_le_iff₀ hB).mp (hI2 hvI).2
  have huU:u≤ ⌈16* A⌉:=by
    have h:(u:ℝ)≤((⌈16* A⌉:ℤ):ℝ):=huR.trans (Int.le_ceil (16* A))
    exact_mod_cast h
  have hvV:v≤ ⌈16* B⌉:=by
    have h:(v:ℝ)≤((⌈16* B⌉:ℤ):ℝ):=hvR.trans (Int.le_ceil (16* B))
    exact_mod_cast h
  have hdet':u* d= 1+ c* v:=by linarith
  have hcv:0≤ c* v:=mul_nonneg hc (by omega)
  have hd1:1≤ d:=by
    by_contra hnot
    have hd0:d≤0:=by omega
    have:u* d≤0:=mul_nonpos_of_nonneg_of_nonpos (by omega) hd0
    linarith
  have hcv':c* v≤(u - 1)* v:=mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hdv:d≤ v:=by
    by_contra hnot
    have hvd:v+1≤ d:=by omega
    have:u*(v+1)≤ u* d:=mul_le_mul_of_nonneg_left hvd (by omega)
    nlinarith
  exact ⟨⟨hu,huU⟩,⟨⟨hc,hcu.le.trans huU⟩,⟨⟨hv,hvV⟩,⟨hd1,hdv.trans hvV⟩⟩⟩⟩
end RootcountCPlan
end CopiedFiniteRootsProof455
section CopiedSwapCompletion456
namespace RootcountCPlan
lemma swapTuple_twice (q:Quad):swapTuple (swapTuple q)= q:=by
  rcases q with ⟨u,c,v,d⟩
  simp [swapTuple]
theorem swapCompletionProof:(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ))):=by
  intro q hq
  rcases q with ⟨u,c,v,d⟩
  rcases hq with ⟨hu,hv,hc,hcu,hdet,huI,hvI,hcI,h00,h01,h10,h11⟩
  dsimp only [Prod.fst,Prod.snd] at *
  have hu0:(0:ℤ) < u:=by omega
  have hv0:(0:ℤ) < v:=by omega
  have hd:1≤ d:=by
    by_contra h
    have hd0:d≤0:=by omega
    have hp:u*d≤0:=mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0) hd0
    have hcv:0≤ c*v:=mul_nonneg hc (le_of_lt hv0)
    nlinarith
  have hp:1≤(u-c)*v:=by
    have hx:0≤(u-c-1)*v:=mul_nonneg (by omega) (le_of_lt hv0)
    nlinarith
  have hdv:d≤ v:=by
    by_contra h
    have hneg:v-d < 0:=by omega
    have hm:u*(v-d) < 0:=mul_neg_of_pos_of_neg hu0 hneg
    nlinarith
  have hswap:swapTuple (u,c,v,d) ∈
      RootSet 1 1 1 1 Set.univ Set.univ Set.univ:=by
    change (v,v-d,u,u-c)∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ
    dsimp only [RootSet,Set.mem_setOf_eq,Prod.fst,Prod.snd]
    refine ⟨hv,hu,by change 0≤ v-d; omega,by change v-d < v; omega,?_,Set.mem_univ _,Set.mem_univ _,
      Set.mem_univ _,Subsingleton.elim _ _,Subsingleton.elim _ _,
      Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    nlinarith
  have huR:(u:ℝ)≠ 0:=by exact_mod_cast (ne_of_gt hu0)
  have hvR:(v:ℝ)≠ 0:=by exact_mod_cast (ne_of_gt hv0)
  have hdetR:(u:ℝ)*(d:ℝ)-(c:ℝ)*(v:ℝ)= 1:=by
    exact_mod_cast hdet
  have hr:(((v-d:ℤ):ℝ)/(v:ℝ)) =
      1-(c:ℝ)/(u:ℝ)-1/((u:ℝ)*(v:ℝ)):=by
    push_cast
    field_simp [huR,hvR]
    nlinarith [hdetR]
  exact ⟨hswap,swapTuple_twice _,hd,hdv,hr⟩
end RootcountCPlan
end CopiedSwapCompletion456
section CopiedSwapResidue456
namespace RootcountCPlan
def swapSL (S:ℕ) (g:SL S):SL S :=
  ⟨!![g 1 0,g 1 0-g 1 1; g 0 0,g 0 0-g 0 1],by
    have h:=g.2
    rw [Matrix.det_fin_two] at h ⊢
    change g 1 0*(g 0 0-g 0 1)-(g 1 0-g 1 1)*g 0 0= 1
    calc
      _= g 0 0*g 1 1-g 0 1*g 1 0:=by ring
      _= 1:=h⟩
lemma swapSL_twice (S:ℕ) (g:SL S):swapSL S (swapSL S g)= g:=by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapSL] <;> ring
theorem swapResidueProof:(∀ S:ℕ,∃ e:RootcountCPlan.SL S ≃ RootcountCPlan.SL S,(∀ g:RootcountCPlan.SL S,RootcountCPlan.SwappedClass g (e g))∧ Function.Involutive e):=by
  intro S
  let e:SL S ≃ SL S :=
    { toFun:=swapSL S
      invFun:=swapSL S
      left_inv:=swapSL_twice S
      right_inv:=swapSL_twice S }
  refine ⟨e,?_,?_⟩
  · intro g
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro g
    exact swapSL_twice S g
end RootcountCPlan
end CopiedSwapResidue456
section CopiedSwapInterval456
namespace RootcountCPlan
set_option maxHeartbeats 2200000 in
theorem swapIntervalFactsProof:(∀ a b δ:ℝ,0≤ δ→ ∀ J:Set ℝ,RootcountCPlan.Interval a b J→ RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ)∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ)∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ):=by
  intro a b δ hδ J hJ
  rcases hJ with ⟨ha,hab,hb,hlo,hhi,hunit⟩
  have hi0:0≤ innerLeft a b δ:=by dsimp [innerLeft]; linarith
  have hilr:innerLeft a b δ≤ innerRight a b δ:=le_max_left _ _
  have hir1:innerRight a b δ≤1:=by
    change max (1-b) (1-a-δ)≤1
    exact max_le (by linarith) (by linarith)
  have ho0:0≤ outerLeft a b δ:=le_max_left _ _
  have holr:outerLeft a b δ≤ outerRight a b δ:=by
    change max 0 (1-b-δ)≤1-a
    exact max_le (by linarith) (by linarith)
  have hor1:outerRight a b δ≤1:=by dsimp [outerRight]; linarith
  have hi:Interval (innerLeft a b δ) (innerRight a b δ) (inner a b δ):=by
    refine ⟨hi0,hilr,hir1,?_,?_,?_⟩
    · exact Set.Subset.rfl
    · intro x hx
      exact ⟨hx.1.le,hx.2.le⟩
    · intro x hx
      exact ⟨le_trans hi0 hx.1.le,lt_of_lt_of_le hx.2 hir1⟩
  have ho:Interval (outerLeft a b δ) (outerRight a b δ) (outer a b δ):=by
    refine ⟨ho0,holr,hor1,?_,?_,?_⟩
    · intro x hx
      exact ⟨⟨hx.1.le,hx.2.le⟩,
        ⟨le_trans ho0 hx.1.le,lt_of_lt_of_le hx.2 hor1⟩⟩
    · intro x hx
      exact hx.1
    · intro x hx
      exact hx.2
  refine ⟨hi,ho,?_,?_⟩
  · dsimp [innerRight,innerLeft]
    by_cases h:b-a≤ δ
    · have he:1-a-δ≤1-b:=by linarith
      rw [max_eq_left he,sub_self,zero_sub,abs_neg,abs_of_nonneg (by linarith:0≤ b-a)]
      exact h
    · have he:1-b≤1-a-δ:=by linarith
      rw [max_eq_right he]
      have heq:1-a-δ-(1-b)-(b-a)= -δ:=by ring
      simpa only [heq,abs_neg,abs_of_nonneg hδ] using (le_rfl:δ≤ δ)
  · dsimp [outerRight,outerLeft]
    by_cases h:δ≤1-b
    · have he:0≤1-b-δ:=by linarith
      rw [max_eq_right he]
      have heq:1-a-(1-b-δ)-(b-a)= δ:=by ring
      simpa only [heq,abs_of_nonneg hδ] using (le_rfl:δ≤ δ)
    · have he:1-b-δ≤0:=by linarith
      rw [max_eq_left he]
      have heq:1-a-0-(b-a)= 1-b:=by ring
      rw [heq,abs_of_nonneg (by linarith:0≤1-b)]
      linarith
end RootcountCPlan
end CopiedSwapInterval456
section CopiedSwapSandwich456
namespace RootcountSwap456
open RootcountCPlan
lemma forget {A B:ℝ} {S:ℕ} {g:SL S} {I1 I2 I3:Set ℝ} {q:Quad}
    (h:q∈ RootSet A B S g I1 I2 I3) :
    q∈ RootSet 1 1 1 1 Set.univ Set.univ Set.univ:=by
  rcases h with ⟨hu,hv,hc,hcu,hdet,_,_,_,_,_,_,_⟩
  exact ⟨hu,hv,hc,hcu,hdet,Set.mem_univ _,Set.mem_univ _,Set.mem_univ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _⟩
lemma reverse_class {S:ℕ} {g0 g1:SL S} (h:SwappedClass g0 g1) :
    SwappedClass g1 g0:=by
  rcases h with ⟨h00,h01,h10,h11⟩
  dsimp [SwappedClass]
  refine ⟨h10.symm,?_,h00.symm,?_⟩
  · rw [h10,h11]; ring
  · rw [h00,h01]; ring
lemma transport (h77:(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ)))) {A B:ℝ} {S:ℕ} {g0 g1:SL S}
    {I1 I2 I3:Set ℝ} {q:Quad}
    (hg:SwappedClass g0 g1) (hq:q∈ RootSet A B S g0 I1 I2 I3) :
    swapTuple q∈ RootSet B A S g1 I2 I1 Set.univ:=by
  have ht:=(h77 q (forget hq)).1
  rcases q with ⟨u,c,v,d⟩
  rcases ht with ⟨hu,hv,hc,hcu,hdet,_,_,_,_,_,_,_⟩
  rcases hq with ⟨_,_,_,_,_,huI,hvI,_,h00,h01,h10,h11⟩
  rcases hg with ⟨g00,g01,g10,g11⟩
  dsimp only [Prod.fst,Prod.snd] at h00 h01 h10 h11 huI hvI
  refine ⟨hu,hv,hc,hcu,hdet,hvI,huI,Set.mem_univ _,?_,?_,?_,?_⟩
  · exact h10.trans g00.symm
  · change ((v-d:ℤ):ZMod S)= g1 0 1
    rw [Int.cast_sub,h10,h11,g01]
  · exact h00.trans g10.symm
  · change ((u-c:ℤ):ZMod S)= g1 1 1
    rw [Int.cast_sub,h00,h01,g11]
lemma reciprocal {A B U V:ℝ} (hA:0 < A) (hB:0 < B)
    (hU:A≤ U) (hV:B≤ V) :
    0 < 1/(U*V)∧1/(U*V)≤1/(A*B):=by
  have hU0:=lt_of_lt_of_le hA hU
  have hV0:=lt_of_lt_of_le hB hV
  have hp:A*B≤ U*V:=mul_le_mul hU hV hB.le hU0.le
  refine ⟨div_pos zero_lt_one (mul_pos hU0 hV0),?_⟩
  apply (div_le_div_iff₀ (mul_pos hU0 hV0) (mul_pos hA hB)).2
  simpa using hp
set_option maxHeartbeats 2200000 in
theorem swapSandwich (h77:(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ)))):(∀ D:RootcountCPlan.Data,∀ g1:RootcountCPlan.SL D.S,RootcountCPlan.SwappedClass D.g0 g1→ RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))):=by
  intro D g1 hg
  have hA:0 < D.A:=by linarith [D.hA]
  have hB:0 < D.B:=by linarith [D.hB]
  constructor
  · rintro _ ⟨q,hq,rfl⟩
    have ht:=transport h77 (reverse_class hg) hq
    have hr:=(h77 q (forget hq)).2.2.2.2
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨_,_,_,_,_,huI,hvI,hcI,_,_,_,_⟩
    dsimp only [Prod.fst,Prod.snd] at huI hvI hcI
    have hu:D.B≤(u:ℝ):=by
      have hh:1≤(u:ℝ)/D.B:=le_trans D.ha2 (D.hI2.2 huI).1
      simpa using (le_div_iff₀ hB).1 hh
    have hv:D.A≤(v:ℝ):=by
      have hh:1≤(v:ℝ)/D.A:=le_trans D.ha1 (D.hI1.2 hvI).1
      simpa using (le_div_iff₀ hA).1 hh
    have hc:=reciprocal hB hA hu hv
    rw [mul_comm D.B D.A] at hc
    have hlo:1-D.b3 < (c:ℝ)/(u:ℝ):=hcI.1
    have hhi:(c:ℝ)/(u:ℝ) < 1-D.a3-1/(D.A*D.B):=by
      have hh:=hcI.2
      change (c:ℝ)/(u:ℝ) < max (1-D.b3) (1-D.a3-1/(D.A*D.B)) at hh
      rcases lt_max_iff.mp hh with h | h
      · linarith
      · exact h
    have hratio:((v-d:ℤ):ℝ)/(v:ℝ)∈ D.I3:=by
      apply D.hI3.1
      change D.a3 < ((v-d:ℤ):ℝ)/(v:ℝ) ∧
        ((v-d:ℤ):ℝ)/(v:ℝ) < D.b3
      dsimp only [Prod.fst,Prod.snd] at hr
      constructor <;> linarith [hc.1,hc.2]
    rcases ht with ⟨a,b,c0,e,f,i,j,_,k,l,m,n⟩
    exact ⟨a,b,c0,e,f,i,j,hratio,k,l,m,n⟩
  · rintro _ ⟨q,hq,rfl⟩
    have ht:=transport h77 hg hq
    have hr:=(h77 q (forget hq)).2.2.2.2
    rcases q with ⟨u,c,v,d⟩
    rcases hq with ⟨_,_,_,_,_,huI,hvI,hcI,_,_,_,_⟩
    dsimp only [Prod.fst,Prod.snd] at huI hvI hcI
    have hu:D.A≤(u:ℝ):=by
      have hh:1≤(u:ℝ)/D.A:=le_trans D.ha1 (D.hI1.2 huI).1
      simpa using (le_div_iff₀ hA).1 hh
    have hv:D.B≤(v:ℝ):=by
      have hh:1≤(v:ℝ)/D.B:=le_trans D.ha2 (D.hI2.2 hvI).1
      simpa using (le_div_iff₀ hB).1 hh
    have hc:=reciprocal hA hB hu hv
    rcases ht with ⟨a,b,c0,e,f,i,j,_,k,l,m,n⟩
    change (0:ℤ)≤ v-d at c0
    change v-d < v at e
    have hv0:(0:ℝ) < v:=lt_of_lt_of_le hB hv
    have hy0:0≤((v-d:ℤ):ℝ)/(v:ℝ):=by
      apply div_nonneg _ hv0.le
      exact_mod_cast c0
    have hy1:((v-d:ℤ):ℝ)/(v:ℝ) < 1:=by
      apply (div_lt_iff₀ hv0).2
      simpa using (show ((v-d:ℤ):ℝ) < (v:ℝ) by exact_mod_cast e)
    have hratio:((v-d:ℤ):ℝ)/(v:ℝ)∈ outer D.a3 D.b3 (1/(D.A*D.B)):=by
      have hx:=D.hI3.2 hcI
      dsimp only [Prod.fst,Prod.snd] at hr
      refine ⟨⟨max_le hy0 ?_,?_⟩,hy0,hy1⟩
      · linarith [hx.2,hc.2]
      · change ((v-d:ℤ):ℝ)/(v:ℝ)≤1-D.a3
        linarith [hx.1,hc.1]
    exact ⟨a,b,c0,e,f,i,j,hratio,k,l,m,n⟩
end RootcountSwap456
end CopiedSwapSandwich456
section CopiedFiberDecompositionProof454
namespace RootcountCPlan
open scoped BigOperators
theorem mem_uRange_iff' (D:Data) (u:ℕ):u∈ uRange D ↔
    (1≤ u∧ u≤ ⌊16* D.A⌋₊)∧((u:ZMod D.S)= D.g0 0 0∧(u:ℝ) / D.A∈ D.I1):=by
  classical
  unfold uRange
  rw [Finset.mem_filter,Finset.mem_Icc]
theorem root_fwd (D:Data) {q:Quad} (hq:q∈ roots D) :
    q.1.toNat∈ uRange D ∧
      (q.2.1,q.2.2.1,q.2.2.2)∈ fiber D.B q.1.toNat D.S D.g0 D.I2 D.I3:=by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=hq
  have hn:((q.1.toNat:ℕ):ℤ)= q.1:=Int.toNat_of_nonneg (by omega)
  have hnR:((q.1.toNat:ℕ):ℝ)= (q.1:ℝ):=by
    rw [← Int.cast_natCast,hn]
  have hnZ:((q.1.toNat:ℕ):ZMod D.S)= (q.1:ZMod D.S):=by
    rw [← Int.cast_natCast,hn]
  have hA:(0:ℝ) < D.A:=by linarith [D.hA]
  refine ⟨?_,?_⟩
  · rw [mem_uRange_iff']
    refine ⟨⟨by omega,?_⟩,?_,?_⟩
    · apply Nat.le_floor
      rw [hnR]
      have h16:=(D.hI1.2 h6).2
      rw [div_le_iff₀ hA] at h16
      have hb16:D.b1* D.A≤16* D.A:=mul_le_mul_of_nonneg_right D.hb1 hA.le
      linarith
    · rw [hnZ]; exact h9
    · rw [hnR]; exact h6
  · show (((q.1.toNat:ℕ):ℤ),q.2.1,q.2.2.1,q.2.2.2) ∈
      RootSet 1 D.B D.S D.g0 Set.univ D.I2 D.I3
    rw [hn]
    exact ⟨h1,h2,h3,h4,h5,Set.mem_univ _,h7,h8,h9,h10,h11,h12⟩
theorem root_bwd (D:Data) {u:ℕ} {r:ℤ × ℤ × ℤ} (hu:u∈ uRange D)
    (hr:r∈ fiber D.B u D.S D.g0 D.I2 D.I3) :
    ((u:ℤ),r.1,r.2.1,r.2.2)∈ roots D:=by
  rw [mem_uRange_iff'] at hu
  obtain ⟨-,-,hI1u⟩:=hu
  obtain ⟨h1,h2,h3,h4,h5,-,h7,h8,h9,h10,h11,h12⟩:=hr
  refine ⟨h1,h2,h3,h4,h5,?_,h7,h8,h9,h10,h11,h12⟩
  show (((u:ℕ):ℤ):ℝ) / D.A∈ D.I1
  rw [Int.cast_natCast]
  exact hI1u
set_option maxHeartbeats 2200000 in
theorem fiberDecomposition_proof (h70:(∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)):(∀ D:RootcountCPlan.Data,Nat.card (RootcountCPlan.roots D)= ∑ u∈ RootcountCPlan.uRange D,Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)):=by
  intro D
  have hA:(0:ℝ) < D.A:=by linarith [D.hA]
  have hB:(0:ℝ) < D.B:=by linarith [D.hB]
  have hI1:D.I1 ⊆ Set.Icc 1 16:=fun x hx =>
    ⟨le_trans D.ha1 (D.hI1.2 hx).1,le_trans (D.hI1.2 hx).2 D.hb1⟩
  have hI2:D.I2 ⊆ Set.Icc 1 16:=fun x hx =>
    ⟨le_trans D.ha2 (D.hI2.2 hx).1,le_trans (D.hI2.2 hx).2 D.hb2⟩
  have hfin:(roots D).Finite:=h70 D.A D.B hA hB D.S D.g0 D.I1 D.I2 D.I3 hI1 hI2
  let e:↥(roots D) ≃ Σ n:↥(uRange D),↥(fiber D.B (n:ℕ) D.S D.g0 D.I2 D.I3) :=
    { toFun:=fun q => ⟨⟨q.1.1.toNat,(root_fwd D q.2).1⟩,
                         ⟨(q.1.2.1,q.1.2.2.1,q.1.2.2.2),(root_fwd D q.2).2⟩⟩
      invFun:=fun p => ⟨((p.1.1:ℤ),p.2.1.1,p.2.1.2.1,p.2.1.2.2),root_bwd D p.1.2 p.2.2⟩
      left_inv:=by
        rintro ⟨q,hq⟩
        apply Subtype.ext
        have h0:(0:ℤ)≤ q.1:=by
          obtain ⟨h1,-⟩:=hq
          omega
        show (((q.1.toNat:ℕ):ℤ),q.2.1,q.2.2.1,q.2.2.2)= q
        rw [Int.toNat_of_nonneg h0]
      right_inv:=by
        rintro ⟨⟨n,hn⟩,⟨r,hr⟩⟩
        apply Sigma.subtype_ext
        · apply Subtype.ext
          show ((n:ℤ)).toNat= n
          exact Int.toNat_natCast n
        · rfl }
  have:Finite ↥(roots D):=hfin.to_subtype
  have:Finite (Σ n:↥(uRange D),↥(fiber D.B (n:ℕ) D.S D.g0 D.I2 D.I3)) :=
    Finite.of_equiv _ e
  have:∀ n:↥(uRange D),Finite ↥(fiber D.B (n:ℕ) D.S D.g0 D.I2 D.I3):=fun n =>
    Finite.of_injective _
      (@sigma_mk_injective _ (fun m:↥(uRange D) => ↥(fiber D.B (m:ℕ) D.S D.g0 D.I2 D.I3)) n)
  rw [Nat.card_congr e,Nat.card_sigma]
  exact Finset.sum_coe_sort (uRange D) (fun u => Nat.card ↥(fiber D.B u D.S D.g0 D.I2 D.I3))
end RootcountCPlan
end CopiedFiberDecompositionProof454
section CopiedRuBridgeProof
namespace RootcountCPlan
theorem ruBridge_proof:RuBridge:=by
  intro u S c0 v0 d0
  ext q
  simp only [ruPairs,Finset.coe_filter,Finset.mem_product,Finset.mem_Ico,Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.2
  · intro h
    have h':=h
    simp only [Rootcount.Ru,Set.mem_ofPred_eq,Nat.cast_mul] at h'
    exact ⟨⟨⟨h'.1,h'.2.1⟩,⟨h'.2.2.1,h'.2.2.2.1⟩⟩,h⟩
end RootcountCPlan
end CopiedRuBridgeProof
section CopiedCanonicalRuProof
namespace RootcountCPlan
theorem canonicalRu_proof (hRB:RuBridge):CanonicalRu:=by
  have hB:∀ (u S:ℕ) (c0 v0 d0:ℤ),
      (ruPairs u S c0 v0 d0:Set (ℤ × ℤ))= Rootcount.Ru u S c0 v0 d0:=hRB
  intro u S hNZ hu hS c0 v0 d0
  have hinj:Set.InjOn (fun q:ℤ × ℤ => ((q.1:ZMod (u*S)),(q.2:ZMod (u*S))))
      (ruPairs u S c0 v0 d0:Set (ℤ × ℤ)):=by
    intro a ha b hb hab
    rw [hB] at ha hb
    obtain ⟨ha1,ha2,ha3,ha4,-⟩:=ha
    obtain ⟨hb1,hb2,hb3,hb4,-⟩:=hb
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1,h2⟩:=hab
    rw [ZMod.intCast_eq_intCast_iff'] at h1 h2
    rw [Int.emod_eq_of_lt ha1 ha2,Int.emod_eq_of_lt hb1 hb2] at h1
    rw [Int.emod_eq_of_lt ha3 ha4,Int.emod_eq_of_lt hb3 hb4] at h2
    exact Prod.ext h1 h2
  refine ⟨?_,?_,?_⟩
  · rw [← hB,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  · exact Finset.card_image_of_injOn hinj
  · intro h k
    have key:∀ x:ℤ,ZMod.stdAddChar (x:ZMod (u*S)) =
        Complex.exp (2* Real.pi* Complex.I* x / ((u*S:ℕ):ℂ)):=fun x => by
      rw [ZMod.stdAddChar_apply,ZMod.toCircle_intCast]
    unfold ruModPairs
    rw [Finset.sum_image hinj]
    unfold ruExp
    refine Finset.sum_congr rfl (fun q _ => ?_)
    dsimp only
    have e:((h:ZMod (u*S))*(q.1:ZMod (u*S))+(k:ZMod (u*S))*(q.2:ZMod (u*S))) =
        ((h*q.1+ k*q.2:ℤ):ZMod (u*S)):=by push_cast; ring
    rw [e,key]
    congr 1
    push_cast
    ring
end RootcountCPlan
end CopiedCanonicalRuProof
section CopiedNaEquiv
namespace Rootcount
namespace NaProof
theorem equiv_part (u S:ℕ) (hu:1≤ u) (c0 v0 d0 c v:ℤ) :
    (Int.ModEq S c c0∧ Int.ModEq S v v0 ∧
      Int.ModEq (u*S) (c*v) ((u:ℤ)*d0-1)) ↔
    ((u:ℤ)*((1+c*v)/(u:ℤ))-c*v=1 ∧
      Int.ModEq S c c0∧ Int.ModEq S v v0∧ Int.ModEq S ((1+c*v)/(u:ℤ)) d0):=by
  have hu0:(u:ℤ)≠ 0:=by exact_mod_cast (show u≠ 0 by omega)
  constructor
  · rintro ⟨hc,hv,h⟩
    obtain ⟨m,hm⟩:=Int.modEq_iff_dvd.mp h
    have hd:(1+ c*v) / (u:ℤ)= d0 - (S:ℤ)* m:=by
      have h1:1+ c*v= (u:ℤ)*(d0 - (S:ℤ)* m):=by linear_combination -hm
      rw [h1,Int.mul_ediv_cancel_left _ hu0]
    refine ⟨?_,hc,hv,?_⟩
    · rw [hd]; linear_combination hm
    · rw [hd]; exact Int.modEq_iff_dvd.mpr ⟨m,by ring⟩
  · rintro ⟨hdet,hc,hv,hd⟩
    refine ⟨hc,hv,?_⟩
    obtain ⟨m,hm⟩:=Int.modEq_iff_dvd.mp hd
    exact Int.modEq_iff_dvd.mpr ⟨m,by linear_combination (u:ℤ)* hm+ hdet⟩
end NaProof
end Rootcount
end CopiedNaEquiv
section CopiedNaFiber
namespace Rootcount
namespace NaProof
open Finset
def RuF (u S:ℕ) (c0 v0 d0:ℤ):Finset (ℤ × ℤ) :=
  (Ico (0:ℤ) ((u* S:ℕ):ℤ) ×ˢ Ico (0:ℤ) ((u* S:ℕ):ℤ)).filter
    (fun q => Int.ModEq S q.1 c0∧ Int.ModEq S q.2 v0 ∧
      Int.ModEq (u* S) (q.1* q.2) ((u:ℤ)* d0 - 1))
def GF (u S:ℕ) (c0:ℤ):Finset ℤ :=
  (Ico (0:ℤ) ((u* S:ℕ):ℤ)).filter (fun c => Int.ModEq S c c0∧ Int.gcd c u= 1)
theorem Ru_eq_coe (u S:ℕ) (c0 v0 d0:ℤ) :
    Ru u S c0 v0 d0= ↑(RuF u S c0 v0 d0):=by
  ext q
  simp only [Ru,RuF,Set.mem_ofPred_eq,coe_filter,mem_product,mem_Ico]
  tauto
theorem isCoprime_of_mem (u S:ℕ) (d0 c v:ℤ)
    (h:Int.ModEq (u* S) (c* v) ((u:ℤ)* d0 - 1)):IsCoprime c (u:ℤ):=by
  obtain ⟨m,hm⟩:=Int.modEq_iff_dvd.mp h
  exact ⟨-v,d0 - (S:ℤ)* m,by linear_combination hm⟩
set_option maxHeartbeats 2200000 in
theorem fiber_card (u S:ℕ) (hu:1≤ u) (hS:1≤ S) (u0 c0 v0 d0:ℤ)
    (huu0:Int.ModEq S (u:ℤ) u0) (hdet:Int.ModEq S (u0*d0-c0*v0) 1) :
    (RuF u S c0 v0 d0).card= (GF u S c0).card:=by
  have hSpos:(0:ℤ) < S:=by exact_mod_cast hS
  have hupos:(0:ℤ) < u:=by exact_mod_cast hu
  have hN:((u* S:ℕ):ℤ)= (u:ℤ)*(S:ℤ):=by push_cast; ring
  apply Finset.card_nbij Prod.fst
  ·
    intro q hq
    simp only [RuF,coe_filter,mem_product,mem_Ico,Set.mem_ofPred_eq] at hq
    obtain ⟨⟨⟨h1,h2⟩,-⟩,hc,-,hm⟩:=hq
    simp only [GF,coe_filter,mem_Ico,Set.mem_ofPred_eq]
    exact ⟨⟨h1,h2⟩,hc,Int.isCoprime_iff_gcd_eq_one.mp (isCoprime_of_mem u S d0 _ _ hm)⟩
  ·
    intro q hq q' hq' hqq
    simp only [RuF,coe_filter,mem_product,mem_Ico,Set.mem_ofPred_eq] at hq hq'
    obtain ⟨⟨-,⟨hv1,hv2⟩⟩,-,hv,hm⟩:=hq
    obtain ⟨⟨-,⟨hv1',hv2'⟩⟩,-,hv',hm'⟩:=hq'
    have hcop:=isCoprime_of_mem u S d0 _ _ hm
    rw [← hqq] at hm'
    obtain ⟨t,ht⟩:(S:ℤ)∣ q.2 - q'.2:=by
      have:=(Int.ModEq.trans hv hv'.symm)
      have:=Int.modEq_iff_dvd.mp this.symm
      exact this
    have h2:(u:ℤ)* S∣ (S:ℤ)*(q.1* t):=by
      have:=Int.modEq_iff_dvd.mp (Int.ModEq.trans hm' hm.symm)
      have e:q.1* q.2 - q.1* q'.2= (S:ℤ)*(q.1* t):=by
        linear_combination q.1* ht
      rw [← e]; exact this
    have h3:(u:ℤ)∣ q.1* t:=by
      rw [mul_comm (u:ℤ) (S:ℤ)] at h2
      exact (mul_dvd_mul_iff_left hSpos.ne').mp h2
    obtain ⟨s,hs⟩:=hcop.symm.dvd_of_dvd_mul_left h3
    have hmod:Int.ModEq ((u* S:ℕ):ℤ) q.2 q'.2:=by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-s,by rw [hN]; linear_combination -ht - (S:ℤ)* hs⟩
    unfold Int.ModEq at hmod
    rw [Int.emod_eq_of_lt hv1 hv2,Int.emod_eq_of_lt hv1' hv2'] at hmod
    exact Prod.ext hqq hmod
  ·
    intro c hc
    simp only [GF,coe_filter,mem_Ico,Set.mem_ofPred_eq] at hc
    obtain ⟨⟨hc1,hc2⟩,hcc,hg⟩:=hc
    obtain ⟨α,β,hαβ⟩:=Int.isCoprime_iff_gcd_eq_one.mpr hg
    set b:ℤ:=v0 % (S:ℤ) with hb
    have hb0:0≤ b:=Int.emod_nonneg _ hSpos.ne'
    have hbS:b < S:=Int.emod_lt_of_pos _ hSpos
    have hb':b= v0 - (S:ℤ)*(v0 / (S:ℤ)):=Int.emod_def _ _
    obtain ⟨x1,h1⟩:=Int.modEq_iff_dvd.mp hcc
    obtain ⟨x3,h3⟩:=Int.modEq_iff_dvd.mp huu0
    obtain ⟨x4,h4⟩:=Int.modEq_iff_dvd.mp hdet
    set r:ℤ:=x4 - c0*(v0 / (S:ℤ)) - x1* v0+(S:ℤ)* x1*(v0 / (S:ℤ))+ x3* d0
      with hr_def
    have hr:c* b - (u:ℤ)* d0+1= (S:ℤ)* r:=by
      rw [hr_def]
      linear_combination (-b)* h1+(c0 - (S:ℤ)* x1)* hb'+ d0* h3+ h4
    set t:ℤ:=(-r* α) % (u:ℤ) with ht_def
    have ht0:0≤ t:=Int.emod_nonneg _ hupos.ne'
    have htu:t < u:=Int.emod_lt_of_pos _ hupos
    have ht:t= -r* α - (u:ℤ)*((-r* α) / (u:ℤ)):=Int.emod_def _ _
    refine ⟨(c,b+(S:ℤ)* t),?_,rfl⟩
    simp only [RuF,coe_filter,mem_product,mem_Ico,Set.mem_ofPred_eq]
    refine ⟨⟨⟨hc1,hc2⟩,⟨by positivity,?_⟩⟩,hcc,?_,?_⟩
    · rw [hN]
      have:(S:ℤ)* t≤(S:ℤ)*((u:ℤ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hSpos.le
      nlinarith
    · apply Int.modEq_iff_dvd.mpr
      exact ⟨(v0 / (S:ℤ)) - t,by rw [hb']; ring⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨c*((-r* α) / (u:ℤ)) - r* β,?_⟩
      linear_combination (-1:ℤ)* hr - (S:ℤ)* c* ht+(S:ℤ)* r* hαβ
end NaProof
end Rootcount
end CopiedNaFiber
section CopiedNaParam
namespace Rootcount
namespace NaProof
open Finset
set_option maxHeartbeats 2200000 in
theorem param_card (u S:ℕ) (hS:1≤ S) (c0:ℤ) :
    (GF u S c0).card =
      ((range u).filter (fun j => Nat.Coprime ((c0 % (S:ℤ)).toNat+ S* j) u)).card:=by
  have hSpos:(0:ℤ) < S:=by exact_mod_cast hS
  set a:ℕ:=(c0 % (S:ℤ)).toNat with ha_def
  have ha:(a:ℤ)= c0 % (S:ℤ):=Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have haS:a < S:=by
    have:=Int.emod_lt_of_pos c0 hSpos
    omega
  symm
  apply Finset.card_nbij (fun j:ℕ => ((a+ S* j:ℕ):ℤ))
  · intro j hj
    simp only [coe_filter,mem_range,Set.mem_ofPred_eq] at hj
    obtain ⟨hju,hcop⟩:=hj
    simp only [GF,coe_filter,mem_Ico,Set.mem_ofPred_eq]
    refine ⟨⟨by positivity,?_⟩,?_,?_⟩
    · have:a+ S* j < u* S:=by
        have:S*(j+1)≤ S* u:=Nat.mul_le_mul_left S hju
        nlinarith
      exact_mod_cast this
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨c0 / (S:ℤ) - j,?_⟩
      push_cast
      rw [ha,Int.emod_def]
      ring
    · rw [Int.gcd_natCast_natCast]
      exact hcop
  · intro j _ j' _ hjj
    simp only at hjj
    have:a+ S* j= a+ S* j':=by exact_mod_cast hjj
    have:S* j= S* j':=by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  · intro c hc
    simp only [GF,coe_filter,mem_Ico,Set.mem_ofPred_eq] at hc
    obtain ⟨⟨hc1,hc2⟩,hcc,hg⟩:=hc
    have hq0:0≤ c / (S:ℤ):=Int.ediv_nonneg hc1 hSpos.le
    have hcS:c % (S:ℤ)= c0 % (S:ℤ):=hcc
    have hdecomp:c= (S:ℤ)*(c / (S:ℤ))+ c % (S:ℤ):=(Int.mul_ediv_add_emod c _).symm
    have hcj:((a+ S*(c / (S:ℤ)).toNat:ℕ):ℤ)= c:=by
      push_cast
      rw [Int.toNat_of_nonneg hq0,ha,← hcS]
      linarith
    refine ⟨(c / (S:ℤ)).toNat,?_,hcj⟩
    simp only [coe_filter,mem_range,Set.mem_ofPred_eq]
    refine ⟨?_,?_⟩
    · rw [Int.toNat_lt hq0]
      rw [Int.ediv_lt_iff_lt_mul hSpos]
      have:((u* S:ℕ):ℤ)= (u:ℤ)*(S:ℤ):=by push_cast; ring
      linarith
    · rw [← hcj,Int.gcd_natCast_natCast] at hg
      exact hg
end NaProof
end Rootcount
end CopiedNaParam
section CopiedNaCount
namespace Rootcount
namespace NaProof
open Finset
def wOf (u S:ℕ):ℕ:=∏ p∈ u.primeFactors.filter (fun p => ¬p∣ S),p
theorem wOf_dvd (u S:ℕ):wOf u S∣ u :=
  (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd u)
theorem wOf_primeFactors (u S:ℕ) :
    (wOf u S).primeFactors= u.primeFactors.filter (fun p => ¬p∣ S) :=
  Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1)
theorem wOf_coprime (u S:ℕ):Nat.Coprime (wOf u S) S :=
  Nat.Coprime.prod_left (fun p hp => by
    obtain ⟨hp1,hp2⟩:=Finset.mem_filter.mp hp
    exact (Nat.Prime.coprime_iff_not_dvd (Nat.mem_primeFactors.mp hp1).1).mpr hp2)
theorem wOf_pos (u S:ℕ):0 < wOf u S :=
  Finset.prod_pos (fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos)
theorem coprime_u_iff_w (u S a:ℕ) (hu:1≤ u)
    (hA:∀ p,p.Prime→ p∣ S→ p∣ u→ ¬ p∣ a) (j:ℕ) :
    Nat.Coprime (a+ S* j) u↔ Nat.Coprime (a+ S* j) (wOf u S):=by
  constructor
  · intro h
    exact Nat.Coprime.coprime_dvd_right (wOf_dvd u S) h
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpc hpu
    by_cases hpS:p∣ S
    · exact hA p hp hpS hpu ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpS j)).mp hpc)
    · have hmem:p∈ u.primeFactors.filter (fun p => ¬p∣ S) :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpu,by omega⟩,hpS⟩
      have hpw:p∣ wOf u S:=Finset.dvd_prod_of_mem (fun p => p) hmem
      have h1:p∣ Nat.gcd (a+ S* j) (wOf u S):=Nat.dvd_gcd hpc hpw
      rw [Nat.Coprime.gcd_eq_one h] at h1
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
theorem coprime_shift (S w a:ℕ) (hw:0 < w) (hcop:Nat.Coprime S w) :
    ∃ e:ℕ,∀ j:ℕ,Nat.Coprime (a+ S* j) w↔ Nat.Coprime (e+ j) w:=by
  obtain ⟨T,-,hT⟩:=Nat.exists_mul_mod_eq_of_coprime 1 hcop hw.ne'
  refine ⟨T* a,fun j => ?_⟩
  have h1:S* T ≡ 1 [MOD w]:=hT
  have h2:S* T* a+ S* j ≡ 1* a+ S* j [MOD w]:=(h1.mul_right a).add_right (S* j)
  have e1:S* T* a+ S* j= S*(T* a+ j):=by ring
  have e2:1* a+ S* j= a+ S* j:=by ring
  rw [e1,e2] at h2
  have hg:Nat.gcd (S*(T* a+ j)) w= Nat.gcd (a+ S* j) w:=h2.gcd_eq
  constructor
  · intro h
    have h':Nat.Coprime (S*(T* a+ j)) w:=by
      unfold Nat.Coprime; rw [hg]; exact h
    exact (Nat.coprime_mul_iff_left.mp h').2
  · intro h
    have h':Nat.Coprime (S*(T* a+ j)) w:=Nat.coprime_mul_iff_left.mpr ⟨hcop,h⟩
    unfold Nat.Coprime at h' ⊢
    rw [← hg]; exact h'
theorem shift_card (w e u:ℕ) :
    ((range u).filter (fun j => Nat.Coprime (e+ j) w)).card =
      ((Ico e (e+ u)).filter (fun x => w.Coprime x)).card:=by
  apply Finset.card_nbij (fun j => e+ j)
  · intro j hj
    simp only [coe_filter,mem_range,Set.mem_ofPred_eq] at hj
    simp only [coe_filter,mem_Ico,Set.mem_ofPred_eq]
    exact ⟨⟨by omega,by omega⟩,Nat.coprime_comm.mp hj.2⟩
  · intro j _ j' _ h
    simp only at h
    omega
  · intro x hx
    simp only [coe_filter,mem_Ico,Set.mem_ofPred_eq] at hx
    refine ⟨x - e,?_,by simp only; omega⟩
    simp only [coe_filter,mem_range,Set.mem_ofPred_eq]
    refine ⟨by omega,?_⟩
    have:e+(x - e)= x:=by omega
    rw [this]
    exact Nat.coprime_comm.mp hx.2
theorem block_card (w e:ℕ):∀ k:ℕ,
    ((Ico e (e+ w* k)).filter (fun x => w.Coprime x)).card= k* Nat.totient w:=by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit:Ico e (e+ w*(k+1)) =
        Ico e (e+ w* k) ∪ Ico (e+ w* k) (e+ w* k+ w):=by
      rw [Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
      congr 1
      ring
    rw [hsplit,Finset.filter_union,Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring
theorem count_w (u w e:ℕ) (hwu:w∣ u) :
    ((range u).filter (fun j => Nat.Coprime (e+ j) w)).card= (u / w)* Nat.totient w:=by
  obtain ⟨k,rfl⟩:=hwu
  rw [shift_card w e (w* k)]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  · rw [Nat.mul_div_cancel_left k hw]
    exact block_card w e k
theorem coprime_count (u S a:ℕ) (hu:1≤ u)
    (hA:∀ p,p.Prime→ p∣ S→ p∣ u→ ¬ p∣ a) :
    (((range u).filter (fun j => Nat.Coprime (a+ S* j) u)).card:ℝ) =
      (u:ℝ)* primeWeight u S:=by
  have hwpos:0 < wOf u S:=wOf_pos u S
  have hwu:wOf u S∣ u:=wOf_dvd u S
  obtain ⟨e,he⟩:=coprime_shift S (wOf u S) a hwpos (wOf_coprime u S).symm
  have h1:((range u).filter (fun j => Nat.Coprime (a+ S* j) u)) =
      ((range u).filter (fun j => Nat.Coprime (e+ j) (wOf u S))):=by
    apply Finset.filter_congr
    intro j _
    rw [coprime_u_iff_w u S a hu hA j,he j]
  rw [h1,count_w u (wOf u S) e hwu]
  have h3:(Nat.totient (wOf u S):ℝ) =
      (wOf u S:ℝ)* ∏ p∈ u.primeFactors.filter (fun p => ¬p∣ S),(1 - (p:ℝ)⁻¹):=by
    have h:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors (wOf u S))
    rw [wOf_primeFactors] at h
    push_cast at h
    exact h
  have hw0:(wOf u S:ℝ)≠ 0:=by exact_mod_cast hwpos.ne'
  rw [Nat.cast_mul,Nat.cast_div hwu hw0,h3,← mul_assoc,div_mul_cancel₀ _ hw0]
  unfold primeWeight
  simp only [one_div]
end NaProof
end Rootcount
end CopiedNaCount
section CopiedNaMain
namespace Rootcount
namespace NaProof
theorem not_dvd_c0 (S u:ℕ) (u0 c0 v0 d0:ℤ) (huu0:Int.ModEq S (u:ℤ) u0)
    (hdet:Int.ModEq S (u0*d0-c0*v0) 1) (p:ℕ) (hp:p.Prime) (hpS:p∣ S)
    (hpu:p∣ u):¬ (p:ℤ)∣ c0:=by
  intro hpc
  have hpS':(p:ℤ)∣ (S:ℤ):=Int.natCast_dvd_natCast.mpr hpS
  have hpu':(p:ℤ)∣ (u:ℤ):=Int.natCast_dvd_natCast.mpr hpu
  have h1:(p:ℤ)∣ u0 - u:=hpS'.trans (Int.modEq_iff_dvd.mp huu0)
  have h2:(p:ℤ)∣ u0:=by have:=dvd_add h1 hpu'; simpa using this
  have h3:(p:ℤ)∣ 1 - (u0*d0 - c0*v0):=hpS'.trans (Int.modEq_iff_dvd.mp hdet)
  have h4:(p:ℤ)∣ u0*d0 - c0*v0 :=
    dvd_sub (dvd_mul_of_dvd_left h2 d0) (dvd_mul_of_dvd_left hpc v0)
  have h5:(p:ℤ)∣ 1:=by have:=dvd_add h3 h4; simpa using this
  have h6:p∣ 1:=by exact_mod_cast h5
  exact hp.one_lt.ne' (Nat.dvd_one.mp h6)
theorem hA_of (S u:ℕ) (hS:1≤ S) (u0 c0 v0 d0:ℤ) (huu0:Int.ModEq S (u:ℤ) u0)
    (hdet:Int.ModEq S (u0*d0-c0*v0) 1) :
    ∀ p,p.Prime→ p∣ S→ p∣ u→ ¬ p∣ (c0 % (S:ℤ)).toNat:=by
  intro p hp hpS hpu hpa
  apply not_dvd_c0 S u u0 c0 v0 d0 huu0 hdet p hp hpS hpu
  have hSpos:(0:ℤ) < S:=by exact_mod_cast hS
  have ha:(((c0 % (S:ℤ)).toNat:ℕ):ℤ)= c0 % (S:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hSpos.ne')
  have h1:(p:ℤ)∣ c0 % (S:ℤ):=by rw [← ha]; exact Int.natCast_dvd_natCast.mpr hpa
  have h2:(p:ℤ)∣ (S:ℤ)*(c0 / (S:ℤ)) :=
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpS) _
  have:=dvd_add h2 h1
  rwa [Int.mul_ediv_add_emod] at this
theorem count_part (u S:ℕ) (hu:1≤ u) (hSq:Squarefree S) (u0 c0 v0 d0:ℤ)
    (huu0:Int.ModEq S (u:ℤ) u0) (hdet:Int.ModEq S (u0*d0-c0*v0) 1) :
    (Ru u S c0 v0 d0).Finite ∧
      (Nat.card (Ru u S c0 v0 d0):ℝ)= (u:ℝ)* primeWeight u S:=by
  have hS:1≤ S:=Nat.one_le_iff_ne_zero.mpr hSq.ne_zero
  rw [Ru_eq_coe]
  refine ⟨Finset.finite_toSet _,?_⟩
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset,
    fiber_card u S hu hS u0 c0 v0 d0 huu0 hdet,param_card u S hS c0]
  exact coprime_count u S _ hu (hA_of S u hS u0 c0 v0 d0 huu0 hdet)
theorem na:Na :=
  ⟨fun u S hu hSq u0 c0 v0 d0 huu0 hdet => count_part u S hu hSq u0 c0 v0 d0 huu0 hdet,
   fun u S hu _ c0 v0 d0 c v => equiv_part u S hu c0 v0 d0 c v⟩
end NaProof
end Rootcount
end CopiedNaMain
section CopiedTauCompareProof446
namespace RootcountCPlan
theorem tauCompare_proof:(∀ m:ℕ,_root_.tau3 m≤ m.divisors.card^2):=by
  intro m
  by_cases hm:m= 0
  · subst m
    simp [tau3]
  unfold tau3
  calc
    (∑ d∈ m.divisors,(m / d).divisors.card)≤ ∑ _d∈ m.divisors,m.divisors.card:=by
      apply Finset.sum_le_sum
      intro d hd
      exact Finset.card_le_card
        (Nat.divisors_subset_of_dvd hm (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1))
    _= m.divisors.card^2:=by simp [pow_two]
end RootcountCPlan
end CopiedTauCompareProof446
section CopiedOrdDivPowerProof446
namespace RootcountCPlan
theorem polynomial_bound446 (k:ℕ) (hk:0 < k) (a:ℕ) :
    (a+1)^ k≤ k^ k*2^ a:=by
  let q:=a / k
  have h1:a+1≤ k*(q+1):=Nat.succ_le_of_lt (by
    simpa [q,Nat.mul_comm] using Nat.lt_mul_div_succ a hk)
  have h2:q+1≤2^ q:=Nat.succ_le_of_lt q.lt_two_pow_self
  calc
    (a+1)^ k≤(k*(q+1))^ k:=Nat.pow_le_pow_left h1 _
    _= k^ k*(q+1)^ k:=by rw [mul_pow]
    _≤ k^ k*(2^ q)^ k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _= k^ k*2^(q* k):=by rw [pow_mul]
    _≤ k^ k*2^ a:=Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self a k)
theorem ordinaryDivisorPower_proof:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ m.divisors.card^k≤(k^k)^(2^k)*m):=by
  intro k hk n hn
  let D:=k^ k
  have hD:0 < D:=pow_pos hk _
  have hfactor:∀ p∈ n.primeFactors,
      (n.factorization p+1)^ k≤(if p < 2^ k then D else 1)* p^ n.factorization p:=by
    intro p hp
    have hp2:2≤ p:=(Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall:p < 2^ k
    · rw [if_pos hsmall]
      exact (polynomial_bound446 k hk (n.factorization p)).trans <|
        Nat.mul_le_mul_left D (Nat.pow_le_pow_left hp2 _)
    · rw [if_neg hsmall,one_mul]
      have hsucc:n.factorization p+1≤2^ n.factorization p :=
        Nat.succ_le_of_lt (n.factorization p).lt_two_pow_self
      calc
        (n.factorization p+1)^ k≤(2^ n.factorization p)^ k:=Nat.pow_le_pow_left hsucc k
        _= (2^ k)^ n.factorization p:=by rw [← pow_mul,← pow_mul,Nat.mul_comm]
        _≤ p^ n.factorization p:=Nat.pow_le_pow_left (le_of_not_gt hsmall) _
  have hsmallcard:(n.primeFactors.filter fun p => p < 2^ k).card≤2^ k:=by
    calc
      _≤(Finset.range (2^ k)).card:=Finset.card_le_card (by
        intro p hp
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _= 2^ k:=Finset.card_range _
  rw [Nat.card_divisors hn,← Finset.prod_pow]
  calc
    (∏ p∈ n.primeFactors,(n.factorization p+1)^ k) ≤
        ∏ p∈ n.primeFactors,((if p < 2^ k then D else 1)* p^ n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hfactor
    _= D^(n.primeFactors.filter fun p => p < 2^ k).card* n:=by
      rw [Finset.prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
      simp [Finset.prod_ite]
    _≤ D^(2^ k)* n:=Nat.mul_le_mul_right n (Nat.pow_le_pow_right hD hsmallcard)
    _= (k^ k)^(2^ k)* n:=rfl
end RootcountCPlan
end CopiedOrdDivPowerProof446
section CopiedRCAssembleTauPower
namespace RootcountCAssembly
open RootcountCPlan
theorem tauPower_of (hc:(∀ m:ℕ,_root_.tau3 m≤ m.divisors.card^2)) (ho:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ m.divisors.card^k≤(k^k)^(2^k)*m)):(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m):=by
  intro k hk m hm
  calc
    tau3 m^k≤(m.divisors.card^2)^k:=Nat.pow_le_pow_left (hc m) k
    _= m.divisors.card^(2*k):=by rw [pow_mul]
    _≤((2*k)^(2*k))^(2^(2*k))*m:=ho (2*k) (by omega) m hm
end RootcountCAssembly
end CopiedRCAssembleTauPower
section CopiedRootcountOrthProof
open ComplexConjugate
namespace Rootcount
namespace OrthAux
variable (m:ℕ) [NeZero m]
noncomputable def KZ (a b:ZMod m):ℂ :=
  ∑ y:(ZMod m)ˣ,ZMod.stdAddChar (a*(y:ZMod m)+ b*((y⁻¹:(ZMod m)ˣ):ZMod m))
theorem Kl_val (a b:ZMod m):Kl m (a.val:ℤ) (b.val:ℤ)= KZ m a b:=by
  simp only [Kl,KZ,Int.cast_natCast,ZMod.natCast_zmod_val]
theorem sum_char (X:ZMod m) :
    ∑ a:ZMod m,ZMod.stdAddChar (a* X)= if X= 0 then (m:ℂ) else 0:=by
  rw [AddChar.sum_mulShift X (ZMod.isPrimitive_stdAddChar m),ZMod.card]
  split_ifs <;> simp
def Xq (q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ):ZMod m :=
  ((q.1:ZMod m)+(q.2.1:ZMod m)) - ((q.2.2.1:ZMod m)+(q.2.2.2:ZMod m))
def Yq (q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ):ZMod m :=
  (((q.1⁻¹:(ZMod m)ˣ):ZMod m)+((q.2.1⁻¹:(ZMod m)ˣ):ZMod m)) -
    (((q.2.2.1⁻¹:(ZMod m)ˣ):ZMod m)+((q.2.2.2⁻¹:(ZMod m)ˣ):ZMod m))
theorem norm_pow_four (z:ℂ):((‖z‖:ℝ):ℂ)^4= z* z* conj z* conj z:=by
  have h:=Complex.mul_conj' z
  calc ((‖z‖:ℝ):ℂ)^4= (((‖z‖:ℝ):ℂ)^2)^2:=by ring
    _= (z* conj z)^2:=by rw [h]
    _= z* z* conj z* conj z:=by ring
theorem mul4 (f g h k:(ZMod m)ˣ→ ℂ) :
    (∑ y,f y)*(∑ y,g y)*(∑ y,h y)*(∑ y,k y) =
      ∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
        f q.1* g q.2.1* h q.2.2.1* k q.2.2.2:=by
  simp only [Fintype.sum_prod_type]
  calc (∑ y,f y)*(∑ y,g y)*(∑ y,h y)*(∑ y,k y)
      = ((∑ y,f y)*(∑ y,g y))*((∑ y,h y)*(∑ y,k y)):=by ring
    _= (∑ y1,∑ y2,f y1* g y2)*(∑ z1,∑ z2,h z1* k z2):=by
        rw [Finset.sum_mul_sum,Finset.sum_mul_sum]
    _= ∑ y1,∑ y2,∑ z1,∑ z2,f y1* g y2* h z1* k z2:=by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y1 _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun y2 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z1 _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z2 _ => ?_)
        ring
theorem expand4 (a b:ZMod m) :
    KZ m a b* KZ m a b* conj (KZ m a b)* conj (KZ m a b) =
      ∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
        ZMod.stdAddChar (a* Xq m q+ b* Yq m q):=by
  have hconj:conj (KZ m a b)= ∑ z:(ZMod m)ˣ,
      ZMod.stdAddChar (-(a*(z:ZMod m)+ b*((z⁻¹:(ZMod m)ˣ):ZMod m))):=by
    rw [KZ,map_sum]
    simp only [AddChar.map_neg_eq_conj]
  rw [hconj,KZ,mul4]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 1
  simp only [Xq,Yq]
  ring
theorem card_eq_Tm :
    ((Finset.univ.filter (fun q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ =>
        Xq m q= 0∧ Yq m q= 0)).card:ℂ)= (Tm m:ℂ):=by
  congr 1
  rw [Tm,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  refine Finset.filter_congr (fun q _ => ?_)
  simp only [Xq,Yq,sub_eq_zero]
theorem orth_complex :
    ∑ a:ZMod m,∑ b:ZMod m,((‖KZ m a b‖:ℝ):ℂ)^4= (m:ℂ)^2*(Tm m:ℂ):=by
  calc ∑ a:ZMod m,∑ b:ZMod m,((‖KZ m a b‖:ℝ):ℂ)^4
      = ∑ a:ZMod m,∑ b:ZMod m,∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          ZMod.stdAddChar (a* Xq m q+ b* Yq m q):=by
        simp only [norm_pow_four,expand4]
    _= ∑ a:ZMod m,∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,∑ b:ZMod m,
          ZMod.stdAddChar (a* Xq m q+ b* Yq m q) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _= ∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,∑ a:ZMod m,∑ b:ZMod m,
          ZMod.stdAddChar (a* Xq m q+ b* Yq m q):=Finset.sum_comm
    _= ∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (∑ a:ZMod m,ZMod.stdAddChar (a* Xq m q)) *
            (∑ b:ZMod m,ZMod.stdAddChar (b* Yq m q)):=by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [AddChar.map_add_eq_mul]
    _= ∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (if Xq m q= 0 then (m:ℂ) else 0)*(if Yq m q= 0 then (m:ℂ) else 0):=by
        simp only [sum_char]
    _= ∑ q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ,
          (if (Xq m q= 0∧ Yq m q= 0) then (m:ℂ)^2 else 0):=by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [ite_zero_mul_ite_zero,sq]
    _= ((Finset.univ.filter (fun q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ =>
          Xq m q= 0∧ Yq m q= 0)).card:ℂ)*(m:ℂ)^2:=by
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _= (m:ℂ)^2*(Tm m:ℂ):=by
        rw [card_eq_Tm,mul_comm]
end OrthAux
theorem orthogonality_proof:Orthogonality:=by
  intro m _ _
  simp only [OrthAux.Kl_val]
  apply Complex.ofReal_injective
  push_cast
  exact OrthAux.orth_complex m
end Rootcount
end CopiedRootcountOrthProof
section CopiedRootcountUnitInvProof
namespace Rootcount
theorem unitInvariance_proof:UnitInvariance:=by
  intro m _ _ h k s
  unfold Kl
  have hs:((((s:ZMod m).val:ℕ):ℤ):ZMod m)= (s:ZMod m):=by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have hs':(((((s⁻¹:(ZMod m)ˣ):ZMod m).val:ℕ):ℤ):ZMod m) =
      ((s⁻¹:(ZMod m)ˣ):ZMod m):=by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  simp only [Int.cast_mul,hs,hs']
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun y => ?_)
  congr 1
  simp only [Equiv.coe_mulLeft,Units.val_mul,mul_inv]
  ring
end Rootcount
end CopiedRootcountUnitInvProof
section CopiedTmAlgebra425
namespace Rootcount
abbrev Tquad (m:ℕ):={q:(ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ × (ZMod m)ˣ //
    (q.1:ZMod m)+(q.2.1:ZMod m)= (q.2.2.1:ZMod m)+(q.2.2.2:ZMod m) ∧
    ((q.1⁻¹:(ZMod m)ˣ):ZMod m)+((q.2.1⁻¹:(ZMod m)ˣ):ZMod m) =
    ((q.2.2.1⁻¹:(ZMod m)ˣ):ZMod m)+((q.2.2.2⁻¹:(ZMod m)ˣ):ZMod m)}
abbrev Ztriple (m:ℕ):={q:ZMod m × ZMod m × ZMod m // q.1* q.2.1* q.2.2= 0}
theorem elim_units425 {R:Type*} [CommRing R] (a b c d:Rˣ)
    (hs:(a:R)+ b= (c:R)+ d)
    (hi:(↑a⁻¹:R)+ ↑b⁻¹= (↑c⁻¹:R)+ ↑d⁻¹) :
    ((a:R)+ b)*((c:R) - a)*((c:R) - b)= 0:=by
  have ha:(a:R)* ↑a⁻¹= 1:=by simp
  have hb:(b:R)* ↑b⁻¹= 1:=by simp
  have hc:(c:R)* ↑c⁻¹= 1:=by simp
  have hd:(d:R)* ↑d⁻¹= 1:=by simp
  have he:((a:R)+ b)* c* d - ((c:R)+ d)* a* b= 0:=by
    calc
      _= (a:R)* b* c* d*(↑a⁻¹+ ↑b⁻¹ - ↑c⁻¹ - ↑d⁻¹):=by
        linear_combination -(b:R)* c* d* ha - (a:R)* c* d* hb +
          (a:R)* b* d* hc+(a:R)* b* c* hd
      _= 0:=by rw [show (↑a⁻¹:R)+ ↑b⁻¹ - ↑c⁻¹ - ↑d⁻¹= 0 by rw [hi]; ring]; ring
  linear_combination -he+((a:R)* b - ((a:R)+ b)* c)* hs
def triple425 {m:ℕ} (q:Tquad m):Ztriple m :=
  ⟨(↑q.1.1+ ↑q.1.2.1,↑q.1.2.2.1 - ↑q.1.1,↑q.1.2.2.1 - ↑q.1.2.1),
    elim_units425 _ _ _ _ q.2.1 q.2.2⟩
theorem two_val425 {m:ℕ} [NeZero m] (x y:ZMod m)
    (he:2*x= 2*y) (hq:(2*x.val)/m= (2*y.val)/m):x= y:=by
  have hm:(2*x.val)%m= (2*y.val)%m:=by
    have h:((2*x.val:ℕ):ZMod m)= ((2*y.val:ℕ):ZMod m):=by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_zmod_val] using he
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  apply ZMod.val_injective m
  have hx:=Nat.mod_add_div (2*x.val) m
  have hy:=Nat.mod_add_div (2*y.val) m
  rw [hm,hq] at hx
  omega
theorem tm_le_twice425 (m:ℕ) [NeZero m] :
    Tm m≤2* Nat.card (Ztriple m):=by
  classical
  let f:Tquad m→ Ztriple m × Fin 2:=fun q =>
    (triple425 q,⟨(2*(q.1.1:ZMod m).val)/m,
      (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne m))).2
        (by have:=ZMod.val_lt (q.1.1:ZMod m); omega)⟩)
  have hf:Function.Injective f:=by
    intro q r h
    have ht:=congrArg (fun t:Ztriple m × Fin 2 => t.1.1) h
    have hq:=congrArg (fun t:Ztriple m × Fin 2 => t.2.val) h
    have h1:=congrArg Prod.fst ht
    have h2:=congrArg (fun t => t.2.1) ht
    have h3:=congrArg (fun t => t.2.2) ht
    dsimp [f,triple425] at h1 h2 h3 hq
    have hy:(q.1.1:ZMod m)= (r.1.1:ZMod m):=by
      apply two_val425 _ _ _ hq
      linear_combination h1 - h2+ h3
    have hb:(q.1.2.1:ZMod m)= (r.1.2.1:ZMod m):=by linear_combination h1 - hy
    have hc:(q.1.2.2.1:ZMod m)= (r.1.2.2.1:ZMod m):=by linear_combination h2+ hy
    have hd:(q.1.2.2.2:ZMod m)= (r.1.2.2.2:ZMod m):=by
      linear_combination -q.2.1+ r.2.1+ hy+ hb - hc
    apply Subtype.ext
    exact Prod.ext (Units.ext hy) (Prod.ext (Units.ext hb) (Prod.ext (Units.ext hc) (Units.ext hd)))
  have h:=Nat.card_le_card_of_injective f hf
  simpa only [Tm,Nat.card_prod,Nat.card_fin,Nat.mul_comm] using h
end Rootcount
end CopiedTmAlgebra425
end
section
namespace RootcountCPlan
open scoped BigOperators
def TotientRatio:Prop:=∀ m n:ℕ,1≤ m→1≤ n→ n∣ m →
  (n:ℝ)≤(Nat.totient n:ℝ)*(tau3 m:ℝ)
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def PointwiseK:Prop:=∀ (m:ℕ) [NeZero m],1≤ m→ ∀ h k:ℤ,
  ‖Kl m h k‖^4≤2*(tau3 m:ℝ)^2*(m:ℝ)^3*(Nat.gcd (Int.gcd h k) m:ℝ)
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def CRTReduction:Prop:=∀ u S:ℕ,1≤ u→ Squarefree S →
  ∀ [NeZero (u* Nat.gcd u S)],∀ c0 v0 d0:ℤ,
  Int.ModEq S ((u:ℤ)*d0-c0*v0) 1→ ∃ γ:ℤ,
    Int.ModEq (u* Nat.gcd u S) (γ*(S / Nat.gcd u S:ℕ)) 1 ∧
    ∀ h k:ℤ,‖ruExp u S c0 v0 d0 h k‖ ≤
      (Nat.gcd u S:ℝ)⁻¹* ∑ j∈ Finset.range (Nat.gcd u S),
        ‖Kl (u* Nat.gcd u S) (γ*h+(j:ℤ)*u) (γ*k*((u:ℤ)*d0-1))‖
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def GcdBounds:Prop:=∀ u s:ℕ,1≤ u→1≤ s→ ∀ γ q h k j:ℤ,
  Int.gcd γ (u*s:ℕ)= 1→ Int.gcd q (u*s:ℕ)= 1 →
  Nat.gcd (Int.gcd (γ*h+j*(u:ℤ)) (γ*k*q)) (u*s) ≤
    if k= 0 then s*Nat.gcd h.natAbs u else Nat.gcd k.natAbs (u*s)
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def FullRuBounds:Prop:=∃ CK:ℝ,0≤ CK ∧
  ∀ u S:ℕ,1≤ u→ Squarefree S→ ∀ c0 v0 d0:ℤ,
  Int.ModEq S ((u:ℤ)*d0-c0*v0) 1 →
  (∀ h k:ℤ,k≠ 0→ ‖ruExp u S c0 v0 d0 h k‖ ≤
    CK*((u* Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ)*
      (Nat.gcd k.natAbs (u* Nat.gcd u S):ℝ)^(1/4:ℝ)) ∧
  (∀ h:ℤ,h≠ 0→ ‖ruExp u S c0 v0 d0 h 0‖ ≤
    CK*((u* Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ)*
      ((Nat.gcd u S* Nat.gcd h.natAbs u:ℕ):ℝ)^(1/4:ℝ))
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
noncomputable def cycInterval {m:ℕ} [NeZero m] (a:ZMod m) (L:ℕ):Finset (ZMod m):=by
  classical
  exact (Finset.range L).image (fun j => a+(j:ZMod m))
noncomputable def cycIndicator {m:ℕ} [NeZero m] (s:Finset (ZMod m)):ZMod m→ ℂ :=
  fun x => if x∈ s then 1 else 0
noncomputable def normalizedDFT {m:ℕ} [NeZero m] (f:ZMod m→ ℂ) (h:ZMod m):ℂ :=
  (m:ℂ)⁻¹* ZMod.dft f h
noncomputable def cycExp {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (h k:ZMod m):ℂ :=
  ∑ i,ZMod.stdAddChar (h*(p i).1+ k*(p i).2)
noncomputable def cycCount {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (s t:Finset (ZMod m)):ℕ:=by
  classical
  exact (Finset.univ.filter (fun i => (p i).1∈ s∧(p i).2∈ t)).card
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def DFTBoxIdentity:Prop:=∀ (m:ℕ) [NeZero m],∀ M:ℕ,
  ∀ p:Fin M→ ZMod m × ZMod m,∀ s t:Finset (ZMod m),
    (cycCount p s t:ℂ)= ∑ h:ZMod m,∑ k:ZMod m,
      normalizedDFT (cycIndicator s) h* normalizedDFT (cycIndicator t) k* cycExp p h k
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def IntervalDFTBound:Prop:=∀ (m:ℕ) [NeZero m],
  ∀ a:ZMod m,∀ L:ℕ,L≤ m →
    normalizedDFT (cycIndicator (cycInterval a L)) 0= (L:ℂ)/(m:ℂ) ∧
    ∀ h:ZMod m,h≠ 0 →
      ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤
        min ((L:ℝ)/m) (1/(2*(h.valMinAbs.natAbs:ℝ)))
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def HarmonicGCD:Prop:=∀ m N:ℕ,1≤ m →
  (∑ k∈ Finset.Icc 1 N,(Nat.gcd k m:ℝ)/(k:ℝ)) ≤
    (m.divisors.card:ℝ)* ∑ k∈ Finset.Icc 1 N,1/(k:ℝ)
end RootcountCPlan
end
section
open scoped BigOperators
section CopiedTmCount425
namespace Rootcount
open Finset
noncomputable def mults425 (m d:ℕ) [NeZero m]:Finset (ZMod m):=by
  classical
  exact univ.filter (fun a => d∣ a.val)
theorem card_mults425 (m d:ℕ) [NeZero m] (hd:d∣ m) :
    (mults425 m d).card≤ m / d:=by
  classical
  have hp:0 < d:=Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne m))
  let f:{a:ZMod m // a∈ mults425 m d} → Fin (m/d):=fun a =>
    ⟨a.1.val/d,(Nat.div_lt_iff_lt_mul hp).2 (by
      rw [Nat.div_mul_cancel hd]
      exact ZMod.val_lt a.1)⟩
  have hf:Function.Injective f:=by
    intro a b hab
    apply Subtype.ext
    apply ZMod.val_injective m
    have ha:d∣ a.1.val:=(mem_filter.mp a.2).2
    have hb:d∣ b.1.val:=(mem_filter.mp b.2).2
    have h:=congrArg Fin.val hab
    dsimp [f] at h
    calc
      a.1.val= a.1.val/d*d:=(Nat.div_mul_cancel ha).symm
      _= b.1.val/d*d:=by rw [h]
      _= b.1.val:=Nat.div_mul_cancel hb
  simpa using Fintype.card_le_of_injective f hf
theorem quotient_prod425 (a b c m:ℕ) (hm:0 < m) (he:a*b*c=m) :
    (m/a)*(m/b)*(m/c)= m^2:=by
  have hp:0 < a*b*c:=by omega
  have hab:0 < a*b:=pos_of_mul_pos_left hp (Nat.zero_le _)
  have hc:0 < c:=pos_of_mul_pos_right hp (Nat.zero_le _)
  have ha:0 < a:=pos_of_mul_pos_left hab (Nat.zero_le _)
  have hb:0 < b:=pos_of_mul_pos_right hab (Nat.zero_le _)
  have h1:m/a= b*c:=by rw [← he,mul_assoc,Nat.mul_div_cancel_left _ ha]
  have h2:m/b= a*c:=by rw [← he,mul_right_comm,Nat.mul_div_cancel _ hb]
  have h3:m/c= a*b:=by rw [← he,Nat.mul_div_cancel _ hc]
  rw [h1,h2,h3,← he]
  ring
set_option maxHeartbeats 2200000 in
theorem zero_triple_bound425 (m:ℕ) [NeZero m] :
    Nat.card (Ztriple m)≤ m^2* tau3 m:=by
  classical
  let s:Finset (ZMod m × ZMod m × ZMod m):=univ.filter (fun q => q.1*q.2.1*q.2.2=0)
  let ds:=m.divisors.sigma (fun d => (m/d).divisors)
  let box:(Σ _:ℕ,ℕ)→ Finset (ZMod m × ZMod m × ZMod m):=fun d =>
    (mults425 m d.1) ×ˢ ((mults425 m d.2) ×ˢ (mults425 m ((m/d.1)/d.2)))
  have hcover:s ⊆ ds.biUnion box:=by
    intro q hq
    have hz:q.1*q.2.1*q.2.2=0:=(mem_filter.mp hq).2
    have hdiv:m∣ q.1.val*q.2.1.val*q.2.2.val:=by
      apply (ZMod.natCast_eq_zero_iff _ m).mp
      simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using hz
    obtain ⟨ab,c,hab,hc,he⟩:=Nat.dvd_mul.mp hdiv
    obtain ⟨a,b,ha,hb,heab⟩:=Nat.dvd_mul.mp hab
    have he':a*b*c=m:=by rw [heab,he]
    have hp:0 < a*b*c:=he'.symm ▸ Nat.pos_of_ne_zero (NeZero.ne m)
    have hab0:0 < a*b:=pos_of_mul_pos_left hp (Nat.zero_le _)
    have hc0:0 < c:=pos_of_mul_pos_right hp (Nat.zero_le _)
    have ha0:0 < a:=pos_of_mul_pos_left hab0 (Nat.zero_le _)
    have hb0:0 < b:=pos_of_mul_pos_right hab0 (Nat.zero_le _)
    have hma:m/a=b*c:=by rw [← he',mul_assoc,Nat.mul_div_cancel_left _ ha0]
    have hmab:(m/a)/b=c:=by rw [hma,Nat.mul_div_cancel_left _ hb0]
    apply mem_biUnion.mpr
    refine ⟨⟨a,b⟩,?_,?_⟩
    · apply mem_sigma.mpr
      constructor
      · apply Nat.mem_divisors.mpr
        exact ⟨⟨b*c,by simpa only [mul_assoc] using he'.symm⟩,NeZero.ne m⟩
      · apply Nat.mem_divisors.mpr
        rw [hma]
        exact ⟨dvd_mul_right b c,by positivity⟩
    · simp only [box,mem_product,mults425,mem_filter,mem_univ,true_and]
      exact ⟨ha,hb,hmab.symm ▸ hc⟩
  have hbox:∀ d∈ ds,(box d).card≤ m^2:=by
    intro d hd
    have hd1:d.1∣ m:=(Nat.mem_divisors.mp (mem_sigma.mp hd).1).1
    have hd2:d.2∣ m/d.1:=(Nat.mem_divisors.mp (mem_sigma.mp hd).2).1
    have he:d.1*d.2*((m/d.1)/d.2)= m:=by
      rw [mul_assoc,Nat.mul_div_cancel' hd2,Nat.mul_div_cancel' hd1]
    have hd2m:d.2∣ m:=dvd_trans hd2 (Nat.div_dvd_of_dvd hd1)
    have hd3m:((m/d.1)/d.2)∣ m:=by
      exact ⟨d.1*d.2,by simpa only [mul_comm] using he.symm⟩
    calc
      (box d).card= (mults425 m d.1).card *
          ((mults425 m d.2).card*(mults425 m ((m/d.1)/d.2)).card):=by
        simp only [box,card_product]
      _≤(m/d.1)*((m/d.2)*(m/((m/d.1)/d.2))) :=
        Nat.mul_le_mul (card_mults425 m d.1 hd1)
          (Nat.mul_le_mul (card_mults425 m d.2 hd2m) (card_mults425 m _ hd3m))
      _= m^2:=by
        rw [← mul_assoc]
        exact quotient_prod425 _ _ _ m (Nat.pos_of_ne_zero (NeZero.ne m)) he
  have hcard:Nat.card (Ztriple m)= s.card:=by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  calc
    Nat.card (Ztriple m)= s.card:=hcard
    _≤(ds.biUnion box).card:=card_le_card hcover
    _≤ ∑ d∈ ds,(box d).card:=card_biUnion_le
    _≤ ∑ _d∈ ds,m^2:=sum_le_sum hbox
    _= m^2* tau3 m:=by simp [ds,card_sigma,tau3,Nat.mul_comm]
end Rootcount
end CopiedTmCount425
section CopiedTmProof425
namespace Rootcount
theorem tmBound425:TmBound:=by
  intro m hm
  let:NeZero m:=⟨by omega⟩
  calc
    Tm m≤2* Nat.card (Ztriple m):=tm_le_twice425 m
    _≤2*(m^2* tau3 m):=Nat.mul_le_mul_left 2 (zero_triple_bound425 m)
    _= 2* m^2* tau3 m:=by ring
end Rootcount
end CopiedTmProof425
section CopiedKRoot428
namespace Rootcount
lemma kl_congr428 (m:ℕ) [NeZero m] {a a' b b':ℤ}
    (ha:(a:ZMod m)= (a':ZMod m)) (hb:(b:ZMod m)= (b':ZMod m)) :
    Kl m a b= Kl m a' b':=by
  unfold Kl
  rw [ha,hb]
lemma cast_val428 (m:ℕ) [NeZero m] (x:ZMod m) :
    (((x.val:ℕ):ℤ):ZMod m)= x:=by
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
set_option maxHeartbeats 2200000 in
lemma orbit_dvd428 (m:ℕ) [NeZero m] (h k:ℤ) (s s':(ZMod m)ˣ)
    (h1:(h:ZMod m)*(s:ZMod m)= (h:ZMod m)*(s':ZMod m))
    (h2:(k:ZMod m)*((s⁻¹:(ZMod m)ˣ):ZMod m) =
      (k:ZMod m)*((s'⁻¹:(ZMod m)ˣ):ZMod m)) :
    ((m / Nat.gcd (Int.gcd h k) m:ℕ):ℤ) ∣
      (((s':ZMod m).val:ℕ):ℤ) - (((s:ZMod m).val:ℕ):ℤ):=by
  have hs:((s⁻¹:(ZMod m)ˣ):ZMod m)*(s:ZMod m)= 1:=Units.inv_mul s
  have hs':((s'⁻¹:(ZMod m)ˣ):ZMod m)*(s':ZMod m)= 1:=Units.inv_mul s'
  have hk0:(k:ZMod m)*((s':ZMod m) - (s:ZMod m))= 0:=by
    linear_combination ((s:ZMod m)*(s':ZMod m))* h2 - ((k:ZMod m)*(s':ZMod m))* hs
      +((k:ZMod m)*(s:ZMod m))* hs'
  have hh0:(h:ZMod m)*((s':ZMod m) - (s:ZMod m))= 0:=by
    rw [mul_sub,h1,sub_self]
  have hDcast:(((((s':ZMod m).val:ℕ):ℤ) - (((s:ZMod m).val:ℕ):ℤ):ℤ):ZMod m) =
      (s':ZMod m) - (s:ZMod m):=by
    rw [Int.cast_sub,cast_val428,cast_val428]
  have dh:(m:ℤ)∣ h*((((s':ZMod m).val:ℕ):ℤ) - (((s:ZMod m).val:ℕ):ℤ)):=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,hDcast,hh0]
  have dk:(m:ℤ)∣ k*((((s':ZMod m).val:ℕ):ℤ) - (((s:ZMod m).val:ℕ):ℤ)):=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_mul,hDcast,hk0]
  generalize (((s':ZMod m).val:ℕ):ℤ) - (((s:ZMod m).val:ℕ):ℤ)= D at dh dk ⊢
  have dG:(m:ℤ)∣ ((Int.gcd h k:ℕ):ℤ)* D:=by
    rw [Int.gcd_eq_gcd_ab]
    have e:(h* Int.gcdA h k+ k* Int.gcdB h k)* D =
        (h* D)* Int.gcdA h k+(k* D)* Int.gcdB h k:=by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dh _) (dvd_mul_of_dvd_left dk _)
  generalize Int.gcd h k= G at dG ⊢
  have dg:(m:ℤ)∣ ((Nat.gcd G m:ℕ):ℤ)* D:=by
    rw [Nat.gcd_eq_gcd_ab]
    have e:((G:ℤ)* Nat.gcdA G m+(m:ℤ)* Nat.gcdB G m)* D =
        ((G:ℤ)* D)* Nat.gcdA G m+(m:ℤ)*(D* Nat.gcdB G m):=by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left dG _) (dvd_mul_right _ _)
  have gpos:0 < Nat.gcd G m:=Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hmg:((m:ℕ):ℤ)= ((Nat.gcd G m:ℕ):ℤ)*((m / Nat.gcd G m:ℕ):ℤ):=by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right G m)]
  rw [hmg] at dg
  exact (mul_dvd_mul_iff_left (by exact_mod_cast gpos.ne')).mp dg
set_option maxHeartbeats 2200000 in
theorem K_of_uses428 (hOrth:Orthogonality) (hUI:UnitInvariance) (hT:TmBound):K:=by
  intro m _ hm h k
  have mpos:0 < m:=hm
  have gpos:0 < Nat.gcd (Int.gcd h k) m:=Nat.gcd_pos_of_pos_right _ mpos
  have gdvd:Nat.gcd (Int.gcd h k) m∣ m:=Nat.gcd_dvd_right _ m
  have m'pos:0 < m / Nat.gcd (Int.gcd h k) m:=Nat.div_pos (Nat.le_of_dvd mpos gdvd) gpos
  have:NeZero (m / Nat.gcd (Int.gcd h k) m):=⟨m'pos.ne'⟩
  have m'dvd:m / Nat.gcd (Int.gcd h k) m∣ m:=Nat.div_dvd_of_dvd gdvd
  have hsurj:=ZMod.unitsMap_surjective (m:=m) m'dvd
  set L:(ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ→(ZMod m)ˣ:=Function.surjInv hsurj with hLdef
  have hL:∀ t,ZMod.unitsMap m'dvd (L t)= t:=Function.surjInv_eq hsurj
  set φ:(ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ→ ZMod m × ZMod m:=fun t =>
    ((h:ZMod m)*((L t:(ZMod m)ˣ):ZMod m),
      (k:ZMod m)*(((L t)⁻¹:(ZMod m)ˣ):ZMod m)) with hφdef
  set F:ZMod m × ZMod m→ ℝ:=fun p => ‖Kl m (p.1.val:ℤ) (p.2.val:ℤ)‖ ^4 with hFdef
  have hF:∀ t,F (φ t)= ‖Kl m h k‖ ^4:=by
    intro t
    have e:Kl m ((((h:ZMod m)*((L t:(ZMod m)ˣ):ZMod m)).val:ℕ):ℤ)
        ((((k:ZMod m)*(((L t)⁻¹:(ZMod m)ˣ):ZMod m)).val:ℕ):ℤ)= Kl m h k:=by
      rw [← hUI m hm h k (L t)]
      apply kl_congr428
      · rw [cast_val428,Int.cast_mul,cast_val428]
      · rw [cast_val428,Int.cast_mul,cast_val428]
    exact congrArg (fun z:ℂ => ‖z‖ ^4) e
  have hinj:Function.Injective φ:=by
    intro t t' htt
    have hd:=orbit_dvd428 m h k (L t) (L t') (congrArg Prod.fst htt) (congrArg Prod.snd htt)
    have key:(((((L t:(ZMod m)ˣ):ZMod m).val:ℕ):ℤ):ZMod (m / Nat.gcd (Int.gcd h k) m)) =
        (((((L t':(ZMod m)ˣ):ZMod m).val:ℕ):ℤ):ZMod (m / Nat.gcd (Int.gcd h k) m)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
    rw [← hL t,← hL t']
    apply Units.ext
    change ZMod.castHom m'dvd (ZMod (m / Nat.gcd (Int.gcd h k) m)) (L t : ZMod m) =
      ZMod.castHom m'dvd (ZMod (m / Nat.gcd (Int.gcd h k) m)) (L t' : ZMod m)
    simp only [ZMod.castHom_apply,ZMod.cast_eq_val]
    simpa only [Int.cast_natCast] using key
  have hsum:(Nat.totient (m / Nat.gcd (Int.gcd h k) m):ℝ)* ‖Kl m h k‖ ^4 ≤
      (m:ℝ)^2*(Tm m:ℝ):=by
    calc (Nat.totient (m / Nat.gcd (Int.gcd h k) m):ℝ)* ‖Kl m h k‖ ^4
          = ∑ t:(ZMod (m / Nat.gcd (Int.gcd h k) m))ˣ,F (φ t):=by
            simp only [hF,Finset.sum_const,Finset.card_univ,ZMod.card_units_eq_totient,
              nsmul_eq_mul]
      _= ∑ p∈ Finset.univ.image φ,F p :=
            (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
      _≤ ∑ p,F p:=Finset.sum_le_univ_sum_of_nonneg (fun p => pow_nonneg (norm_nonneg _) 4)
      _= ∑ a:ZMod m,∑ b:ZMod m,F (a,b):=Fintype.sum_prod_type _
      _= (m:ℝ)^2*(Tm m:ℝ):=hOrth m hm
  have hTm:(Tm m:ℝ)≤2*(m:ℝ)^2*(tau3 m:ℝ):=by
    exact_mod_cast hT m hm
  have hm2:(0:ℝ)≤(m:ℝ)^2:=by positivity
  calc ‖Kl m h k‖ ^4*(Nat.totient (m / Nat.gcd (Int.gcd h k) m):ℝ)
        = (Nat.totient (m / Nat.gcd (Int.gcd h k) m):ℝ)* ‖Kl m h k‖ ^4:=mul_comm _ _
    _≤(m:ℝ)^2*(Tm m:ℝ):=hsum
    _≤(m:ℝ)^2*(2*(m:ℝ)^2*(tau3 m:ℝ)):=mul_le_mul_of_nonneg_left hTm hm2
    _= 2*(m:ℝ)^4*(tau3 m:ℝ):=by ring
end Rootcount
end CopiedKRoot428
section CopiedTotientRatioProof446
namespace RootcountCPlan
theorem le_totient_mul_card_divisors446 (n:ℕ) (hn:1≤ n) :
    n≤ Nat.totient n* n.divisors.card:=by
  calc n= ∑ d∈ n.divisors,Nat.totient d:=(Nat.sum_totient n).symm
    _≤ ∑ _d∈ n.divisors,Nat.totient n:=by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _= Nat.totient n* n.divisors.card:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
theorem card_divisors_le_tau3_446 (m:ℕ) (hm:m≠ 0):m.divisors.card≤ tau3 m:=by
  unfold tau3
  have h1:(1:ℕ)∈ m.divisors:=Nat.one_mem_divisors.mpr hm
  have h:=Finset.single_le_sum (f:=fun d => (m / d).divisors.card)
    (fun _ _ => Nat.zero_le _) h1
  simpa using h
theorem totientRatio_proof:TotientRatio:=by
  intro m n hm hn hnm
  have hm0:m≠ 0:=by omega
  have h1:n≤ Nat.totient n* n.divisors.card:=le_totient_mul_card_divisors446 n hn
  have h2:n.divisors.card≤ m.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hnm)
  have h3:m.divisors.card≤ tau3 m:=card_divisors_le_tau3_446 m hm0
  have h4:n≤ Nat.totient n* tau3 m:=h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  exact_mod_cast h4
end RootcountCPlan
end CopiedTotientRatioProof446
section CopiedN66Proof450
namespace RootcountJoins450
open RootcountCPlan
theorem pointwiseFromK:(Rootcount.K→ RootcountCPlan.TotientRatio→ RootcountCPlan.PointwiseK):=by
  intro hK hT m _ hm h k
  let d:=Nat.gcd (Int.gcd h k) m
  let n:=m / d
  have hm0:0 < m:=hm
  have hdvd:d∣ m:=Nat.gcd_dvd_right _ _
  have hd0:0 < d:=Nat.gcd_pos_of_pos_right _ hm0
  have hnd:n* d= m:=Nat.div_mul_cancel hdvd
  have hn0:0 < n:=by
    apply Nat.pos_of_ne_zero
    intro hnz
    have he:=hnd
    rw [hnz,zero_mul] at he
    exact (Nat.ne_of_gt hm0) he.symm
  have hnm:n∣ m:=⟨d,hnd.symm⟩
  have hratio:=hT m n hm hn0 hnm
  have hmoment:=hK m hm h k
  have hndR:(n:ℝ)*(d:ℝ)= (m:ℝ):=by exact_mod_cast hnd
  have h1:‖Kl m h k‖^4*(n:ℝ) ≤
      2*(m:ℝ)^4*(tau3 m:ℝ)^2:=by
    calc
      _≤ ‖Kl m h k‖^4*((Nat.totient n:ℝ)*(tau3 m:ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _= (‖Kl m h k‖^4*(Nat.totient n:ℝ))*(tau3 m:ℝ):=by ring
      _≤(2*(m:ℝ)^4*(tau3 m:ℝ))*(tau3 m:ℝ) :=
        mul_le_mul_of_nonneg_right hmoment (by positivity)
      _= _:=by ring
  have h2:=mul_le_mul_of_nonneg_right h1 (show (0:ℝ)≤ d by positivity)
  have hmR:(0:ℝ) < m:=by exact_mod_cast hm0
  apply (mul_le_mul_iff_left₀ hmR).mp
  calc
    _= (‖Kl m h k‖^4*(n:ℝ))*(d:ℝ):=by rw [mul_assoc,hndR]
    _≤(2*(m:ℝ)^4*(tau3 m:ℝ)^2)*(d:ℝ):=h2
    _= _:=by dsimp [d]; ring
end RootcountJoins450
end CopiedN66Proof450
section CopiedRCAssemblePointwiseK
namespace RootcountCAssembly
open RootcountCPlan
theorem pointwise_of (h1:Rootcount.K) (h2:TotientRatio)
    (h3:(Rootcount.K→ RootcountCPlan.TotientRatio→ RootcountCPlan.PointwiseK)):PointwiseK:=h3 h1 h2
end RootcountCAssembly
end CopiedRCAssemblePointwiseK
section CopiedCRTReductionProof440
open scoped BigOperators
namespace CRT440
lemma split_coprime (u S:ℕ) (hu:1≤ u) (hS:Squarefree S) :
    Nat.Coprime (S / Nat.gcd u S) (u* Nat.gcd u S):=by
  have h:Nat.Coprime (S / Nat.gcd u S) u:=by
    simpa [Nat.gcd_comm] using Nat.coprime_div_gcd_of_squarefree hS (by omega:u≠ 0)
  exact h.mul_right (h.of_dvd_right (Nat.gcd_dvd_left u S))
lemma inverse_exists (u S:ℕ) (hu:1≤ u) (hS:Squarefree S) :
    ∃ γ:ℤ,Int.ModEq (u* Nat.gcd u S) (γ*(S / Nat.gcd u S:ℕ)) 1:=by
  obtain ⟨γ,hγ⟩:=Int.mod_coprime (split_coprime u S hu hS)
  exact ⟨γ,by simpa [mul_comm] using hγ⟩
lemma q_isUnit (u s:ℕ) (hs:s∣ u) (d:ℤ) :
    IsUnit ((u:ZMod (u*s))*(d:ZMod (u*s)) - 1):=by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨-1 - (u:ZMod (u*s))*(d:ZMod (u*s)),?_⟩
  have hz:(u:ZMod (u*s))^2= 0:=by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    simpa [pow_two] using Nat.mul_dvd_mul_left u hs
  calc
    _= 1 - (u:ZMod (u*s))^2*(d:ZMod (u*s))^2:=by ring
    _= 1:=by rw [hz]; ring
end CRT440
open scoped BigOperators
namespace CRT440
noncomputable def restrictedKl (u s:ℕ) [NeZero (u*s)]
    (c0 q a b:ℤ):ℂ :=
  ∑ y:(ZMod (u*s))ˣ,
    if Int.ModEq s ((y:ZMod (u*s)).val:ℤ) c0 then
      ZMod.stdAddChar ((a:ZMod (u*s))*(y:ZMod (u*s)) +
        (b*q:ZMod (u*s))*((y⁻¹:(ZMod (u*s))ˣ):ZMod (u*s))) else 0
lemma sum_range_zmod (n:ℕ) [NeZero n] (f:ZMod n→ ℂ) :
    ∑ j∈ Finset.range n,f j= ∑ j:ZMod n,f j:=by
  classical
  apply Finset.sum_bij (fun (j:ℕ) _ => (j:ZMod n)) (by simp)
  · intro a ha b hb hab
    have:=congrArg ZMod.val hab
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] using this
  · intro b _
    exact ⟨b.val,Finset.mem_range.mpr b.val_lt,ZMod.natCast_zmod_val b⟩
  · simp
lemma char_scale (u s:ℕ) (hu:1≤ u) [NeZero s] [NeZero (u*s)] (x:ℤ) :
    ZMod.stdAddChar ((↑u*x:ℤ):ZMod (u*s)) =
      ZMod.stdAddChar (x:ZMod s):=by
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hu0:(u:ℂ)≠ 0:=by exact_mod_cast (by omega:u≠ 0)
  field_simp
lemma char_mask (u s:ℕ) (hu:1≤ u) [NeZero s] [NeZero (u*s)]
    (c0:ℤ) (y:ZMod (u*s)) :
    (∑ j∈ Finset.range s,
      ZMod.stdAddChar ((j:ZMod (u*s))*(u:ZMod (u*s))*(y-(c0:ZMod (u*s))))) =
      if Int.ModEq s (y.val:ℤ) c0 then (s:ℂ) else 0:=by
  classical
  have hc (j:ℕ) :
      ZMod.stdAddChar ((j:ZMod (u*s))*(u:ZMod (u*s))*(y-(c0:ZMod (u*s)))) =
      ZMod.stdAddChar ((j:ZMod s)*((y.val:ZMod s)-(c0:ZMod s))):=by
    convert! char_scale u s hu ((j:ℤ)*((y.val:ℤ)-c0)) using 1 <;>
      push_cast <;> try rw [ZMod.natCast_zmod_val]
    all_goals congr 1 <;> ring
  simp_rw [hc]
  rw [sum_range_zmod s (fun j => ZMod.stdAddChar (j*((y.val:ZMod s)-(c0:ZMod s))))]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar s)]
  simp only [ZMod.card,sub_eq_zero,← Int.cast_natCast (R:=ZMod s),
    ZMod.intCast_eq_intCast_iff,Nat.cast_ite,Nat.cast_zero]
lemma restricted_identity (u s:ℕ) (hu:1≤ u) (hs:1≤ s)
    [NeZero (u*s)] (c0 q a b:ℤ) :
    (s:ℂ)* restrictedKl u s c0 q a b =
      ∑ j∈ Finset.range s,
        ZMod.stdAddChar (-(j:ZMod (u*s))*(u:ZMod (u*s))*(c0:ZMod (u*s))) *
          Kl (u*s) (a+(j:ℤ)*u) (b*q):=by
  classical
  letI:NeZero s:=⟨by omega⟩
  unfold restrictedKl
  rw [Finset.mul_sum]
  calc
    _= ∑ y:(ZMod (u*s))ˣ,
        (∑ j∈ Finset.range s,
          ZMod.stdAddChar ((j:ZMod (u*s))*(u:ZMod (u*s))*((y:ZMod (u*s))-(c0:ZMod (u*s))))) *
          ZMod.stdAddChar ((a:ZMod (u*s))*(y:ZMod (u*s))+
            (b*q:ZMod (u*s))*((y⁻¹:(ZMod (u*s))ˣ):ZMod (u*s))):=by
      apply Finset.sum_congr rfl
      intro y _
      rw [char_mask u s hu]
      split_ifs <;> simp
    _= _:=by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      unfold Kl
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
lemma orthogonality_bound (u s:ℕ) (hu:1≤ u) (hs:1≤ s)
    [NeZero (u*s)] (c0 q a b:ℤ) :
    ‖restrictedKl u s c0 q a b‖ ≤
      (s:ℝ)⁻¹* ∑ j∈ Finset.range s,‖Kl (u*s) (a+(j:ℤ)*u) (b*q)‖:=by
  classical
  have hs0:(s:ℂ)≠ 0:=by exact_mod_cast (by omega:s≠ 0)
  have he:=restricted_identity u s hu hs c0 q a b
  have hx:restrictedKl u s c0 q a b= (s:ℂ)⁻¹ *
      ∑ j∈ Finset.range s,
        ZMod.stdAddChar (-(j:ZMod (u*s))*(u:ZMod (u*s))*(c0:ZMod (u*s))) *
          Kl (u*s) (a+(j:ℤ)*u) (b*q):=by
    rw [← he,← mul_assoc,inv_mul_cancel₀ hs0,one_mul]
  rw [hx,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg s))
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
end CRT440
open scoped BigOperators
namespace CRT440
lemma integer_crt (m t:ℕ) [NeZero m] [NeZero t] (hmt:Nat.Coprime m t)
    (a b:ℤ):∃ c:ℤ,0≤ c∧ c < (m*t:ℕ) ∧
      Int.ModEq m c a∧ Int.ModEq t c b:=by
  letI:NeZero (m*t):=⟨mul_ne_zero (NeZero.ne m) (NeZero.ne t)⟩
  let e:=ZMod.chineseRemainder hmt
  let x:=e.symm ((a:ZMod m),(b:ZMod t))
  have hx:e x= ((a:ZMod m),(b:ZMod t)):=e.apply_symm_apply _
  refine ⟨x.val,by positivity,by exact_mod_cast x.val_lt,?_,?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    have:=congrArg Prod.fst hx
    change (ZMod.cast x:ZMod m × ZMod t).1= _ at this
    rw [Prod.fst_zmod_cast,ZMod.cast_eq_val] at this
    simpa only [Int.cast_natCast] using this
  · rw [← ZMod.intCast_eq_intCast_iff]
    have:=congrArg Prod.snd hx
    change (ZMod.cast x:ZMod m × ZMod t).2= _ at this
    rw [Prod.snd_zmod_cast,ZMod.cast_eq_val] at this
    simpa only [Int.cast_natCast] using this
lemma modEq_mul (m t:ℕ) (hmt:Nat.Coprime m t) (a b:ℤ) :
    Int.ModEq (m*t) a b↔ Int.ModEq m a b∧ Int.ModEq t a b:=by
  simpa using (Int.modEq_and_modEq_iff_modEq_mul
    (m:=(m:ℤ)) (n:=(t:ℤ)) (a:=a) (b:=b) (by simpa using hmt)).symm
lemma repr_unique (n:ℕ) (a b:ℤ) (ha0:0≤ a) (han:a < n)
    (hb0:0≤ b) (hbn:b < n) (hab:Int.ModEq n a b):a= b:=by
  simpa [Int.ModEq,Int.emod_eq_of_lt ha0 han,Int.emod_eq_of_lt hb0 hbn] using hab
lemma mem_ruPairs (u S:ℕ) (c0 v0 d0:ℤ) (q:ℤ × ℤ) :
    q∈ RootcountCPlan.ruPairs u S c0 v0 d0↔ q∈ Rootcount.Ru u S c0 v0 d0:=by
  classical
  simp only [RootcountCPlan.ruPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
  constructor
  · exact And.right
  · intro h
    exact ⟨⟨⟨h.1,by simpa using h.2.1⟩,⟨h.2.2.1,by simpa using h.2.2.2.1⟩⟩,h⟩
lemma exp_char (u S:ℕ) [NeZero (u*S)] (c v h k:ℤ) :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*
      (((h:ℝ)*c+(k:ℝ)*v)/((u*S:ℕ):ℝ):ℂ)) =
    ZMod.stdAddChar (((h*c+k*v:ℤ):ZMod (u*S))):=by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring
end CRT440
open scoped BigOperators
namespace CRT440
lemma pair_product (u s t:ℕ) (c0 v0 d0:ℤ) (p:ℤ × ℤ)
    (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    (p.1:ZMod (u*s))*(p.2:ZMod (u*s))= (u:ZMod (u*s))*(d0:ZMod (u*s))-1:=by
  have h:=(mem_ruPairs _ _ _ _ _ _).mp hp
  have hm:(u*s:ℕ)∣ u*(s*t):=⟨t,by ring⟩
  have he:=Int.ModEq.of_dvd (show ((u*s:ℕ):ℤ)∣ ((u*(s*t):ℕ):ℤ) by exact_mod_cast hm)
    h.2.2.2.2.2.2
  have he':=(ZMod.intCast_eq_intCast_iff _ _ (u*s)).mpr he
  simpa only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one] using he'
lemma pair_unit (u s t:ℕ) (hs:s∣ u) (c0 v0 d0:ℤ) (p:ℤ × ℤ)
    (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    IsUnit (p.1:ZMod (u*s)):=by
  have h:IsUnit ((p.1:ZMod (u*s))*(p.2:ZMod (u*s))):=by
    rw [pair_product u s t c0 v0 d0 p hp]
    exact q_isUnit u s hs d0
  obtain ⟨r,hr⟩:=isUnit_iff_exists_inv.mp h
  exact isUnit_iff_exists_inv.mpr ⟨(p.2:ZMod (u*s))*r,by simpa [mul_assoc] using hr⟩
lemma pair_v (u s t:ℕ) (c0 v0 d0:ℤ) (p:ℤ × ℤ)
    (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (y:(ZMod (u*s))ˣ) (hy:(y:ZMod (u*s))= (p.1:ZMod (u*s))) :
    (p.2:ZMod (u*s))= ((u:ZMod (u*s))*(d0:ZMod (u*s))-1) *
      ((y⁻¹:(ZMod (u*s))ˣ):ZMod (u*s)):=by
  rw [← pair_product u s t c0 v0 d0 p hp,← hy]
  calc
    _= (p.2:ZMod (u*s))*((y:ZMod (u*s))*((y⁻¹:(ZMod (u*s))ˣ):ZMod (u*s))):=by simp
    _= _:=by ring
lemma pair_injective (u s t:ℕ) [NeZero (u*s)] (hmt:Nat.Coprime (u*s) t)
    (c0 v0 d0:ℤ) (p r:ℤ × ℤ)
    (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (hr:r∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0)
    (y:(ZMod (u*s))ˣ)
    (hy:(y:ZMod (u*s))= (p.1:ZMod (u*s)))
    (hyr:(y:ZMod (u*s))= (r.1:ZMod (u*s))):p= r:=by
  have hp':=(mem_ruPairs _ _ _ _ _ _).mp hp
  have hr':=(mem_ruPairs _ _ _ _ _ _).mp hr
  have hc:Int.ModEq (u*s) p.1 r.1 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (hy.symm.trans hyr)
  have hv:Int.ModEq (u*s) p.2 r.2 :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp
      ((pair_v u s t c0 v0 d0 p hp y hy).trans (pair_v u s t c0 v0 d0 r hr y hyr).symm)
  have hst:(t:ℤ)∣ (s*t:ℕ):=by exact_mod_cast dvd_mul_left t s
  have hct:=(hp'.2.2.2.2.1.of_dvd hst).trans (hr'.2.2.2.2.1.of_dvd hst).symm
  have hvt:=(hp'.2.2.2.2.2.1.of_dvd hst).trans (hr'.2.2.2.2.2.1.of_dvd hst).symm
  apply Prod.ext
  · apply repr_unique (u*(s*t)) p.1 r.1 hp'.1 hp'.2.1 hr'.1 hr'.2.1
    simpa only [Nat.mul_assoc,Nat.cast_mul,mul_assoc] using (modEq_mul (u*s) t hmt p.1 r.1).mpr ⟨hc,hct⟩
  · apply repr_unique (u*(s*t)) p.2 r.2 hp'.2.2.1 hp'.2.2.2.1 hr'.2.2.1 hr'.2.2.2.1
    simpa only [Nat.mul_assoc,Nat.cast_mul,mul_assoc] using (modEq_mul (u*s) t hmt p.2 r.2).mpr ⟨hv,hvt⟩
set_option maxHeartbeats 2200000 in
lemma pair_exists (u s t:ℕ) [NeZero (u*s)] [NeZero t]
    (hmt:Nat.Coprime (u*s) t) (c0 v0 d0:ℤ)
    (hdet:Int.ModEq (s*t) ((u:ℤ)*d0-c0*v0) 1)
    (y:(ZMod (u*s))ˣ) (hy:Int.ModEq s ((y:ZMod (u*s)).val:ℤ) c0) :
    ∃ p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      (y:ZMod (u*s))= (p.1:ZMod (u*s)):=by
  let z:ZMod (u*s):=((u:ZMod (u*s))*(d0:ZMod (u*s))-1) *
      ((y⁻¹:(ZMod (u*s))ˣ):ZMod (u*s))
  obtain ⟨c,hc0,hcN,hcm,hct⟩:=integer_crt (u*s) t hmt ((y:ZMod (u*s)).val) c0
  obtain ⟨v,hv0,hvN,hvm,hvt⟩:=integer_crt (u*s) t hmt z.val v0
  have hcm':(c:ZMod (u*s))= (y:ZMod (u*s)):=by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcm
  have hvm':(v:ZMod (u*s))= z:=by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hvm
  have hsm:(s:ℤ)∣ (u*s:ℕ):=by exact_mod_cast dvd_mul_left s u
  have hst:Nat.Coprime s t:=hmt.of_dvd_left (dvd_mul_left s u)
  have hcs:Int.ModEq s c c0:=(hcm.of_dvd hsm).trans hy
  have hcv:Int.ModEq (u*s) (c*v) ((u:ℤ)*d0-1):=by
    apply (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mp
    push_cast
    rw [hcm',hvm']
    dsimp [z]
    calc
      _= ((u:ZMod (u*s))*(d0:ZMod (u*s))-1) *
        ((y:ZMod (u*s))*((y⁻¹:(ZMod (u*s))ˣ):ZMod (u*s))):=by ring
      _= _:=by simp
  have hcvs:Int.ModEq s (c*v) ((u:ℤ)*d0-1):=hcv.of_dvd hsm
  have hdets:Int.ModEq s ((u:ℤ)*d0-c0*v0) 1 :=
    hdet.of_dvd (by exact_mod_cast dvd_mul_right s t)
  have hcUnit:IsUnit (c0:ZMod s):=by
    have hcast:=(ZMod.castHom (dvd_mul_left s u) (ZMod s)).isUnit_map y.isUnit
    have hyy:(ZMod.castHom (dvd_mul_left s u) (ZMod s)) (y:ZMod (u*s))= (c0:ZMod s):=by
      rw [← hcm',map_intCast]
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcs
    rwa [hyy] at hcast
  have hvs:Int.ModEq s v v0:=by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    apply hcUnit.mul_left_cancel
    have H:=(ZMod.intCast_eq_intCast_iff _ _ _).mpr hcvs
    have D:=(ZMod.intCast_eq_intCast_iff _ _ _).mpr hdets
    have C:=(ZMod.intCast_eq_intCast_iff _ _ _).mpr hcs
    push_cast at H D
    rw [C] at H
    linear_combination H+ D
  refine ⟨(c,v),(mem_ruPairs _ _ _ _ _ _).mpr ?_,hcm'.symm⟩
  refine ⟨hc0,by simpa [Nat.mul_assoc] using hcN,hv0,by simpa [Nat.mul_assoc] using hvN,
    (modEq_mul s t hst c c0).mpr ⟨hcs,hct⟩,
    (modEq_mul s t hst v v0).mpr ⟨hvs,hvt⟩,?_⟩
  have hdett:Int.ModEq t ((u:ℤ)*d0-c0*v0) 1 :=
    hdet.of_dvd (by exact_mod_cast dvd_mul_left t s)
  have hcvt:Int.ModEq t (c*v) ((u:ℤ)*d0-1):=by
    have H:=hct.mul hvt
    rw [Int.modEq_iff_dvd] at H hdett ⊢
    convert! dvd_sub H hdett using 1 <;> ring
  simpa only [Nat.mul_assoc,Nat.cast_mul,mul_assoc] using
    (modEq_mul (u*s) t hmt (c*v) ((u:ℤ)*d0-1)).mpr ⟨hcv,hcvt⟩
end CRT440
open scoped BigOperators
namespace CRT440
lemma char_scale_right (m t:ℕ) (ht:1≤ t) [NeZero m] [NeZero (m*t)] (x:ℤ) :
    ZMod.stdAddChar ((t*x:ℤ):ZMod (m*t))= ZMod.stdAddChar (x:ZMod m):=by
  rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have ht0:(t:ℂ)≠ 0:=by exact_mod_cast (by omega:t≠ 0)
  field_simp
lemma char_crt_phase (m t:ℕ) (ht:1≤ t) [NeZero m] [NeZero (m*t)]
    (γ x x0:ℤ) (hγ:Int.ModEq m (γ*t) 1) (hx:Int.ModEq t x x0) :
    ZMod.stdAddChar (x:ZMod (m*t)) =
      ZMod.stdAddChar (((1-γ*t)*x0:ℤ):ZMod (m*t)) *
        ZMod.stdAddChar ((γ*x:ℤ):ZMod m):=by
  rw [← char_scale_right m t ht (γ*x),← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  norm_cast
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [Int.modEq_iff_dvd] at hγ hx ⊢
  convert! mul_dvd_mul hγ hx using 1 <;> push_cast <;> ring
lemma char_crt_phase_transport (N m t:ℕ) (ht:1≤ t) [NeZero m] [NeZero N]
    (hN:m*t=N) (γ x x0:ℤ) (hγ:Int.ModEq m (γ*t) 1) (hx:Int.ModEq t x x0) :
    ZMod.stdAddChar (x:ZMod N) =
      ZMod.stdAddChar (((1-γ*t)*x0:ℤ):ZMod N) *
        ZMod.stdAddChar ((γ*x:ℤ):ZMod m):=by
  subst N
  exact char_crt_phase m t ht γ x x0 hγ hx
lemma ru_phase (u s t:ℕ) [NeZero (u*s)] [NeZero (u*(s*t))]
    (ht:1≤ t) (c0 v0 d0 γ:ℤ)
    (hγ:Int.ModEq (u*s) (γ*t) 1) (h k:ℤ) (p:ℤ × ℤ)
    (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
    ZMod.stdAddChar (((h*p.1+k*p.2:ℤ):ZMod (u*(s*t)))) =
      ZMod.stdAddChar (((1-γ*t)*(h*c0+k*v0):ℤ):ZMod (u*(s*t))) *
      ZMod.stdAddChar (((γ*(h*p.1+k*p.2):ℤ):ZMod (u*s))):=by
  have hp':=(mem_ruPairs _ _ _ _ _ _).mp hp
  have hd:(t:ℤ)∣ (s*t:ℕ):=by exact_mod_cast dvd_mul_left t s
  have hx:=((hp'.2.2.2.2.1.of_dvd hd).mul_left h).add
    ((hp'.2.2.2.2.2.1.of_dvd hd).mul_left k)
  exact char_crt_phase_transport (u*(s*t)) (u*s) t ht (Nat.mul_assoc u s t) γ
    (h*p.1+k*p.2) (h*c0+k*v0) hγ hx
end CRT440
open scoped BigOperators
namespace CRT440
lemma restricted_reindex (u s t:ℕ) [NeZero (u*s)] [NeZero t]
    (hs:s∣ u) (hmt:Nat.Coprime (u*s) t) (c0 v0 d0:ℤ)
    (hdet:Int.ModEq (s*t) ((u:ℤ)*d0-c0*v0) 1) (γ h k:ℤ) :
    (∑ p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      ZMod.stdAddChar (((γ*(h*p.1+k*p.2):ℤ):ZMod (u*s)))) =
      restrictedKl u s c0 ((u:ℤ)*d0-1) (γ*h) (γ*k):=by
  classical
  unfold restrictedKl
  rw [← Finset.sum_filter]
  let U (p:ℤ × ℤ) (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :=
    (pair_unit u s t hs c0 v0 d0 p hp).unit
  have hU (p:ℤ × ℤ) (hp:p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0) :
      (U p hp:ZMod (u*s))= (p.1:ZMod (u*s)):=IsUnit.unit_spec _
  apply Finset.sum_bij U
  · intro p hp
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hm:Int.ModEq (u*s) ((U p hp:ZMod (u*s)).val:ℤ) p.1:=by
      apply (ZMod.intCast_eq_intCast_iff _ _ (u*s)).mp
      simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hU p hp
    have hp':=(mem_ruPairs _ _ _ _ _ _).mp hp
    exact (hm.of_dvd (by exact_mod_cast dvd_mul_left s u)).trans
      (hp'.2.2.2.2.1.of_dvd (by exact_mod_cast dvd_mul_right s t))
  · intro p hp r hr he
    apply pair_injective u s t hmt c0 v0 d0 p r hp hr (U p hp) (hU p hp)
    rw [he]
    exact hU r hr
  · intro y hy
    have hy':=(Finset.mem_filter.mp hy).2
    obtain ⟨p,hp,hyp⟩:=pair_exists u s t hmt c0 v0 d0 hdet y hy'
    refine ⟨p,hp,?_⟩
    exact Units.ext ((hU p hp).trans hyp.symm)
  · intro p hp
    have hv:=pair_v u s t c0 v0 d0 p hp (U p hp) (hU p hp)
    push_cast
    rw [← hU p hp,hv]
    congr 1
    ring
lemma crt_reindex_general (u s t:ℕ) [NeZero (u*s)] [NeZero t]
    [NeZero (u*(s*t))] (ht:1≤ t) (hs:s∣ u)
    (hmt:Nat.Coprime (u*s) t) (c0 v0 d0 γ:ℤ)
    (hdet:Int.ModEq (s*t) ((u:ℤ)*d0-c0*v0) 1)
    (hγ:Int.ModEq (u*s) (γ*t) 1) (h k:ℤ) :
    ‖RootcountCPlan.ruExp u (s*t) c0 v0 d0 h k‖ =
      ‖restrictedKl u s c0 ((u:ℤ)*d0-1) (γ*h) (γ*k)‖:=by
  unfold RootcountCPlan.ruExp
  have he:(∑ p∈ RootcountCPlan.ruPairs u (s*t) c0 v0 d0,
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*
        (((h:ℝ)*p.1+(k:ℝ)*p.2)/((u*(s*t):ℕ):ℝ):ℂ))) =
      ZMod.stdAddChar (((1-γ*t)*(h*c0+k*v0):ℤ):ZMod (u*(s*t))) *
      restrictedKl u s c0 ((u:ℤ)*d0-1) (γ*h) (γ*k):=by
    rw [← restricted_reindex u s t hs hmt c0 v0 d0 hdet γ h k,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [exp_char u (s*t)]
    exact ru_phase u s t ht c0 v0 d0 γ hγ h k p hp
  rw [he,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul]
theorem main:RootcountCPlan.CRTReduction:=by
  intro u S hu hS inst c0 v0 d0 hdet
  let s:=Nat.gcd u S
  let t:=S / s
  have hs:1≤ s:=Nat.gcd_pos_of_pos_left S hu
  have hsS:s∣ S:=Nat.gcd_dvd_right u S
  have hst:s*t= S:=Nat.mul_div_cancel' hsS
  have ht:1≤ t:=Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hS.ne_zero) hsS) hs
  haveI:NeZero t:=⟨by omega⟩
  haveI:NeZero (u*(s*t)):=⟨mul_ne_zero (by omega) (by rw [hst]; exact hS.ne_zero)⟩
  obtain ⟨γ,hγ⟩:=inverse_exists u S hu hS
  refine ⟨γ,hγ,?_⟩
  intro h k
  have hd:Int.ModEq (s*t) ((u:ℤ)*d0-c0*v0) 1:=by
    rw [← Nat.cast_mul,hst]
    exact hdet
  have hcop:Nat.Coprime (u*s) t:=(split_coprime u S hu hS).symm
  have H:=crt_reindex_general u s t ht (Nat.gcd_dvd_left u S) hcop c0 v0 d0 γ hd hγ h k
  rw [hst] at H
  rw [H]
  exact orthogonality_bound u s hu hs c0 ((u:ℤ)*d0-1) (γ*h) (γ*k)
end CRT440
end CopiedCRTReductionProof440
section CopiedGcdBoundsProof
namespace RootcountCPlan
set_option maxHeartbeats 2200000 in
theorem gcdBounds_proof:GcdBounds:=by
  intro u s hu hs γ q h k j hγ hq
  have cγ:Nat.Coprime γ.natAbs (u* s):=hγ
  have cq:Nat.Coprime q.natAbs (u* s):=hq
  have hNpos:0 < u* s:=Nat.mul_pos hu hs
  have hGN:Nat.gcd (Int.gcd (γ*h+j*(u:ℤ)) (γ*k*q)) (u*s)∣ u* s:=Nat.gcd_dvd_right _ _
  have hGA:Nat.gcd (Int.gcd (γ*h+j*(u:ℤ)) (γ*k*q)) (u*s)∣ (γ*h+j*(u:ℤ)).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hGB:Nat.gcd (Int.gcd (γ*h+j*(u:ℤ)) (γ*k*q)) (u*s)∣ (γ*k*q).natAbs :=
    (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  generalize Nat.gcd (Int.gcd (γ*h+j*(u:ℤ)) (γ*k*q)) (u*s)= G at hGN hGA hGB ⊢
  split_ifs with hk
  ·
    have h1:G∣ Nat.gcd G u* Nat.gcd G s:=Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hGN
    have h2:Nat.gcd G u∣ Nat.gcd h.natAbs u:=by
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have heA:((Nat.gcd G u:ℕ):ℤ)∣ γ*h+j*(u:ℤ) :=
        Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans hGA)
      have heu:((Nat.gcd G u:ℕ):ℤ)∣ (u:ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have heγh:((Nat.gcd G u:ℕ):ℤ)∣ γ*h:=by
        have e:γ*h= (γ*h+j*(u:ℤ)) - j*(u:ℤ):=by ring
        rw [e]
        exact dvd_sub heA (Dvd.dvd.mul_left heu j)
      have hcop:Nat.Coprime (Nat.gcd G u) γ.natAbs :=
        (cγ.coprime_dvd_right ((Nat.gcd_dvd_right G u).trans (Nat.dvd_mul_right u s))).symm
      have hprod:Nat.gcd G u∣ γ.natAbs* h.natAbs:=by
        rw [← Int.natAbs_mul]
        exact Int.natCast_dvd.mp heγh
      exact hcop.dvd_of_dvd_mul_left hprod
    have h4:G∣ s* Nat.gcd h.natAbs u:=by
      rw [mul_comm]
      exact h1.trans (Nat.mul_dvd_mul h2 (Nat.gcd_dvd_right _ _))
    exact Nat.le_of_dvd (Nat.mul_pos hs (Nat.gcd_pos_of_pos_right _ hu)) h4
  ·
    rw [Int.natAbs_mul,Int.natAbs_mul] at hGB
    have cGγ:Nat.Coprime G γ.natAbs:=(cγ.coprime_dvd_right hGN).symm
    have cGq:Nat.Coprime G q.natAbs:=(cq.coprime_dvd_right hGN).symm
    have hGk:G∣ k.natAbs:=cGγ.dvd_of_dvd_mul_left (cGq.dvd_of_dvd_mul_right hGB)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hNpos) (Nat.dvd_gcd hGk hGN)
end RootcountCPlan
end CopiedGcdBoundsProof
section CopiedN68Proof450
namespace RootcountJoins450
open RootcountCPlan
open scoped BigOperators
private theorem quarter_four (x:ℝ) (hx:0≤ x) :
    (x^(1/4:ℝ))^(4:ℕ)= x:=by
  rw [← Real.rpow_mul_natCast hx]
  norm_num
private theorem gcd_one_of_inverse (m:ℕ) (a b:ℤ)
    (h:Int.ModEq m (a*b) 1):Int.gcd a m= 1:=by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  obtain ⟨z,hz⟩:=Int.modEq_iff_dvd.mp h
  exact ⟨b,z,by linear_combination hz⟩
private theorem gcd_ud_sub_one (u s:ℕ) (hs:s∣ u) (d:ℤ) :
    Int.gcd ((u:ℤ)*d-1) (u*s:ℕ)= 1:=by
  obtain ⟨a,ha⟩:=hs
  have haZ:(u:ℤ)= (s:ℤ)*(a:ℤ):=by exact_mod_cast ha
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  refine ⟨-((u:ℤ)*d+1),(a:ℤ)*d^2,?_⟩
  push_cast
  rw [haZ]
  ring
set_option maxHeartbeats 2200000 in
theorem allFromInputs:(RootcountCPlan.PointwiseK→(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)→ RootcountCPlan.CRTReduction→ RootcountCPlan.GcdBounds→ RootcountCPlan.FullRuBounds):=by
  intro hP hT hCRT hG
  let D:ℝ:=((16:ℝ)^16)^(2^16:ℕ)
  let C:ℝ:=(2* D^(1/4:ℝ))^(1/4:ℝ)
  have hD:0≤ D:=by dsimp [D]; positivity
  have hC:0≤ C:=Real.rpow_nonneg (by positivity) _
  have hC4:C^4= 2* D^(1/4:ℝ):=quarter_four _ (by positivity)
  have norm_bound:∀ (m:ℕ) [NeZero m],1≤ m→ ∀ a b:ℤ,∀ G:ℕ,
      Nat.gcd (Int.gcd a b) m≤ G →
      ‖Kl m a b‖ ≤ C*(m:ℝ)^(13/16:ℝ)*(G:ℝ)^(1/4:ℝ):=by
    intro m _ hm a b G hgd
    have hm0:(0:ℝ) < m:=by exact_mod_cast hm
    have ht:=hT 8 (by norm_num) m (by omega)
    change tau3 m^8≤((16:ℕ)^16)^(2^16:ℕ)*m at ht
    have htR:(tau3 m:ℝ)^8≤ D*(m:ℝ):=by
      dsimp only [D]
      exact_mod_cast ht
    have ht2:(tau3 m:ℝ)^2≤ D^(1/4:ℝ)*(m:ℝ)^(1/4:ℝ):=by
      apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by positivity)
      rw [mul_pow,quarter_four D hD,quarter_four _ hm0.le]
      simpa only [← pow_mul] using htR
    have hpoint:‖Kl m a b‖^4≤2*(tau3 m:ℝ)^2*(m:ℝ)^3*(G:ℝ):=by
      exact (hP m hm a b).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hgd) (by positivity))
    have hmpow:((m:ℝ)^(13/16:ℝ))^(4:ℕ) =
        (m:ℝ)^(1/4:ℝ)*(m:ℝ)^3:=by
      rw [← Real.rpow_mul_natCast hm0.le]
      have he:(13/16:ℝ)*(4:ℕ)= 1/4+(3:ℕ):=by norm_num
      rw [he,Real.rpow_add hm0,Real.rpow_natCast]
    apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by positivity)
    calc
      _≤2*(tau3 m:ℝ)^2*(m:ℝ)^3*(G:ℝ):=hpoint
      _≤2*(D^(1/4:ℝ)*(m:ℝ)^(1/4:ℝ))*(m:ℝ)^3*(G:ℝ):=by
        gcongr
      _= (C*(m:ℝ)^(13/16:ℝ)*(G:ℝ)^(1/4:ℝ))^4:=by
        rw [mul_pow,mul_pow,hC4,hmpow,quarter_four _ (by positivity)]
        ring
  refine ⟨C,hC,?_⟩
  intro u S hu hS c0 v0 d0 hdet
  have hs:0 < Nat.gcd u S:=Nat.gcd_pos_of_pos_left S hu
  have hm:0 < u* Nat.gcd u S:=Nat.mul_pos hu hs
  letI:NeZero (u* Nat.gcd u S):=⟨by omega⟩
  obtain ⟨γ,hγ,hcrt⟩:=hCRT u S hu hS c0 v0 d0 hdet
  have hγg:Int.gcd γ (u* Nat.gcd u S:ℕ)= 1:=gcd_one_of_inverse _ _ _ hγ
  have hqg:Int.gcd ((u:ℤ)*d0-1) (u* Nat.gcd u S:ℕ)= 1 :=
    gcd_ud_sub_one u (Nat.gcd u S) (Nat.gcd_dvd_left u S) d0
  have havg:∀ h k:ℤ,
      ‖ruExp u S c0 v0 d0 h k‖ ≤
      C*((u* Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ)*
        ((if k= 0 then Nat.gcd u S* Nat.gcd h.natAbs u
          else Nat.gcd k.natAbs (u* Nat.gcd u S):ℕ):ℝ)^(1/4:ℝ):=by
    intro h k
    let G:=if k= 0 then Nat.gcd u S* Nat.gcd h.natAbs u
      else Nat.gcd k.natAbs (u* Nat.gcd u S)
    let B:=C*((u* Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ)*(G:ℝ)^(1/4:ℝ)
    have hb:∀ j:ℕ,‖Kl (u* Nat.gcd u S) (γ*h+(j:ℤ)*u)
        (γ*k*((u:ℤ)*d0-1))‖ ≤ B:=by
      intro j
      exact norm_bound _ hm _ _ G (hG u (Nat.gcd u S) hu hs γ _ h k j hγg hqg)
    calc
      _≤(Nat.gcd u S:ℝ)⁻¹* ∑ j∈ Finset.range (Nat.gcd u S),
          ‖Kl (u* Nat.gcd u S) (γ*h+(j:ℤ)*u) (γ*k*((u:ℤ)*d0-1))‖:=hcrt h k
      _≤(Nat.gcd u S:ℝ)⁻¹* ∑ _j∈ Finset.range (Nat.gcd u S),B:=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun j _ => hb j)
      _= B:=by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt hs)),one_mul]
  constructor
  · intro h k hk
    simpa only [if_neg hk] using havg h k
  · intro h _hh
    simpa using havg h 0
end RootcountJoins450
end CopiedN68Proof450
section CopiedRCAssembleFullRuBounds
namespace RootcountCAssembly
open RootcountCPlan
theorem fullRu_of (h1:PointwiseK) (h2:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)) (h3:CRTReduction)
    (h4:GcdBounds) (h5:(RootcountCPlan.PointwiseK→(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)→ RootcountCPlan.CRTReduction→ RootcountCPlan.GcdBounds→ RootcountCPlan.FullRuBounds)):FullRuBounds:=h5 h1 h2 h3 h4
end RootcountCAssembly
end CopiedRCAssembleFullRuBounds
section CopiedRCDFTBoxProof445
namespace RootcountCPlan
open scoped BigOperators
theorem normalized_inversion445 {m:ℕ} [NeZero m]
    (f:ZMod m→ ℂ) (x:ZMod m) :
    f x= ∑ h:ZMod m,normalizedDFT f h* ZMod.stdAddChar (h*x):=by
  have hi:=congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at hi
  simp only [smul_eq_mul] at hi
  calc
    f x= (m:ℂ)⁻¹* ∑ h:ZMod m,ZMod.stdAddChar (h*x)* ZMod.dft f h:=hi.symm
    _= ∑ h:ZMod m,normalizedDFT f h* ZMod.stdAddChar (h*x):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _hh
      simp only [normalizedDFT]
      ring
theorem dftBoxIdentity445:DFTBoxIdentity:=by
  intro m _inst M p s t
  have hc:(cycCount p s t:ℂ) =
      ∑ i:Fin M,cycIndicator s (p i).1* cycIndicator t (p i).2:=by
    classical
    calc
      (cycCount p s t:ℂ) =
          ∑ _i∈ Finset.univ.filter (fun i => (p i).1∈ s∧(p i).2∈ t),(1:ℂ):=by
        simp [cycCount]
      _= ∑ i:Fin M,if (p i).1∈ s∧(p i).2∈ t then (1:ℂ) else 0:=by
        rw [Finset.sum_filter]
      _= _:=by
        apply Finset.sum_congr rfl
        intro i _hi
        simp only [cycIndicator]
        split_ifs <;> simp_all
  rw [hc]
  calc
    (∑ i:Fin M,cycIndicator s (p i).1* cycIndicator t (p i).2) =
        ∑ i:Fin M,∑ h:ZMod m,∑ k:ZMod m,
          normalizedDFT (cycIndicator s) h* normalizedDFT (cycIndicator t) k *
            ZMod.stdAddChar (h*(p i).1+k*(p i).2):=by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [normalized_inversion445 (cycIndicator s) (p i).1,
        normalized_inversion445 (cycIndicator t) (p i).2,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [AddChar.map_add_eq_mul]
      ring
    _= _:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _hk
      simp only [cycExp,Finset.mul_sum]
end RootcountCPlan
end CopiedRCDFTBoxProof445
section CopiedInterval443
namespace RootcountCPlan
open scoped BigOperators
lemma interval_image {m:ℕ} [NeZero m] (a:ZMod m) (L:ℕ) :
    cycInterval a L= (Finset.range L).image (fun j:ℕ => a+(j:ZMod m)):=by
  classical
  ext x
  simp [cycInterval,eq_neg_add_iff_add_eq]
lemma interval_inj {m:ℕ} [NeZero m] (a:ZMod m) {L:ℕ} (hL:L≤ m) :
    Set.InjOn (fun j:ℕ => a+(j:ZMod m)) (Finset.range L):=by
  intro i hi j hj hij
  have hc:(i:ZMod m)= (j:ZMod m):=add_left_cancel hij
  have he:=(ZMod.natCast_eq_natCast_iff' i j m).mp hc
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hL),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hL)] at he
lemma char_norm {m:ℕ} [NeZero m] (h:ZMod m):‖ZMod.stdAddChar h‖ = 1:=by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]
lemma interval_dft {m:ℕ} [NeZero m] (a h:ZMod m) {L:ℕ} (hL:L≤ m) :
    normalizedDFT (cycIndicator (cycInterval a L)) h =
      (m:ℂ)⁻¹* ZMod.stdAddChar (-(a*h)) *
        ∑ j∈ Finset.range L,ZMod.stdAddChar (-h)^ j:=by
  classical
  have hs:ZMod.dft (cycIndicator (cycInterval a L)) h =
      ∑ x∈ cycInterval a L,ZMod.stdAddChar (-(x*h)):=by
    simp only [ZMod.dft_apply,cycIndicator,smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [normalizedDFT,hs,interval_image,Finset.sum_image (interval_inj a hL)]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  rw [show -((a+(j:ZMod m))*h)= -(a*h)+ j • (-h) by simp [add_mul,nsmul_eq_mul]; ring]
  rw [AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
lemma interval_zero {m:ℕ} [NeZero m] (a:ZMod m) {L:ℕ} (hL:L≤ m) :
    normalizedDFT (cycIndicator (cycInterval a L)) 0= (L:ℂ)/(m:ℂ):=by
  rw [interval_dft a 0 hL]
  simp [div_eq_mul_inv,mul_comm]
lemma interval_triangle {m:ℕ} [NeZero m] (a h:ZMod m) {L:ℕ} (hL:L≤ m) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤(L:ℝ)/m:=by
  rw [interval_dft a h hL,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
    char_norm,mul_one]
  calc
    (m:ℝ)⁻¹* ‖∑ j∈ Finset.range L,ZMod.stdAddChar (-h)^j‖ ≤
        (m:ℝ)⁻¹* ∑ j∈ Finset.range L,‖ZMod.stdAddChar (-h)^j‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _= (L:ℝ)/m:=by simp [norm_pow,char_norm,div_eq_mul_inv,mul_comm]
lemma char_gap {m:ℕ} [NeZero m] (h:ZMod m) :
    4*(h.valMinAbs.natAbs:ℝ)/(m:ℝ)≤ ‖ZMod.stdAddChar h - 1‖:=by
  have hm:(0:ℝ) < m:=Nat.cast_pos.mpr (NeZero.pos m)
  have hmn:(m:ℝ)≠ 0:=ne_of_gt hm
  have hπ:Real.pi≠ 0:=ne_of_gt Real.pi_pos
  let x:ℝ:=Real.pi*(h.valMinAbs:ℝ) / m
  have hab:|(h.valMinAbs:ℝ)| = (h.valMinAbs.natAbs:ℝ):=by
    simpa only [Int.cast_natCast,Int.cast_abs] using
      congrArg (fun z:ℤ => (z:ℝ)) (Int.natCast_natAbs h.valMinAbs).symm
  have hx:|x| ≤ Real.pi / 2:=by
    dsimp [x]
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hm,hab]
    rw [div_le_iff₀ hm]
    have hb:(h.valMinAbs.natAbs:ℝ)*2≤(m:ℝ):=by
      exact_mod_cast (le_trans (Nat.mul_le_mul_right 2 (ZMod.natAbs_valMinAbs_le h))
        (Nat.div_mul_le_self m 2))
    nlinarith [Real.pi_pos]
  have hj:=Real.mul_abs_le_abs_sin hx
  have hc:ZMod.stdAddChar h= Complex.exp (Complex.I*(2*x:ℝ)):=by
    rw [← ZMod.coe_valMinAbs h,ZMod.stdAddChar_coe]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [hc,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*x)/2= x by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have hax:|x| = Real.pi*(h.valMinAbs.natAbs:ℝ) / m:=by
    dsimp [x]
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos hm,hab]
  rw [hax] at hj
  have hi:2/Real.pi*(Real.pi*(h.valMinAbs.natAbs:ℝ)/m) =
      2*(h.valMinAbs.natAbs:ℝ)/m:=by field_simp
  rw [hi] at hj
  calc
    4*(h.valMinAbs.natAbs:ℝ)/m= 2*(2*(h.valMinAbs.natAbs:ℝ)/m):=by ring
    _≤2*|Real.sin x|:=mul_le_mul_of_nonneg_left hj (by norm_num)
lemma interval_frequency {m:ℕ} [NeZero m] (a h:ZMod m) {L:ℕ}
    (hL:L≤ m) (hh:h≠ 0) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) h‖ ≤
      1/(2*(h.valMinAbs.natAbs:ℝ)):=by
  classical
  let z:ℂ:=ZMod.stdAddChar (-h)
  let G:ℂ:=∑ j∈ Finset.range L,z^j
  have hz:‖z‖ = 1:=char_norm (-h)
  have hA:(0:ℝ) < h.valMinAbs.natAbs:=by
    exact_mod_cast (Int.natAbs_pos.mpr ((ZMod.valMinAbs_eq_zero h).not.mpr hh))
  have hg:G*(z-1)= z^L-1:=geom_sum_mul z L
  have hn:‖G‖*‖z-1‖ ≤2:=by
    calc
      ‖G‖*‖z-1‖ = ‖G*(z-1)‖:=(norm_mul _ _).symm
      _= ‖z^L-1‖:=congrArg norm hg
      _≤ ‖z^L‖+‖(1:ℂ)‖:=norm_sub_le _ _
      _= 2:=by norm_num [norm_pow,hz]
  have hb:‖G‖*(4*(h.valMinAbs.natAbs:ℝ)/m)≤2:=by
    apply le_trans (mul_le_mul_of_nonneg_left (show
      4*(h.valMinAbs.natAbs:ℝ)/m≤ ‖z-1‖ from by
        simpa only [z,ZMod.natAbs_valMinAbs_neg] using char_gap (-h)) (norm_nonneg G)) hn
  rw [interval_dft a h hL,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
    char_norm,mul_one]
  change (m:ℝ)⁻¹* ‖G‖ ≤1/(2*(h.valMinAbs.natAbs:ℝ))
  apply (le_div_iff₀ (by positivity:0 < 2*(h.valMinAbs.natAbs:ℝ))).mpr
  calc
    (m:ℝ)⁻¹*‖G‖*(2*(h.valMinAbs.natAbs:ℝ)) =
      (‖G‖*(4*(h.valMinAbs.natAbs:ℝ)/m))/2:=by ring
    _≤1:=by linarith
theorem intervalDFTBound443:IntervalDFTBound:=by
  intro m _inst a L hL
  refine ⟨interval_zero a hL,?_⟩
  intro h hh
  exact le_min (interval_triangle a h hL) (interval_frequency a h hL hh)
end RootcountCPlan
end CopiedInterval443
section CopiedHarmonic443
namespace RootcountCPlan
open scoped BigOperators
lemma multiples_harmonic443 (d N:ℕ) (hd:0 < d) :
    (∑ k∈ Finset.Icc 1 N,if d∣ k then (d:ℝ)/(k:ℝ) else 0) ≤
      ∑ k∈ Finset.Icc 1 N,1/(k:ℝ):=by
  classical
  let K:=(Finset.Icc 1 N).filter (fun k:ℕ => d∣ k)
  have hk (k:ℕ) (h:k∈ K):1≤ k∧ k≤ N∧ d∣ k:=by
    rcases Finset.mem_filter.mp h with ⟨h1,h2⟩
    exact ⟨(Finset.mem_Icc.mp h1).1,(Finset.mem_Icc.mp h1).2,h2⟩
  have hi:Set.InjOn (fun k:ℕ => k/d) K:=by
    intro k hk1 l hl1 he
    calc
      k= d*(k/d):=(Nat.mul_div_cancel' (hk k hk1).2.2).symm
      _= d*(l/d):=congrArg (fun q:ℕ => d*q) he
      _= l:=Nat.mul_div_cancel' (hk l hl1).2.2
  have hs:K.image (fun k:ℕ => k/d) ⊆ Finset.Icc 1 N:=by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k,hk1,rfl⟩
    have hk1':=hk k hk1
    have hn:k/d≠ 0:=by
      intro he
      have heq:=Nat.mul_div_cancel' hk1'.2.2
      rw [he,mul_zero] at heq
      omega
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn,
      le_trans (Nat.div_le_self k d) hk1'.2.1⟩
  calc
    (∑ k∈ Finset.Icc 1 N,if d∣ k then (d:ℝ)/(k:ℝ) else 0) =
        ∑ k∈ K,(d:ℝ)/(k:ℝ):=(Finset.sum_filter _ _).symm
    _= ∑ j∈ K.image (fun k:ℕ => k/d),1/(j:ℝ):=by
      rw [Finset.sum_image hi]
      apply Finset.sum_congr rfl
      intro k hk1
      have he:(k:ℝ)= (d:ℝ)*((k/d:ℕ):ℝ):=by
        exact_mod_cast (Nat.mul_div_cancel' (hk k hk1).2.2).symm
      rw [he]
      have hd':(d:ℝ)≠ 0:=by exact_mod_cast hd.ne'
      field_simp
    _≤ ∑ j∈ Finset.Icc 1 N,1/(j:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
theorem harmonicGCD443:HarmonicGCD:=by
  classical
  intro m N hm
  have hm0:m≠ 0:=by omega
  calc
    (∑ k∈ Finset.Icc 1 N,(Nat.gcd k m:ℝ)/(k:ℝ)) ≤
        ∑ k∈ Finset.Icc 1 N,∑ d∈ m.divisors,
          if d∣ k then (d:ℝ)/(k:ℝ) else 0:=by
      apply Finset.sum_le_sum
      intro k _hk
      have hg:Nat.gcd k m∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k m,hm0⟩
      have ht:=Finset.single_le_sum
        (f:=fun d:ℕ => if d∣ k then (d:ℝ)/(k:ℝ) else 0)
        (by intro d _hd; split_ifs <;> positivity) hg
      simpa only [if_pos (Nat.gcd_dvd_left k m)] using ht
    _= ∑ d∈ m.divisors,∑ k∈ Finset.Icc 1 N,
          if d∣ k then (d:ℝ)/(k:ℝ) else 0:=Finset.sum_comm
    _≤ ∑ _d∈ m.divisors,∑ k∈ Finset.Icc 1 N,1/(k:ℝ):=by
      apply Finset.sum_le_sum
      intro d hd
      exact multiples_harmonic443 d N (Nat.pos_of_mem_divisors hd)
    _= (m.divisors.card:ℝ)* ∑ k∈ Finset.Icc 1 N,1/(k:ℝ):=by
      simp [Finset.sum_const,nsmul_eq_mul]
end RootcountCPlan
end CopiedHarmonic443
end
section
namespace RootcountCPlan
open scoped BigOperators
def WeightedCyclicCounting:Prop:=∃ C:ℝ,0 < C ∧
  ∀ u S:ℕ,∀ [NeZero (u*S)],1≤ u→1≤ S→ ∀ M:ℕ,
  ∀ p:Fin M→ ZMod (u*S) × ZMod (u*S),∀ K:ℝ,0≤ K →
  (∀ h k:ℤ,0 < max |h| |k| → max |h| |k| ≤((u*S/2:ℕ):ℤ) →
    ‖cycExp p (h:ZMod (u*S)) (k:ZMod (u*S))‖ ≤ K *
      (if k= 0 then ((Nat.gcd u S* Nat.gcd h.natAbs u:ℕ):ℝ)^(1/4:ℝ)
        else (Nat.gcd k.natAbs (u* Nat.gcd u S):ℝ)^(1/4:ℝ))) →
  ∀ a b:ZMod (u*S),∀ L1 L2:ℕ,L1≤ u*S→ L2≤ u*S →
    |(cycCount p (cycInterval a L1) (cycInterval b L2):ℝ) -
      (M:ℝ)*((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤
      C*K*(tau3 (u* Nat.gcd u S):ℝ)*(Nat.gcd u S:ℝ)^(1/4:ℝ)*
        (2+Real.log ((u*S:ℕ):ℝ))^2
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def LogAbsorption:Prop:=∃ C:ℝ,0 < C∧ ∀ x:ℝ,1≤ x →
  (2+Real.log x)^2≤ C*x^(1/25:ℝ)
end RootcountCPlan
end
section
namespace RootcountCPlan
open scoped BigOperators
def FiberEstimate:Prop:=∃ CF:ℝ,0≤ CF ∧
  ∀ B:ℝ,2≤ B→ ∀ u S:ℕ,1≤ u→ Squarefree S→ ∀ g0:SL S,
  (u:ZMod S)= g0 0 0→ ∀ a2 b2 a3 b3:ℝ,
  1≤ a2→ a2≤ b2→ b2≤16→0≤ a3→ a3≤ b3→ b3≤1 →
  ∀ I2 I3:Set ℝ,Between a2 b2 I2→ Between a3 b3 I3→ I3 ⊆ Set.Ico 0 1 →
    (fiber B u S g0 I2 I3).Finite ∧
    |(Nat.card (fiber B u S g0 I2 I3):ℝ) -
      B*(b2-a2)*(b3-a3)/(S:ℝ)^2*Rootcount.primeWeight u S| ≤
      CF*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2
end RootcountCPlan
end
section
open scoped BigOperators
section CopiedN59Proof450
namespace RootcountJoins450
open RootcountCPlan
open scoped BigOperators
private noncomputable def harmonicSum (R:ℕ):ℝ :=
  ∑ r∈ Finset.Icc 1 R,1/(r:ℝ)
private theorem harmonicSum_nonneg (R:ℕ):0≤ harmonicSum R:=by
  unfold harmonicSum
  exact Finset.sum_nonneg (fun _ _ => by positivity)
private theorem harmonicSum_bound (n:ℕ) (hn:1≤ n) :
    harmonicSum (n/2)+1≤2+ Real.log n:=by
  have he:harmonicSum (n/2)= (harmonic (n/2):ℝ):=by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [harmonicSum,one_div]
  rw [he]
  by_cases h:n/2= 0
  · simp only [h,harmonic_zero,Rat.cast_zero,zero_add]
    have hl:0≤ Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast hn)
    linarith
  · have hpos:(0:ℝ) < (n/2:ℕ):=by exact_mod_cast (Nat.pos_of_ne_zero h)
    have hl:=Real.log_le_log hpos (show ((n/2:ℕ):ℝ)≤ n by exact_mod_cast (Nat.div_le_self n 2))
    have hb:=harmonic_le_one_add_log (n/2)
    linarith
private theorem interval_zero_norm (hI:IntervalDFTBound) (n:ℕ) [NeZero n]
    (a:ZMod n) (L:ℕ) (hL:L≤ n) :
    ‖normalizedDFT (cycIndicator (cycInterval a L)) 0‖ ≤1:=by
  rw [(hI n a L hL).1,norm_div]
  simp only [Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast (NeZero.pos n))).2 (by exact_mod_cast hL)
set_option maxHeartbeats 2200000 in
private theorem interval_weight_sum (hI:IntervalDFTBound) (n:ℕ) [NeZero n]
    (a:ZMod n) (L:ℕ) (hL:L≤ n) (w:ℕ→ ℝ)
    (hw:∀ r,0≤ w r) :
    (∑ x∈(Finset.univ:Finset (ZMod n)).erase 0,
      ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖ * w x.valMinAbs.natAbs) ≤
      ∑ r∈ Finset.Icc 1 (n/2),w r / (r:ℝ):=by
  classical
  let F:=normalizedDFT (cycIndicator (cycInterval a L))
  let s:Finset (ZMod n):=Finset.univ.erase 0
  have maps:∀ x∈ s,x.valMinAbs.natAbs∈ Finset.Icc 1 (n/2):=by
    intro x hx
    have hx0:x≠ 0:=(Finset.mem_erase.mp hx).1
    have hz:x.valMinAbs≠ 0:=by simpa using hx0
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by simpa using hz),ZMod.natAbs_valMinAbs_le x⟩
  change (∑ x∈ s,‖F x‖ * w x.valMinAbs.natAbs)≤ _
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_le_sum
  intro r hr
  let t:=s.filter (fun x => x.valMinAbs.natAbs= r)
  have hcard:t.card≤2:=by
    have hsub:t ⊆ {(r:ZMod n),-(r:ZMod n)}:=by
      intro x hx
      have he:=(Finset.mem_filter.mp hx).2
      have he':x.valMinAbs.natAbs= (r:ℤ).natAbs:=by simpa using he
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases Int.natAbs_eq_natAbs_iff.mp he' with hp | hm
      · have hc:=congrArg (fun z:ℤ => (z:ZMod n)) hp
        exact Or.inl (by simpa using hc)
      · have hc:=congrArg (fun z:ℤ => (z:ZMod n)) hm
        exact Or.inr (by simpa using hc)
    exact (Finset.card_le_card hsub).trans (by
      simpa using Finset.card_insert_le (r:ZMod n) {-(r:ZMod n)})
  calc
    _≤ ∑ _x∈ t,(1/(2*(r:ℝ)))* w r:=by
      apply Finset.sum_le_sum
      intro x hx
      have ht:=Finset.mem_filter.mp hx
      have hx0:x≠ 0:=(Finset.mem_erase.mp ht.1).1
      have hb:=((hI n a L hL).2 x hx0).trans (min_le_right _ _)
      change ‖F x‖ ≤ _ at hb
      rw [ht.2] at hb ⊢
      exact mul_le_mul_of_nonneg_right hb (hw r)
    _= (t.card:ℝ)*((1/(2*(r:ℝ)))* w r):=by
      rw [Finset.sum_const,nsmul_eq_mul]
    _≤2*((1/(2*(r:ℝ)))* w r) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by positivity) (hw r))
    _= w r / (r:ℝ):=by ring
private theorem interval_norm_sum (hI:IntervalDFTBound) (n:ℕ) [NeZero n]
    (a:ZMod n) (L:ℕ) (hL:L≤ n) :
    (∑ x:ZMod n,‖normalizedDFT (cycIndicator (cycInterval a L)) x‖) ≤
      1+ harmonicSum (n/2):=by
  classical
  have hw:=interval_weight_sum hI n a L hL (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at hw
  have hz:=interval_zero_norm hI n a L hL
  have he:=Finset.sum_erase_add (Finset.univ:Finset (ZMod n))
    (fun x => ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖) (Finset.mem_univ 0)
  change _≤1+ ∑ r∈ Finset.Icc 1 (n/2),1/(r:ℝ)
  linarith
private theorem gcd_quarter_le (r v:ℕ) (hv:1≤ v) :
    (Nat.gcd r v:ℝ)^(1/4:ℝ)≤ Nat.gcd r v:=by
  have hge:(1:ℝ)≤ Nat.gcd r v:=by exact_mod_cast (Nat.gcd_pos_of_pos_right r hv)
  calc
    _≤(Nat.gcd r v:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    _= _:=Real.rpow_one _
private theorem interval_gcd_sum (hI:IntervalDFTBound) (hH:HarmonicGCD)
    (n:ℕ) [NeZero n] (a:ZMod n) (L:ℕ) (hL:L≤ n)
    (v:ℕ) (hv:1≤ v) :
    (∑ x∈(Finset.univ:Finset (ZMod n)).erase 0,
      ‖normalizedDFT (cycIndicator (cycInterval a L)) x‖ *
        (Nat.gcd x.valMinAbs.natAbs v:ℝ)^(1/4:ℝ)) ≤
      (v.divisors.card:ℝ)*harmonicSum (n/2):=by
  calc
    _≤ ∑ r∈ Finset.Icc 1 (n/2),(Nat.gcd r v:ℝ)^(1/4:ℝ)/(r:ℝ) :=
      interval_weight_sum hI n a L hL _ (fun _ => by positivity)
    _≤ ∑ r∈ Finset.Icc 1 (n/2),(Nat.gcd r v:ℝ)/(r:ℝ):=by
      apply Finset.sum_le_sum
      intro r _
      exact div_le_div_of_nonneg_right (gcd_quarter_le r v hv) (by positivity)
    _≤ _:=hH v (n/2) hv
private theorem divisors_le_tau3 (m:ℕ) (hm:m≠ 0):m.divisors.card≤ tau3 m:=by
  have he:(1:ℕ)∈ m.divisors:=Nat.mem_divisors.mpr ⟨one_dvd m,hm⟩
  have hh:=Finset.single_le_sum (f:=fun d => (m/d).divisors.card)
    (s:=m.divisors) (fun _ _ => Nat.zero_le _) he
  simpa only [Nat.div_one,tau3] using hh
private theorem frequency_upper (n:ℕ) [NeZero n] (x:ZMod n) :
    |x.valMinAbs| ≤((n/2:ℕ):ℤ):=by
  rw [← Int.natCast_natAbs]
  exact_mod_cast ZMod.natAbs_valMinAbs_le x
private theorem frequency_nonzero (n:ℕ) [NeZero n] (x y:ZMod n)
    (hxy:x≠ 0 ∨ y≠ 0):0 < max |x.valMinAbs| |y.valMinAbs|:=by
  rcases hxy with hx | hy
  · exact lt_of_lt_of_le (abs_pos.mpr (by simpa using hx)) (le_max_left _ _)
  · exact lt_of_lt_of_le (abs_pos.mpr (by simpa using hy)) (le_max_right _ _)
set_option maxHeartbeats 2200000 in
theorem weightedFromGeneric:(RootcountCPlan.DFTBoxIdentity→ RootcountCPlan.IntervalDFTBound→ RootcountCPlan.HarmonicGCD→ RootcountCPlan.WeightedCyclicCounting):=by
  classical
  intro hD hI hH
  refine ⟨1,zero_lt_one,?_⟩
  intro u S _ hu hS M p K hK hfreq a b L1 L2 hL1 hL2
  let n:=u*S
  let s:=Nat.gcd u S
  let t:=u*s
  let H:=harmonicSum (n/2)
  let T:ℝ:=tau3 t
  let Q:ℝ:=(s:ℝ)^(1/4:ℝ)
  let F:=normalizedDFT (cycIndicator (cycInterval a L1))
  let G:=normalizedDFT (cycIndicator (cycInterval b L2))
  let e:Finset (ZMod (u*S)):=Finset.univ.erase 0
  let A:=∑ h:ZMod (u*S),‖F h‖
  let U:=∑ h∈ e,‖F h‖ *(Nat.gcd h.valMinAbs.natAbs u:ℝ)^(1/4:ℝ)
  let V:=∑ k∈ e,‖G k‖ *(Nat.gcd k.valMinAbs.natAbs t:ℝ)^(1/4:ℝ)
  have hs:1≤ s:=Nat.gcd_pos_of_pos_left S hu
  have ht:1≤ t:=Nat.mul_pos hu hs
  have hn:1≤ n:=Nat.mul_pos hu hS
  have hH0:0≤ H:=harmonicSum_nonneg _
  have hT0:0≤ T:=by dsimp [T]; positivity
  have hQ:1≤ Q:=Real.one_le_rpow (by exact_mod_cast hs) (by norm_num)
  have hQ0:0≤ Q:=le_trans zero_le_one hQ
  have hU0:0≤ U:=Finset.sum_nonneg (fun _ _ => by positivity)
  have hV0:0≤ V:=Finset.sum_nonneg (fun _ _ => by positivity)
  have hA0:0≤ A:=Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have htu:(u.divisors.card:ℝ)≤ T:=by
    dsimp only [T]
    exact_mod_cast (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega:t≠ 0)
      (show u∣ t from dvd_mul_right u s))).trans (divisors_le_tau3 t (by omega))
  have htt:(t.divisors.card:ℝ)≤ T:=by
    dsimp only [T]
    exact_mod_cast divisors_le_tau3 t (by omega)
  have hUb:U≤ T*H :=
    (interval_gcd_sum hI hH (u*S) a L1 hL1 u hu).trans (mul_le_mul_of_nonneg_right htu hH0)
  have hVb:V≤ T*H :=
    (interval_gcd_sum hI hH (u*S) b L2 hL2 t ht).trans (mul_le_mul_of_nonneg_right htt hH0)
  have hAb:A≤1+H:=interval_norm_sum hI (u*S) a L1 hL1
  have hG0:‖G 0‖ ≤1:=interval_zero_norm hI (u*S) b L2 hL2
  have haxis:∀ h∈ e,‖cycExp p h 0‖ ≤
      K*(Q*(Nat.gcd h.valMinAbs.natAbs u:ℝ)^(1/4:ℝ)):=by
    intro h hh
    have hh0:h≠ 0:=(Finset.mem_erase.mp hh).1
    have hf:=hfreq h.valMinAbs 0
      (by simpa using frequency_nonzero (u*S) h 0 (Or.inl hh0))
      (by simpa using max_le (frequency_upper (u*S) h) (frequency_upper (u*S) 0))
    simp only [Int.cast_zero,ZMod.coe_valMinAbs,ite_true,Nat.cast_mul] at hf
    rw [Real.mul_rpow (Nat.cast_nonneg (Nat.gcd u S)) (Nat.cast_nonneg (Nat.gcd h.valMinAbs.natAbs u))] at hf
    exact hf
  have hother:∀ h:ZMod (u*S),∀ k∈ e,‖cycExp p h k‖ ≤
      K*(Nat.gcd k.valMinAbs.natAbs t:ℝ)^(1/4:ℝ):=by
    intro h k hk
    have hk0:k≠ 0:=(Finset.mem_erase.mp hk).1
    have hkz:k.valMinAbs≠ 0:=by simpa using hk0
    have hf:=hfreq h.valMinAbs k.valMinAbs
      (frequency_nonzero (u*S) h k (Or.inr hk0))
      (max_le (frequency_upper (u*S) h) (frequency_upper (u*S) k))
    simpa only [ZMod.coe_valMinAbs,if_neg hkz] using hf
  let f:=fun h k => F h* G k* cycExp p h k
  have hsplit:(cycCount p (cycInterval a L1) (cycInterval b L2):ℂ) -
      (M:ℂ)*((L1:ℂ)/(u*S:ℕ))*((L2:ℂ)/(u*S:ℕ)) =
      (∑ h∈ e,f h 0)+ ∑ h:ZMod (u*S),∑ k∈ e,f h k:=by
    have hz:f 0 0= (M:ℂ)*((L1:ℂ)/(u*S:ℕ))*((L2:ℂ)/(u*S:ℕ)):=by
      dsimp [f,F,G]
      rw [(hI (u*S) a L1 hL1).1,(hI (u*S) b L2 hL2).1]
      simp only [cycExp,zero_mul,zero_add,AddChar.map_zero_eq_one,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      ring
    have hi:=hD (u*S) M p (cycInterval a L1) (cycInterval b L2)
    change (cycCount p _ _:ℂ)= ∑ h,∑ k,f h k at hi
    have he (h:ZMod (u*S)):(∑ k:ZMod (u*S),f h k)= (∑ k∈ e,f h k)+f h 0 :=
      (Finset.sum_erase_add Finset.univ (f h) (Finset.mem_univ 0)).symm
    rw [hi]
    simp_rw [he]
    rw [Finset.sum_add_distrib,
      ← Finset.sum_erase_add Finset.univ (fun h => f h 0) (Finset.mem_univ 0),hz]
    dsimp only [e]
    ring
  have hdisc:|(cycCount p (cycInterval a L1) (cycInterval b L2):ℝ) -
      (M:ℝ)*((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤
      (∑ h∈ e,‖F h‖*‖G 0‖*‖cycExp p h 0‖) +
        ∑ h:ZMod (u*S),∑ k∈ e,‖F h‖*‖G k‖*‖cycExp p h k‖:=by
    have hr:|(cycCount p (cycInterval a L1) (cycInterval b L2):ℝ) -
        (M:ℝ)*((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| =
        ‖(cycCount p (cycInterval a L1) (cycInterval b L2):ℂ) -
        (M:ℂ)*((L1:ℂ)/(u*S:ℕ))*((L2:ℂ)/(u*S:ℕ))‖:=by
      rw [← Real.norm_eq_abs,← Complex.norm_real]
      push_cast
      rfl
    rw [hr,hsplit]
    calc
      _≤ ‖∑ h∈ e,f h 0‖ + ‖∑ h:ZMod (u*S),∑ k∈ e,f h k‖:=norm_add_le _ _
      _≤(∑ h∈ e,‖f h 0‖)+ ∑ h:ZMod (u*S),∑ k∈ e,‖f h k‖:=by
        apply add_le_add (norm_sum_le _ _)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
      _= _:=by simp only [f,norm_mul]
  have hweighted:|(cycCount p (cycInterval a L1) (cycInterval b L2):ℝ) -
      (M:ℝ)*((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤
      K*(‖G 0‖*Q*U+A*V):=by
    refine hdisc.trans ?_
    calc
      _≤(∑ h∈ e,‖F h‖*‖G 0‖*(K*(Q*(Nat.gcd h.valMinAbs.natAbs u:ℝ)^(1/4:ℝ)))) +
          ∑ h:ZMod (u*S),∑ k∈ e,‖F h‖*‖G k‖*(K*(Nat.gcd k.valMinAbs.natAbs t:ℝ)^(1/4:ℝ)):=by
        apply add_le_add
        · exact Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left (haxis h hh) (by positivity))
        · apply Finset.sum_le_sum
          intro h _
          exact Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hother h k hk) (by positivity))
      _= _:=by
        dsimp only [A,U,V]
        simp_rw [mul_add,Finset.mul_sum,Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl
          intro h _
          ring
        · rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          apply Finset.sum_congr rfl
          intro h _
          ring
  have hlog:=harmonicSum_bound n hn
  have hlog0:0≤2+Real.log (n:ℝ):=le_trans (by linarith) hlog
  have hpoly:Q*(T*H)+(1+H)*(T*H)≤ T*Q*(H+1)^2:=by
    have hx:(1+H)*(T*H)≤ Q*((1+H)*(T*H)):=by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ (by positivity:0≤(1+H)*(T*H))
    nlinarith [mul_nonneg hT0 hQ0]
  calc
    _≤ K*(‖G 0‖*Q*U+A*V):=hweighted
    _≤ K*(1*Q*(T*H)+(1+H)*(T*H)):=by gcongr
    _= K*(Q*(T*H)+(1+H)*(T*H)):=by ring
    _≤ K*(T*Q*(H+1)^2):=mul_le_mul_of_nonneg_left hpoly hK
    _≤ K*(T*Q*(2+Real.log (n:ℝ))^2):=by gcongr
    _= _:=by dsimp [T,Q,n,t,s]; ring
end RootcountJoins450
end CopiedN59Proof450
section CopiedRCAssembleWeightedCyclicCounting
namespace RootcountCAssembly
open RootcountCPlan
theorem weighted_of (h1:DFTBoxIdentity) (h2:IntervalDFTBound)
    (h3:HarmonicGCD) (h4:(RootcountCPlan.DFTBoxIdentity→ RootcountCPlan.IntervalDFTBound→ RootcountCPlan.HarmonicGCD→ RootcountCPlan.WeightedCyclicCounting)):WeightedCyclicCounting:=h4 h1 h2 h3
end RootcountCAssembly
end CopiedRCAssembleWeightedCyclicCounting
section CopiedLogAbsorptionProof446
namespace RootcountCPlan
theorem logAbsorption_proof:LogAbsorption:=by
  refine ⟨2704,by norm_num,fun x hx => ?_⟩
  have hx0:(0:ℝ)≤ x:=le_trans (by norm_num) hx
  have hy:1≤ x^(1 / 50:ℝ):=Real.one_le_rpow hx (by norm_num)
  have hlog0:0≤ Real.log x:=Real.log_nonneg hx
  have hlog:Real.log x≤50* x^(1 / 50:ℝ):=by
    have h:=Real.log_le_rpow_div hx0 (by norm_num:(0:ℝ) < 1 / 50)
    convert! h using 1
    ring
  calc
    (2+ Real.log x)^2≤(52* x^(1 / 50:ℝ))^2:=by
      gcongr
      nlinarith
    _= 2704*(x^(1 / 50:ℝ))^2:=by ring
    _= 2704* x^(1 / 25:ℝ):=by
      rw [← Real.rpow_mul_natCast hx0]
      norm_num
end RootcountCPlan
end CopiedLogAbsorptionProof446
section CopiedN72Proof441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
noncomputable def ruPoints (u S:ℕ) (c0 v0 d0:ℤ) :
    Fin (ruModPairs u S c0 v0 d0).card→ ZMod (u*S) × ZMod (u*S) :=
  fun i => ((ruModPairs u S c0 v0 d0).equivFin.symm i).val
theorem cycExp_ruPoints (hc:CanonicalRu) (u S:ℕ) [NeZero (u*S)]
    (hu:1≤ u) (hS:1≤ S) (c0 v0 d0 h k:ℤ) :
    cycExp (ruPoints u S c0 v0 d0) (h:ZMod (u*S)) (k:ZMod (u*S)) =
      ruExp u S c0 v0 d0 h k:=by
  rw [(hc u S hu hS c0 v0 d0).2.2]
  unfold cycExp ruPoints
  rw [← Finset.sum_coe_sort (ruModPairs u S c0 v0 d0)]
  exact Equiv.sum_comp (ruModPairs u S c0 v0 d0).equivFin.symm
    (fun q:↥(ruModPairs u S c0 v0 d0) =>
      ZMod.stdAddChar ((h:ZMod (u*S))*q.val.1+(k:ZMod (u*S))*q.val.2))
theorem raw_cyclic_discrepancy (hc:CanonicalRu) (hf:FullRuBounds)
    (hw:WeightedCyclicCounting) :
    ∃ C:ℝ,0≤ C∧ ∀ (u S:ℕ) [NeZero (u*S)],
    1≤ u→ Squarefree S→ ∀ c0 v0 d0:ℤ,
    Int.ModEq S ((u:ℤ)*d0-c0*v0) 1 →
    ∀ a b:ZMod (u*S),∀ L1 L2:ℕ,L1≤ u*S→ L2≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2):ℝ) -
      ((ruModPairs u S c0 v0 d0).card:ℝ) *
        ((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤
      C*((u*Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ) *
        (tau3 (u*Nat.gcd u S):ℝ)*(Nat.gcd u S:ℝ)^(1/4:ℝ) *
        (2+Real.log ((u*S:ℕ):ℝ))^2:=by
  obtain ⟨CK,hCK,hfull⟩:=hf
  obtain ⟨CW,hCW,hweighted⟩:=hw
  refine ⟨CW*CK,mul_nonneg hCW.le hCK,?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have hS1:1≤ S:=Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  let K:ℝ:=CK*((u*Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ)
  have hK:0≤ K:=mul_nonneg hCK (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfreq:∀ h k:ℤ,0 < max |h| |k| →
      max |h| |k| ≤((u*S/2:ℕ):ℤ) →
      ‖cycExp (ruPoints u S c0 v0 d0) (h:ZMod (u*S)) (k:ZMod (u*S))‖ ≤
      K*(if k= 0 then ((Nat.gcd u S* Nat.gcd h.natAbs u:ℕ):ℝ)^(1/4:ℝ)
        else (Nat.gcd k.natAbs (u*Nat.gcd u S):ℝ)^(1/4:ℝ)):=by
    intro h k hne _
    rw [cycExp_ruPoints hc u S hu hS1]
    by_cases hk:k= 0
    · subst k
      have hh:h≠ 0:=by intro hh; subst h; norm_num at hne
      simpa only [K,ite_true] using (hfull u S hu hS c0 v0 d0 hdet).2 h hh
    · simpa only [K,if_neg hk] using (hfull u S hu hS c0 v0 d0 hdet).1 h k hk
  have h:=hweighted u S hu hS1 (ruModPairs u S c0 v0 d0).card
    (ruPoints u S c0 v0 d0) K hK hfreq a b L1 L2 hL1 hL2
  simpa only [K,mul_assoc] using h
theorem tau_eighth (ht:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)):∃ C:ℝ,0≤ C ∧
    ∀ m:ℕ,m≠ 0→(tau3 m:ℝ)≤ C*(m:ℝ)^(1/8:ℝ):=by
  let c:ℕ:=((2*8)^(2*8))^(2^(2*8))
  refine ⟨(c:ℝ)^(1/8:ℝ),Real.rpow_nonneg (Nat.cast_nonneg _) _,?_⟩
  intro m hm
  have hn:tau3 m^8≤ c*m:=ht 8 (by decide) m hm
  have hr:(tau3 m:ℝ)^8≤(c:ℝ)*(m:ℝ):=by exact_mod_cast hn
  have hroot:=Real.rpow_le_rpow (show 0≤(tau3 m:ℝ)^8 by positivity)
    hr (show 0≤(1/8:ℝ) by norm_num)
  rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) 8 (1/8:ℝ),
    Real.mul_rpow (Nat.cast_nonneg c) (Nat.cast_nonneg m)] at hroot
  norm_num only [Nat.cast_ofNat,mul_one,show (8:ℝ)*(1/8)= 1 by norm_num,
    Real.rpow_one] at hroot
  exact hroot
set_option maxHeartbeats 2200000 in
theorem analytic_envelope (ht:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)) (hl:LogAbsorption) :
    ∃ C:ℝ,0≤ C∧ ∀ u S:ℕ,1≤ u→1≤ S →
      ((u*Nat.gcd u S:ℕ):ℝ)^(13/16:ℝ) *
        (tau3 (u*Nat.gcd u S):ℝ)*(Nat.gcd u S:ℝ)^(1/4:ℝ) *
        (2+Real.log ((u*S:ℕ):ℝ))^2 ≤
      C*(u:ℝ)^(391/400:ℝ)*(S:ℝ)^(491/400:ℝ):=by
  obtain ⟨CT,hCT,htau⟩:=tau_eighth ht
  obtain ⟨CL,hCL,hlog⟩:=hl
  refine ⟨CT*CL,mul_nonneg hCT hCL.le,?_⟩
  intro u S hu hS
  have hu0:0 < u:=lt_of_lt_of_le (by decide) hu
  have hS0:0 < S:=lt_of_lt_of_le (by decide) hS
  have hg0:0 < Nat.gcd u S:=Nat.gcd_pos_of_pos_left S hu0
  have hm0:u*Nat.gcd u S≠ 0:=Nat.ne_of_gt (Nat.mul_pos hu0 hg0)
  have hn0:0 < ((u*S:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos hu0 hS0
  have hn1:1≤((u*S:ℕ):ℝ):=by exact_mod_cast Nat.mul_le_mul hu hS
  have hmn:((u*Nat.gcd u S:ℕ):ℝ)≤((u*S:ℕ):ℝ):=by
    exact_mod_cast Nat.mul_le_mul_left u (Nat.gcd_le_right u hS0)
  have hgr:(Nat.gcd u S:ℝ)≤(S:ℝ):=by
    exact_mod_cast Nat.gcd_le_right u hS0
  have ha:=Real.rpow_le_rpow (show 0≤((u*Nat.gcd u S:ℕ):ℝ) by positivity)
    hmn (show 0≤(13/16:ℝ) by norm_num)
  have ht':=(htau _ hm0).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hmn (show 0≤(1/8:ℝ) by norm_num)) hCT)
  have hg:=Real.rpow_le_rpow (Nat.cast_nonneg _) hgr (show 0≤(1/4:ℝ) by norm_num)
  have hl':=hlog _ hn1
  calc
    _≤((u*S:ℕ):ℝ)^(13/16:ℝ) *
        (CT*((u*S:ℕ):ℝ)^(1/8:ℝ))*(S:ℝ)^(1/4:ℝ) *
        (CL*((u*S:ℕ):ℝ)^(1/25:ℝ)):=by
      exact mul_le_mul
        (mul_le_mul (mul_le_mul ha ht' (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          hg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
        hl' (sq_nonneg _) (by positivity)
    _= (CT*CL)*(u:ℝ)^(391/400:ℝ)*(S:ℝ)^(491/400:ℝ):=by
      simp only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg u) (Nat.cast_nonneg S)]
      have huR:0 < (u:ℝ):=by exact_mod_cast hu0
      have hSR:0 < (S:ℝ):=by exact_mod_cast hS0
      have huEq:(u:ℝ)^(391/400:ℝ) =
          (u:ℝ)^(13/16:ℝ)*(u:ℝ)^(1/8:ℝ)*(u:ℝ)^(1/25:ℝ):=by
        rw [← Real.rpow_add huR,← Real.rpow_add huR]; norm_num
      have hSEq:(S:ℝ)^(491/400:ℝ) =
          (S:ℝ)^(13/16:ℝ)*(S:ℝ)^(1/8:ℝ)*(S:ℝ)^(1/4:ℝ) *
          (S:ℝ)^(1/25:ℝ):=by
        rw [← Real.rpow_add hSR,← Real.rpow_add hSR,← Real.rpow_add hSR]; norm_num
      rw [huEq,hSEq]
      ring
theorem cyclic_discrepancy (hc:CanonicalRu) (hf:FullRuBounds)
    (hw:WeightedCyclicCounting) (ht:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)) (hl:LogAbsorption) :
    ∃ C:ℝ,0≤ C∧ ∀ (u S:ℕ) [NeZero (u*S)],
    1≤ u→ Squarefree S→ ∀ c0 v0 d0:ℤ,
    Int.ModEq S ((u:ℤ)*d0-c0*v0) 1 →
    ∀ a b:ZMod (u*S),∀ L1 L2:ℕ,L1≤ u*S→ L2≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2):ℝ) -
      ((ruModPairs u S c0 v0 d0).card:ℝ) *
        ((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤
      C*(u:ℝ)^(391/400:ℝ)*(S:ℝ)^(491/400:ℝ):=by
  obtain ⟨CR,hCR,hraw⟩:=raw_cyclic_discrepancy hc hf hw
  obtain ⟨CE,hCE,henv⟩:=analytic_envelope ht hl
  refine ⟨CR*CE,mul_nonneg hCR hCE,?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have h:=hraw u S hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  have he:=mul_le_mul_of_nonneg_left
    (henv u S hu (Nat.one_le_iff_ne_zero.mpr hS.ne_zero)) hCR
  exact h.trans (by simpa only [mul_assoc] using he)
theorem cyclic_discrepancy_relaxed (hc:CanonicalRu) (hf:FullRuBounds)
    (hw:WeightedCyclicCounting) (ht:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)) (hl:LogAbsorption) :
    ∃ C:ℝ,0≤ C∧ ∀ (u S:ℕ) [NeZero (u*S)],
    1≤ u→ Squarefree S→ ∀ c0 v0 d0:ℤ,
    Int.ModEq S ((u:ℤ)*d0-c0*v0) 1 →
    ∀ a b:ZMod (u*S),∀ L1 L2:ℕ,L1≤ u*S→ L2≤ u*S →
    |(cycCount (ruPoints u S c0 v0 d0) (cycInterval a L1) (cycInterval b L2):ℝ) -
      ((ruModPairs u S c0 v0 d0).card:ℝ) *
        ((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤
      C*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2:=by
  obtain ⟨C,hC,hcyc⟩:=cyclic_discrepancy hc hf hw ht hl
  refine ⟨C,hC,?_⟩
  intro u S _ hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2
  apply (hcyc u S hu hS c0 v0 d0 hdet a b L1 L2 hL1 hL2).trans
  have huR:1≤(u:ℝ):=by exact_mod_cast hu
  have hSR:1≤(S:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  have hU:=Real.rpow_le_rpow_of_exponent_le huR
    (show (391/400:ℝ)≤99/100 by norm_num)
  have hS':=Real.rpow_le_rpow_of_exponent_le hSR
    (show (491/400:ℝ)≤2 by norm_num)
  rw [Real.rpow_two] at hS'
  exact mul_le_mul (mul_le_mul_of_nonneg_left hU hC) hS'
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
noncomputable def coordCount {m:ℕ} [NeZero m] (a x:ZMod m) (L:ℕ):ℕ:=by
  classical
  exact ((Finset.range L).filter (fun j:ℕ => a+(j:ZMod m)=x)).card
noncomputable def gridCount {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (a b:ZMod m) (L1 L2:ℕ):ℕ :=
  ∑ i,coordCount a (p i).1 L1* coordCount b (p i).2 L2
theorem mem_cycInterval {m:ℕ} [NeZero m] (a x:ZMod m) (L:ℕ) :
    x∈ cycInterval a L↔ ∃ j:ℕ,j < L∧ a+(j:ZMod m)=x:=by
  classical
  simp [cycInterval]
  constructor
  · rintro ⟨j,hj,he⟩
    refine ⟨j,hj,?_⟩
    rw [he]
    abel
  · rintro ⟨j,hj,he⟩
    refine ⟨j,hj,?_⟩
    calc
      (j:ZMod m)= -a+(a+(j:ZMod m)):=by abel
      _= -a+x:=by rw [he]
theorem coordCount_zero {m:ℕ} [NeZero m] (a x:ZMod m) :
    coordCount a x 0= 0:=by simp [coordCount]
theorem coordCount_add {m:ℕ} [NeZero m] (a x:ZMod m) (L1 L2:ℕ) :
    coordCount a x (L1+L2)= coordCount a x L1+ coordCount (a+(L1:ZMod m)) x L2:=by
  classical
  simp only [coordCount,Finset.card_filter,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.cast_add,add_assoc]
theorem coordCount_short {m:ℕ} [NeZero m] (a x:ZMod m) (L:ℕ) (hL:L≤ m) :
    coordCount a x L= if x∈ cycInterval a L then 1 else 0:=by
  classical
  have hinj:Set.InjOn (fun j:ℕ => a+(j:ZMod m)) (Finset.range L):=by
    intro i hi j hj hij
    have hi':i < m:=lt_of_lt_of_le (Finset.mem_range.mp hi) hL
    have hj':j < m:=lt_of_lt_of_le (Finset.mem_range.mp hj) hL
    have heq:(i:ZMod m)= (j:ZMod m):=add_left_cancel hij
    have hval:=congrArg ZMod.val heq
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj'] using hval
  have hcard:(((Finset.range L).filter (fun j:ℕ => a+(j:ZMod m)=x)).image
      (fun j:ℕ => a+(j:ZMod m))).card= coordCount a x L:=by
    exact Finset.card_image_of_injOn (hinj.mono (by intro j hj; exact (Finset.mem_filter.mp hj).1))
  by_cases hx:x∈ cycInterval a L
  · rw [if_pos hx]
    have himg:((Finset.range L).filter (fun j:ℕ => a+(j:ZMod m)=x)).image
        (fun j:ℕ => a+(j:ZMod m))= {x}:=by
      ext y
      constructor
      · intro hy
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hj).2
      · intro hy
        have hyx:y= x:=Finset.mem_singleton.mp hy
        subst y
        obtain ⟨j,hj,hjx⟩:=(mem_cycInterval a x L).mp hx
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hjx⟩,hjx⟩
    rw [← hcard,himg,Finset.card_singleton]
  · rw [if_neg hx]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hx ((mem_cycInterval a x L).mpr ⟨j,Finset.mem_range.mp (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩)
theorem coordCount_period {m:ℕ} [NeZero m] (a x:ZMod m) :
    coordCount a x m= 1:=by
  rw [coordCount_short a x m le_rfl,if_pos]
  apply (mem_cycInterval a x m).mpr
  refine ⟨(x-a).val,ZMod.val_lt _,?_⟩
  rw [ZMod.natCast_zmod_val]
  abel
theorem coordCount_mul {m:ℕ} [NeZero m] (a x:ZMod m) (q:ℕ) :
    coordCount a x (q*m)= q:=by
  induction q with
  | zero => simp [coordCount_zero]
  | succ q ih =>
    rw [Nat.succ_mul,coordCount_add,ih]
    simp [coordCount_period]
theorem coordCount_divmod {m:ℕ} [NeZero m] (a x:ZMod m) (L:ℕ) :
    coordCount a x L= L/m+ if x∈ cycInterval a (L%m) then 1 else 0:=by
  have heq:L= (L/m)*m+ L%m:=by simpa [Nat.mul_comm] using (Nat.div_add_mod L m).symm
  conv_lhs => rw [heq]
  rw [coordCount_add,coordCount_mul]
  simp only [Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  rw [coordCount_short a x (L%m) (Nat.mod_lt L (NeZero.pos m)).le]
theorem cycInterval_full {m:ℕ} [NeZero m] (a:ZMod m) :
    cycInterval a m= Finset.univ:=by
  ext x
  simp only [Finset.mem_univ,iff_true]
  apply (mem_cycInterval a x m).mpr
  refine ⟨(x-a).val,ZMod.val_lt _,?_⟩
  rw [ZMod.natCast_zmod_val]
  abel
theorem cycCount_eq_sum {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (s t:Finset (ZMod m)) :
    cycCount p s t= ∑ i,(if (p i).1∈ s then 1 else 0) *
      (if (p i).2∈ t then 1 else 0):=by
  classical
  unfold cycCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp_all
theorem gridCount_decompose {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (a b:ZMod m) (L1 L2:ℕ) :
    gridCount p a b L1 L2= (L1/m)*(L2/m)*M +
      (L1/m)*cycCount p (cycInterval a m) (cycInterval b (L2%m)) +
      (L2/m)*cycCount p (cycInterval a (L1%m)) (cycInterval b m) +
      cycCount p (cycInterval a (L1%m)) (cycInterval b (L2%m)):=by
  classical
  simp only [gridCount,coordCount_divmod,cycCount_eq_sum,cycInterval_full,
    Finset.mem_univ,ite_true,one_mul,mul_one]
  simp only [Nat.add_mul,Nat.mul_add,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
theorem length_divmod_real (m L:ℕ) (hm:0 < m) :
    (L:ℝ)/(m:ℝ)= ((L/m:ℕ):ℝ)+((L%m:ℕ):ℝ)/(m:ℝ):=by
  have h:(L:ℝ)= (m:ℝ)*((L/m:ℕ):ℝ)+((L%m:ℕ):ℝ):=by
    exact_mod_cast (Nat.div_add_mod L m).symm
  have hmR:(m:ℝ)≠ 0:=by exact_mod_cast Nat.ne_of_gt hm
  apply (div_eq_iff hmR).mpr
  rw [h]
  field_simp
theorem grid_discrepancy {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (E:ℝ)
    (hE:∀ a b:ZMod m,∀ L1 L2:ℕ,L1≤ m→ L2≤ m →
      |(cycCount p (cycInterval a L1) (cycInterval b L2):ℝ) -
        (M:ℝ)*((L1:ℝ)/m)*((L2:ℝ)/m)| ≤ E)
    (a b:ZMod m) (L1 L2:ℕ) :
    |(gridCount p a b L1 L2:ℝ) -
      (M:ℝ)*((L1:ℝ)/m)*((L2:ℝ)/m)| ≤
      (((L1/m:ℕ):ℝ)+((L2/m:ℕ):ℝ)+1)*E:=by
  have hr1:L1%m≤ m:=(Nat.mod_lt L1 (NeZero.pos m)).le
  have hr2:L2%m≤ m:=(Nat.mod_lt L2 (NeZero.pos m)).le
  let D1:ℝ:=(cycCount p (cycInterval a m) (cycInterval b (L2%m)):ℝ) -
    (M:ℝ)*((m:ℝ)/m)*(((L2%m:ℕ):ℝ)/m)
  let D2:ℝ:=(cycCount p (cycInterval a (L1%m)) (cycInterval b m):ℝ) -
    (M:ℝ)*(((L1%m:ℕ):ℝ)/m)*((m:ℝ)/m)
  let D3:ℝ:=(cycCount p (cycInterval a (L1%m)) (cycInterval b (L2%m)):ℝ) -
    (M:ℝ)*(((L1%m:ℕ):ℝ)/m)*(((L2%m:ℕ):ℝ)/m)
  have h1:|D1| ≤ E:=hE a b m (L2%m) le_rfl hr2
  have h2:|D2| ≤ E:=hE a b (L1%m) m hr1 le_rfl
  have h3:|D3| ≤ E:=hE a b (L1%m) (L2%m) hr1 hr2
  have heq:(gridCount p a b L1 L2:ℝ) -
      (M:ℝ)*((L1:ℝ)/m)*((L2:ℝ)/m) =
      ((L1/m:ℕ):ℝ)*D1+((L2/m:ℕ):ℝ)*D2+ D3:=by
    rw [gridCount_decompose]
    push_cast
    rw [length_divmod_real m L1 (NeZero.pos m),length_divmod_real m L2 (NeZero.pos m)]
    dsimp [D1,D2,D3]
    have hmR:(m:ℝ)≠ 0:=by exact_mod_cast (NeZero.ne m)
    rw [div_self hmR]
    ring
  rw [heq]
  calc
    _≤ |((L1/m:ℕ):ℝ)*D1| + |((L2/m:ℕ):ℝ)*D2| + |D3| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _= ((L1/m:ℕ):ℝ)*|D1| +((L2/m:ℕ):ℝ)*|D2| + |D3|:=by
      simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤((L1/m:ℕ):ℝ) from Nat.cast_nonneg _),
        abs_of_nonneg (show (0:ℝ)≤((L2/m:ℕ):ℝ) from Nat.cast_nonneg _)]
    _≤((L1/m:ℕ):ℝ)*E+((L2/m:ℕ):ℝ)*E+ E:=by
      gcongr
    _= _:=by ring
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
noncomputable def enumResidues {m:ℕ} (R:Finset (ZMod m × ZMod m)) :
    Fin R.card→ ZMod m × ZMod m:=fun i => (R.equivFin.symm i).val
theorem enum_sum_indicator {m:ℕ} (R:Finset (ZMod m × ZMod m))
    (q:ZMod m × ZMod m) :
    (∑ i:Fin R.card,if enumResidues R i= q then 1 else 0) =
      if q∈ R then 1 else 0:=by
  classical
  calc
    _= ∑ r:↥R,if r.val= q then 1 else 0 :=
      Equiv.sum_comp R.equivFin.symm (fun r:↥R => if r.val=q then (1:ℕ) else 0)
    _= ∑ r∈ R,if r= q then 1 else 0:=Finset.sum_coe_sort R (fun r => if r=q then (1:ℕ) else 0)
    _= _:=by simp
theorem gridCount_enum {m:ℕ} [NeZero m]
    (R:Finset (ZMod m × ZMod m)) (a b:ZMod m) (L1 L2:ℕ) :
    gridCount (enumResidues R) a b L1 L2 =
      (((Finset.range L1) ×ˢ (Finset.range L2)).filter
        (fun jk:ℕ × ℕ => (a+(jk.1:ZMod m),b+(jk.2:ZMod m))∈ R)).card:=by
  classical
  simp only [gridCount,coordCount,Finset.card_filter,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_product]
  conv_lhs =>
    arg 2
    intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← enum_sum_indicator R (a+(j:ZMod m),b+(k:ZMod m))]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h1:a+(j:ZMod m)=(enumResidues R i).1
  · by_cases h2:b+(k:ZMod m)=(enumResidues R i).2
    · have he:enumResidues R i= (a+(j:ZMod m),b+(k:ZMod m)):=Prod.ext h1.symm h2.symm
      simp only [if_pos h1,if_pos h2,if_pos he,one_mul]
    · have he:enumResidues R i≠ (a+(j:ZMod m),b+(k:ZMod m)) :=
        fun h => h2 (congrArg Prod.snd h).symm
      simp only [if_pos h1,if_neg h2,if_neg he,mul_zero]
  · have he:enumResidues R i≠ (a+(j:ZMod m),b+(k:ZMod m)) :=
      fun h => h1 (congrArg Prod.fst h).symm
    simp only [if_neg h1,if_neg he,zero_mul]
noncomputable def integerBox (x y:ℤ) (L1 L2:ℕ):Finset (ℤ × ℤ) :=
  ((Finset.range L1) ×ˢ (Finset.range L2)).image
    (fun jk:ℕ × ℕ => (x+(jk.1:ℤ),y+(jk.2:ℤ)))
theorem mem_integerBox (x y:ℤ) (L1 L2:ℕ) (q:ℤ × ℤ) :
    q∈ integerBox x y L1 L2 ↔
      x≤ q.1∧ q.1 < x+(L1:ℤ)∧ y≤ q.2∧ q.2 < y+(L2:ℤ):=by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,hjk,rfl⟩:=Finset.mem_image.mp h
    simp only [Finset.mem_product,Finset.mem_range] at hjk
    dsimp
    omega
  · rintro ⟨h1,h2,h3,h4⟩
    apply Finset.mem_image.mpr
    refine ⟨((q.1-x).toNat,(q.2-y).toNat),?_,?_⟩
    · simp only [Finset.mem_product,Finset.mem_range]
      omega
    · apply Prod.ext <;> dsimp <;> omega
noncomputable def residueBox {m:ℕ} (R:Finset (ZMod m × ZMod m))
    (x y:ℤ) (L1 L2:ℕ):Finset (ℤ × ℤ):=by
  classical
  exact (integerBox x y L1 L2).filter (fun q => ((q.1:ZMod m),(q.2:ZMod m))∈ R)
theorem residueBox_card {m:ℕ} [NeZero m]
    (R:Finset (ZMod m × ZMod m)) (x y:ℤ) (L1 L2:ℕ) :
    (residueBox R x y L1 L2).card =
      gridCount (enumResidues R) (x:ZMod m) (y:ZMod m) L1 L2:=by
  classical
  rw [gridCount_enum]
  symm
  apply Finset.card_nbij (fun jk:ℕ × ℕ => (x+(jk.1:ℤ),y+(jk.2:ℤ)))
  · intro jk hjk
    obtain ⟨hrange,hR⟩:=Finset.mem_filter.mp hjk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨jk,hrange,rfl⟩,?_⟩
    simpa only [Int.cast_add,Int.cast_natCast] using hR
  · intro jk1 h1 jk2 h2 he
    apply Prod.ext
    · have h:=congrArg Prod.fst he
      dsimp at h
      exact_mod_cast add_left_cancel h
    · have h:=congrArg Prod.snd he
      dsimp at h
      exact_mod_cast add_left_cancel h
  · intro q hq
    obtain ⟨hbox,hR⟩:=Finset.mem_filter.mp hq
    obtain ⟨jk,hjk,rfl⟩:=Finset.mem_image.mp hbox
    refine ⟨jk,Finset.mem_filter.mpr ⟨hjk,?_⟩,rfl⟩
    simpa only [Int.cast_add,Int.cast_natCast] using hR
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
theorem mem_ruModPairs_iff (hb:RuBridge) (u S:ℕ) [NeZero (u*S)]
    (c0 v0 d0 c v:ℤ) :
    ((c:ZMod (u*S)),(v:ZMod (u*S)))∈ ruModPairs u S c0 v0 d0 ↔
      Int.ModEq S c c0∧ Int.ModEq S v v0 ∧
        Int.ModEq (u*S) (c*v) ((u:ℤ)*d0-1):=by
  classical
  have hdiv:(S:ℤ)∣ ((u*S:ℕ):ℤ):=by
    refine ⟨(u:ℤ),?_⟩
    push_cast
    ring
  constructor
  · intro h
    obtain ⟨q,hq,he⟩:=Finset.mem_image.mp h
    have hR:q∈ Rootcount.Ru u S c0 v0 d0:=by
      rw [← hb u S c0 v0 d0]
      exact hq
    have hc:Int.ModEq (u*S) c q.1 :=
      (ZMod.intCast_eq_intCast_iff c q.1 (u*S)).mp (congrArg Prod.fst he).symm
    have hv:Int.ModEq (u*S) v q.2 :=
      (ZMod.intCast_eq_intCast_iff v q.2 (u*S)).mp (congrArg Prod.snd he).symm
    exact ⟨(Int.ModEq.of_dvd hdiv hc).trans hR.2.2.2.2.1,
      (Int.ModEq.of_dvd hdiv hv).trans hR.2.2.2.2.2.1,
      (hc.mul hv).trans hR.2.2.2.2.2.2⟩
  · rintro ⟨hc,hv,hcv⟩
    let m:ℤ:=((u*S:ℕ):ℤ)
    have hm:0 < m:=by
      dsimp [m]
      exact_mod_cast NeZero.pos (u*S)
    have hcm:Int.ModEq m (c%m) c:=Int.mod_modEq c m
    have hvm:Int.ModEq m (v%m) v:=Int.mod_modEq v m
    have hR:(c%m,v%m)∈ Rootcount.Ru u S c0 v0 d0 :=
      ⟨Int.emod_nonneg c (ne_of_gt hm),Int.emod_lt_of_pos c hm,
       Int.emod_nonneg v (ne_of_gt hm),Int.emod_lt_of_pos v hm,
       (Int.ModEq.of_dvd hdiv hcm).trans hc,
       (Int.ModEq.of_dvd hdiv hvm).trans hv,
       (hcm.mul hvm).trans hcv⟩
    apply Finset.mem_image.mpr
    refine ⟨(c%m,v%m),?_,?_⟩
    · rw [← hb u S c0 v0 d0] at hR
      exact hR
    · apply Prod.ext
      · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcm
      · exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hvm
noncomputable def cLift {S:ℕ} [NeZero S] (g0:SL S):ℤ:=(g0 0 1).val
noncomputable def vLift {S:ℕ} [NeZero S] (g0:SL S):ℤ:=(g0 1 0).val
noncomputable def dLift {S:ℕ} [NeZero S] (g0:SL S):ℤ:=(g0 1 1).val
theorem lifted_compatibility {S:ℕ} [NeZero S] (u:ℕ) (g0:SL S)
    (hu:(u:ZMod S)=g0 0 0) :
    Int.ModEq S ((u:ℤ)*dLift g0-cLift g0*vLift g0) 1:=by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  push_cast
  simp only [cLift,vLift,dLift,Int.cast_natCast,ZMod.natCast_zmod_val,hu]
  simpa only [Matrix.det_fin_two] using g0.det_coe
set_option maxHeartbeats 2200000 in
theorem fiber_iff_residue (hb:RuBridge) (hn:Rootcount.Na)
    (B:ℝ) (u S:ℕ) [NeZero S] [NeZero (u*S)]
    (hu:1≤ u) (hS:Squarefree S) (g0:SL S) (hres:(u:ZMod S)=g0 0 0)
    (I2 I3:Set ℝ) (c v d:ℤ) :
    (c,v,d)∈ fiber B u S g0 I2 I3 ↔
      0≤ c∧ c < (u:ℤ)∧1≤ v∧(v:ℝ)/B∈ I2∧(c:ℝ)/(u:ℝ)∈ I3 ∧
      ((c:ZMod (u*S)),(v:ZMod (u*S))) ∈
        ruModPairs u S (cLift g0) (vLift g0) (dLift g0) ∧
      d= (1+c*v)/(u:ℤ):=by
  classical
  rw [mem_ruModPairs_iff hb]
  have hc:(c:ZMod S)=g0 0 1↔ Int.ModEq S c (cLift g0):=by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [cLift]
  have hv:(v:ZMod S)=g0 1 0↔ Int.ModEq S v (vLift g0):=by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [vLift]
  have hd:(d:ZMod S)=g0 1 1↔ Int.ModEq S d (dLift g0):=by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp [dLift]
  have heq:=hn.2 u S hu hS (cLift g0) (vLift g0) (dLift g0) c v
  constructor
  · intro h
    simp only [fiber,RootSet,Set.mem_setOf_eq,Int.cast_natCast] at h
    have hud:(u:ℤ)≠ 0:=by exact_mod_cast Nat.ne_of_gt (lt_of_lt_of_le (by decide) hu)
    have hdval:d= (1+c*v)/(u:ℤ):=by
      have hmul:1+c*v=(u:ℤ)*d:=by linarith [h.2.2.2.2.1]
      rw [hmul,Int.mul_ediv_cancel_left _ hud]
    have hcomplete:(u:ℤ)*((1+c*v)/(u:ℤ))-c*v=1 ∧
      Int.ModEq S c (cLift g0)∧ Int.ModEq S v (vLift g0) ∧
      Int.ModEq S ((1+c*v)/(u:ℤ)) (dLift g0):=by
      rw [← hdval]
      exact ⟨h.2.2.2.2.1,hc.mp h.2.2.2.2.2.2.2.2.2.1,
        hv.mp h.2.2.2.2.2.2.2.2.2.2.1,hd.mp h.2.2.2.2.2.2.2.2.2.2.2⟩
    exact ⟨h.2.2.1,h.2.2.2.1,h.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
      heq.mpr hcomplete,hdval⟩
  · rintro ⟨hc0,hcu,hv1,hI2,hI3,hcong,rfl⟩
    have hdall:=heq.mp hcong
    simp only [fiber,RootSet,Set.mem_setOf_eq,Int.cast_natCast]
    exact ⟨by exact_mod_cast hu,hv1,hc0,hcu,hdall.1,Set.mem_univ _,hI2,hI3,hres,
      hc.mpr hdall.2.1,hv.mpr hdall.2.2.1,(by simpa [dLift] using
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hdall.2.2.2)⟩
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
noncomputable def closedLo (a:ℝ):ℤ:=⌈a⌉
noncomputable def closedLen (a b:ℝ):ℕ:=(⌊b⌋+1-⌈a⌉).toNat
noncomputable def openLo (a:ℝ):ℤ:=⌊a⌋+1
noncomputable def openLen (a b:ℝ):ℕ:=(⌈b⌉-(⌊a⌋+1)).toNat
theorem length_estimate (l h:ℤ) (t:ℝ) (ht:0≤ t)
    (hl:t-1≤(h:ℝ)-(l:ℝ)) (hh:(h:ℝ)-(l:ℝ)≤ t+1) :
    |(((h-l).toNat:ℕ):ℝ)-t| ≤1:=by
  by_cases hdelta:0≤ h-l
  · have hcast:(((h-l).toNat:ℕ):ℝ)= (h:ℝ)-(l:ℝ):=by
      exact_mod_cast Int.toNat_of_nonneg hdelta
    rw [hcast,abs_le]
    constructor <;> linarith
  · have hz:(h-l).toNat= 0:=Int.toNat_eq_zero.mpr (le_of_lt (lt_of_not_ge hdelta))
    have hneg:(h:ℝ)-(l:ℝ) < 0:=by exact_mod_cast lt_of_not_ge hdelta
    rw [hz,Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg ht]
    linarith
theorem closedLen_estimate (a b:ℝ) (hab:a≤ b) :
    |(closedLen a b:ℝ)-(b-a)| ≤1:=by
  apply length_estimate ⌈a⌉ (⌊b⌋+1) (b-a) (sub_nonneg.mpr hab)
  · push_cast
    linarith [Int.lt_floor_add_one b,Int.ceil_lt_add_one a]
  · push_cast
    linarith [Int.floor_le b,Int.le_ceil a]
theorem openLen_estimate (a b:ℝ) (hab:a≤ b) :
    |(openLen a b:ℝ)-(b-a)| ≤1:=by
  apply length_estimate (⌊a⌋+1) ⌈b⌉ (b-a) (sub_nonneg.mpr hab)
  · push_cast
    linarith [Int.floor_le a,Int.le_ceil b]
  · push_cast
    linarith [Int.lt_floor_add_one a,Int.ceil_lt_add_one b]
theorem mem_integerBox_endpoints (x h y k:ℤ) (q:ℤ × ℤ) :
    q∈ integerBox x y (h-x).toNat (k-y).toNat ↔
      x≤ q.1∧ q.1 < h∧ y≤ q.2∧ q.2 < k:=by
  rw [mem_integerBox]
  omega
theorem mem_closedBox (a b c d:ℝ) (q:ℤ × ℤ) :
    q∈ integerBox (closedLo a) (closedLo c) (closedLen a b) (closedLen c d) ↔
      a≤(q.1:ℝ)∧(q.1:ℝ)≤ b∧ c≤(q.2:ℝ)∧(q.2:ℝ)≤ d:=by
  unfold closedLo closedLen
  rw [mem_integerBox_endpoints]
  have h1:⌈a⌉ ≤ q.1↔ a≤(q.1:ℝ):=Int.ceil_le
  have h2:q.1 < ⌊b⌋+1↔ (q.1:ℝ)≤ b:=by
    have hi:q.1 < ⌊b⌋+1↔ q.1≤ ⌊b⌋:=by omega
    exact hi.trans Int.le_floor
  have h3:⌈c⌉ ≤ q.2↔ c≤(q.2:ℝ):=Int.ceil_le
  have h4:q.2 < ⌊d⌋+1↔ (q.2:ℝ)≤ d:=by
    have hi:q.2 < ⌊d⌋+1↔ q.2≤ ⌊d⌋:=by omega
    exact hi.trans Int.le_floor
  rw [h1,h2,h3,h4]
theorem mem_openBox (a b c d:ℝ) (q:ℤ × ℤ) :
    q∈ integerBox (openLo a) (openLo c) (openLen a b) (openLen c d) ↔
      a < (q.1:ℝ)∧(q.1:ℝ) < b∧ c < (q.2:ℝ)∧(q.2:ℝ) < d:=by
  unfold openLo openLen
  rw [mem_integerBox_endpoints]
  have h1:⌊a⌋+1≤ q.1↔ a < (q.1:ℝ):=by
    have hi:⌊a⌋+1≤ q.1↔ ⌊a⌋ < q.1:=by omega
    exact hi.trans Int.floor_lt
  have h2:q.1 < ⌈b⌉ ↔ (q.1:ℝ) < b:=Int.lt_ceil
  have h3:⌊c⌋+1≤ q.2↔ c < (q.2:ℝ):=by
    have hi:⌊c⌋+1≤ q.2↔ ⌊c⌋ < q.2:=by omega
    exact hi.trans Int.floor_lt
  have h4:q.2 < ⌈d⌉ ↔ (q.2:ℝ) < d:=Int.lt_ceil
  rw [h1,h2,h3,h4]
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
def pairFiber (B:ℝ) (u S:ℕ) [NeZero S] (g0:SL S) (I2 I3:Set ℝ):Set (ℤ × ℤ) :=
  {q | 0≤ q.1∧ q.1 < (u:ℤ)∧1≤ q.2∧(q.2:ℝ)/B∈ I2 ∧
    (q.1:ℝ)/(u:ℝ)∈ I3∧((q.1:ZMod (u*S)),(q.2:ZMod (u*S))) ∈
      ruModPairs u S (cLift g0) (vLift g0) (dLift g0)}
noncomputable def fiberPairEquiv (hb:RuBridge) (hn:Rootcount.Na)
    (B:ℝ) (u S:ℕ) [NeZero S] [NeZero (u*S)]
    (hu:1≤ u) (hS:Squarefree S) (g0:SL S) (hres:(u:ZMod S)=g0 0 0)
    (I2 I3:Set ℝ):fiber B u S g0 I2 I3 ≃ pairFiber B u S g0 I2 I3 where
  toFun q:=⟨(q.val.1,q.val.2.1),by
    have h:=(fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 q.val.1 q.val.2.1 q.val.2.2).mp q.property
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩⟩
  invFun q:=by
    refine ⟨(q.val.1,q.val.2,(1+q.val.1*q.val.2)/(u:ℤ)),?_⟩
    apply (fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 _ _ _).mpr
    exact ⟨q.property.1,q.property.2.1,q.property.2.2.1,q.property.2.2.2.1,
      q.property.2.2.2.2.1,q.property.2.2.2.2.2,rfl⟩
  left_inv q:=by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    exact ((fiber_iff_residue hb hn B u S hu hS g0 hres I2 I3 _ _ _).mp q.property).2.2.2.2.2.2.symm
  right_inv q:=by apply Subtype.ext; rfl
set_option maxHeartbeats 2200000 in
theorem pairFiber_sandwich
    (B:ℝ) (hB:2≤ B) (u S:ℕ) [NeZero S] (hu:1≤ u) (g0:SL S)
    (a2 b2 a3 b3:ℝ) (ha2:1≤ a2) (hb2:b2≤16)
    (ha3:0≤ a3) (hb3:b3≤1) (I2 I3:Set ℝ)
    (hI2:Between a2 b2 I2) (hI3:Between a3 b3 I3) :
    let R:=ruModPairs u S (cLift g0) (vLift g0) (dLift g0)
    (residueBox R (openLo ((u:ℝ)*a3)) (openLo (B*a2))
      (openLen ((u:ℝ)*a3) ((u:ℝ)*b3)) (openLen (B*a2) (B*b2)):Set (ℤ × ℤ)) ⊆
      pairFiber B u S g0 I2 I3 ∧
    pairFiber B u S g0 I2 I3 ⊆
      (residueBox R (closedLo ((u:ℝ)*a3)) (closedLo (B*a2))
        (closedLen ((u:ℝ)*a3) ((u:ℝ)*b3)) (closedLen (B*a2) (B*b2)):Set (ℤ × ℤ)):=by
  have huR:0 < (u:ℝ):=by exact_mod_cast lt_of_lt_of_le (by decide) hu
  have hBR:0 < B:=by linarith
  constructor
  · intro q hq
    obtain ⟨hbox,hR⟩:=Finset.mem_filter.mp hq
    obtain ⟨hc1,hc2,hv1,hv2⟩:=(mem_openBox _ _ _ _ q).mp hbox
    have hI3':(q.1:ℝ)/(u:ℝ)∈ Set.Ioo a3 b3 :=
      ⟨(lt_div_iff₀ huR).mpr (by nlinarith),(div_lt_iff₀ huR).mpr (by nlinarith)⟩
    have hI2':(q.2:ℝ)/B∈ Set.Ioo a2 b2 :=
      ⟨(lt_div_iff₀ hBR).mpr (by nlinarith),(div_lt_iff₀ hBR).mpr (by nlinarith)⟩
    have hc0:0≤ q.1:=by
      have:0≤(q.1:ℝ):=by nlinarith
      exact_mod_cast this
    have hcu:q.1 < (u:ℤ):=by
      have:(q.1:ℝ) < (u:ℝ):=by nlinarith
      exact_mod_cast this
    have hv0:1≤ q.2:=by
      have:(1:ℝ)≤(q.2:ℝ):=by nlinarith
      exact_mod_cast this
    exact ⟨hc0,hcu,hv0,hI2.1 hI2',hI3.1 hI3',hR⟩
  · intro q hq
    obtain ⟨hc0,hcu,hv1,h2,h3,hR⟩:=hq
    have hc:=hI3.2 h3
    have hv:=hI2.2 h2
    apply Finset.mem_filter.mpr
    refine ⟨(mem_closedBox _ _ _ _ q).mpr ?_,hR⟩
    refine ⟨?_,?_,?_,?_⟩
    · have h:=(le_div_iff₀ huR).mp hc.1
      nlinarith
    · have h:=(div_le_iff₀ huR).mp hc.2
      nlinarith
    · have h:=(le_div_iff₀ hBR).mp hv.1
      nlinarith
    · have h:=(div_le_iff₀ hBR).mp hv.2
      nlinarith
theorem natCard_sandwich {α:Type*} (L U:Finset α) (F:Set α)
    (hl:(L:Set α) ⊆ F) (hu:F ⊆ (U:Set α)) :
    F.Finite∧ L.card≤ Nat.card F∧ Nat.card F≤ U.card:=by
  have hF:F.Finite:=U.finite_toSet.subset hu
  refine ⟨hF,?_,?_⟩
  · simpa using Nat.card_mono hF hl
  · simpa using Nat.card_mono U.finite_toSet hu
theorem primeWeight_le_one (u S:ℕ):Rootcount.primeWeight u S≤1:=by
  classical
  unfold Rootcount.primeWeight
  apply Finset.prod_le_one
  · intro p hp
    have hp1:1≤ p:=(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le
    have hpR:(1:ℝ)≤(p:ℝ):=by exact_mod_cast hp1
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpR)
  · intro p hp
    exact sub_le_self _ (by positivity)
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
theorem grid_discrepancy_real {m M:ℕ} [NeZero m]
    (p:Fin M→ ZMod m × ZMod m) (E:ℝ) (hE0:0≤ E)
    (hE:∀ a b:ZMod m,∀ L1 L2:ℕ,L1≤ m→ L2≤ m →
      |(cycCount p (cycInterval a L1) (cycInterval b L2):ℝ) -
        (M:ℝ)*((L1:ℝ)/m)*((L2:ℝ)/m)| ≤ E)
    (a b:ZMod m) (L1 L2:ℕ) :
    |(gridCount p a b L1 L2:ℝ) -
      (M:ℝ)*((L1:ℝ)/m)*((L2:ℝ)/m)| ≤
      ((L1:ℝ)/m+(L2:ℝ)/m+1)*E:=by
  apply (grid_discrepancy p E hE a b L1 L2).trans
  apply mul_le_mul_of_nonneg_right _ hE0
  have hm:0 < (m:ℝ):=by exact_mod_cast NeZero.pos m
  have h1:((L1/m:ℕ):ℝ)≤(L1:ℝ)/m:=by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self L1 m
  have h2:((L2/m:ℕ):ℝ)≤(L2:ℝ)/m:=by
    apply (le_div_iff₀ hm).mpr
    exact_mod_cast Nat.div_mul_le_self L2 m
  linarith
set_option maxHeartbeats 2200000 in
theorem absorb_rectangle (B u S C M N x y l1 l2:ℝ)
    (hB:2≤ B) (hu:1≤ u) (hS:1≤ S) (hC:0≤ C)
    (hM:0≤ M) (hMu:M≤ u)
    (hx0:0≤ x) (hxu:x≤ u) (hy0:0≤ y) (hyB:y≤15*B)
    (hl1:0≤ l1) (hl2:0≤ l2)
    (hL1:|l1-x| ≤1) (hL2:|l2-y| ≤1)
    (hN:|N-M*(l1/(u*S))*(l2/(u*S))| ≤
      (l1/(u*S)+l2/(u*S)+1)*(C*u^(99/100:ℝ)*S^2)) :
    |N-M*(x/(u*S))*(y/(u*S))| ≤
      (16*(C+1))*(B/u+1)*u^(99/100:ℝ)*S^2:=by
  have hu0:0 < u:=by linarith
  have hS0:0 < S:=by linarith
  have hm0:0 < u*S:=mul_pos hu0 hS0
  have hmu:u≤ u*S:=by nlinarith
  have hBT:0≤ B/u:=by positivity
  have hl1u:l1≤ u+1:=by linarith [(abs_le.mp hL1).2]
  have hl2B:l2≤15*B+1:=by linarith [(abs_le.mp hL2).2]
  have hq1:l1/(u*S)≤2:=(div_le_iff₀ hm0).mpr (by nlinarith)
  have hq2:l2/(u*S)≤15*B/u+1:=by
    apply (div_le_iff₀ hm0).mpr
    have ht0:0≤15*B/u+1:=by positivity
    have hm:=mul_le_mul_of_nonneg_left hmu ht0
    have heq:(15*B/u+1)*u= 15*B+u:=by field_simp <;> ring
    rw [heq] at hm
    linarith
  have hperiod:l1/(u*S)+l2/(u*S)+1≤16*(B/u+1):=by
    have heq:15*B/u= 15*(B/u):=by ring
    rw [heq] at hq2
    linarith
  have hcoeff0:0≤ M/(u*S)^2:=by positivity
  have hcoeff:M/(u*S)^2≤1/u:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos hm0) hu0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hMu) hu0.le,
      mul_nonneg (sub_nonneg.mpr hmu) (by positivity:(0:ℝ)≤ u*S+u)]
  have hprod:|l1*l2-x*y| ≤ u+15*B+1:=by
    calc
      _= |l1*(l2-y)+y*(l1-x)|:=by congr 1; ring
      _≤ |l1*(l2-y)|+|y*(l1-x)|:=abs_add_le _ _
      _= l1*|l2-y|+y*|l1-x|:=by
        simp only [abs_mul,abs_of_nonneg hl1,abs_of_nonneg hy0]
      _≤ l1*1+y*1:=add_le_add
        (mul_le_mul_of_nonneg_left hL2 hl1) (mul_le_mul_of_nonneg_left hL1 hy0)
      _≤ u+15*B+1:=by linarith
  have hboundary:|M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S))| ≤
      16*(B/u+1):=by
    have heq:M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S)) =
        (M/(u*S)^2)*(l1*l2-x*y):=by ring
    rw [heq,abs_mul,abs_of_nonneg hcoeff0]
    calc
      _≤(1/u)*(u+15*B+1):=mul_le_mul hcoeff hprod (abs_nonneg _) (by positivity)
      _= (u+15*B+1)/u:=by ring
      _≤(16*B+16*u)/u:=(div_le_div_iff_of_pos_right hu0).mpr (by linarith)
      _= 16*(B/u+1):=by field_simp <;> ring
  have hD:1≤ u^(99/100:ℝ)*S^2:=by
    have hr:=Real.rpow_le_rpow_of_exponent_le hu (show (0:ℝ)≤99/100 by norm_num)
    rw [Real.rpow_zero] at hr
    have hS2:1≤ S^2:=by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hS2)]
  calc
    _= |(N-M*(l1/(u*S))*(l2/(u*S)))+
        (M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S)))|:=by congr 1; ring
    _≤ |N-M*(l1/(u*S))*(l2/(u*S))|+
        |M*(l1/(u*S))*(l2/(u*S))-M*(x/(u*S))*(y/(u*S))|:=abs_add_le _ _
    _≤(16*(B/u+1))*(C*u^(99/100:ℝ)*S^2)+16*(B/u+1) :=
      add_le_add (hN.trans (mul_le_mul_of_nonneg_right hperiod (by positivity))) hboundary
    _≤(16*(B/u+1))*(C*u^(99/100:ℝ)*S^2)+16*(B/u+1)*(u^(99/100:ℝ)*S^2) :=
      add_le_add le_rfl (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hD
          (show 0≤16*(B/u+1) by positivity))
    _= _:=by ring
end RootcountFiber441
namespace RootcountFiber441
open RootcountCPlan
open scoped BigOperators
set_option maxHeartbeats 2200000 in
theorem directFiberFromCounting:(RootcountCPlan.RuBridge→ RootcountCPlan.CanonicalRu→ Rootcount.Na→(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)→ RootcountCPlan.FullRuBounds→ RootcountCPlan.WeightedCyclicCounting→ RootcountCPlan.LogAbsorption→ RootcountCPlan.FiberEstimate):=by
  intro hb hc hn ht hf hw hl
  obtain ⟨C,hC,hcyc⟩:=cyclic_discrepancy_relaxed hc hf hw ht hl
  refine ⟨16*(C+1),by positivity,?_⟩
  intro B hB u S hu hS g0 hres a2 b2 a3 b3 ha2 hab2 hb2 ha3 hab3 hb3 I2 I3 hI2 hI3 hI3unit
  letI:NeZero S:=⟨hS.ne_zero⟩
  letI:NeZero (u*S):=⟨Nat.mul_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hu)) hS.ne_zero⟩
  have hS1:1≤ S:=Nat.one_le_iff_ne_zero.mpr hS.ne_zero
  have huR:1≤(u:ℝ):=by exact_mod_cast hu
  have hSR:1≤(S:ℝ):=by exact_mod_cast hS1
  have hu0:0 < (u:ℝ):=by linarith
  have hS0:0 < (S:ℝ):=by linarith
  have hB0:0 < B:=by linarith
  let R:=ruModPairs u S (cLift g0) (vLift g0) (dLift g0)
  let P:=pairFiber B u S g0 I2 I3
  let x:ℝ:=(u:ℝ)*(b3-a3)
  let y:ℝ:=B*(b2-a2)
  let E:ℝ:=C*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2
  let T:ℝ:=B*(b2-a2)*(b3-a3)/(S:ℝ)^2*Rootcount.primeWeight u S
  let Z:ℝ:=(16*(C+1))*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2
  have hdet:=lifted_compatibility u g0 hres
  have hcard:(R.card:ℝ)= (u:ℝ)*Rootcount.primeWeight u S:=by
    change ((ruModPairs u S (cLift g0) (vLift g0) (dLift g0)).card:ℝ)= _
    rw [(hc u S hu hS1 (cLift g0) (vLift g0) (dLift g0)).2.1,
      (hc u S hu hS1 (cLift g0) (vLift g0) (dLift g0)).1]
    exact (hn.1 u S hu hS (u:ℤ) (cLift g0) (vLift g0) (dLift g0)
      (Int.ModEq.refl _) hdet).2
  have hMu:(R.card:ℝ)≤(u:ℝ):=by
    rw [hcard]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (primeWeight_le_one u S) hu0.le
  have htarget:(R.card:ℝ)*(x/((u:ℝ)*(S:ℝ)))*(y/((u:ℝ)*(S:ℝ)))= T:=by
    rw [hcard]
    dsimp [x,y,T]
    field_simp
    <;> ring
  have hx0:0≤ x:=mul_nonneg hu0.le (sub_nonneg.mpr hab3)
  have hxu:x≤(u:ℝ):=by dsimp [x]; nlinarith
  have hy0:0≤ y:=mul_nonneg hB0.le (sub_nonneg.mpr hab2)
  have hyB:y≤15*B:=by dsimp [y]; nlinarith
  have hE0:0≤ E:=by dsimp [E]; positivity
  have hshort:∀ a b:ZMod (u*S),∀ L1 L2:ℕ,L1≤ u*S→ L2≤ u*S →
      |(cycCount (enumResidues R) (cycInterval a L1) (cycInterval b L2):ℝ) -
        (R.card:ℝ)*((L1:ℝ)/(u*S:ℕ))*((L2:ℝ)/(u*S:ℕ))| ≤ E:=by
    intro a b L1 L2 hL1 hL2
    exact hcyc u S hu hS (cLift g0) (vLift g0) (dLift g0) hdet a b L1 L2 hL1 hL2
  have hrect:∀ (z w:ℤ) (L1 L2:ℕ),|(L1:ℝ)-x| ≤1→ |(L2:ℝ)-y| ≤1 →
      |((residueBox R z w L1 L2).card:ℝ)-T| ≤ Z:=by
    intro z w L1 L2 hL1 hL2
    have hgrid:=grid_discrepancy_real (enumResidues R) E hE0 hshort
      (z:ZMod (u*S)) (w:ZMod (u*S)) L1 L2
    have hgrid':|((residueBox R z w L1 L2).card:ℝ) -
        (R.card:ℝ)*((L1:ℝ)/((u:ℝ)*(S:ℝ)))*((L2:ℝ)/((u:ℝ)*(S:ℝ)))| ≤
        ((L1:ℝ)/((u:ℝ)*(S:ℝ))+(L2:ℝ)/((u:ℝ)*(S:ℝ))+1)*
          (C*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2):=by
      rw [residueBox_card]
      simpa only [Nat.cast_mul,E] using hgrid
    have h:=absorb_rectangle B (u:ℝ) (S:ℝ) C (R.card:ℝ)
      ((residueBox R z w L1 L2).card:ℝ) x y (L1:ℝ) (L2:ℝ)
      hB huR hSR hC (Nat.cast_nonneg _) hMu hx0 hxu hy0 hyB
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL1 hL2 hgrid'
    rw [htarget] at h
    exact h
  let L:=residueBox R (openLo ((u:ℝ)*a3)) (openLo (B*a2))
    (openLen ((u:ℝ)*a3) ((u:ℝ)*b3)) (openLen (B*a2) (B*b2))
  let U:=residueBox R (closedLo ((u:ℝ)*a3)) (closedLo (B*a2))
    (closedLen ((u:ℝ)*a3) ((u:ℝ)*b3)) (closedLen (B*a2) (B*b2))
  have hUL:=pairFiber_sandwich B hB u S hu g0 a2 b2 a3 b3 ha2 hb2 ha3 hb3 I2 I3 hI2 hI3
  obtain ⟨hP,hPL,hPU⟩:=natCard_sandwich L U P hUL.1 hUL.2
  have hscale3:(u:ℝ)*a3≤(u:ℝ)*b3:=mul_le_mul_of_nonneg_left hab3 hu0.le
  have hscale2:B*a2≤ B*b2:=mul_le_mul_of_nonneg_left hab2 hB0.le
  have hLo:|(L.card:ℝ)-T| ≤ Z:=by
    apply hrect
    · simpa only [x,mul_sub] using openLen_estimate ((u:ℝ)*a3) ((u:ℝ)*b3) hscale3
    · simpa only [y,mul_sub] using openLen_estimate (B*a2) (B*b2) hscale2
  have hHi:|(U.card:ℝ)-T| ≤ Z:=by
    apply hrect
    · simpa only [x,mul_sub] using closedLen_estimate ((u:ℝ)*a3) ((u:ℝ)*b3) hscale3
    · simpa only [y,mul_sub] using closedLen_estimate (B*a2) (B*b2) hscale2
  let e:=fiberPairEquiv hb hn B u S hu hS g0 hres I2 I3
  have hfin:(fiber B u S g0 I2 I3).Finite:=by
    letI:=hP.fintype
    letI:Fintype (fiber B u S g0 I2 I3):=Fintype.ofEquiv P e.symm
    exact Set.toFinite _
  refine ⟨hfin,?_⟩
  have hnat:Nat.card (fiber B u S g0 I2 I3)= Nat.card P:=Nat.card_congr e
  change |(Nat.card (fiber B u S g0 I2 I3):ℝ)-T| ≤ Z
  rw [hnat]
  have hPLR:(L.card:ℝ)≤(Nat.card P:ℝ):=by exact_mod_cast hPL
  have hPUR:(Nat.card P:ℝ)≤(U.card:ℝ):=by exact_mod_cast hPU
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp hLo).1]
  · linarith [(abs_le.mp hHi).2]
end RootcountFiber441
end CopiedN72Proof441
section CopiedRCAssembleFiberEstimate
namespace RootcountCAssembly
open RootcountCPlan
theorem fiber_of (h1:RuBridge) (h2:CanonicalRu) (h3:Rootcount.Na)
    (h4:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)) (h5:FullRuBounds) (h6:WeightedCyclicCounting)
    (h7:LogAbsorption) (h8:(RootcountCPlan.RuBridge→ RootcountCPlan.CanonicalRu→ Rootcount.Na→(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)→ RootcountCPlan.FullRuBounds→ RootcountCPlan.WeightedCyclicCounting→ RootcountCPlan.LogAbsorption→ RootcountCPlan.FiberEstimate)):FiberEstimate :=
  h8 h1 h2 h3 h4 h5 h6 h7
end RootcountCAssembly
end CopiedRCAssembleFiberEstimate
section CopiedSumFiberErrorsProof454
namespace RootcountCPlan
open scoped BigOperators
theorem rpow99_mul_le (A u:ℝ) (hA:0 < A) (hAu:A≤ u) :
    u^(99/100:ℝ)* A≤ A^(99/100:ℝ)* u:=by
  have hr:1≤ u / A:=by rw [le_div_iff₀ hA]; linarith
  have h1:(u / A)^(99/100:ℝ)≤ u / A:=by
    calc (u / A)^(99/100:ℝ)≤(u / A)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
      _= u / A:=Real.rpow_one _
  have h2:u^(99/100:ℝ)= (u / A)^(99/100:ℝ)* A^(99/100:ℝ):=by
    rw [← Real.mul_rpow (by linarith) hA.le,div_mul_cancel₀ u hA.ne']
  have hApos:0 < A^(99/100:ℝ):=Real.rpow_pos_of_pos hA _
  rw [h2]
  calc (u / A)^(99/100:ℝ)* A^(99/100:ℝ)* A
      ≤(u / A)* A^(99/100:ℝ)* A:=by
        apply mul_le_mul_of_nonneg_right _ hA.le
        exact mul_le_mul_of_nonneg_right h1 hApos.le
    _= A^(99/100:ℝ)* u:=by field_simp
set_option maxHeartbeats 2200000 in
theorem sumFiberErrors_proof:(∀ A B C:ℝ,2≤ A→ A≤ B→0≤ C→ ∀ S:ℕ,∀ T:Finset ℕ,(∀ u∈ T,A≤(u:ℝ)∧(u:ℝ)≤16*A)→(∑ u∈ T,C*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)≤300*C*B*A^(99/100:ℝ)*(S:ℝ)^2):=by
  intro A B C hA hAB hC S T hT
  have hA0:0 < A:=by linarith
  have hB0:0 < B:=by linarith
  have ha0:0 < A^(99/100:ℝ):=Real.rpow_pos_of_pos hA0 _
  have hS2:0≤(S:ℝ)^2:=by positivity
  have hterm:∀ u∈ T,C*(B / (u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2 ≤
      17* C* B*(A^(99/100:ℝ) / A)*(S:ℝ)^2:=by
    intro u hu
    obtain ⟨h1,h2⟩:=hT u hu
    have hu0:(0:ℝ) < u:=by linarith
    have key:=rpow99_mul_le A u hA0 h1
    have e1:(B / (u:ℝ)+1)*(u:ℝ)^(99/100:ℝ) =
        (B+ u)*((u:ℝ)^(99/100:ℝ) / u):=by
      field_simp
    have e2:(u:ℝ)^(99/100:ℝ) / u≤ A^(99/100:ℝ) / A:=by
      rw [div_le_div_iff₀ hu0 hA0]; linarith [key]
    have e3:B+ u≤17* B:=by linarith
    have e4:0≤(u:ℝ)^(99/100:ℝ) / u:=by positivity
    have e5:(B / (u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)≤17* B*(A^(99/100:ℝ) / A):=by
      rw [e1]
      exact mul_le_mul e3 e2 e4 (by linarith)
    calc C*(B / (u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2
        = C*((B / (u:ℝ)+1)*(u:ℝ)^(99/100:ℝ))*(S:ℝ)^2:=by ring
      _≤ C*(17* B*(A^(99/100:ℝ) / A))*(S:ℝ)^2:=by
        apply mul_le_mul_of_nonneg_right _ hS2
        exact mul_le_mul_of_nonneg_left e5 hC
      _= 17* C* B*(A^(99/100:ℝ) / A)*(S:ℝ)^2:=by ring
  have hcard:(T.card:ℝ)≤15* A+1:=by
    have hsub:T ⊆ Finset.Icc ⌈A⌉₊ ⌊16* A⌋₊:=by
      intro u hu
      obtain ⟨h1,h2⟩:=hT u hu
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr h1,Nat.le_floor h2⟩
    have h1:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have hm:((⌊16* A⌋₊:ℕ):ℝ)≤16* A:=Nat.floor_le (by linarith)
    have hk:A≤((⌈A⌉₊:ℕ):ℝ):=Nat.le_ceil A
    have h2:T.card+ ⌈A⌉₊ ≤ ⌊16* A⌋₊ +1 ∨ T.card= 0:=by omega
    rcases h2 with h2 | h2
    · have h3:((T.card+ ⌈A⌉₊:ℕ):ℝ)≤((⌊16* A⌋₊ +1:ℕ):ℝ):=by exact_mod_cast h2
      push_cast at h3
      linarith
    · rw [h2]; push_cast; linarith
  have hM:0≤17* C* B*(A^(99/100:ℝ) / A)*(S:ℝ)^2:=by
    have:0≤ A^(99/100:ℝ) / A:=div_nonneg ha0.le hA0.le
    have hCB:0≤ C* B:=mul_nonneg hC hB0.le
    have:=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤17) hCB) this) hS2
    simpa [mul_assoc] using this
  have hK:0≤ C* B* A^(99/100:ℝ)*(S:ℝ)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hB0.le) ha0.le) hS2
  calc (∑ u∈ T,C*(B / (u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)
      ≤ ∑ u∈ T,17* C* B*(A^(99/100:ℝ) / A)*(S:ℝ)^2:=Finset.sum_le_sum hterm
    _= (T.card:ℝ)*(17* C* B*(A^(99/100:ℝ) / A)*(S:ℝ)^2):=by
        rw [Finset.sum_const,nsmul_eq_mul]
    _≤(15* A+1)*(17* C* B*(A^(99/100:ℝ) / A)*(S:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hcard hM
    _= (17*(15* A+1) / A)*(C* B* A^(99/100:ℝ)*(S:ℝ)^2):=by
        field_simp
    _≤300*(C* B* A^(99/100:ℝ)*(S:ℝ)^2):=by
        apply mul_le_mul_of_nonneg_right _ hK
        rw [div_le_iff₀ hA0]; linarith
    _= 300* C* B* A^(99/100:ℝ)*(S:ℝ)^2:=by ring
end RootcountCPlan
end CopiedSumFiberErrorsProof454
end
section
namespace RootcountCPlan
open scoped BigOperators
def OrderedC:Prop:=∃ C0:ℝ,0≤ C0∧ ∀ D:Data,D.A≤ D.B →
  (roots D).Finite∧ |(Nat.card (roots D):ℝ)-mainTerm D| ≤ C0*errorScale D
end RootcountCPlan
end
section
namespace Rootcount
def C:Prop:=∃ C0:ℝ,∀ A B:ℝ,2≤ A→2≤ B →
  ∀ S:ℕ,Squarefree S→ ∀ g0:Matrix.SpecialLinearGroup (Fin 2) (ZMod S),
  ∀ a1 b1 a2 b2 a3 b3:ℝ,
    1≤ a1→ a1≤ b1→ b1≤16→1≤ a2→ a2≤ b2→ b2≤16 →
    0≤ a3→ a3≤ b3→ b3≤1→ ∀ I1 I2 I3:Set ℝ,
    Set.Ioo a1 b1 ⊆ I1→ I1 ⊆ Set.Icc a1 b1 →
    Set.Ioo a2 b2 ⊆ I2→ I2 ⊆ Set.Icc a2 b2 →
    Set.Ioo a3 b3 ⊆ I3→ I3 ⊆ Set.Icc a3 b3→ I3 ⊆ Set.Ico 0 1 →
    (RootSet A B S g0 I1 I2 I3).Finite ∧
    |(Nat.card (RootSet A B S g0 I1 I2 I3):ℝ) -
      A* B*(b1-a1)*(b2-a2)*(b3-a3) /
        (Real.pi^2 / 6*(Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)):ℝ))| ≤
      C0* A* B*(S:ℝ)^2*(min A B)^(-(1/100:ℝ))
end Rootcount
end
section
open scoped BigOperators
section CopiedNb430Weight
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace Rootcount
noncomputable def gS (S l:ℕ):ℝ:=if Nat.Coprime l S then (μ l:ℝ) / l else 0
lemma gS_zero (S:ℕ):gS S 0= 0:=by
  simp [gS]
lemma abs_gS_le (S l:ℕ):|gS S l| ≤1 / (l:ℝ):=by
  unfold gS
  split_ifs
  · rw [abs_div,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg l)
    exact_mod_cast abs_moebius_le_one
  · simp
noncomputable def hS (S:ℕ):ArithmeticFunction ℝ :=
  ⟨fun l => if Nat.Coprime l S then 1 / (l:ℝ) else 0,by simp⟩
lemma hS_apply (S l:ℕ):hS S l= if Nat.Coprime l S then 1 / (l:ℝ) else 0:=rfl
lemma hS_mult (S:ℕ):(hS S).IsMultiplicative:=by
  refine ⟨by simp [hS_apply],?_⟩
  intro m n _
  rw [hS_apply,hS_apply,hS_apply]
  by_cases hm:Nat.Coprime m S
  · by_cases hn:Nat.Coprime n S
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hm,hn⟩),if_pos hm,if_pos hn,Nat.cast_mul,
        one_div_mul_one_div]
    · rw [if_neg (fun h => hn (Nat.coprime_mul_iff_left.mp h).2),if_neg hn,mul_zero]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1),if_neg hm,zero_mul]
noncomputable def GS (S:ℕ):ArithmeticFunction ℝ:=pmul (μ:ArithmeticFunction ℝ) (hS S)
lemma GS_apply (S l:ℕ):GS S l= gS S l:=by
  simp only [GS,pmul_apply,intCoe_apply,hS_apply,gS]
  split_ifs <;> ring
lemma GS_mult (S:ℕ):(GS S).IsMultiplicative :=
  (isMultiplicative_moebius.intCast).pmul (hS_mult S)
noncomputable def WS (S:ℕ):ArithmeticFunction ℝ :=
  prodPrimeFactors (fun p => if p∣ S then (1:ℝ) else 1 - 1 / (p:ℝ))
lemma WS_apply (S u:ℕ) (hu:u≠ 0):WS S u= primeWeight u S:=by
  rw [WS,prodPrimeFactors_apply hu,primeWeight,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h:p∣ S <;> simp [h]
lemma WS_mult (S:ℕ):(WS S).IsMultiplicative:=IsMultiplicative.prodPrimeFactors _
lemma WS_eq (S:ℕ):WS S= GS S*(ζ:ArithmeticFunction ℝ):=by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers (WS S) (WS_mult S) _
    ((GS_mult S).mul isMultiplicative_zeta.natCast)]
  intro p i hp
  rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp]
  rcases i with _ | k
  · simp [WS,(GS_mult S).map_one]
  · rw [WS,prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,Finset.prod_singleton]
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    have hz:∑ x∈ range k,GS S (p^(x+1+1))= 0:=by
      apply Finset.sum_eq_zero
      intro x _
      rw [GS,pmul_apply,intCoe_apply,moebius_apply_prime_pow hp (by omega)]
      simp
    rw [hz,zero_add,pow_zero,(GS_mult S).map_one,zero_add,pow_one,GS_apply,gS,
      moebius_apply_prime hp]
    by_cases h:p∣ S
    · have hc:¬ p.Coprime S:=fun hc => (hp.coprime_iff_not_dvd.mp hc) h
      rw [if_pos h,if_neg hc,zero_add]
    · have hc:p.Coprime S:=hp.coprime_iff_not_dvd.mpr h
      rw [if_neg h,if_pos hc]
      push_cast
      ring
theorem primeWeight_eq_sum (S u:ℕ) (hu:u≠ 0) :
    primeWeight u S= ∑ l∈ u.divisors,gS S l:=by
  rw [← WS_apply S u hu,WS_eq,coe_mul_zeta_apply]
  exact Finset.sum_congr rfl (fun l _ => GS_apply S l)
end Rootcount
end CopiedNb430Weight
section CopiedNb430Const
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius
namespace Rootcount
lemma gS_div_abs_le (S l:ℕ):|gS S l / l| ≤1 / (l:ℝ)^2:=by
  rw [abs_div,Nat.abs_cast]
  calc |gS S l| / l≤(1 / l) / l :=
        div_le_div_of_nonneg_right (abs_gS_le S l) (Nat.cast_nonneg l)
    _= 1 / (l:ℝ)^2:=by rw [div_div,sq]
lemma summable_gS (S:ℕ):Summable (fun l:ℕ => gS S l / l):=by
  apply Summable.of_norm_bounded (g:=fun l:ℕ => 1 / (l:ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  intro l
  rw [Real.norm_eq_abs]
  exact gS_div_abs_le S l
lemma slFactor_pos (S:ℕ):0 < slFactor S:=by
  unfold slFactor
  apply Finset.prod_pos
  intro p hp
  have h2:(2:ℝ)≤ p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have:((p:ℝ)^2)⁻¹ < 1:=inv_lt_one_of_one_lt₀ (by nlinarith)
  linarith
lemma cpow_two_nat (x:ℂ):x^(2:ℂ)= x^(2:ℕ):=by
  exact_mod_cast Complex.cpow_natCast x 2
theorem tsum_gS (S:ℕ) [NeZero S] :
    ∑' l:ℕ,gS S l / l= 1 / (slFactor S*(Real.pi^2 / 6)):=by
  have hre:1 < (2:ℂ).re:=by norm_num
  have h1:=DirichletCharacter.LSeries.mul_mu_eq_one (1:DirichletCharacter ℂ S) hre
  have h2:LSeries (fun n:ℕ => (1:DirichletCharacter ℂ S) (n:ZMod S)) 2 =
      ((slFactor S:ℝ):ℂ)*((Real.pi:ℂ)^2 / 6):=by
    rw [← DirichletCharacter.LFunction_eq_LSeries _ hre]
    have h:=DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N:=S) (s:=2)
      (by norm_num)
    rw [show DirichletCharacter.LFunction (1:DirichletCharacter ℂ S) 2 =
      (∏ p∈ S.primeFactors,(1 - (p:ℂ)^(-(2:ℂ))))* riemannZeta 2 from h,
      riemannZeta_two]
    congr 1
    unfold slFactor
    push_cast
    apply Finset.prod_congr rfl
    intro p _
    rw [Complex.cpow_neg,cpow_two_nat]
  have h3:LSeries ((fun n:ℕ => (1:DirichletCharacter ℂ S) (n:ZMod S)) *
      fun n:ℕ => ((μ n:ℤ):ℂ)) 2 =
      ((∑' l:ℕ,gS S l / l:ℝ):ℂ):=by
    rw [LSeries,Complex.ofReal_tsum]
    congr 1
    funext n
    rw [LSeries.term_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [gS_zero]
    · rw [if_neg hn,Pi.mul_apply,cpow_two_nat]
      unfold gS
      by_cases hc:Nat.Coprime n S
      · rw [if_pos hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime n S).mpr hc)]
        push_cast
        ring
      · rw [if_neg hc,MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime n S).mp h))]
        simp
  rw [h2,h3] at h1
  have hsl:=slFactor_pos S
  have key:(∑' l:ℕ,gS S l / l)*(slFactor S*(Real.pi^2 / 6))= 1:=by
    apply Complex.ofReal_injective
    push_cast at h1 ⊢
    linear_combination h1
  have hpos:0 < slFactor S*(Real.pi^2 / 6):=by positivity
  rw [eq_div_iff hpos.ne']
  exact key
lemma sum_shift_inv_sq_le (N n:ℕ) :
    ∑ i∈ range n,1 / ((i+(N+1):ℕ):ℝ)^2≤2 / ((N:ℝ)+1):=by
  have h:=sum_Ioo_inv_sq_le (α:=ℝ) N (N+1+ n)
  rw [← Finset.Ico_add_one_left_eq_Ioo,Finset.sum_Ico_eq_sum_range] at h
  have e:N+1+ n - (N+1)= n:=by omega
  rw [e] at h
  calc ∑ i∈ range n,1 / ((i+(N+1):ℕ):ℝ)^2
      = ∑ k∈ range n,(((N+1+ k:ℕ):ℝ)^2)⁻¹:=by
        apply Finset.sum_congr rfl
        intro k _
        rw [one_div,add_comm k (N+1)]
    _≤2 / ((N:ℝ)+1):=h
theorem tail_gS_le (S N:ℕ) :
    |∑' l:ℕ,gS S l / l - ∑ l∈ range (N+1),gS S l / l| ≤2 / ((N:ℝ)+1):=by
  have hs:=summable_gS S
  have hsplit:=hs.sum_add_tsum_nat_add (N+1)
  have hshift:Summable (fun i:ℕ => gS S (i+(N+1)) / ((i+(N+1):ℕ):ℝ)) :=
    (summable_nat_add_iff (N+1)).mpr hs
  have hdiff:∑' l:ℕ,gS S l / l - ∑ l∈ range (N+1),gS S l / l =
      ∑' i:ℕ,gS S (i+(N+1)) / ((i+(N+1):ℕ):ℝ):=by
    rw [← hsplit]
    ring
  rw [hdiff]
  have hb:Summable (fun i:ℕ => 1 / ((i+(N+1):ℕ):ℝ)^2) :=
    (summable_nat_add_iff (f:=fun l:ℕ => 1 / (l:ℝ)^2) (N+1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  calc |∑' i:ℕ,gS S (i+(N+1)) / ((i+(N+1):ℕ):ℝ)|
      ≤ ∑' i:ℕ,|gS S (i+(N+1)) / ((i+(N+1):ℕ):ℝ)|:=by
        have:=norm_tsum_le_tsum_norm hshift.norm
        simpa only [Real.norm_eq_abs] using this
    _≤ ∑' i:ℕ,1 / ((i+(N+1):ℕ):ℝ)^2 :=
        Summable.tsum_le_tsum (fun i => gS_div_abs_le S (i+(N+1))) hshift.abs hb
    _≤2 / ((N:ℝ)+1) :=
        Real.tsum_le_of_sum_range_le (fun i => by positivity) (fun n => sum_shift_inv_sq_le N n)
end Rootcount
end CopiedNb430Const
section CopiedNb430Count
open Finset
namespace Rootcount
lemma ico_count_bounds (m:ℕ) (hm:0 < m) (v a b:ℕ) :
    ((b:ℝ) - a) / m - 1≤(#{w∈ Ico a b | w ≡ v [MOD m]}:ℝ) ∧
    (a≤ b→(#{w∈ Ico a b | w ≡ v [MOD m]}:ℝ)≤((b:ℝ) - a) / m+1):=by
  have h:=Nat.Ico_filter_modEq_card a b hm v
  set c:=#{w∈ Ico a b | w ≡ v [MOD m]} with hc
  set p:ℚ:=((b:ℚ) - v) / m with hp
  set q:ℚ:=((a:ℚ) - v) / m with hq
  have hpq:p - q= ((b:ℚ) - a) / m:=by rw [hp,hq]; ring
  have hp1:(⌈p⌉:ℚ) < p+1:=Int.ceil_lt_add_one p
  have hp2:p≤ ⌈p⌉:=Int.le_ceil p
  have hq1:(⌈q⌉:ℚ) < q+1:=Int.ceil_lt_add_one q
  have hq2:q≤ ⌈q⌉:=Int.le_ceil q
  have hcq:(c:ℚ)= max ((⌈p⌉:ℚ) - ⌈q⌉) 0:=by
    have e:((c:ℤ):ℚ)= ((max (⌈p⌉ - ⌈q⌉) 0:ℤ):ℚ):=by rw [h]
    push_cast at e
    exact e
  have hm':(0:ℚ) < m:=by exact_mod_cast hm
  constructor
  · have e:((b:ℚ) - a) / m - 1≤(c:ℚ):=by
      rw [hcq]
      apply le_trans _ (le_max_left _ _)
      rw [← hpq]
      linarith
    have e2:=(Rat.cast_le (K:=ℝ)).mpr e
    push_cast at e2
    exact e2
  · intro hab
    have e:(c:ℚ)≤((b:ℚ) - a) / m+1:=by
      rw [hcq]
      apply max_le
      · rw [← hpq]
        linarith
      · have hba:(0:ℚ)≤(b:ℚ) - a:=sub_nonneg.mpr (by exact_mod_cast hab)
        have:(0:ℚ)≤((b:ℚ) - a) / m:=div_nonneg hba hm'.le
        linarith
    have e2:=(Rat.cast_le (K:=ℝ)).mpr e
    push_cast at e2
    exact e2
set_option maxHeartbeats 2200000 in
theorem count_window (m:ℕ) (hm:0 < m) (v:ℕ) (x y:ℝ) (hx:0≤ x) (hxy:x≤ y)
    (T:Finset ℕ)
    (h1:∀ w∈ T,x≤(w:ℝ)∧(w:ℝ)≤ y∧ w ≡ v [MOD m])
    (h2:∀ w:ℕ,x < (w:ℝ)→(w:ℝ) < y→ w ≡ v [MOD m]→ w∈ T) :
    |(T.card:ℝ) - (y - x) / m| ≤2:=by
  have hm1:(1:ℝ)≤ m:=by exact_mod_cast hm
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  rw [abs_sub_le_iff]
  constructor
  ·
    have hsub:T ⊆ {w∈ Ico ⌈x⌉₊ (⌊y⌋₊ +1) | w ≡ v [MOD m]}:=by
      intro w hw
      obtain ⟨h1x,h1y,h1v⟩:=h1 w hw
      rw [Finset.mem_filter,Finset.mem_Ico]
      exact ⟨⟨Nat.ceil_le.mpr h1x,Nat.lt_succ_of_le (Nat.le_floor h1y)⟩,h1v⟩
    have hab:⌈x⌉₊ ≤ ⌊y⌋₊ +1:=by
      apply Nat.ceil_le.mpr
      push_cast
      linarith [Nat.lt_floor_add_one y]
    have hc:=(ico_count_bounds m hm v ⌈x⌉₊ (⌊y⌋₊ +1)).2 hab
    have hcard:(T.card:ℝ)≤(#{w∈ Ico ⌈x⌉₊ (⌊y⌋₊ +1) | w ≡ v [MOD m]}:ℝ):=by
      exact_mod_cast Finset.card_le_card hsub
    have hfl:(⌊y⌋₊:ℝ)≤ y:=Nat.floor_le (le_trans hx hxy)
    have hce:x≤(⌈x⌉₊:ℝ):=Nat.le_ceil x
    have key:(((⌊y⌋₊ +1:ℕ):ℝ) - (⌈x⌉₊:ℝ)) / m≤(y - x) / m+1:=by
      rw [div_le_iff₀ hm0]
      have e:((y - x) / m+1)* m= (y - x)+ m:=by field_simp
      rw [e]
      push_cast
      linarith
    linarith
  ·
    by_cases hab:⌊x⌋₊ +1≤ ⌈y⌉₊
    · have hsub:{w∈ Ico (⌊x⌋₊ +1) ⌈y⌉₊ | w ≡ v [MOD m]} ⊆ T:=by
        intro w hw
        rw [Finset.mem_filter,Finset.mem_Ico] at hw
        obtain ⟨⟨hw1,hw2⟩,hwv⟩:=hw
        refine h2 w ?_ (Nat.lt_ceil.mp hw2) hwv
        have e:((⌊x⌋₊ +1:ℕ):ℝ)≤ w:=by exact_mod_cast hw1
        push_cast at e
        linarith [Nat.lt_floor_add_one x]
      have hc:=(ico_count_bounds m hm v (⌊x⌋₊ +1) ⌈y⌉₊).1
      have hcard:(#{w∈ Ico (⌊x⌋₊ +1) ⌈y⌉₊ | w ≡ v [MOD m]}:ℝ)≤(T.card:ℝ):=by
        exact_mod_cast Finset.card_le_card hsub
      have hfl:(⌊x⌋₊:ℝ)≤ x:=Nat.floor_le hx
      have hce:y≤(⌈y⌉₊:ℝ):=Nat.le_ceil y
      have key:(y - x) / m - 1≤(((⌈y⌉₊:ℕ):ℝ) - ((⌊x⌋₊ +1:ℕ):ℝ)) / m:=by
        rw [le_div_iff₀ hm0]
        have e:((y - x) / m - 1)* m= (y - x) - m:=by field_simp
        rw [e]
        push_cast
        linarith
      linarith
    · rw [not_le] at hab
      have h3:(⌈y⌉₊:ℝ)≤ ⌊x⌋₊:=by exact_mod_cast Nat.lt_succ_iff.mp hab
      have hyx:y≤ x:=le_trans (Nat.le_ceil y) (le_trans h3 (Nat.floor_le hx))
      have e:(y - x) / m≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le
      have e2:(0:ℝ)≤ T.card:=Nat.cast_nonneg _
      linarith
end Rootcount
end CopiedNb430Count
section CopiedNb430Main
open ArithmeticFunction Finset
namespace Rootcount
lemma swap_sum (S N:ℕ) (U:Finset ℕ) (hU:∀ u∈ U,1≤ u∧ u≤ N) :
    ∑ u∈ U,primeWeight u S =
      ∑ l∈ range (N+1),gS S l*((U.filter (fun u => l∣ u)).card:ℝ):=by
  calc ∑ u∈ U,primeWeight u S
      = ∑ u∈ U,∑ l∈ range (N+1),if l∣ u then gS S l else 0:=by
        apply Finset.sum_congr rfl
        intro u hu
        obtain ⟨hu1,huN⟩:=hU u hu
        rw [primeWeight_eq_sum S u (by omega),← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext l
        simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_range]
        constructor
        · rintro ⟨hl,-⟩
          have:=Nat.le_of_dvd (by omega) hl
          exact ⟨by omega,hl⟩
        · rintro ⟨-,hl⟩
          exact ⟨hl,by omega⟩
    _= ∑ l∈ range (N+1),∑ u∈ U,if l∣ u then gS S l else 0:=Finset.sum_comm
    _= ∑ l∈ range (N+1),gS S l*((U.filter (fun u => l∣ u)).card:ℝ):=by
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
set_option maxHeartbeats 2200000 in
lemma count_l (A:ℝ) (hA:2≤ A) (S:ℕ) [NeZero S] (u0:ZMod S) (a b:ℝ) (ha:1≤ a)
    (hab:a≤ b) (hb:b≤16) (I:Set ℝ) (hI1:Set.Ioo a b ⊆ I) (hI2:I ⊆ Set.Icc a b)
    (U:Finset ℕ)
    (hU:∀ u,u∈ U↔ (u∈ Finset.Icc 1 ⌊16* A⌋₊ ∧((u:ZMod S)= u0∧(u:ℝ) / A∈ I)))
    (l:ℕ) (hl:1≤ l) (hlS:Nat.Coprime l S) :
    |((U.filter (fun u => l∣ u)).card:ℝ) - A*(b - a) / (l* S)| ≤2:=by
  have hA0:0 < A:=by linarith
  have hl0:(0:ℝ) < l:=by exact_mod_cast hl
  have hS0:0 < S:=Nat.pos_of_ne_zero (NeZero.ne S)
  have hS0':(0:ℝ) < S:=by exact_mod_cast hS0
  set V:=U.filter (fun u => l∣ u) with hV
  set T:=V.image (fun u => u / l) with hT
  have hinj:Set.InjOn (fun u => u / l) (V:Set ℕ):=by
    intro u hu u' hu' huu
    rw [hV,Finset.coe_filter,Set.mem_setOf_eq] at hu hu'
    have e1:=Nat.div_mul_cancel hu.2
    have e2:=Nat.div_mul_cancel hu'.2
    simp only at huu
    rw [← e1,← e2,huu]
  have hcardT:T.card= V.card:=Finset.card_image_of_injOn hinj
  set r:ZMod S:=u0*((l:ℕ):ZMod S)⁻¹ with hr
  have hll:((l:ℕ):ZMod S)*((l:ℕ):ZMod S)⁻¹= 1:=ZMod.coe_mul_inv_eq_one l hlS
  have hxy:a* A / l≤ b* A / l:=by
    apply div_le_div_of_nonneg_right _ hl0.le
    nlinarith
  have h1:∀ w∈ T,a* A / l≤(w:ℝ)∧(w:ℝ)≤ b* A / l∧ w ≡ r.val [MOD S]:=by
    intro w hw
    rw [hT,Finset.mem_image] at hw
    obtain ⟨u,hu,rfl⟩:=hw
    rw [hV,Finset.mem_filter,hU] at hu
    obtain ⟨⟨_,hu0,huI⟩,hlu⟩:=hu
    have hu_eq:l*(u / l)= u:=Nat.mul_div_cancel' hlu
    have hmem:=hI2 huI
    rw [Set.mem_Icc,le_div_iff₀ hA0,div_le_iff₀ hA0] at hmem
    have hcast:(u:ℝ)= l*((u / l:ℕ):ℝ):=by
      rw [← Nat.cast_mul,hu_eq]
    refine ⟨?_,?_,?_⟩
    · rw [div_le_iff₀ hl0]
      nlinarith
    · rw [le_div_iff₀ hl0]
      nlinarith
    · rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
      have hlw:((l:ℕ):ZMod S)*((u / l:ℕ):ZMod S)= u0:=by
        rw [← Nat.cast_mul,hu_eq,hu0]
      calc ((u / l:ℕ):ZMod S)
          = (((l:ℕ):ZMod S)⁻¹*((l:ℕ):ZMod S))*((u / l:ℕ):ZMod S):=by
            rw [mul_comm (((l:ℕ):ZMod S)⁻¹),hll,one_mul]
        _= r:=by rw [mul_assoc,hlw,hr,mul_comm]
  have h2:∀ w:ℕ,a* A / l < (w:ℝ)→(w:ℝ) < b* A / l→ w ≡ r.val [MOD S] →
      w∈ T:=by
    intro w hxw hwy hwv
    rw [div_lt_iff₀ hl0] at hxw
    rw [lt_div_iff₀ hl0] at hwy
    rw [hT,Finset.mem_image]
    refine ⟨l* w,?_,Nat.mul_div_cancel_left w (by omega)⟩
    rw [hV,Finset.mem_filter,hU]
    refine ⟨⟨?_,?_,?_⟩,dvd_mul_right l w⟩
    · rw [Finset.mem_Icc]
      constructor
      · have hpos:(0:ℝ) < ((l* w:ℕ):ℝ):=by push_cast; nlinarith
        have:=Nat.cast_pos.mp hpos
        omega
      · apply Nat.le_floor
        push_cast
        nlinarith
    · have hw':(w:ZMod S)= r:=by
        rw [← ZMod.natCast_zmod_val r]
        exact (ZMod.natCast_eq_natCast_iff w r.val S).mpr hwv
      push_cast
      rw [hw',hr,← mul_assoc,mul_comm ((l:ℕ):ZMod S) u0,mul_assoc,hll,mul_one]
    · apply hI1
      rw [Set.mem_Ioo,lt_div_iff₀ hA0,div_lt_iff₀ hA0]
      push_cast
      constructor <;> nlinarith
  have key:=count_window S hS0 r.val (a* A / l) (b* A / l) (by positivity) hxy T h1 h2
  rw [hcardT] at key
  have e:(b* A / l - a* A / l) / S= A*(b - a) / (l* S):=by
    field_simp
  rw [e] at key
  exact key
set_option maxHeartbeats 2200000 in
theorem nb_main:Nb:=by
  refine ⟨10,?_⟩
  intro A hA S hS u0 a b ha hab hb I hI1 hI2
  have hS0:S≠ 0:=hS.ne_zero
  have:NeZero S:=⟨hS0⟩
  have hA0:0 < A:=by linarith
  have hS1:(1:ℝ)≤ S:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS0
  have hS0':(0:ℝ) < S:=by linarith
  obtain ⟨U,hPS,hU⟩:∃ U:Finset ℕ,progressionSum A S u0 I= ∑ u∈ U,primeWeight u S ∧
      ∀ u,u∈ U↔ (u∈ Finset.Icc 1 ⌊16* A⌋₊ ∧((u:ZMod S)= u0∧(u:ℝ) / A∈ I)):=by
    unfold progressionSum
    classical
    exact ⟨_,rfl,fun u => Finset.mem_filter⟩
  set N:=⌊16* A⌋₊ with hN
  have hUN:∀ u∈ U,1≤ u∧ u≤ N:=fun u hu => Finset.mem_Icc.mp ((hU u).mp hu).1
  rw [hPS,swap_sum S N U hUN]
  set L:=A*(b - a) with hL
  have hL0:0≤ L:=by rw [hL]; nlinarith
  have hL15:L≤15* A:=by rw [hL]; nlinarith
  set cS:=∑' l:ℕ,gS S l / l with hcS
  have hcS':cS= 1 / (slFactor S*(Real.pi^2 / 6)):=tsum_gS S
  have hsl:=slFactor_pos S
  have hmain:A*(b - a) / ((S:ℝ)*(Real.pi^2 / 6))*(slFactor S)⁻¹= L / S* cS:=by
    rw [hcS',hL]
    field_simp
  rw [hmain]
  set n:ℕ→ ℝ:=fun l => ((U.filter (fun u => l∣ u)).card:ℝ) with hn
  have hdecomp:∑ l∈ range (N+1),gS S l* n l - L / S* cS =
      ∑ l∈ range (N+1),gS S l*(n l - L / (l* S)) +
        L / S*(∑ l∈ range (N+1),gS S l / l - cS):=by
    have e:∑ l∈ range (N+1),gS S l*(L / (l* S)) =
        L / S* ∑ l∈ range (N+1),gS S l / l:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [e]
    ring
  rw [hdecomp]
  have hE1:|∑ l∈ range (N+1),gS S l*(n l - L / (l* S))| ≤
      2* ∑ l∈ range (N+1),(1 / (l:ℝ)):=by
    rw [Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul]
    by_cases hl0:l= 0
    · subst hl0
      simp [gS_zero]
    by_cases hc:Nat.Coprime l S
    · have hg:=abs_gS_le S l
      have hcnt:=count_l A hA S u0 a b ha hab hb I hI1 hI2 U hU l (by omega) hc
      calc |gS S l| * |n l - L / (l* S)| ≤(1 / l)*2 :=
            mul_le_mul hg hcnt (abs_nonneg _) (by positivity)
        _= 2*(1 / l):=by ring
    · have hg0:gS S l= 0:=by simp only [gS,if_neg hc]
      rw [hg0,abs_zero,zero_mul]
      positivity
  have hH:∑ l∈ range (N+1),(1 / (l:ℝ))≤1+ Real.log N:=by
    have h:=harmonic_le_one_add_log N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,div_zero,add_zero]
    have e:((harmonic N:ℚ):ℝ)= ∑ i∈ range N,1 / ((i+1:ℕ):ℝ):=by
      simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    rw [← e]
    exact h
  have hE2:|L / S*(∑ l∈ range (N+1),gS S l / l - cS)| ≤2:=by
    rw [abs_mul,abs_of_nonneg (by positivity:0≤ L / S),abs_sub_comm]
    have ht:=tail_gS_le S N
    have hN1:16* A < (N:ℝ)+1:=Nat.lt_floor_add_one (16* A)
    have hLS:L / S≤15* A:=by
      rw [div_le_iff₀ hS0']
      nlinarith
    calc L / S* |cS - ∑ l∈ range (N+1),gS S l / l| ≤(15* A)*(2 / ((N:ℝ)+1)) :=
          mul_le_mul hLS ht (abs_nonneg _) (by positivity)
      _≤2:=by
          rw [mul_div_assoc',div_le_iff₀ (by positivity)]
          nlinarith
  have hlogN:Real.log N≤3* Real.log 2+ Real.log (2* A):=by
    have h32:(32:ℕ)≤ N:=Nat.le_floor (by push_cast; linarith)
    have hNpos:(0:ℝ) < N:=by
      have:(32:ℝ)≤ N:=by exact_mod_cast h32
      linarith
    have h1:Real.log N≤ Real.log (16* A) :=
      Real.log_le_log hNpos (Nat.floor_le (by positivity))
    have h2:Real.log (16* A)= Real.log 8+ Real.log (2* A):=by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      ring_nf
    have h3:Real.log 8= 3* Real.log 2:=by
      rw [show (8:ℝ)= 2^3 by norm_num,Real.log_pow]
      norm_num
    linarith
  have hlog2A:2* Real.log 2≤ Real.log (2* A):=by
    have h:=Real.log_le_log (by norm_num:(0:ℝ) < 4) (by linarith:(4:ℝ)≤2* A)
    have h4:Real.log 4= 2* Real.log 2:=by
      rw [show (4:ℝ)= 2^2 by norm_num,Real.log_pow]
      norm_num
    linarith
  have hl2:=Real.log_two_gt_d9
  calc |∑ l∈ range (N+1),gS S l*(n l - L / (l* S)) +
        L / S*(∑ l∈ range (N+1),gS S l / l - cS)|
      ≤ |∑ l∈ range (N+1),gS S l*(n l - L / (l* S))| +
        |L / S*(∑ l∈ range (N+1),gS S l / l - cS)|:=abs_add_le _ _
    _≤2*(1+ Real.log N)+2:=by linarith
    _≤10* Real.log (2* A):=by linarith
end Rootcount
end CopiedNb430Main
section CopiedOrderedAssemblyProof455
namespace RootcountCPlan
open scoped BigOperators
theorem oa_I1_sub (D:Data):D.I1 ⊆ Set.Icc 1 16:=fun _ hx =>
  ⟨le_trans D.ha1 (D.hI1.2 hx).1,le_trans (D.hI1.2 hx).2 D.hb1⟩
theorem oa_I2_sub (D:Data):D.I2 ⊆ Set.Icc 1 16:=fun _ hx =>
  ⟨le_trans D.ha2 (D.hI2.2 hx).1,le_trans (D.hI2.2 hx).2 D.hb2⟩
theorem oa_uRange_facts (D:Data) (u:ℕ) (hu:u∈ uRange D) :
    D.A≤(u:ℝ)∧(u:ℝ)≤16* D.A∧1≤ u∧(u:ZMod D.S)= D.g0 0 0:=by
  classical
  have hA:(0:ℝ) < D.A:=by linarith [D.hA]
  simp only [uRange,Finset.mem_filter,Finset.mem_Icc] at hu
  obtain ⟨⟨hu1,-⟩,hres,hI⟩:=hu
  have hmem:=D.hI1.2 hI
  have hlo:1≤(u:ℝ) / D.A:=le_trans D.ha1 hmem.1
  have hhi:(u:ℝ) / D.A≤16:=le_trans hmem.2 D.hb1
  refine ⟨?_,?_,hu1,hres⟩
  · rwa [le_div_iff₀ hA,one_mul] at hlo
  · rw [div_le_iff₀ hA] at hhi; linarith
theorem oa_uRange_sum (D:Data) :
    ∑ u∈ uRange D,Rootcount.primeWeight u D.S =
      Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1:=rfl
theorem oa_log_bound (A:ℝ) (hA:2≤ A) :
    Real.log (2* A)≤(200 / 99)* A^(99 / 100:ℝ):=by
  have hA0:0≤ A:=by linarith
  have h1:Real.log (2* A)≤(2* A)^(99 / 100:ℝ) / (99 / 100) :=
    Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2:(2* A)^(99 / 100:ℝ)= (2:ℝ)^(99 / 100:ℝ)* A^(99 / 100:ℝ) :=
    Real.mul_rpow (by norm_num) hA0
  have h3:(2:ℝ)^(99 / 100:ℝ)≤2:=by
    calc (2:ℝ)^(99 / 100:ℝ)≤(2:ℝ)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _= 2:=Real.rpow_one 2
  have h4:0≤ A^(99 / 100:ℝ):=Real.rpow_nonneg hA0 _
  rw [h2] at h1
  calc Real.log (2* A)≤(2:ℝ)^(99 / 100:ℝ)* A^(99 / 100:ℝ) / (99 / 100):=h1
    _≤2* A^(99 / 100:ℝ) / (99 / 100):=by gcongr
    _= (200 / 99)* A^(99 / 100:ℝ):=by ring
theorem oa_errorScale_eq (D:Data) (h:D.A≤ D.B) :
    errorScale D= D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2:=by
  have hApos:0 < D.A:=by linarith [D.hA]
  have hpow:D.A^(99 / 100:ℝ)= D.A* D.A^(-(1 / 100:ℝ)):=by
    calc D.A^(99 / 100:ℝ)= D.A^((1:ℝ)+(-(1 / 100:ℝ))):=by norm_num
      _= D.A^(1:ℝ)* D.A^(-(1 / 100:ℝ)):=Real.rpow_add hApos _ _
      _= D.A* D.A^(-(1 / 100:ℝ)):=by rw [Real.rpow_one]
  unfold errorScale
  rw [min_eq_left h,hpow]
  ring
theorem oa_mainTerm_eq (hSL:Rootcount.SLCard) (D:Data) :
    mainTerm D= D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
      (D.A*(D.b1 - D.a1) / ((D.S:ℝ)*(Real.pi^2 / 6))*(Rootcount.slFactor D.S)⁻¹):=by
  unfold mainTerm
  rw [hSL D.S D.hS]
  ring
set_option maxHeartbeats 2200000 in
theorem orderedAssembly_proof:((∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)→(∀ D:RootcountCPlan.Data,Nat.card (RootcountCPlan.roots D)= ∑ u∈ RootcountCPlan.uRange D,Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))→ RootcountCPlan.FiberEstimate→(∀ A B C:ℝ,2≤ A→ A≤ B→0≤ C→ ∀ S:ℕ,∀ T:Finset ℕ,(∀ u∈ T,A≤(u:ℝ)∧(u:ℝ)≤16*A)→(∑ u∈ T,C*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)≤300*C*B*A^(99/100:ℝ)*(S:ℝ)^2)→ Rootcount.Nb→ Rootcount.SLCard→ RootcountCPlan.OrderedC):=by
  intro h70 h73 h71 h74 hNb hSL
  obtain ⟨CF,hCF0,hCF⟩:=h71
  obtain ⟨CN,hCN⟩:=hNb
  refine ⟨300* CF+(1000 / 33)* |CN|,by positivity,?_⟩
  intro D hAB
  have hApos:(0:ℝ) < D.A:=by linarith [D.hA]
  have hBpos:(0:ℝ) < D.B:=by linarith [D.hB]
  have hS1:(1:ℝ)≤(D.S:ℝ):=by
    have h:1≤ D.S:=Nat.one_le_iff_ne_zero.mpr D.hS.ne_zero
    exact_mod_cast h
  have hs2:(1:ℝ)≤(D.S:ℝ)^2:=by nlinarith
  refine ⟨h70 D.A D.B hApos hBpos D.S D.g0 D.I1 D.I2 D.I3 (oa_I1_sub D) (oa_I2_sub D),?_⟩
  have hcount:(Nat.card (roots D):ℝ) =
      ∑ u∈ uRange D,(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3):ℝ):=by
    rw [h73 D,Nat.cast_sum]
  have hfib:∀ u∈ uRange D,
      |(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3):ℝ) -
        D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2* Rootcount.primeWeight u D.S| ≤
      CF*(D.B / (u:ℝ)+1)*(u:ℝ)^(99 / 100:ℝ)*(D.S:ℝ)^2:=by
    intro u hu
    obtain ⟨-,-,hu1,hres⟩:=oa_uRange_facts D u hu
    exact (hCF D.B D.hB u D.S hu1 D.hS D.g0 hres D.a2 D.b2 D.a3 D.b3 D.ha2 D.hab2 D.hb2
      D.ha3 D.hab3 D.hb3 D.I2 D.I3 D.hI2 D.hI3 D.hI3unit).2
  have hsum74:=h74 D.A D.B CF D.hA hAB hCF0 D.S (uRange D)
    (fun u hu => ⟨(oa_uRange_facts D u hu).1,(oa_uRange_facts D u hu).2.1⟩)
  have hstep1:|(Nat.card (roots D):ℝ) - D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
      Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1| ≤
      300* CF* D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2:=by
    rw [hcount,← oa_uRange_sum D,Finset.mul_sum,← Finset.sum_sub_distrib]
    calc _≤ ∑ u∈ uRange D,|(Nat.card (fiber D.B u D.S D.g0 D.I2 D.I3):ℝ) -
          D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2* Rootcount.primeWeight u D.S| :=
          Finset.abs_sum_le_sum_abs _ _
      _≤ ∑ u∈ uRange D,CF*(D.B / (u:ℝ)+1)*(u:ℝ)^(99 / 100:ℝ)*(D.S:ℝ)^2 :=
          Finset.sum_le_sum hfib
      _≤ _:=hsum74
  have hNbD:=hCN D.A D.hA D.S D.hS (D.g0 0 0) D.a1 D.b1 D.ha1 D.hab1 D.hb1 D.I1 D.hI1.1 D.hI1.2
  rw [oa_mainTerm_eq hSL D,oa_errorScale_eq D hAB]
  have hL2:0≤ D.b2 - D.a2:=by linarith [D.hab2]
  have hL2':D.b2 - D.a2≤15:=by linarith [D.ha2,D.hb2]
  have hL3:0≤ D.b3 - D.a3:=by linarith [D.hab3]
  have hL3':D.b3 - D.a3≤1:=by linarith [D.ha3,D.hb3]
  have hnum0:0≤ D.B*(D.b2 - D.a2)*(D.b3 - D.a3) :=
    mul_nonneg (mul_nonneg hBpos.le hL2) hL3
  have hK0:0≤ D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 :=
    div_nonneg hnum0 (by positivity)
  have hK15:D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2≤15* D.B:=by
    have hnum:D.B*(D.b2 - D.a2)*(D.b3 - D.a3)≤15* D.B:=by
      have h23:(D.b2 - D.a2)*(D.b3 - D.a3)≤15:=by nlinarith
      nlinarith
    exact (div_le_self hnum0 hs2).trans hnum
  have hlog:=oa_log_bound D.A D.hA
  have hlog0:0≤ Real.log (2* D.A):=Real.log_nonneg (by linarith [D.hA])
  have hAp0:0≤ D.A^(99 / 100:ℝ):=Real.rpow_nonneg hApos.le _
  have hPQ:|D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
        Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 -
      D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
        (D.A*(D.b1 - D.a1) / ((D.S:ℝ)*(Real.pi^2 / 6))*(Rootcount.slFactor D.S)⁻¹)| ≤
      D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2*(|CN| * Real.log (2* D.A)):=by
    rw [← mul_sub,abs_mul,abs_of_nonneg hK0]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact hNbD.trans (mul_le_mul_of_nonneg_right (le_abs_self CN) hlog0)
  have hKlog:D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2*(|CN| * Real.log (2* D.A)) ≤
      (1000 / 33)* |CN| *(D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2):=by
    have hBA0:0≤ D.B* D.A^(99 / 100:ℝ):=mul_nonneg hBpos.le hAp0
    calc D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2*(|CN| * Real.log (2* D.A))
        ≤(15* D.B)*(|CN| *((200 / 99)* D.A^(99 / 100:ℝ))):=by
          apply mul_le_mul hK15 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog (abs_nonneg CN)
      _= (1000 / 33)* |CN| *(D.B* D.A^(99 / 100:ℝ)):=by ring
      _≤(1000 / 33)* |CN| *(D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_mul_of_one_le_right hBA0 hs2
  calc _≤ |(Nat.card (roots D):ℝ) - D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
          Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1| +
        |D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
          Rootcount.progressionSum D.A D.S (D.g0 0 0) D.I1 -
        D.B*(D.b2 - D.a2)*(D.b3 - D.a3) / (D.S:ℝ)^2 *
          (D.A*(D.b1 - D.a1) / ((D.S:ℝ)*(Real.pi^2 / 6)) *
            (Rootcount.slFactor D.S)⁻¹)|:=abs_sub_le _ _ _
    _≤300* CF* D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2 +
        (1000 / 33)* |CN| *(D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2) :=
        add_le_add hstep1 (hPQ.trans hKlog)
    _= (300* CF+(1000 / 33)* |CN|)*(D.B* D.A^(99 / 100:ℝ)*(D.S:ℝ)^2):=by
        ring
end RootcountCPlan
end CopiedOrderedAssemblyProof455
section CopiedRCAssembleOrderedC
namespace RootcountCAssembly
open RootcountCPlan
theorem ordered_of (h1:(∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)) (h2:(∀ D:RootcountCPlan.Data,Nat.card (RootcountCPlan.roots D)= ∑ u∈ RootcountCPlan.uRange D,Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))) (h3:FiberEstimate)
    (h4:(∀ A B C:ℝ,2≤ A→ A≤ B→0≤ C→ ∀ S:ℕ,∀ T:Finset ℕ,(∀ u∈ T,A≤(u:ℝ)∧(u:ℝ)≤16*A)→(∑ u∈ T,C*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)≤300*C*B*A^(99/100:ℝ)*(S:ℝ)^2)) (h5:Rootcount.Nb) (h6:Rootcount.SLCard)
    (h7:((∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)→(∀ D:RootcountCPlan.Data,Nat.card (RootcountCPlan.roots D)= ∑ u∈ RootcountCPlan.uRange D,Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))→ RootcountCPlan.FiberEstimate→(∀ A B C:ℝ,2≤ A→ A≤ B→0≤ C→ ∀ S:ℕ,∀ T:Finset ℕ,(∀ u∈ T,A≤(u:ℝ)∧(u:ℝ)≤16*A)→(∑ u∈ T,C*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)≤300*C*B*A^(99/100:ℝ)*(S:ℝ)^2)→ Rootcount.Nb→ Rootcount.SLCard→ RootcountCPlan.OrderedC)):OrderedC:=h7 h1 h2 h3 h4 h5 h6
end RootcountCAssembly
end CopiedRCAssembleOrderedC
section CopiedFullAssemblyProof457
namespace RootcountCPlan
open scoped BigOperators
theorem swapTuple_swapTuple457 (q:Quad):swapTuple (swapTuple q)= q:=by
  obtain ⟨u,c,v,d⟩:=q
  simp [swapTuple]
theorem swapTuple_injective457:Function.Injective swapTuple:=by
  intro x y h
  have h2:=congrArg swapTuple h
  rwa [swapTuple_swapTuple457,swapTuple_swapTuple457] at h2
theorem card_le_of_swap_image457 {X Y:Set Quad} (hY:Y.Finite)
    (h:swapTuple '' X ⊆ Y):Nat.card X≤ Nat.card Y:=by
  rw [← Nat.card_image_of_injective swapTuple_injective457 X]
  exact Nat.card_mono hY h
theorem errorScale_ge_one457 (D:Data):1≤ errorScale D:=by
  unfold errorScale
  have hA:2≤ D.A:=D.hA
  have hB:2≤ D.B:=D.hB
  have hS1:(1:ℝ)≤(D.S:ℝ):=by
    have h0:D.S≠ 0:=D.hS.ne_zero
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hm2:2≤ min D.A D.B:=le_min hA hB
  have hm1:(1:ℝ)≤ min D.A D.B:=by linarith
  have hmpos:(0:ℝ) < min D.A D.B:=by linarith
  have hmB:min D.A D.B≤ D.B:=min_le_right _ _
  have hrp:(min D.A D.B)^(-1:ℝ)≤(min D.A D.B)^(-(1/100:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  rw [Real.rpow_neg_one] at hrp
  have hS2:(1:ℝ)≤(D.S:ℝ)^2:=by nlinarith
  have hAB0:0≤ D.A* D.B:=mul_nonneg (by linarith) (by linarith)
  have hX:min D.A D.B≤ D.A* D.B*(D.S:ℝ)^2:=by
    have h2:D.B≤ D.A* D.B:=by nlinarith
    have h3:D.A* D.B≤ D.A* D.B*(D.S:ℝ)^2:=by nlinarith
    linarith
  have hinv0:0≤(min D.A D.B)⁻¹:=inv_nonneg.mpr hmpos.le
  have hcancel:min D.A D.B*(min D.A D.B)⁻¹= 1:=mul_inv_cancel₀ hmpos.ne'
  have key:1≤ D.A* D.B*(D.S:ℝ)^2*(min D.A D.B)⁻¹:=by
    have:=mul_le_mul_of_nonneg_right hX hinv0
    linarith
  have hX0:0≤ D.A* D.B*(D.S:ℝ)^2:=mul_nonneg hAB0 (sq_nonneg _)
  calc (1:ℝ)≤ D.A* D.B*(D.S:ℝ)^2*(min D.A D.B)⁻¹:=key
    _≤ D.A* D.B*(D.S:ℝ)^2*(min D.A D.B)^(-(1/100:ℝ)) :=
      mul_le_mul_of_nonneg_left hrp hX0
theorem denom_cases457 (S:ℕ):(Real.pi^2 / 6*(Nat.card (SL S):ℝ))= 0 ∨
    3/2≤ Real.pi^2 / 6*(Nat.card (SL S):ℝ):=by
  rcases Nat.eq_zero_or_pos (Nat.card (SL S)) with h | h
  · left
    simp [h]
  · right
    have h1:(1:ℝ)≤(Nat.card (SL S):ℝ):=by exact_mod_cast h
    have hpi:3 < Real.pi:=Real.pi_gt_three
    have hpi2:9 < Real.pi^2:=by nlinarith
    nlinarith
theorem main_shift457 (A B L1 L2 l l' Q δ:ℝ) (hA:0 < A) (hB:0 < B)
    (hL1:0≤ L1) (hL1':L1≤15) (hL2:0≤ L2) (hL2':L2≤15)
    (hδ:δ= 1 / (A* B)) (hl:|l' - l| ≤ δ) (hQ:Q= 0 ∨ 3/2≤ Q) :
    |B* A* L2* L1* l' / Q - A* B* L1* L2* l / Q| ≤150:=by
  rcases hQ with hQ | hQ
  · simp [hQ]
  · have hQpos:0 < Q:=by linarith
    have hAB:0 < A* B:=mul_pos hA hB
    rw [show B* A* L2* L1* l' / Q - A* B* L1* L2* l / Q
        = (A* B)*(L1* L2)*(l' - l) / Q by ring]
    rw [abs_div,abs_of_pos hQpos,div_le_iff₀ hQpos]
    rw [abs_mul,abs_mul,abs_of_pos hAB,abs_of_nonneg (mul_nonneg hL1 hL2)]
    have hL:L1* L2≤225:=by nlinarith
    have h1:(A* B)* |l' - l| ≤1:=by
      calc (A* B)* |l' - l| ≤(A* B)* δ:=mul_le_mul_of_nonneg_left hl hAB.le
        _= 1:=by rw [hδ,mul_one_div_cancel hAB.ne']
    have h2:0≤(A* B)* |l' - l|:=mul_nonneg hAB.le (abs_nonneg _)
    calc A* B*(L1* L2)* |l' - l| = (L1* L2)*((A* B)* |l' - l|):=by ring
      _≤225*1:=mul_le_mul hL h1 h2 (by norm_num)
      _≤150* Q:=by linarith
set_option maxHeartbeats 2200000 in
theorem fullAssembly_proof457:((∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)→(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ)))→(∀ S:ℕ,∃ e:RootcountCPlan.SL S ≃ RootcountCPlan.SL S,(∀ g:RootcountCPlan.SL S,RootcountCPlan.SwappedClass g (e g))∧ Function.Involutive e)→(∀ a b δ:ℝ,0≤ δ→ ∀ J:Set ℝ,RootcountCPlan.Interval a b J→ RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ)∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ)∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ)→(∀ D:RootcountCPlan.Data,∀ g1:RootcountCPlan.SL D.S,RootcountCPlan.SwappedClass D.g0 g1→ RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B))))→ RootcountCPlan.OrderedC→ Rootcount.C):=by
  intro hFin _hComp hRes hInt hSand hOrd
  unfold OrderedC at hOrd
  obtain ⟨K,_hK,hOrdK⟩:=hOrd
  unfold Rootcount.C
  refine ⟨K+150,?_⟩
  intro A B hA hB S hS g0 a1 b1 a2 b2 a3 b3 ha1 hab1 hb1 ha2 hab2 hb2 ha3 hab3 hb3
    I1 I2 I3 hI1l hI1u hI2l hI2u hI3l hI3u hI3unit
  let D:Data :=
    { A:=A,B:=B,hA:=hA,hB:=hB,S:=S,hS:=hS,g0:=g0,
      a1:=a1,b1:=b1,a2:=a2,b2:=b2,a3:=a3,b3:=b3,
      ha1:=ha1,hab1:=hab1,hb1:=hb1,ha2:=ha2,hab2:=hab2,hb2:=hb2,
      ha3:=ha3,hab3:=hab3,hb3:=hb3,I1:=I1,I2:=I2,I3:=I3,
      hI1:=⟨hI1l,hI1u⟩,hI2:=⟨hI2l,hI2u⟩,hI3:=⟨hI3l,hI3u⟩,
      hI3unit:=hI3unit }
  have hI1box:I1 ⊆ Set.Icc 1 16:=fun x hx =>
    ⟨le_trans ha1 (hI1u hx).1,le_trans (hI1u hx).2 hb1⟩
  have hI2box:I2 ⊆ Set.Icc 1 16:=fun x hx =>
    ⟨le_trans ha2 (hI2u hx).1,le_trans (hI2u hx).2 hb2⟩
  have hfinD:(RootSet A B S g0 I1 I2 I3).Finite :=
    hFin A B (by linarith) (by linarith) S g0 I1 I2 I3 hI1box hI2box
  refine ⟨hfinD,?_⟩
  have hE1:1≤ errorScale D:=errorScale_ge_one457 D
  have hEeq:errorScale D= A* B*(S:ℝ)^2*(min A B)^(-(1/100:ℝ)):=rfl
  suffices hmain:|(Nat.card (roots D):ℝ) - mainTerm D| ≤(K+150)* errorScale D by
    have h2:(K+150)* errorScale D =
        (K+150)* A* B*(S:ℝ)^2*(min A B)^(-(1/100:ℝ)):=by
      rw [hEeq]; ring
    rw [h2] at hmain
    exact hmain
  rcases le_or_gt A B with hAB | hBA
  ·
    obtain ⟨_,h⟩:=hOrdK D hAB
    have hE0:0≤ errorScale D:=by linarith
    calc |(Nat.card (roots D):ℝ) - mainTerm D| ≤ K* errorScale D:=h
      _≤(K+150)* errorScale D:=by linarith
  ·
    obtain ⟨e,he,_⟩:=hRes S
    have hsw:SwappedClass g0 (e g0):=he g0
    have hABpos:0 < A* B:=mul_pos (by linarith) (by linarith)
    have hδ0:(0:ℝ)≤1 / (A* B):=le_of_lt (one_div_pos.mpr hABpos)
    have hJ:Interval a3 b3 I3:=⟨ha3,hab3,hb3,hI3l,hI3u,hI3unit⟩
    obtain ⟨hIn,hOut,hLin,hLout⟩:=hInt a3 b3 (1 / (A* B)) hδ0 I3 hJ
    obtain ⟨hIn1,hIn2,hIn3,hIn4,hIn5,hIn6⟩:=hIn
    obtain ⟨hOut1,hOut2,hOut3,hOut4,hOut5,hOut6⟩:=hOut
    let Din:Data :=
      { A:=B,B:=A,hA:=hB,hB:=hA,S:=S,hS:=hS,g0:=e g0,
        a1:=a2,b1:=b2,a2:=a1,b2:=b1,
        a3:=innerLeft a3 b3 (1 / (A* B)),b3:=innerRight a3 b3 (1 / (A* B)),
        ha1:=ha2,hab1:=hab2,hb1:=hb2,ha2:=ha1,hab2:=hab1,hb2:=hb1,
        ha3:=hIn1,hab3:=hIn2,hb3:=hIn3,
        I1:=I2,I2:=I1,I3:=inner a3 b3 (1 / (A* B)),
        hI1:=⟨hI2l,hI2u⟩,hI2:=⟨hI1l,hI1u⟩,
        hI3:=⟨hIn4,hIn5⟩,hI3unit:=hIn6 }
    let Dout:Data :=
      { A:=B,B:=A,hA:=hB,hB:=hA,S:=S,hS:=hS,g0:=e g0,
        a1:=a2,b1:=b2,a2:=a1,b2:=b1,
        a3:=outerLeft a3 b3 (1 / (A* B)),b3:=outerRight a3 b3 (1 / (A* B)),
        ha1:=ha2,hab1:=hab2,hb1:=hb2,ha2:=ha1,hab2:=hab1,hb2:=hb1,
        ha3:=hOut1,hab3:=hOut2,hb3:=hOut3,
        I1:=I2,I2:=I1,I3:=outer a3 b3 (1 / (A* B)),
        hI1:=⟨hI2l,hI2u⟩,hI2:=⟨hI1l,hI1u⟩,
        hI3:=⟨hOut4,hOut5⟩,hI3unit:=hOut6 }
    have hBA':Din.A≤ Din.B:=hBA.le
    have hBA'':Dout.A≤ Dout.B:=hBA.le
    obtain ⟨_,hIn_est⟩:=hOrdK Din hBA'
    obtain ⟨hfinOut,hOut_est⟩:=hOrdK Dout hBA''
    obtain ⟨hs1,hs2⟩:=hSand D (e g0) hsw
    have hcard1:Nat.card (roots Din)≤ Nat.card (roots D) :=
      card_le_of_swap_image457 (X:=roots Din) (Y:=roots D) hfinD hs1
    have hcard2:Nat.card (roots D)≤ Nat.card (roots Dout) :=
      card_le_of_swap_image457 (X:=roots D) (Y:=roots Dout) hfinOut hs2
    have hEin:errorScale Din= errorScale D:=by
      show B* A*(S:ℝ)^2*(min B A)^(-(1/100:ℝ)) =
        A* B*(S:ℝ)^2*(min A B)^(-(1/100:ℝ))
      rw [min_comm,mul_comm B A]
    have hEout:errorScale Dout= errorScale D:=by
      show B* A*(S:ℝ)^2*(min B A)^(-(1/100:ℝ)) =
        A* B*(S:ℝ)^2*(min A B)^(-(1/100:ℝ))
      rw [min_comm,mul_comm B A]
    have hQ:=denom_cases457 S
    have hshiftIn:|mainTerm Din - mainTerm D| ≤150 :=
      main_shift457 A B (b1 - a1) (b2 - a2) (b3 - a3)
        (innerRight a3 b3 (1 / (A* B)) - innerLeft a3 b3 (1 / (A* B))) _ (1 / (A* B))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rfl hLin hQ
    have hshiftOut:|mainTerm Dout - mainTerm D| ≤150 :=
      main_shift457 A B (b1 - a1) (b2 - a2) (b3 - a3)
        (outerRight a3 b3 (1 / (A* B)) - outerLeft a3 b3 (1 / (A* B))) _ (1 / (A* B))
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        rfl hLout hQ
    rw [hEin] at hIn_est
    rw [hEout] at hOut_est
    have c1:(Nat.card (roots Din):ℝ)≤(Nat.card (roots D):ℝ):=by
      exact_mod_cast hcard1
    have c2:(Nat.card (roots D):ℝ)≤(Nat.card (roots Dout):ℝ):=by
      exact_mod_cast hcard2
    rw [abs_le] at hIn_est hOut_est hshiftIn hshiftOut ⊢
    obtain ⟨i1,i2⟩:=hIn_est
    obtain ⟨o1,o2⟩:=hOut_est
    obtain ⟨s1,s2⟩:=hshiftIn
    obtain ⟨t1,t2⟩:=hshiftOut
    constructor
    · linarith
    · linarith
end RootcountCPlan
end CopiedFullAssemblyProof457
section CopiedRCAssembleC
namespace RootcountCAssembly
open RootcountCPlan
set_option maxHeartbeats 2200000 in
theorem root_of (h1:(∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)) (h2:(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ)))) (h3:(∀ S:ℕ,∃ e:RootcountCPlan.SL S ≃ RootcountCPlan.SL S,(∀ g:RootcountCPlan.SL S,RootcountCPlan.SwappedClass g (e g))∧ Function.Involutive e))
    (h4:(∀ a b δ:ℝ,0≤ δ→ ∀ J:Set ℝ,RootcountCPlan.Interval a b J→ RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ)∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ)∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ)) (h5:(∀ D:RootcountCPlan.Data,∀ g1:RootcountCPlan.SL D.S,RootcountCPlan.SwappedClass D.g0 g1→ RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B))))) (h6:OrderedC)
    (h7:((∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)→(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ)))→(∀ S:ℕ,∃ e:RootcountCPlan.SL S ≃ RootcountCPlan.SL S,(∀ g:RootcountCPlan.SL S,RootcountCPlan.SwappedClass g (e g))∧ Function.Involutive e)→(∀ a b δ:ℝ,0≤ δ→ ∀ J:Set ℝ,RootcountCPlan.Interval a b J→ RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ)∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ)∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ)→(∀ D:RootcountCPlan.Data,∀ g1:RootcountCPlan.SL D.S,RootcountCPlan.SwappedClass D.g0 g1→ RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B))))→ RootcountCPlan.OrderedC→ Rootcount.C)):Rootcount.C:=h7 h1 h2 h3 h4 h5 h6
end RootcountCAssembly
end CopiedRCAssembleC
namespace RootcountCopies507
theorem source_n20:Rootcount.SLCard :=
  RootcountSL.slCard
theorem source_n70:(∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite) :=
  RootcountCPlan.finiteRoots_proof
theorem source_n77:(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ))) :=
  RootcountCPlan.swapCompletionProof
theorem source_n78:(∀ S:ℕ,∃ e:RootcountCPlan.SL S ≃ RootcountCPlan.SL S,(∀ g:RootcountCPlan.SL S,RootcountCPlan.SwappedClass g (e g))∧ Function.Involutive e) :=
  RootcountCPlan.swapResidueProof
theorem source_n79:(∀ a b δ:ℝ,0≤ δ→ ∀ J:Set ℝ,RootcountCPlan.Interval a b J→ RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ)∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ)∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ) :=
  RootcountCPlan.swapIntervalFactsProof
theorem source_n80:(∀ D:RootcountCPlan.Data,∀ g1:RootcountCPlan.SL D.S,RootcountCPlan.SwappedClass D.g0 g1→ RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B)))) :=
  RootcountSwap456.swapSandwich source_n77
theorem source_n73:(∀ D:RootcountCPlan.Data,Nat.card (RootcountCPlan.roots D)= ∑ u∈ RootcountCPlan.uRange D,Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3)) :=
  RootcountCPlan.fiberDecomposition_proof source_n70
theorem source_n60:RootcountCPlan.RuBridge :=
  RootcountCPlan.ruBridge_proof
theorem source_n61:RootcountCPlan.CanonicalRu :=
  RootcountCPlan.canonicalRu_proof source_n60
theorem source_n18:Rootcount.Na :=
  Rootcount.NaProof.na
theorem source_n49:(∀ m:ℕ,_root_.tau3 m≤ m.divisors.card^2) :=
  RootcountCPlan.tauCompare_proof
theorem source_n50:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ m.divisors.card^k≤(k^k)^(2^k)*m) :=
  RootcountCPlan.ordinaryDivisorPower_proof
theorem source_n51:(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m) :=
  RootcountCAssembly.tauPower_of source_n49 source_n50
theorem source_n15:Rootcount.Orthogonality :=
  Rootcount.orthogonality_proof
theorem source_n16:Rootcount.UnitInvariance :=
  Rootcount.unitInvariance_proof
theorem source_n17:Rootcount.TmBound :=
  Rootcount.tmBound425
theorem source_n14:Rootcount.K :=
  Rootcount.K_of_uses428 source_n15 source_n16 source_n17
theorem source_n53:RootcountCPlan.TotientRatio :=
  RootcountCPlan.totientRatio_proof
theorem source_n66:(Rootcount.K→ RootcountCPlan.TotientRatio→ RootcountCPlan.PointwiseK) :=
  RootcountJoins450.pointwiseFromK
theorem source_n64:RootcountCPlan.PointwiseK :=
  RootcountCAssembly.pointwise_of source_n14 source_n53 source_n66
theorem source_n62:RootcountCPlan.CRTReduction :=
  CRT440.main
theorem source_n63:RootcountCPlan.GcdBounds :=
  RootcountCPlan.gcdBounds_proof
theorem source_n68:(RootcountCPlan.PointwiseK→(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)→ RootcountCPlan.CRTReduction→ RootcountCPlan.GcdBounds→ RootcountCPlan.FullRuBounds) :=
  RootcountJoins450.allFromInputs
theorem source_n67:RootcountCPlan.FullRuBounds :=
  RootcountCAssembly.fullRu_of source_n64 source_n51 source_n62 source_n63 source_n68
theorem source_n54:RootcountCPlan.DFTBoxIdentity :=
  RootcountCPlan.dftBoxIdentity445
theorem source_n56:RootcountCPlan.IntervalDFTBound :=
  RootcountCPlan.intervalDFTBound443
theorem source_n57:RootcountCPlan.HarmonicGCD :=
  RootcountCPlan.harmonicGCD443
theorem source_n59:(RootcountCPlan.DFTBoxIdentity→ RootcountCPlan.IntervalDFTBound→ RootcountCPlan.HarmonicGCD→ RootcountCPlan.WeightedCyclicCounting) :=
  RootcountJoins450.weightedFromGeneric
theorem source_n58:RootcountCPlan.WeightedCyclicCounting :=
  RootcountCAssembly.weighted_of source_n54 source_n56 source_n57 source_n59
theorem source_n69:RootcountCPlan.LogAbsorption :=
  RootcountCPlan.logAbsorption_proof
theorem source_n72:(RootcountCPlan.RuBridge→ RootcountCPlan.CanonicalRu→ Rootcount.Na→(∀ k:ℕ,0 < k→ ∀ m:ℕ,m≠ 0→ _root_.tau3 m^ k≤((2*k)^(2*k))^(2^(2*k))*m)→ RootcountCPlan.FullRuBounds→ RootcountCPlan.WeightedCyclicCounting→ RootcountCPlan.LogAbsorption→ RootcountCPlan.FiberEstimate) :=
  RootcountFiber441.directFiberFromCounting
theorem source_n71:RootcountCPlan.FiberEstimate :=
  RootcountCAssembly.fiber_of source_n60 source_n61 source_n18 source_n51 source_n67 source_n58 source_n69 source_n72
theorem source_n74:(∀ A B C:ℝ,2≤ A→ A≤ B→0≤ C→ ∀ S:ℕ,∀ T:Finset ℕ,(∀ u∈ T,A≤(u:ℝ)∧(u:ℝ)≤16*A)→(∑ u∈ T,C*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)≤300*C*B*A^(99/100:ℝ)*(S:ℝ)^2) :=
  RootcountCPlan.sumFiberErrors_proof
theorem source_n19:Rootcount.Nb :=
  Rootcount.nb_main
theorem source_n76:((∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)→(∀ D:RootcountCPlan.Data,Nat.card (RootcountCPlan.roots D)= ∑ u∈ RootcountCPlan.uRange D,Nat.card (RootcountCPlan.fiber D.B u D.S D.g0 D.I2 D.I3))→ RootcountCPlan.FiberEstimate→(∀ A B C:ℝ,2≤ A→ A≤ B→0≤ C→ ∀ S:ℕ,∀ T:Finset ℕ,(∀ u∈ T,A≤(u:ℝ)∧(u:ℝ)≤16*A)→(∑ u∈ T,C*(B/(u:ℝ)+1)*(u:ℝ)^(99/100:ℝ)*(S:ℝ)^2)≤300*C*B*A^(99/100:ℝ)*(S:ℝ)^2)→ Rootcount.Nb→ Rootcount.SLCard→ RootcountCPlan.OrderedC) :=
  RootcountCPlan.orderedAssembly_proof
theorem source_n75:RootcountCPlan.OrderedC :=
  RootcountCAssembly.ordered_of source_n70 source_n73 source_n71 source_n74 source_n19 source_n20 source_n76
theorem source_n81:((∀ A B:ℝ,0 < A→0 < B→ ∀ S:ℕ,∀ g0:RootcountCPlan.SL S,∀ I1 I2 I3:Set ℝ,I1 ⊆ Set.Icc 1 16→ I2 ⊆ Set.Icc 1 16→(_root_.RootSet A B S g0 I1 I2 I3).Finite)→(∀ q:RootcountCPlan.Quad,q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ→ RootcountCPlan.swapTuple q∈ _root_.RootSet 1 1 1 1 Set.univ Set.univ Set.univ∧ RootcountCPlan.swapTuple (RootcountCPlan.swapTuple q)= q∧1≤ q.2.2.2∧ q.2.2.2≤ q.2.2.1∧((q.2.2.1-q.2.2.2:ℤ):ℝ)/(q.2.2.1:ℝ)= 1-(q.2.1:ℝ)/(q.1:ℝ)-1/((q.1:ℝ)*(q.2.2.1:ℝ)))→(∀ S:ℕ,∃ e:RootcountCPlan.SL S ≃ RootcountCPlan.SL S,(∀ g:RootcountCPlan.SL S,RootcountCPlan.SwappedClass g (e g))∧ Function.Involutive e)→(∀ a b δ:ℝ,0≤ δ→ ∀ J:Set ℝ,RootcountCPlan.Interval a b J→ RootcountCPlan.Interval (RootcountCPlan.innerLeft a b δ) (RootcountCPlan.innerRight a b δ) (RootcountCPlan.inner a b δ)∧ RootcountCPlan.Interval (RootcountCPlan.outerLeft a b δ) (RootcountCPlan.outerRight a b δ) (RootcountCPlan.outer a b δ)∧ |(RootcountCPlan.innerRight a b δ-RootcountCPlan.innerLeft a b δ)-(b-a)| ≤ δ∧ |(RootcountCPlan.outerRight a b δ-RootcountCPlan.outerLeft a b δ)-(b-a)| ≤ δ)→(∀ D:RootcountCPlan.Data,∀ g1:RootcountCPlan.SL D.S,RootcountCPlan.SwappedClass D.g0 g1→ RootcountCPlan.swapTuple '' _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.inner D.a3 D.b3 (1/(D.A*D.B))) ⊆ RootcountCPlan.roots D∧ RootcountCPlan.swapTuple '' RootcountCPlan.roots D ⊆ _root_.RootSet D.B D.A D.S g1 D.I2 D.I1 (RootcountCPlan.outer D.a3 D.b3 (1/(D.A*D.B))))→ RootcountCPlan.OrderedC→ Rootcount.C) :=
  RootcountCPlan.fullAssembly_proof457
theorem source_n21:Rootcount.C :=
  RootcountCAssembly.root_of source_n70 source_n77 source_n78 source_n79 source_n80 source_n75 source_n81
theorem target:Rootcount.C:=source_n21
end RootcountCopies507
end
section
namespace Tau2Stmt
def Tau2:Prop :=
  ∀ T:ℝ,1≤ T →
    ∑ n∈ Finset.Icc 1 ⌊T⌋₊,((n.divisors.card:ℕ):ℝ)^2≤ T*(1+ Real.log T)^3
end Tau2Stmt
end
section
open Finset
namespace Tau2Proof
theorem count_step (N:ℕ) :
    ∑ n∈ Icc 1 N,(n.divisors.card)^2 =
      ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,N / Nat.lcm d e:=by
  have h1:∀ n∈ Icc 1 N,(n.divisors.card)^2 =
      ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,(if d∣ n∧ e∣ n then 1 else 0):=by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hdiv:n.divisors= (Icc 1 N).filter (· ∣ n):=by
      ext d
      simp only [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
      constructor
      · rintro ⟨hd,-⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),(Nat.le_of_dvd (by omega) hd).trans hn.2⟩,hd⟩
      · rintro ⟨-,hd⟩
        exact ⟨hd,by omega⟩
    rw [hdiv,sq,Finset.card_eq_sum_ones,Finset.sum_mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_filter]
    by_cases hd:d∣ n
    · simp only [hd,ite_true,true_and,mul_one]
    · simp [hd]
  rw [Finset.sum_congr rfl h1,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.card_filter]
  have hI:Icc 1 N= Ioc 0 N:=by
    ext x; simp only [Finset.mem_Icc,Finset.mem_Ioc]; omega
  rw [hI,← Nat.Ioc_filter_dvd_card_eq_div N (Nat.lcm d e)]
  congr 1
  apply Finset.filter_congr
  intro x _
  exact Nat.lcm_dvd_iff.symm
set_option maxHeartbeats 2200000 in
theorem lcm_sum_le (N:ℕ) :
    ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,(1:ℝ) / (Nat.lcm d e:ℝ)≤((harmonic N:ℚ):ℝ)^3:=by
  have hH:((harmonic N:ℚ):ℝ)= ∑ i∈ Icc 1 N,(1:ℝ) / (i:ℝ):=by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  set g:ℕ × ℕ × ℕ→ ℝ:=fun x => (1:ℝ) / ((x.1:ℝ)*(x.2.1:ℝ)*(x.2.2:ℝ)) with hg
  have hcube:((harmonic N:ℚ):ℝ)^3= ∑ x∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N),g x:=by
    rw [hH,Finset.sum_product,pow_three,Finset.sum_mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_product,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [hg]
    ring
  set φ:ℕ × ℕ→ ℕ × ℕ × ℕ:=fun p => (Nat.gcd p.1 p.2,p.1 / Nat.gcd p.1 p.2,p.2 / Nat.gcd p.1 p.2)
    with hφ
  have hinj:Set.InjOn φ ↑(Icc 1 N ×ˢ Icc 1 N):=by
    rintro ⟨d,e⟩ _ ⟨d',e'⟩ _ h
    simp only [hφ,Prod.mk.injEq] at h
    obtain ⟨hg1,hd,he⟩:=h
    have h1:d= d':=by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left d e),← Nat.div_mul_cancel (Nat.gcd_dvd_left d' e'),
        hd,hg1]
    have h2:e= e':=by
      rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right d e),← Nat.div_mul_cancel (Nat.gcd_dvd_right d' e'),
        he,hg1]
    rw [h1,h2]
  have hval:∀ p∈ Icc 1 N ×ˢ Icc 1 N,(1:ℝ) / (Nat.lcm p.1 p.2:ℝ)= g (φ p):=by
    rintro ⟨d,e⟩ hp
    simp only [Finset.mem_product,Finset.mem_Icc] at hp
    have hgpos:0 < Nat.gcd d e:=Nat.gcd_pos_of_pos_left e (by omega)
    have hlcm:Nat.lcm d e= Nat.gcd d e*(d / Nat.gcd d e)*(e / Nat.gcd d e):=by
      have hm:=Nat.gcd_mul_lcm d e
      have hd:d= Nat.gcd d e*(d / Nat.gcd d e):=(Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
      have he:e= Nat.gcd d e*(e / Nat.gcd d e):=(Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
      apply Nat.eq_of_mul_eq_mul_left hgpos
      calc Nat.gcd d e* Nat.lcm d e= d* e:=hm
        _= (Nat.gcd d e*(d / Nat.gcd d e))*(Nat.gcd d e*(e / Nat.gcd d e)):=by
          rw [← hd,← he]
        _= Nat.gcd d e*(Nat.gcd d e*(d / Nat.gcd d e)*(e / Nat.gcd d e)):=by ring
    simp only [hg,hφ]
    rw [hlcm]
    push_cast
    ring
  have hsub:(Icc 1 N ×ˢ Icc 1 N).image φ ⊆ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N):=by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨d,e⟩,hp,rfl⟩:=hx
    simp only [Finset.mem_product,Finset.mem_Icc] at hp
    have hgpos:0 < Nat.gcd d e:=Nat.gcd_pos_of_pos_left e (by omega)
    have hgd:Nat.gcd d e≤ d:=Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)
    have hge:Nat.gcd d e≤ e:=Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)
    simp only [hφ,Finset.mem_product,Finset.mem_Icc]
    refine ⟨⟨hgpos,by omega⟩,⟨Nat.div_pos hgd hgpos,(Nat.div_le_self _ _).trans hp.1.2⟩,
      ⟨Nat.div_pos hge hgpos,(Nat.div_le_self _ _).trans hp.2.2⟩⟩
  have hnonneg:∀ x∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N),x ∉ (Icc 1 N ×ˢ Icc 1 N).image φ→0≤ g x:=by
    intro x _ _
    simp only [hg]
    positivity
  rw [← Finset.sum_product' (f:=fun d e => (1:ℝ) / (Nat.lcm d e:ℝ))]
  calc ∑ p∈ Icc 1 N ×ˢ Icc 1 N,(1:ℝ) / (Nat.lcm p.1 p.2:ℝ)
      = ∑ p∈ Icc 1 N ×ˢ Icc 1 N,g (φ p):=Finset.sum_congr rfl hval
    _= ∑ x∈(Icc 1 N ×ˢ Icc 1 N).image φ,g x:=(Finset.sum_image hinj).symm
    _≤ ∑ x∈ Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N),g x:=Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
    _= ((harmonic N:ℚ):ℝ)^3:=hcube.symm
theorem tau2 (T:ℝ) (hT:1≤ T) :
    ∑ n∈ Icc 1 ⌊T⌋₊,((n.divisors.card:ℝ))^2≤ T*(1+ Real.log T)^3:=by
  set N:=⌊T⌋₊ with hN
  have hN1:1≤ N:=Nat.one_le_floor_iff T |>.mpr hT
  have hNT:(N:ℝ)≤ T:=Nat.floor_le (by linarith)
  have hc:∑ n∈ Icc 1 N,((n.divisors.card:ℝ))^2 =
      ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,((N / Nat.lcm d e:ℕ):ℝ):=by
    have:=congrArg (Nat.cast:ℕ→ ℝ) (count_step N)
    push_cast at this
    exact this
  have hHnn:(0:ℝ)≤((harmonic N:ℚ):ℝ):=by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hHle:((harmonic N:ℚ):ℝ)≤1+ Real.log T:=by
    calc ((harmonic N:ℚ):ℝ)≤1+ Real.log N:=harmonic_le_one_add_log N
      _≤1+ Real.log T:=by
        gcongr
  rw [hc]
  calc ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,((N / Nat.lcm d e:ℕ):ℝ)
      ≤ ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,T*((1:ℝ) / (Nat.lcm d e:ℝ)):=by
        apply Finset.sum_le_sum; intro d _; apply Finset.sum_le_sum; intro e _
        calc ((N / Nat.lcm d e:ℕ):ℝ)≤(N:ℝ) / (Nat.lcm d e:ℝ):=Nat.cast_div_le
          _≤ T / (Nat.lcm d e:ℝ):=by gcongr
          _= T*((1:ℝ) / (Nat.lcm d e:ℝ)):=by ring
    _= T* ∑ d∈ Icc 1 N,∑ e∈ Icc 1 N,(1:ℝ) / (Nat.lcm d e:ℝ):=by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    _≤ T*((harmonic N:ℚ):ℝ)^3:=by
        gcongr
        exact lcm_sum_le N
    _≤ T*(1+ Real.log T)^3:=by
        gcongr
theorem main:Tau2Stmt.Tau2:=fun T hT => by
  have h:=tau2 T hT
  simpa using h
end Tau2Proof
end
section
namespace Reg
open Matrix
structure Setup where
  K:ℕ
  J:ℕ
  S:Type
  [fS:Fintype S]
  [dS:DecidableEq S]
  band:S→ Fin K
  L:S→ Type
  [fL:∀ p,Fintype (L p)]
  [dL:∀ p,DecidableEq (L p)]
  [neL:∀ p,Nonempty (L p)]
  Pos:Type
  [fPos:Fintype Pos]
  [dPos:DecidableEq Pos]
  root:Pos
  line:Pos→(p:S)→ L p
  V:Fin K→ ℝ
instance (D:Setup):Fintype D.S:=D.fS
instance (D:Setup):DecidableEq D.S:=D.dS
instance (D:Setup) (p:D.S):Fintype (D.L p):=D.fL p
instance (D:Setup) (p:D.S):DecidableEq (D.L p):=D.dL p
instance (D:Setup) (p:D.S):Nonempty (D.L p):=D.neL p
instance (D:Setup):Fintype D.Pos:=D.fPos
instance (D:Setup):DecidableEq D.Pos:=D.dPos
variable (D:Setup)
def IsG (G:Finset D.S):Prop :=
  ∀ i:Fin D.K,(G.filter (fun p => D.band p= i)).card= D.J+1
instance (G:Finset D.S):Decidable (IsG D G):=by unfold IsG; infer_instance
noncomputable def goodLists (U:Setup) := Finset.univ.filter (IsG U)
theorem sameFilt {α : Type} (s : Finset α) (p q : α → Prop) (d : DecidablePred p) (e : DecidablePred q) (h : ∀ x, p x ↔ q x) : @Finset.filter α p d s = @Finset.filter α q e s := by
  ext a; simp only [Finset.mem_filter, h a]
abbrev State:Type:={x:D.Pos × Finset D.S // IsG D x.2}
def pos {D:Setup} (s:State D):D.Pos:=s.1.1
def grp {D:Setup} (s:State D):Finset D.S:=s.1.2
def n (p:D.S):ℕ:=Fintype.card (D.L p)
abbrev Omega:Type:=(p:D.S)→ D.L p
def PiOm (ω:Omega D):Matrix (State D) (State D) ℂ :=
  diagonal (fun s => if ∀ p∈ grp s,ω p= D.line (pos s) p then 1 else 0)
noncomputable def C:ℝ :=
  ∏ i:Fin D.K,Real.sqrt ((D.V i^(D.J+1))⁻¹*((D.J+1).factorial:ℝ))
def Aom (AAA:Matrix (State D) (State D) ℂ) (ω:Omega D):Matrix (State D) (State D) ℂ :=
  PiOm D ω* AAA* PiOm D ω
def Joined (s t:State D):Prop :=
  ∀ i:Fin D.K,((grp s ∩ grp t).filter (fun p => D.band p= i)).card= D.J
noncomputable def normSq {ι:Type} [Fintype ι] (v:ι→ ℂ):ℝ:=∑ i,‖v i‖ ^2
end Reg
end
section
namespace Count
abbrev Vec:Type:=ℤ × ℤ
def e1:Vec:=(1,0)
def det (z w:Vec):ℤ:=z.1* w.2 - z.2* w.1
def Primitive (z:Vec):Prop:=Int.gcd z.1 z.2= 1
noncomputable def tau (rho:ℝ) (z:Vec):ℝ :=
  (z.1:ℝ) - rho*(z.2:ℝ)
structure PositionSet (rho:ℝ) where
  points:Finset Vec
  primitive:∀ z∈ points,Primitive z
  root_mem:e1∈ points
  ratio_bounds:∀ z∈ points,∀ z'∈ points,
    (1:ℝ) / 16≤ tau rho z' / tau rho z ∧
      tau rho z' / tau rho z≤16
abbrev PositionSet.Pos {rho:ℝ} (P:PositionSet rho):Type :=
  {z:Vec // z∈ P.points}
structure CompanionChoice {rho:ℝ} (P:PositionSet rho) where
  w:P.Pos→ Vec
  det_one:∀ z:P.Pos,det z.val (w z)= 1
def w_z {rho:ℝ} {P:PositionSet rho}
    (W:CompanionChoice P) (z:P.Pos):Vec:=W.w z
noncomputable def r (rho:ℝ) (z w:Vec):ℝ :=
  tau rho w / tau rho z
noncomputable def r_z {rho:ℝ} {P:PositionSet rho}
    (W:CompanionChoice P) (z:P.Pos):ℝ :=
  r rho z.val (w_z W z)
end Count
end
section
namespace Dirty
open Reg Matrix
variable (D:Setup)
open Classical in
noncomputable def AAAof (good:State D→ Prop) (κ:State D→ State D→ ℂ) :
    Matrix (State D) (State D) ℂ:=fun s t =>
  if Joined D s t∧ good s∧ good t then
    ((∏ i:Fin D.K,(D.V i*((D.J:ℝ)+1))⁻¹:ℝ):ℂ)* κ s t
  else 0
end Dirty
end
section
namespace Dirty
open Reg Count
structure Data where
  K:ℕ
  J:ℕ
  band:Fin K→ Finset ℕ
  w:Fin K→ ℝ
  ρ:ℝ
  Zz:PositionSet ρ
  W:CompanionChoice Zz
variable (X:Data)
def P (i:Fin X.K):Finset ℕ:=(X.band i).filter Nat.Prime
abbrev Site:Type:=(i:Fin X.K) × {p:ℕ // p∈ P X i}
def val {X:Data} (q:Site X):ℕ:=q.2.1
def lineP (p:ℕ) (z:Vec):Option (ZMod p) :=
  if ((z.2:ℤ):ZMod p)= 0 then none else some ((z.1:ZMod p)*(z.2:ZMod p)⁻¹)
noncomputable def Vb (i:Fin X.K):ℝ:=∑ p∈ P X i,(1:ℝ) / p
noncomputable abbrev setup:Setup where
  K:=X.K
  J:=X.J
  S:=Site X
  band:=fun q => q.1
  L:=fun q => Option (ZMod q.2.1)
  fL:=fun q => by
    haveI:NeZero q.2.1:=⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
    infer_instance
  Pos:=X.Zz.Pos
  root:=⟨e1,X.Zz.root_mem⟩
  line:=fun z q => lineP q.2.1 z.1
  V:=Vb X
noncomputable def Dprod (s t:State (setup X)):ℕ:=∏ q∈ grp s ∩ grp t,val (X:=X) q
noncomputable def aprod (s t:State (setup X)):ℕ:=∏ q∈ grp t \ grp s,val (X:=X) q
noncomputable def bprod (s t:State (setup X)):ℕ:=∏ q∈ grp s \ grp t,val (X:=X) q
structure Kern where
  Y:ℝ
  d0:ℝ
  η:ℝ→ ℝ
  ψ1:ℝ→ ℝ
  cmp:ℤ→ ℂ
noncomputable def env (k:Kern) (z z':Vec) (Dd a b:ℕ):ℝ :=
  if (Dd:ℤ)∣ det z z' then
    k.d0 / Dd*(if k.d0≤ Dd∧(Dd:ℝ) < 2* k.d0 then 1 else 0) *
      k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y)* k.ψ1 (((det z z' / Dd:ℤ):ℝ) / k.Y)
  else 0
noncomputable def Psi (k:Kern) (z z':Vec) (Dd a b:ℕ):ℂ :=
  (env k z z' Dd a b:ℂ) *
    ((if det z z' / Dd= (b:ℤ) - a then 1 else 0) - k.cmp (det z z' / Dd - b+ a))
noncomputable def kPsi (k:Kern) (s t:State (setup X)):ℂ :=
  Psi k (pos s).1 (pos t).1 (Dprod X s t) (aprod X s t) (bprod X s t)
noncomputable def dZ (x:ℝ):ℝ:=|x - round x|
def M1 (L A0 Y:ℝ):Set ℝ :=
  {θ | 0≤ θ∧ θ < 1∧ ∃ kk:ℕ,∃ h:ℤ,1≤ kk∧(kk:ℝ)≤ L^ A0∧ Int.gcd h kk= 1 ∧
    dZ (θ - h / kk)≤2* L^ A0 / Y}
noncomputable def cmpM1 (L A0 Y:ℝ) (n:ℤ):ℂ :=
  ∫ θ in M1 L A0 Y,Complex.exp (2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ))
def IsOmission (G:Finset (Site X)) (Dd:ℕ):Prop :=
  ∃ o:Fin X.K→ Site X,(∀ i,o i∈ G∧(o i).1= i) ∧
    Dd= ∏ q∈ G \ Finset.univ.image o,val (X:=X) q
noncomputable def rz (s:State (setup X)):ℝ:=r_z X.W (pos s)
def Test1 (k:Kern) (s:State (setup X)):Prop :=
  ∀ Dd:ℕ,IsOmission X (grp s) Dd→ k.d0≤ Dd→(Dd:ℝ) < 2* k.d0 →
    ∀ ℓ:ℕ,1≤ ℓ→(ℓ:ℝ)≤ k.Y^(0.2:ℝ) →
      k.Y^(-0.7:ℝ) < dZ ((ℓ:ℝ)* Dd* rz X s)
def TfTuples (I:Finset (Fin X.K)):Finset (Fin X.K→ ℕ) :=
  Fintype.piFinset (fun i => if i∈ I then ({1}:Finset ℕ) else P X i)
def ZTuples (I:Finset (Fin X.K)) (istar:Fin X.K):Finset (Fin X.K→ ℕ) :=
  Fintype.piFinset (fun i => if i∈ I∧ i≠ istar then P X i else ({1}:Finset ℕ))
def Test2 (s:State (setup X)):Prop :=
  ∀ (I:Finset (Fin X.K)) (hI:I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x∈ E,∏ i∈ Finset.univ.filter (fun i => i ∉ I),((x i:ℝ)* Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x∈ TfTuples X I,x ∉ E →
        ∀ Dd Dd':ℕ,IsOmission X (grp s) Dd→ IsOmission X (grp s) Dd' →
        ∀ y∈ ZTuples X I (I.max' hI),∀ y'∈ ZTuples X I (I.max' hI),
          Dd* ∏ i,y i≠ Dd'* ∏ i,y' i →
            100* Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd* ∏ i,y i:ℕ):ℤ) - ((Dd'* ∏ i,y' i:ℕ):ℤ):ℝ) *
                (∏ i,x i:ℕ)* rz X s)
def Good (k:Kern) (s:State (setup X)):Prop:=Test1 X k s∧ Test2 X s
end Dirty
end
section
namespace Engine
open Reg Count Dirty Matrix
def Cnu (ν:ℤ) (z:Vec):Prop:=Primitive z∧ Int.gcd z.1 ν= 1
def M1nu (L A0 Y:ℝ) (ν:ℤ):Set ℝ :=
  {θ | 0≤ θ∧ θ < 1∧ Int.fract (-(ν:ℝ)* θ)∈ M1 L A0 Y}
noncomputable def cmpNu (L A0 Y:ℝ) (ν n:ℤ):ℂ :=
  ∫ θ in M1nu L A0 Y ν,Complex.exp (2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ))
noncomputable def envNu (k:Kern) (ν:ℤ) (z z':Vec) (Dd a b:ℕ):ℝ :=
  if (Dd:ℤ)∣ det z z' then
    k.d0 / Dd*(if k.d0≤ Dd∧(Dd:ℝ) < 2* k.d0 then 1 else 0) *
      k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y) *
        k.ψ1 (-((((det z z' / Dd:ℤ):ℝ) / k.Y) / (ν:ℝ)))
  else 0
noncomputable def PsiRawNu (k:Kern) (ν:ℤ) (z z':Vec) (Dd a b:ℕ):ℂ :=
  (envNu k ν z z' Dd a b:ℂ)*(if det z z' / Dd= ν*((a:ℤ) - b) then 1 else 0)
noncomputable def PsiCompNu (k:Kern) (L A0:ℝ) (ν:ℤ) (z z':Vec) (Dd a b:ℕ):ℂ :=
  (envNu k ν z z' Dd a b:ℂ)* cmpNu L A0 k.Y ν (det z z' / Dd - ν*((a:ℤ) - b))
noncomputable def uomG (D:Setup) (ω:Omega D) (G:Finset D.S):State D→ ℂ :=
  ∑ s:State D,if pos s= D.root∧ grp s= G then (C D:ℂ) • (PiOm D ω *ᵥ Pi.single s 1) else 0
noncomputable def momentG (D:Setup) (AAA:Matrix (State D) (State D) ℂ) (R:ℕ)
    (G:Finset D.S):ℂ :=
  (Fintype.card (Omega D):ℂ)⁻¹ *
    ∑ ω:Omega D,star (uomG D ω G) ⬝ᵥ ((Aom D AAA ω*(Aom D AAA ω)ᴴ)^ R *ᵥ uomG D ω G)
def Test1r (X:Data) (k:Kern) (G:Finset (Site X)) (r:ℝ):Prop :=
  ∀ Dd:ℕ,IsOmission X G Dd→ k.d0≤ Dd→(Dd:ℝ) < 2* k.d0 →
    ∀ ℓ:ℕ,1≤ ℓ→(ℓ:ℝ)≤ k.Y^(0.2:ℝ) →
      k.Y^(-0.7:ℝ) < dZ ((ℓ:ℝ)* Dd* r)
def Test2r (X:Data) (G:Finset (Site X)) (r:ℝ):Prop :=
  ∀ (I:Finset (Fin X.K)) (hI:I.Nonempty),
    ∃ E ⊆ TfTuples X I,
      (∑ x∈ E,∏ i∈ Finset.univ.filter (fun i => i ∉ I),((x i:ℝ)* Vb X i)⁻¹)
          ≤ Real.exp (-(X.w (I.max' hI)) / 4) ∧
      ∀ x∈ TfTuples X I,x ∉ E →
        ∀ Dd Dd':ℕ,IsOmission X G Dd→ IsOmission X G Dd' →
        ∀ y∈ ZTuples X I (I.max' hI),∀ y'∈ ZTuples X I (I.max' hI),
          Dd* ∏ i,y i≠ Dd'* ∏ i,y' i →
            100* Real.exp (-(X.w (I.max' hI))) ≤
              dZ ((((Dd* ∏ i,y i:ℕ):ℤ) - ((Dd'* ∏ i,y' i:ℕ):ℤ):ℝ) *
                (∏ i,x i:ℕ)* r)
end Engine
end
section
namespace EngineRoot
open Reg Count Dirty Engine Matrix
open Classical in
noncomputable def boxPts (A B:ℝ):Finset Vec :=
  ((Finset.Icc ⌈A⌉ ⌊16* A⌋) ×ˢ (Finset.Icc ⌈B⌉ ⌊2* B⌋)).filter Primitive
abbrev AState (X:Data) (A B:ℝ):Type :=
  {x:{P:Vec // P∈ boxPts A B} × Finset (Site X) //
    IsG (setup X) x.2∧ ∀ q∈ x.2,((val q:ℕ):ℤ)∣ x.1.1.1}
open Classical in
noncomputable instance instFintypeAState (X:Data) (A B:ℝ):Fintype (AState X A B) :=
  Subtype.fintype _
def posA {X:Data} {A B:ℝ} (x:AState X A B):Vec:=x.1.1.1
def grpA {X:Data} {A B:ℝ} (x:AState X A B):Finset (Site X):=x.1.2
def JoinedG (X:Data) (G G':Finset (Site X)):Prop :=
  ∀ i:Fin X.K,((G ∩ G').filter (fun q => q.1= i)).card= X.J
noncomputable def DprodG (X:Data) (G G':Finset (Site X)):ℕ:=∏ q∈ G ∩ G',val (X:=X) q
noncomputable def aprodG (X:Data) (G G':Finset (Site X)):ℕ:=∏ q∈ G' \ G,val (X:=X) q
noncomputable def bprodG (X:Data) (G G':Finset (Site X)):ℕ:=∏ q∈ G \ G',val (X:=X) q
def GoodA (X:Data) (k:Kern) (ν:ℤ) (P:Vec) (G:Finset (Site X)):Prop :=
  ∃ cP dP:ℤ,P.1* dP - P.2* cP= 1 ∧
    Test1r X k G (-(ν:ℝ)* cP / P.1)∧ Test2r X G (-(ν:ℝ)* cP / P.1)
noncomputable def edgeC (X:Data):ℝ:=∏ i:Fin X.K,(Vb X i*((X.J:ℝ)+1))⁻¹
open Classical in
noncomputable def kNuRaw (X:Data) (k:Kern) (ν:ℤ) (A B:ℝ) (x y:AState X A B):ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X:ℂ)* PsiRawNu k ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0
open Classical in
noncomputable def kNuComp (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (A B:ℝ) (x y:AState X A B):ℂ :=
  if JoinedG X (grpA x) (grpA y) then
    (edgeC X:ℂ)* PsiCompNu k L A0 ν (posA x) (posA y) (DprodG X (grpA x) (grpA y))
      (aprodG X (grpA x) (grpA y)) (bprodG X (grpA x) (grpA y))
  else 0
noncomputable def KK (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (A B:ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y => kNuRaw X k ν A B x y - kNuComp X k L A0 ν A B x y
open Classical in
noncomputable def badPair (X:Data) (k:Kern) (ν:ℤ) (A B:ℝ) (x y:AState X A B):ℝ :=
  if GoodA X k ν (posA x) (grpA x)∧ GoodA X k ν (posA y) (grpA y) then 0 else 1
open Classical in
noncomputable def AAnu (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (A B:ℝ) :
    Matrix (AState X A B) (AState X A B) ℂ :=
  fun x y =>
    if GoodA X k ν (posA x) (grpA x)∧ GoodA X k ν (posA y) (grpA y) then KK X k L A0 ν A B x y else 0
noncomputable def momentA (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (A B:ℝ) (R:ℕ):ℂ :=
  ((C (setup X)^2:ℝ):ℂ) *
    ∑ x:AState X A B,((AAnu X k L A0 ν A B*(AAnu X k L A0 ν A B)ᴴ)^ R) x x
noncomputable def edgeMass (X:Data) (k:Kern) (ν:ℤ) (A B:ℝ)
    (κ:AState X A B→ AState X A B→ ℂ):ℝ :=
  C (setup X)^2* ∑ x:AState X A B,∑ y:AState X A B,‖κ x y‖ * badPair X k ν A B x y
noncomputable def gEr (ν:ℤ) (A B s t0 r:ℝ) (z:Vec):ℝ × ℝ :=
  (A* s* tau ((ν:ℝ)* r) z,B* t0* tau ((ν:ℝ)* r) z - (ν:ℝ)*(z.2:ℝ) / (A* s))
open Classical in
noncomputable def Zset (ν:ℤ) (A B T s t0 r:ℝ):Finset Vec :=
  ((Finset.Icc (-⌊T⌋) ⌊T⌋) ×ˢ (Finset.Icc (-⌊T⌋) ⌊T⌋)).filter (fun z =>
    Cnu ν z∧ A≤(gEr ν A B s t0 r z).1∧(gEr ν A B s t0 r z).1≤16* A ∧
      B≤(gEr ν A B s t0 r z).2∧(gEr ν A B s t0 r z).2≤2* B)
def IsRootData (X:Data) (ν:ℤ) (A B T s t0 r:ℝ) (Xr:Data):Prop :=
  ∃ (Z:PositionSet ((ν:ℝ)* r)) (W:CompanionChoice Z),
    Z.points= Zset ν A B T s t0 r∧ Xr= ⟨X.K,X.J,X.band,X.w,(ν:ℝ)* r,Z,W⟩
noncomputable def sumG (X:Data) (k:Kern) (R:ℕ):ℝ :=
  ∑ G∈ Finset.univ.filter (IsG (setup X)),
    (momentG (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) R G).re
def rootBox:Set (ℝ × ℝ × ℝ):=Set.Icc 1 16 ×ˢ Set.Icc 1 2 ×ˢ Set.Ico 0 1
end EngineRoot
end
section
namespace Engine
noncomputable def BFirst (K0:ℕ) (hK0:1≤ K0) (X:Dirty.Data)
    (hX:X.K= K0):ℝ :=
  Real.exp (X.w (Fin.cast hX.symm (⟨0,hK0⟩:Fin K0)))
def BHyp (K0:ℕ) (hK0:1≤ K0) (c κ Cflat cY L:ℝ)
    (X:Dirty.Data) (hX:X.K= K0) (k:Dirty.Kern):Prop :=
  (∀ i:Fin X.K,
    X.band i= (Finset.range (⌊Real.exp (c* X.w i)⌋₊ +1)).filter
      (fun p:ℕ => p.Prime∧ Real.exp (X.w i) < (p:ℝ))) ∧
  (∀ i j:Fin X.K,(i:ℕ)+1= (j:ℕ)→8* c* X.w i≤ X.w j) ∧
  (∀ i:Fin X.K,Cflat* Real.log L≤ X.w i) ∧
  (X.J:ℝ)≤ L^ κ ∧
  1≤ k.Y∧ BFirst K0 hK0 X hX≤ cY* k.Y
def BZeroPins:Prop :=
  (0:ℝ)⁻¹= 0 ∧
  (0:ℝ)^(-(1 / 3:ℝ))= 0 ∧
  Real.exp 0^(-(1 / 3:ℝ))= 1 ∧
  (0:ℝ)^(1:ℝ)= 0 ∧
  (⌊Real.exp (0:ℝ)⌋₊:ℕ)= 1 ∧
  (⌊(0:ℝ)^(1:ℝ)⌋₊:ℕ)= 0 ∧
  ENNReal.ofReal (-1:ℝ)= 0 ∧
  (∀ C:ℝ,ENNReal.ofReal (C*(0:ℝ)^(-(1 / 3:ℝ)))= 0) ∧
  (∀ (K0:ℕ) (hK0:1≤ K0) (X:Dirty.Data) (hX:X.K= K0),
    0 < BFirst K0 hK0 X hX ∧
    (X.w (Fin.cast hX.symm (⟨0,hK0⟩:Fin K0))= 0 →
      BFirst K0 hK0 X hX^(-(1 / 3:ℝ))= 1))
def B:Prop :=
  BZeroPins ∧
  ∀ (K0:ℕ) (hK0:1≤ K0) (c κ Cflat cY:ℝ),
    2≤ c→0 < κ→30* κ*(K0:ℝ)+1≤ Cflat→0 < cY →
    ∃ Cbad L0:ℝ,∀ L:ℝ,L0≤ L →
      ∀ (X:Dirty.Data) (hX:X.K= K0) (k:Dirty.Kern)
        (G:Finset (Dirty.Site X)),
        Reg.IsG (Dirty.setup X) G→ BHyp K0 hK0 c κ Cflat cY L X hX k →
        MeasureTheory.volume
          {r:ℝ | 0≤ r∧ r < 1∧ ¬ (Test1r X k G r∧ Test2r X G r)} ≤
          ENNReal.ofReal (Cbad* BFirst K0 hK0 X hX^(-(1 / 3:ℝ)))
end Engine
end
section
namespace EngineRoot
open Reg Count Dirty Engine
def RootHyp (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 Cflat cY cθ ηm L:ℝ) (ψ:ℝ→ ℝ)
    (X:Data) (hX:X.K= K0) (k:Kern):Prop :=
  BHyp K0 hK0 c κ Cflat cY L X hX k∧(∀ i:Fin X.K,c* X.w i≤ L^ θ) ∧
  Real.log k.Y≤ cθ* L^ θ∧ k.cmp= cmpM1 L A0 k.Y ∧
  (∀ x,|k.η x| ≤ ηm)∧(∀ x,(x < 1 ∨ 4 < x)→ k.η x= 0)∧ k.ψ1= ψ
def R:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0:ℝ) (ψ:ℝ→ ℝ),
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→1≤ A0→0 < Cflat→0 < cY→0 < cθ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0) →
    ∃ Cpos0:ℝ,∀ Cpos:ℝ,Cpos0≤ Cpos→ ∃ x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (A B:ℝ) (R:ℕ) (Xf:ℝ→ ℝ→ ℝ→ Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        1≤ R→(R:ℝ)≤ Real.log x^(θ+2* κ)+1 →
        x^(1 / 6:ℝ)≤ A→ x^(1 / 6:ℝ)≤ B →
        (∀ s t0 r:ℝ,1≤ s→ s≤16→1≤ t0→ t0≤2→0≤ r→ r < 1 →
          IsRootData X ν A B (Cpos* R* k.d0* k.Y) s t0 r (Xf s t0 r)) →
        MeasureTheory.IntegrableOn (fun p:ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k R) rootBox ∧
        ‖momentA X k (Real.log x) A0 ν A B R -
            ((A* B / (Real.pi^2 / 6) *
              ∫ p in rootBox,sumG (Xf p.1 p.2.1 p.2.2) k R:ℝ):ℂ)‖ ≤
          A* B* x^(-(1 / 4000:ℝ))
def E:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 Cflat cY cθ ηm ψm T0:ℝ) (ψ:ℝ→ ℝ),
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→1≤ A0→30* κ*(K0:ℝ)+1≤ Cflat →
    0 < cY→0 < cθ→(∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0) →
    ∃ Cedge x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (A B:ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        x^(1 / 6:ℝ)≤ A→ x^(1 / 6:ℝ)≤ B →
        edgeMass X k ν A B (kNuRaw X k ν A B) ≤
          Cedge*(A* B)*(Real.log x^(3* A0)* BFirst K0 hK0 X hX^(-(1 / 3:ℝ)) +
            x^(-(1 / 4000:ℝ))) ∧
        edgeMass X k ν A B (kNuComp X k (Real.log x) A0 ν A B) ≤
          Cedge*(A* B)*(Real.log x^(3* A0)* BFirst K0 hK0 X hX^(-(1 / 3:ℝ)) +
            x^(-(1 / 4000:ℝ)))
end EngineRoot
end
section
namespace EngineRoot
open Reg Count Dirty Engine MeasureTheory
def NoOmissionWindow461 (X:Data) (k:Kern):Prop :=
  ∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,
    IsOmission X G Dd→ ¬ (k.d0≤(Dd:ℝ)∧(Dd:ℝ) < 2* k.d0)
def EmptyWindow461:Prop :=
  ∀ (X:Data) (k:Kern) (ν:ℤ) (A B L A0:ℝ) (n:ℕ),
    NoOmissionWindow461 X k→1≤ n →
    momentA X k L A0 ν A B n= 0 ∧
    (∀ (T s t0 r:ℝ) (Xr:Data),IsRootData X ν A B T s t0 r Xr→ sumG Xr k n= 0) ∧
    (∀ (T:ℝ) (Xf:ℝ→ ℝ→ ℝ→ Data),
      (∀ s t0 r:ℝ,1≤ s→ s≤16→1≤ t0→ t0≤2→0≤ r→ r < 1 →
        IsRootData X ν A B T s t0 r (Xf s t0 r)) →
      IntegrableOn (fun p:ℝ × ℝ × ℝ => sumG (Xf p.1 p.2.1 p.2.2) k n) rootBox ∧
      (∫ p in rootBox,sumG (Xf p.1 p.2.1 p.2.2) k n)= 0)
end EngineRoot
end
section
namespace EngineRoot
open Reg Count Dirty Engine
def Z:Prop :=
  (∀ (ν:ℤ) (A B T s t0 r:ℝ),ν≠ 0→0 < A→0 < B→1≤ T→1≤ s→ s≤16→1≤ t0→ t0≤2 →
    0≤ r→ r < 1 →
    e1∈ Zset ν A B T s t0 r∧(∀ z∈ Zset ν A B T s t0 r,Primitive z) ∧
    (∀ z∈ Zset ν A B T s t0 r,∀ z'∈ Zset ν A B T s t0 r,
      (1:ℝ) / 16≤ tau ((ν:ℝ)* r) z' / tau ((ν:ℝ)* r) z ∧
        tau ((ν:ℝ)* r) z' / tau ((ν:ℝ)* r) z≤16) ∧
    ∀ X:Data,∃ Xr:Data,IsRootData X ν A B T s t0 r Xr) ∧
  (∀ (X:Data) (ν:ℤ) (A B T s t0 r:ℝ) (Xr Xr':Data) (k:Kern) (R:ℕ),
    IsRootData X ν A B T s t0 r Xr→ IsRootData X ν A B T s t0 r Xr'→ sumG Xr k R= sumG Xr' k R)
end EngineRoot
end
section
namespace EngineRoot
open Reg Count Dirty Engine
def A:Prop :=
  ∀ (K0:ℕ) (κ θ A0 E0 Cflat Cmain:ℝ),1≤ K0→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    ∃ L0:ℝ,∀ L:ℝ,L0≤ L→ ∀ (J R:ℕ) (f:ℝ),J= ⌊L^ κ⌋₊ → R= ⌈L^(θ+2* κ)⌉₊ →
      L^ Cflat≤ f →
      1≤ R∧(R:ℝ)≤ L^(1:ℝ)∧(R:ℝ)*(((J:ℝ)+1)^ K0)⁻¹≤1 ∧
      L^(4*(1:ℝ)* K0+1)≤ f ∧
      Cmain*(L^(θ - A0)+ Real.sqrt ((R:ℝ)*(((J:ℝ)+1)^ K0)⁻¹) +
        L^((1:ℝ)* K0+3* A0+1)* f^(-(1 / 20:ℝ)))≤ L^(-E0) ∧
      Real.exp L^(-(1 / 4000:ℝ))≤ L^(-(2*(R:ℝ)* E0))
end EngineRoot
end
section
namespace Engine
open Matrix
def H:Prop :=
  (∀ (ι:Type) [Fintype ι] [DecidableEq ι]
      (A:Matrix ι ι ℂ) (f h:ι→ ℂ) (R:ℕ),
    1≤ R →
    let B:=A* Aᴴ
    (star f ⬝ᵥ (B *ᵥ f)).re ≤
      Reg.normSq f^(1 - 1 / (R:ℝ)) *
        (star f ⬝ᵥ ((B^ R) *ᵥ f)).re^(1 / (R:ℝ)) ∧
    ‖star f ⬝ᵥ (A *ᵥ h)‖ ≤
      Real.sqrt (Reg.normSq h)* Reg.normSq f^((1 - 1 / (R:ℝ)) / 2) *
        (star f ⬝ᵥ ((B^ R) *ᵥ f)).re^(1 / (2*(R:ℝ))) ∧
    (∀ S:Finset ι,(∀ i:ι,i ∉ S→ f i= 0) →
      (star f ⬝ᵥ ((B^ R) *ᵥ f)).re ≤
        (∑ i∈ S,((B^ R) i i).re)* ∑ i∈ S,‖f i‖ ^2) ∧
    0≤ Reg.normSq f ∧
    0≤(star f ⬝ᵥ ((B^ R) *ᵥ f)).re ∧
    (Reg.normSq f= 0 →
      (star f ⬝ᵥ ((B^ R) *ᵥ f)).re= 0 ∧
      Reg.normSq f^(1 - 1 / (R:ℝ))= (if R= 1 then 1 else 0) ∧
      Reg.normSq f^((1 - 1 / (R:ℝ)) / 2)= (if R= 1 then 1 else 0)) ∧
    ((star f ⬝ᵥ ((B^ R) *ᵥ f)).re= 0 →
      (star f ⬝ᵥ ((B^ R) *ᵥ f)).re^(1 / (R:ℝ))= 0 ∧
      (star f ⬝ᵥ ((B^ R) *ᵥ f)).re^(1 / (2*(R:ℝ)))= 0)) ∧
  (1 - 1 / (1:ℝ)= 0) ∧
  ((1 - 1 / (1:ℝ)) / 2= 0) ∧
  ((0:ℝ)^(0:ℝ)= 1) ∧
  ((0:ℝ)^(1 / (1:ℝ))= 0) ∧
  ((0:ℝ)^(1 / (2*(1:ℝ)))= 0) ∧
  Reg.normSq (fun _:Fin 1 => (2:ℂ))= 4
end Engine
end
section
namespace EnginePair
open Reg Count Dirty Engine EngineRoot Matrix
noncomputable def pairStar (X:Data) {A B:ℝ} (M:Matrix (AState X A B) (AState X A B) ℂ)
    (f:AState X A B→ ℂ):ℂ :=
  ((C (setup X)^2:ℝ):ℂ)* ∑ x:AState X A B,f x*(starRingEnd ℂ) (∑ y:AState X A B,M x y* f y)
def MomentAR:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ →
    ∃ Cpos0:ℝ,∀ Cpos:ℝ,Cpos0≤ Cpos→ ∃ x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (A B:ℝ) (R:ℕ) (Xf:ℝ→ ℝ→ ℝ→ Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ → R= ⌈Real.log x^(θ+2* κ)⌉₊ →
        x^(1 / 6:ℝ)≤ A→ x^(1 / 6:ℝ)≤ B →
        (∀ s t0 r:ℝ,1≤ s→ s≤16→1≤ t0→ t0≤2→0≤ r→ r < 1 →
          IsRootData X ν A B (Cpos* R* k.d0* k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A* B*((MeasureTheory.volume rootBox).toReal / (Real.pi^2 / 6)+1) *
            Real.log x^(-(2*(R:ℝ)* E0))
def Inputs:Prop:=Engine.H∧ EngineRoot.Z∧ EngineRoot.EmptyWindow461∧ MomentAR
end EnginePair
end
section
namespace EnginePairPlan
open Reg Count Dirty Engine EngineRoot EnginePair Matrix
def RH:Prop :=
  ∀ (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 Cflat cY cθ ηm L:ℝ) (ψ:ℝ→ ℝ) (X:Data) (hX:X.K= K0)
    (k:Kern),
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k →
    (2≤ c→0 < Cflat→1 < L→ ∀ q q':Site X,val q= val q'→ q= q') ∧
    (∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,IsOmission X G Dd →
      1≤ Dd∧(Dd:ℝ)≤ Real.exp ((X.K:ℝ)*((X.J:ℝ)+1)* L^ θ))
end EnginePairPlan
end
section
namespace EngineEnd
open Reg Count Dirty Engine EngineRoot EnginePair
noncomputable def sig (σ:ℕ→ ℂ) (n:ℕ):ℂ:=∏ p∈ n.primeFactors,σ p
noncomputable def prodG (X:Data) (G:Finset (Site X)):ℕ:=∏ q∈ G,val (X:=X) q
noncomputable def fSig (X:Data) (A B:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (x:AState X A B):ℂ :=
  (starRingEnd ℂ) (sig σ (prodG X (grpA x)))* α ((posA x).1 / (prodG X (grpA x):ℤ)) *
    (starRingEnd ℂ) (β (posA x).2)
def kAt (k:Kern) (j:ℕ):Kern:=⟨k.Y,2^ j,k.η,k.ψ1,k.cmp⟩
noncomputable def opSum (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ)
    (n:ℕ):ℂ :=
  ∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹ *
    pairStar X (KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N) (fSig X (2^ j* k.Y* M) N σ α β)
abbrev Tup (X:Data):Type:=(i:Fin X.K)→ {p:ℕ // p∈ P X i}
def aval {X:Data} (a:Tup X):ℕ:=∏ i,(a i).1
noncomputable def wAB (X:Data) (a b:Tup X):ℝ :=
  ∏ i:Fin X.K,(Vb X i^ X.J)⁻¹*(X.J.factorial:ℝ) *
    ∑ S∈(((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,∏ p∈ S,(1:ℝ) / p
noncomputable def Hnu (k:Kern) (L A0:ℝ) (ν t:ℤ) (a b:ℕ):ℂ :=
  (k.ψ1 (-(((t:ℝ) / k.Y) / (ν:ℝ))):ℂ)* cmpNu L A0 k.Y ν (t - ν*((a:ℤ) - b))
noncomputable def Dterm (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (a b:ℕ) (m kk r s:ℤ):ℂ :=
  α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
    ((if (b:ℤ)* m* kk - a* r* s= ν*((a:ℤ) - b) then 1 else 0) -
      Hnu k L A0 ν ((b:ℤ)* m* kk - a* r* s) a b)
noncomputable def Dprim (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (M N:ℝ) (a b:ℕ):ℂ :=
  ((k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y):ℝ):ℂ) *
    ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
      ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        if Int.gcd m s= 1∧ Int.gcd r kk= 1 then Dterm k L A0 ν α β a b m kk r s else 0
noncomputable def pairSum (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ):ℂ :=
  ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
    ∑ a:Tup X,∑ b:Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b))*(wAB X a b:ℂ) *
          Dprim k L A0 ν α β M N (aval a) (aval b)
      else 0
def KBound:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ →
    ∃ Ck x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (A B S:ℝ) (f:AState X A B→ ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        x^(1 / 6:ℝ)≤ A→ x^(1 / 6:ℝ)≤ B→ A≤ x^(2:ℝ) →
        (∀ y,‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck*(A* B)* S^2*(Real.log x^(-E0) +
            (Real.log x^(3* A0)* BFirst K0 hK0 X hX^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))
def Inputs:Prop:=KBound∧ EnginePairPlan.RH
end EngineEnd
end
section
namespace EngineHead
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
def rawQ (ν:ℤ) (a b:ℕ) (m kk r s:ℤ):Prop :=
  ∃ h:ℤ,0 < h∧ m* kk+ ν= a* h∧ r* s+ ν= b* h
open Classical in
noncomputable def QXi (X:Data) (k:Kern) (ν:ℤ) (M N:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ):ℂ :=
  ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
    ∑ a:Tup X,∑ b:Tup X,
      sig ξ (aval a)*(starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y):ℝ):ℂ) *
        ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
          ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
            if rawQ ν (aval a) (aval b) m kk r s then
              α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) else 0
noncomputable def QMaj (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ):ℂ :=
  ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
    ∑ a:Tup X,∑ b:Tup X,
      sig ξ (aval a)*(starRingEnd ℂ) (sig ξ (aval b)) *
        ((k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y):ℝ):ℂ) *
        ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
          ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
            α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
              Hnu k L A0 ν ((aval b:ℤ)* m* kk - (aval a:ℤ)* r* s) (aval a) (aval b)
noncomputable def Dfull (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (M N:ℝ) (a b:ℕ):ℂ :=
  ((k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y):ℝ):ℂ) *
    ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
      ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        Dterm k L A0 ν α β a b m kk r s
noncomputable def copSum (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (τ:ℕ→ ℂ) (α β:ℤ→ ℂ):ℂ :=
  ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
    ∑ a:Tup X,∑ b:Tup X,
      if Nat.Coprime (aval a) (aval b) then
        sig τ (aval a)*(starRingEnd ℂ) (sig τ (aval b))* Dfull k L A0 ν α β M N (aval a) (aval b)
      else 0
open Classical in
noncomputable def gcdSum (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ):ℂ :=
  ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
    ∑ a:Tup X,∑ b:Tup X,
      if Nat.Coprime (aval a) (aval b) then 0 else
        sig ξ (aval a)*(starRingEnd ℂ) (sig ξ (aval b)) *
          ((k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y):ℝ):ℂ) *
          ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
            ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
              α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
                ((if rawQ ν (aval a) (aval b) m kk r s then 1 else 0) -
                  Hnu k L A0 ν ((aval b:ℤ)* m* kk - (aval a:ℤ)* r* s) (aval a) (aval b))
def WIn:Prop :=
  ∀ (X:Data) (a b:Tup X),
    0≤ wAB X a b∧ wAB X a b≤1 ∧
    1 - wAB X a b≤ ∑ i:Fin X.K,
      ((X.J:ℝ)*(1 / ((a i).1* Vb X i)+1 / ((b i).1* Vb X i)) +
        (X.J:ℝ)*((X.J:ℝ) - 1) / 2* ∑ p∈ P X i,(1 / ((p:ℝ)* Vb X i))^2)
def OBodyIn:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ →
    ∃ Ch x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (n:ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        0 < M→ x^(1 / 6:ℝ)≤ k.Y* M→ x^(1 / 6:ℝ)≤ N→2^ n* k.Y* M≤ x^(2:ℝ) →
        (∀ p:ℕ,‖σ p‖ = 1) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N∧ ∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        (∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,IsOmission X G Dd→ Dd < 2^ n) →
        ‖pairSum X k (Real.log x) A0 ν M N σ α β‖ ≤
          Ch*(n:ℝ)*(k.Y* M* N)*(Sa* Sb)^2*(Real.log x^(-E0) +
            (Real.log x^(3* A0)* BFirst K0 hK0 X hX^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))
def Inputs:Prop:=OBodyIn∧ WIn
end EngineHead
end
section
namespace EngineHead
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
def Split:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ),
    0 < M→0 < N→(|ν|:ℝ) < M* N →
    (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ))→(∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)) →
    QXi X k ν M N ξ α β - QMaj X k L A0 ν M N ξ α β =
      copSum X k L A0 ν M N ξ α β+ gcdSum X k L A0 ν M N ξ α β
def HBody:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ→0 < v0 →
    ∃ Ch x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        (∀ i:Fin X.K,v0≤ Vb X i) →
        x^(1 / 6:ℝ)≤ M→ x^(1 / 6:ℝ)≤ N→ M* N≤ x^(2:ℝ) →
        (∀ p:ℕ,‖ξ p‖ ≤1) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
          ∀ p:ℕ,p.Prime→(p:ℝ)≤ Real.exp (Real.log x^(1 - κ))→ ¬ (p:ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch*(k.Y* M* N)*(Sa* Sb)^2* Real.log x*(Real.log x^(-E0) +
            (Real.log x^(3* A0+3)* BFirst K0 hK0 X hX^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))
def H:Prop:=Inputs→ HBody
end EngineHead
end
section
namespace Split608
open Dirty EngineEnd EngineHead
lemma aval_pos {X:Data} (a:Tup X):0 < aval a:=by
  unfold aval
  apply Finset.prod_pos
  intro i _hi
  exact (Finset.mem_filter.mp (a i).property).2.pos
lemma raw_cross (ν:ℤ) (a b:ℕ) (m kk r s:ℤ)
    (h:rawQ ν a b m kk r s) :
    (b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b):=by
  obtain ⟨h,_hp,hm,hr⟩:=h
  have hc:(b:ℤ)*(m* kk+ ν)= (a:ℤ)*(r* s+ ν):=by
    rw [hm,hr]
    ring
  linear_combination hc
lemma raw_iff_cross (ν:ℤ) (a b:ℕ) (m kk r s:ℤ)
    (ha:0 < a) (hab:Nat.Coprime a b) (hp:0 < m* kk+ ν) :
    rawQ ν a b m kk r s ↔
      (b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b):=by
  constructor
  · exact raw_cross ν a b m kk r s
  · intro hx
    have hc:(b:ℤ)*(m* kk+ ν)= (a:ℤ)*(r* s+ ν):=by
      linear_combination hx
    have hd:(a:ℤ)∣ (b:ℤ)*(m* kk+ ν):=⟨r* s+ ν,hc⟩
    have hg:Int.gcd (a:ℤ) (b:ℤ)= 1:=by
      simpa only [Int.gcd_natCast_natCast] using hab
    obtain ⟨h,hm⟩:=Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have haZ:0 < (a:ℤ):=by exact_mod_cast ha
    have hh:0 < h:=by
      by_contra hn
      have hn':h≤0:=le_of_not_gt hn
      have hnp:=mul_nonpos_of_nonneg_of_nonpos haZ.le hn'
      omega
    refine ⟨h,hh,hm,?_⟩
    apply mul_left_cancel₀ (ne_of_gt haZ)
    calc
      (a:ℤ)*(r* s+ ν)= (b:ℤ)*(m* kk+ ν):=hc.symm
      _= (a:ℤ)*((b:ℤ)* h):=by rw [hm]; ring
lemma supported_positive (ν:ℤ) (M N:ℝ) (m kk:ℤ)
    (hM:0 < M) (hN:0 < N) (hν:|(ν:ℝ)| < M* N)
    (hm:M≤(m:ℝ)) (hk:N≤(kk:ℝ)) :
    0 < m* kk+ ν:=by
  have hprod:M* N≤(m:ℝ)*(kk:ℝ) :=
    mul_le_mul hm hk hN.le (hM.le.trans hm)
  have habs:-(ν:ℝ)≤ |(ν:ℝ)|:=neg_le_abs _
  have hreal:(0:ℝ) < (m:ℝ)*(kk:ℝ)+(ν:ℝ):=by linarith
  exact_mod_cast hreal
end Split608
end
section
namespace Split608
open Dirty EngineEnd EngineHead Classical
lemma term_difference (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ)
    (α β:ℤ→ ℂ) (a b:ℕ) (m kk r s:ℤ)
    (ha:0 < a) (hab:Nat.Coprime a b)
    (hM:0 < M) (hN:0 < N) (hν:|(ν:ℝ)| < M* N)
    (hα:∀ m:ℤ,α m≠ 0→ M≤(m:ℝ))
    (hβ:∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)) :
    (if rawQ ν a b m kk r s then
      α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) else 0) -
      α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
        Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b =
      Dterm k L A0 ν α β a b m kk r s:=by
  classical
  by_cases hm:α m= 0
  · simp [hm,Dterm]
  by_cases hk:β kk= 0
  · simp [hk,Dterm]
  have hp:=supported_positive ν M N m kk hM hN hν (hα m hm) (hβ kk hk)
  rw [raw_iff_cross ν a b m kk r s ha hab hp]
  unfold Dterm
  split_ifs <;> ring
lemma full_difference (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ)
    (α β:ℤ→ ℂ) (a b:ℕ)
    (ha:0 < a) (hab:Nat.Coprime a b)
    (hM:0 < M) (hN:0 < N) (hν:|(ν:ℝ)| < M* N)
    (hα:∀ m:ℤ,α m≠ 0→ M≤(m:ℝ))
    (hβ:∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)) :
    ((k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y):ℝ):ℂ) *
      ((∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
          if rawQ ν a b m kk r s then
            α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) else 0) -
       ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
          α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
            Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b) =
      Dfull k L A0 ν α β M N a b:=by
  classical
  unfold Dfull
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _hm
  apply Finset.sum_congr rfl
  intro kk _hk
  apply Finset.sum_congr rfl
  intro r _hr
  apply Finset.sum_congr rfl
  intro s _hs
  exact term_difference k L A0 ν M N α β a b m kk r s ha hab hM hN hν hα hβ
end Split608
end
section
namespace Split608
open Dirty EngineEnd EngineHead
theorem split:EngineHead.Split:=by
  classical
  intro X k L A0 ν M N ξ α β hM hN hν hα hβ
  unfold QXi QMaj copSum gcdSum
  rw [← mul_sub,← mul_add]
  congr 1
  simp_rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  apply Finset.sum_congr rfl
  intro b _hb
  by_cases hab:Nat.Coprime (aval a) (aval b)
  · simp only [if_pos hab,add_zero]
    rw [← mul_sub,mul_assoc,
      full_difference k L A0 ν M N α β (aval a) (aval b)
        (aval_pos a) hab hM hN hν hα hβ]
  · simp only [if_neg hab,zero_add]
    rw [← mul_sub]
    congr 1
    simp only [mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib]
end Split608
end
section
namespace EngineHeadPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
def Tau1:Prop :=
  ∀ (l Hh:ℕ) (ν:ℤ),1≤ l→ Int.gcd (l:ℤ) ν= 1 →
    (∑ h∈ Finset.Icc 1 Hh,((Nat.divisors ((l:ℤ)*(h:ℤ) - ν).toNat).card:ℝ)^2) ≤
      4*((Hh:ℝ)+((l:ℝ)*(Hh:ℝ)+ |(ν:ℝ)|)^(3 / 4:ℝ)) *
        (1+ Real.log ((l:ℝ)*(Hh:ℝ)+ |(ν:ℝ)|))^3
def Avg:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ),
    (∀ p:ℕ,‖ξ p‖ ≤1) →
    ∃ σ:ℕ→ ℂ,(∀ p:ℕ,‖σ p‖ = 1) ∧
      ‖copSum X k L A0 ν M N ξ α β‖ ≤ ‖copSum X k L A0 ν M N σ α β‖
def HnuBound:Prop :=
  ∀ (k:Kern) (L A0 ψm T0:ℝ) (ν t:ℤ) (a b:ℕ),
    ν≠ 0→0≤ L→0 < k.Y→(∀ u:ℝ,|k.ψ1 u| ≤ ψm)→(∀ u:ℝ,T0 < |u| → k.ψ1 u= 0) →
    ‖Hnu k L A0 ν t a b‖ ≤ ψm*(4* L^(3* A0) / k.Y) ∧
    (T0* |(ν:ℝ)| * k.Y < |(t:ℝ)| → Hnu k L A0 ν t a b= 0)
open Classical in
def PairCount:Prop :=
  ∀ (X:Data) (Y:ℝ),0≤ Y →
    ((∏ i:Fin X.K,Vb X i^2:ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab:Tup X × Tup X =>
          (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)).card:ℝ)≤16* Y^2 ∧
    ((∏ i:Fin X.K,Vb X i^2:ℝ))⁻¹ *
        ((Finset.univ.filter (fun ab:Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)).card:ℝ) ≤
      16* Y^2* ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
        (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j)
open Classical in
def PairBound:Prop :=
  ∀ (k:Kern) (L A0 ψm T0:ℝ) (ν:ℤ) (M N Sa Sb:ℝ) (α β:ℤ→ ℂ) (a b:ℕ),
    ν≠ 0→0≤ L→1≤ k.Y→0≤ T0 →
    (∀ u:ℝ,|k.ψ1 u| ≤ ψm)→(∀ u:ℝ,T0 < |u| → k.ψ1 u= 0) →
    0 < M→0 < N→(|ν|:ℝ) < M* N→ k.Y^4≤ M* N →
    (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
    (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N)→(∀ s:ℤ,‖β s‖ ≤ Sb) →
    k.Y≤(a:ℝ)→(a:ℝ)≤4* k.Y→ k.Y≤(b:ℝ)→(b:ℝ)≤4* k.Y →
    Int.gcd (a:ℤ) ν= 1→ Int.gcd (b:ℤ) ν= 1 →
    (∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
      ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
          ((if rawQ ν a b m kk r s then 1 else 0) +
            (if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
              then 1 else 0) +
            ‖Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b‖)) ≤
      (Sa* Sb)^2*(M* N / k.Y)*(5+ Real.log (M* N))^3 *
        (120+16* ψm*(2* T0* |(ν:ℝ)| +1)* L^(3* A0))
def PrimCore:Prop :=
  ∀ (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (M N T0 Z:ℝ) (a b:ℕ),
    ν≠ 0→0 < k.Y→ a≠ b →
    (∀ u:ℝ,T0 < |u| → k.ψ1 u= 0) →
    (∀ s:ℤ,β s≠ 0→ ∀ p:ℕ,p.Prime→(p:ℝ)≤ Z→ ¬ (p:ℤ)∣ s) →
    T0* |(ν:ℝ)| * k.Y < Z →
    (k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y)≠ 0→ |(ν:ℝ)*((a:ℝ) - (b:ℝ))| < Z) →
    Dfull k L A0 ν α β M N a b - Dprim k L A0 ν α β M N a b =
      ((k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y):ℝ):ℂ) *
        ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
          ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
            if ¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1)∧(b:ℤ)* m* kk - (a:ℤ)* r* s= 0 then
              -(α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s)* Hnu k L A0 ν 0 a b)
            else 0
def Prim:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ→0 < v0 →
    ∃ x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (α β:ℤ→ ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        (∀ i:Fin X.K,v0≤ Vb X i) →
        x^(1 / 6:ℝ)≤ M→ x^(1 / 6:ℝ)≤ N→ M* N≤ x^(2:ℝ) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
          ∀ p:ℕ,p.Prime→(p:ℝ)≤ Real.exp (Real.log x^(1 - κ))→ ¬ (p:ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        ∀ a b:Tup X,Nat.Coprime (aval a) (aval b) →
          Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
              Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b) =
            ((k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y):ℝ):ℂ) *
              ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
                ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
                  if ¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1) ∧
                      (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then
                    -(α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
                      Hnu k (Real.log x) A0 ν 0 (aval a) (aval b))
                  else 0
def Scales:Prop :=
  ∀ (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 Cflat cY cθ ηm:ℝ) (ψ:ℝ→ ℝ),
    2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < Cflat→0 < cY→0 < cθ →
    ∃ x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N:ℝ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        x^(1 / 6:ℝ)≤ N→ M* N≤ x^(2:ℝ) →
        (∃ n:ℕ,(n:ℝ)≤ Real.log x∧2^ n* k.Y* M≤ x^(2:ℝ) ∧
          ∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,IsOmission X G Dd→ Dd < 2^ n) ∧
        (∀ i:Fin X.K,∀ p∈ P X i,(p:ℝ)≤ Real.exp (Real.log x^(1 - κ)))
def GcdBound:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ→0 < v0 →
    ∃ C x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        (∀ i:Fin X.K,v0≤ Vb X i) →
        x^(1 / 6:ℝ)≤ M→ x^(1 / 6:ℝ)≤ N→ M* N≤ x^(2:ℝ) →
        (∀ p:ℕ,‖ξ p‖ ≤1) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
          ∀ p:ℕ,p.Prime→(p:ℝ)≤ Real.exp (Real.log x^(1 - κ))→ ¬ (p:ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ ≤
          C*(k.Y* M* N)*(Sa* Sb)^2* Real.log x^(3* A0+3) *
            (BFirst K0 hK0 X hX)⁻¹
def T0Bound:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ→0 < v0 →
    ∃ C x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        (∀ i:Fin X.K,v0≤ Vb X i) →
        x^(1 / 6:ℝ)≤ M→ x^(1 / 6:ℝ)≤ N→ M* N≤ x^(2:ℝ) →
        (∀ p:ℕ,‖σ p‖ = 1) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
          ∀ p:ℕ,p.Prime→(p:ℝ)≤ Real.exp (Real.log x^(1 - κ))→ ¬ (p:ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        ‖((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
            ∑ a:Tup X,∑ b:Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b)) *
                  (Dfull k (Real.log x) A0 ν α β M N (aval a) (aval b) -
                    Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b))
              else 0‖ ≤
          C*(M* N)*(Sa* Sb)^2* Real.log x^(3* A0+3)
def WIns:Prop :=
  WIn →
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ→0 < v0 →
    ∃ C x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        (∀ i:Fin X.K,v0≤ Vb X i) →
        x^(1 / 6:ℝ)≤ M→ x^(1 / 6:ℝ)≤ N→ M* N≤ x^(2:ℝ) →
        (∀ p:ℕ,‖σ p‖ = 1) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
          ∀ p:ℕ,p.Prime→(p:ℝ)≤ Real.exp (Real.log x^(1 - κ))→ ¬ (p:ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        ‖((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
            ∑ a:Tup X,∑ b:Tup X,
              if Nat.Coprime (aval a) (aval b) then
                sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b))*((1 - wAB X a b:ℝ):ℂ) *
                  Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)
              else 0‖ ≤
          C*(k.Y* M* N)*(Sa* Sb)^2* Real.log x^(3* A0+4) *
            (BFirst K0 hK0 X hX)⁻¹
end EngineHeadPlan
end
section
namespace H617
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan
set_option maxHeartbeats 2200000 in
theorem combine
    (Y M N S2 L f x E0 A0 cY CG CT CW CO n qN cN gN tN wN oN:ℝ)
    (hY:1≤ Y) (hM:0 < M) (hN:0 < N) (hS2:0≤ S2) (hL:1≤ L) (hf:1≤ f)
    (hfY:f≤ cY* Y) (hcY:0 < cY) (hx:0 < x) (hn0:0≤ n) (hnL:n≤ L)
    (hq:qN≤ cN+ gN) (hc:cN≤ tN+ wN+ oN)
    (hg:gN≤ CG*(Y* M* N)* S2* L^(3* A0+3)* f⁻¹)
    (ht:tN≤ CT*(M* N)* S2* L^(3* A0+3))
    (hw:wN≤ CW*(Y* M* N)* S2* L^(3* A0+4)* f⁻¹)
    (ho:oN≤ CO* n*(Y* M* N)* S2 *
      (L^(-E0)+(L^(3* A0)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))) :
    qN≤(|CG| + |CT| * cY+ |CW| + |CO|)*(Y* M* N)* S2* L *
      (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))):=by
  have hL0:0 < L:=lt_of_lt_of_le one_pos hL
  have hf0:0 < f:=lt_of_lt_of_le one_pos hf
  have hY0:0≤ Y:=le_trans zero_le_one hY
  have hP:0≤ Y* M* N:=mul_nonneg (mul_nonneg hY0 hM.le) hN.le
  have hPS:0≤ Y* M* N* S2:=mul_nonneg hP hS2
  have hE:0≤ L^(-E0):=Real.rpow_nonneg hL0.le _
  have hX:0≤ x^(-(1 / 4000:ℝ)):=Real.rpow_nonneg hx.le _
  have hL3:0≤ L^(3* A0+3):=Real.rpow_nonneg hL0.le _
  have hF3:0≤ f^(-(1 / 3:ℝ)):=Real.rpow_nonneg hf0.le _
  have hT0:0≤ L^(3* A0+3)* f^(-(1 / 3:ℝ)):=mul_nonneg hL3 hF3
  have hTB:L^(3* A0+3)* f^(-(1 / 3:ℝ)) ≤
      L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))):=by
    linarith
  have hB0:0≤ L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))) :=
    le_trans hT0 hTB
  have hfinv:f⁻¹≤ f^(-(1 / 3:ℝ)):=by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hfinv0:0≤ f⁻¹:=inv_nonneg.mpr hf0.le
  have hkey:L^(3* A0+3)* f⁻¹ ≤
      L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))) :=
    le_trans (mul_le_mul_of_nonneg_left hfinv hL3) hTB
  have hkey0:0≤ L^(3* A0+3)* f⁻¹:=mul_nonneg hL3 hfinv0
  have hgN:gN≤ |CG| *(Y* M* N* S2* L *
      (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by
    calc gN≤ CG*(Y* M* N)* S2* L^(3* A0+3)* f⁻¹:=hg
      _= CG*(Y* M* N* S2*(L^(3* A0+3)* f⁻¹)):=by ring
      _≤ |CG| *(Y* M* N* S2*(L^(3* A0+3)* f⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hPS hkey0)
      _≤ |CG| *(Y* M* N* S2*(L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))))):=by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact le_trans hkey (le_mul_of_one_le_left hB0 hL)
      _= |CG| *(Y* M* N* S2* L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by ring
  have hpow4:L^(3* A0+4)= L^(3* A0+3)* L:=by
    rw [show 3* A0+4= (3* A0+3)+1 by ring]
    exact Real.rpow_add_one hL0.ne' _
  have hwN:wN≤ |CW| *(Y* M* N* S2* L *
      (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by
    calc wN≤ CW*(Y* M* N)* S2* L^(3* A0+4)* f⁻¹:=hw
      _= CW*(Y* M* N* S2* L*(L^(3* A0+3)* f⁻¹)):=by rw [hpow4]; ring
      _≤ |CW| *(Y* M* N* S2* L*(L^(3* A0+3)* f⁻¹)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (mul_nonneg hPS hL0.le) hkey0)
      _≤ |CW| *(Y* M* N* S2* L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left hkey (mul_nonneg hPS hL0.le)
  have hcYf:1≤ cY* Y* f^(-(1 / 3:ℝ)):=by
    have h1:1≤ cY* Y* f⁻¹:=by
      rw [← div_eq_mul_inv]
      exact (one_le_div hf0).mpr hfY
    have h2:0≤ cY* Y:=le_trans hf0.le hfY
    exact le_trans h1 (mul_le_mul_of_nonneg_left hfinv h2)
  have hMN:0≤ M* N* S2* L^(3* A0+3) :=
    mul_nonneg (mul_nonneg (mul_nonneg hM.le hN.le) hS2) hL3
  have htN:tN≤ |CT| * cY*(Y* M* N* S2* L *
      (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by
    calc tN≤ CT*(M* N)* S2* L^(3* A0+3):=ht
      _= CT*(M* N* S2* L^(3* A0+3)):=by ring
      _≤ |CT| *(M* N* S2* L^(3* A0+3)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hMN
      _≤ |CT| *(M* N* S2* L^(3* A0+3)*(cY* Y* f^(-(1 / 3:ℝ)))):=by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact le_mul_of_one_le_right hMN hcYf
      _= |CT| * cY*(Y* M* N* S2*(L^(3* A0+3)* f^(-(1 / 3:ℝ)))):=by ring
      _≤ |CT| * cY*(Y* M* N* S2*(L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))))):=by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hcY.le)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact le_trans hTB (le_mul_of_one_le_left hB0 hL)
      _= |CT| * cY*(Y* M* N* S2* L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by ring
  have hL3':L^(3* A0)≤ L^(3* A0+3):=Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hL30:0≤ L^(3* A0):=Real.rpow_nonneg hL0.le _
  have hB':L^(-E0)+(L^(3* A0)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))) ≤
      L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))):=by
    have:=mul_le_mul_of_nonneg_right hL3' hF3
    linarith
  have hB'0:0≤ L^(-E0)+(L^(3* A0)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))):=by
    have:=mul_nonneg hL30 hF3
    linarith
  have hoN:oN≤ |CO| *(Y* M* N* S2* L *
      (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by
    calc oN≤ CO* n*(Y* M* N)* S2 *
          (L^(-E0)+(L^(3* A0)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))):=ho
      _= CO*(Y* M* N* S2 *
          (n*(L^(-E0)+(L^(3* A0)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))))):=by ring
      _≤ |CO| *(Y* M* N* S2 *
          (n*(L^(-E0)+(L^(3* A0)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))))) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hPS (mul_nonneg hn0 hB'0))
      _≤ |CO| *(Y* M* N* S2*(L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))))):=by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hPS
          exact mul_le_mul hnL hB' hB'0 hL0.le
      _= |CO| *(Y* M* N* S2* L *
            (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by ring
  have hfin:(|CG| + |CT| * cY+ |CW| + |CO|)*(Y* M* N)* S2* L *
      (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ)))) =
      |CG| *(Y* M* N* S2* L *
        (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))) +
      |CT| * cY*(Y* M* N* S2* L *
        (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))) +
      |CW| *(Y* M* N* S2* L *
        (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))) +
      |CO| *(Y* M* N* S2* L *
        (L^(-E0)+(L^(3* A0+3)* f^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))):=by ring
  rw [hfin]
  linarith
theorem cop_decomp (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) :
    copSum X k L A0 ν M N σ α β =
      ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
          ∑ a:Tup X,∑ b:Tup X,
            (if Nat.Coprime (aval a) (aval b) then
              sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b)) *
                (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
            else 0) +
        ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
          ∑ a:Tup X,∑ b:Tup X,
            (if Nat.Coprime (aval a) (aval b) then
              sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b))*((1 - wAB X a b:ℝ):ℂ) *
                Dprim k L A0 ν α β M N (aval a) (aval b)
            else 0) +
        pairSum X k L A0 ν M N σ α β:=by
  unfold copSum pairSum
  rw [← mul_add,← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs
  · push_cast
    ring
  · simp
set_option maxHeartbeats 2200000 in
theorem h_of (hS:EngineHead.Split) (hA:EngineHeadPlan.Avg) (hSc:EngineHeadPlan.Scales)
    (hG:EngineHeadPlan.GcdBound) (hT:EngineHeadPlan.T0Bound) (hW:EngineHeadPlan.WIns) :
    EngineHead.H:=by
  rintro ⟨hO,hWin⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨CO,xO,hOb⟩:=hO ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψ hψc hψm hψT hψ1 hν hc hκ
    hθ hθκ hE0 hA0 hKE hCf hcY hcθ
  have hK0r:(1:ℝ)≤(K0:ℝ):=Nat.one_le_cast.mpr hK0
  have hCf0:0 < Cflat:=by linarith
  obtain ⟨xS,hScb⟩:=hSc K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hc hκ hθ hθκ hCf0 hcY hcθ
  obtain ⟨CG,xG,hGb⟩:=hG ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  obtain ⟨CT,xT,hTb⟩:=hT ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  obtain ⟨CW,xW,hWb⟩:=hW hWin ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψ hψc hψm hψT hψ1
    hν hc hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨|CG| + |CT| * cY+ |CW| + |CO|,
    max (max (max xO xS) (max xG xT)) (max xW (max (Real.exp 1) ((|(ν:ℝ)| +1)^(6:ℕ)))),?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hR hJ hV hM hN hMN hξ hα hSa hβ hSb
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxO,hxS⟩,hxG,hxT⟩,hxW,hxe,hxν⟩:=hx
  have hx0:0 < x:=lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1:1≤ Real.log x:=by
    have h:=Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at h
  have hx6:0 < x^(1 / 6:ℝ):=Real.rpow_pos_of_pos hx0 _
  have hM0:0 < M:=lt_of_lt_of_le hx6 hM
  have hN0:0 < N:=lt_of_lt_of_le hx6 hN
  have hν6:|(ν:ℝ)| +1≤ x^(1 / 6:ℝ):=by
    have h0:(0:ℝ)≤ |(ν:ℝ)| +1:=by positivity
    have h1:((|(ν:ℝ)| +1)^(6:ℕ))^(1 / 6:ℝ)≤ x^(1 / 6:ℝ) :=
      Real.rpow_le_rpow (pow_nonneg h0 6) hxν (by norm_num)
    have h2:((|(ν:ℝ)| +1)^(6:ℕ))^(1 / 6:ℝ)= |(ν:ℝ)| +1:=by
      rw [show (1 / 6:ℝ)= ((6:ℕ):ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast h0 (by norm_num)
    rw [h2] at h1
    exact h1
  have hνMN:|(ν:ℝ)| < M* N:=by
    have h1:1≤ M:=by linarith [abs_nonneg (ν:ℝ)]
    have h2:|(ν:ℝ)| +1≤ N:=le_trans hν6 hN
    have h3:N≤ M* N:=le_mul_of_one_le_left hN0.le h1
    linarith
  have hsplit:=hS X k (Real.log x) A0 ν M N ξ α β hM0 hN0 hνMN (fun m hm => (hα m hm).1)
    (fun s hs => (hβ s hs).1)
  obtain ⟨σ,hσ,hAvg⟩:=hA X k (Real.log x) A0 ν M N ξ α β hξ
  obtain ⟨⟨n,hnL,h2n,hom⟩,hZ⟩:=hScb x hxS X hX k M N hR hJ hN hMN
  obtain ⟨_,_,hw,_,hY1,hfY⟩:=hR.1
  have hf1:1≤ BFirst K0 hK0 X hX:=by
    unfold BFirst
    apply Real.one_le_exp
    exact le_trans (mul_nonneg hCf0.le (Real.log_nonneg hL1)) (hw _)
  have hβ':∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
      ∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s:=by
    intro s hs
    obtain ⟨h1,h2,h3⟩:=hβ s hs
    refine ⟨h1,h2,?_⟩
    rintro ⟨i,p,hp⟩
    exact h3 p (Finset.mem_filter.1 hp).2 (hZ i p hp)
  have hYM:x^(1 / 6:ℝ)≤ k.Y* M:=le_trans hM (le_mul_of_one_le_left hM0.le hY1)
  have hOn:=hOb x hxO X hX k M N Sa Sb σ α β n hR hJ hM0 hYM hN h2n hσ hα hSa hβ' hSb hom
  have hGn:=hGb x hxG X hX k M N Sa Sb ξ α β hR hJ hV hM hN hMN hξ hα hSa hβ hSb
  have hTn:=hTb x hxT X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hα hSa hβ hSb
  have hWn:=hWb x hxW X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hα hSa hβ hSb
  have hq:‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
      ‖copSum X k (Real.log x) A0 ν M N ξ α β‖ + ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖:=by
    rw [hsplit]
    exact norm_add_le _ _
  refine combine k.Y M N ((Sa* Sb)^2) (Real.log x) (BFirst K0 hK0 X hX) x E0 A0 cY CG CT CW CO
    (n:ℝ) _ _ _ _ _ _ hY1 hM0 hN0 (sq_nonneg _) hL1 hf1 hfY hcY hx0 (Nat.cast_nonneg n) hnL hq ?_
    hGn hTn hWn hOn
  refine le_trans hAvg ?_
  rw [cop_decomp]
  exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
end H617
end
section
open Finset
namespace Tau1P630
def tp (t:ℕ × ℕ × ℕ):ℕ:=t.1* t.2.1* t.2.2
def small (D:ℕ):Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D)).filter (fun t => tp t≤ D)
def pick (n g a b c:ℕ):ℕ × (ℕ × ℕ × ℕ) :=
  if n≤ g^4 then (0,(a,b,c))
  else if n≤ a^4 then (1,(g,b,c))
  else if n≤ b^4 then (2,(g,a,c))
  else (3,(g,a,b))
def delMap (n:ℕ) (p:ℕ × ℕ):ℕ × (ℕ × ℕ × ℕ) :=
  pick n (Nat.gcd p.1 p.2) (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) (n / Nat.lcm p.1 p.2)
def delInv (n:ℕ) (q:ℕ × (ℕ × ℕ × ℕ)):ℕ × ℕ :=
  if q.1= 0 then (n / tp q.2* q.2.1,n / tp q.2* q.2.2.1)
  else if q.1= 1 then (q.2.1*(n / tp q.2),q.2.1* q.2.2.1)
  else if q.1= 2 then (q.2.1* q.2.2.1,q.2.1*(n / tp q.2))
  else (q.2.1* q.2.2.1,q.2.1* q.2.2.2)
theorem pow4_of_big {n t u:ℕ} (hn:0 < n) (htu:t* u= n) (hu:n≤ u^4) :
    t^4≤ n^3:=by
  have h1:t^4* n≤ t^4* u^4:=Nat.mul_le_mul_left _ hu
  have h2:t^4* u^4= n^3* n:=by
    rw [← mul_pow,htu]; ring
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 hn
set_option maxHeartbeats 2200000 in
theorem pick_spec (n g a b c:ℕ) (hn:0 < n) (hprod:g* a* b* c= n) :
    delInv n (pick n g a b c)= (g* a,g* b)∧(pick n g a b c).1 < 4 ∧
      0 < (pick n g a b c).2.1∧0 < (pick n g a b c).2.2.1∧0 < (pick n g a b c).2.2.2 ∧
      tp (pick n g a b c).2∣ n∧ tp (pick n g a b c).2^4≤ n^3:=by
  have hg:0 < g:=Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have ha:0 < a:=Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have hb:0 < b:=Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  have hc:0 < c:=Nat.pos_of_ne_zero (by rintro rfl; simp at hprod; omega)
  unfold pick
  split_ifs with H0 H1 H2
  ·
    have hdiv:n / (a* b* c)= g :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_,by norm_num,ha,hb,hc,?_,?_⟩
    · simp [delInv,tp,hdiv]
    · exact Dvd.intro_left g (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H0
  ·
    have hdiv:n / (g* b* c)= a :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_,by norm_num,hg,hb,hc,?_,?_⟩
    · simp [delInv,tp,hdiv]
    · exact Dvd.intro_left a (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H1
  ·
    have hdiv:n / (g* a* c)= b :=
      Nat.div_eq_of_eq_mul_left (by positivity) (by rw [← hprod]; ring)
    refine ⟨?_,by norm_num,hg,ha,hc,?_,?_⟩
    · simp [delInv,tp,hdiv]
    · exact Dvd.intro_left b (by simp only [tp]; rw [← hprod]; ring)
    · exact pow4_of_big hn (by simp only [tp]; rw [← hprod]; ring) H2
  ·
    refine ⟨?_,by norm_num,hg,ha,hb,?_,?_⟩
    · simp [delInv]
    · exact Dvd.intro c (by simp only [tp]; exact hprod)
    · simp only [tp]
      have H0':g^4 < n:=not_le.mp H0
      have H1':a^4 < n:=not_le.mp H1
      have H2':b^4 < n:=not_le.mp H2
      calc (g* a* b)^4= g^4* a^4* b^4:=by ring
        _≤ n* n* n:=Nat.mul_le_mul (Nat.mul_le_mul H0'.le H1'.le) H2'.le
        _= n^3:=by ring
theorem key (n:ℕ) (hn:0 < n) (d1 d2:ℕ) (h1:d1∣ n) (h2:d2∣ n) :
    ∃ g a b c:ℕ,delMap n (d1,d2)= pick n g a b c∧ g* a= d1∧ g* b= d2 ∧
      g* a* b* c= n:=by
  have hd1:0 < d1:=Nat.pos_of_dvd_of_pos h1 hn
  have hgpos:0 < Nat.gcd d1 d2:=Nat.gcd_pos_of_pos_left d2 hd1
  have hga:Nat.gcd d1 d2*(d1 / Nat.gcd d1 d2)= d1 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 d2)
  have hgb:Nat.gcd d1 d2*(d2 / Nat.gcd d1 d2)= d2 :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d1 d2)
  have hlcm:Nat.lcm d1 d2 =
      Nat.gcd d1 d2*(d1 / Nat.gcd d1 d2)*(d2 / Nat.gcd d1 d2):=by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [Nat.gcd_mul_lcm]
    calc d1* d2= (Nat.gcd d1 d2*(d1 / Nat.gcd d1 d2)) *
          (Nat.gcd d1 d2*(d2 / Nat.gcd d1 d2)):=by rw [hga,hgb]
      _= Nat.gcd d1 d2*(Nat.gcd d1 d2*(d1 / Nat.gcd d1 d2)*(d2 / Nat.gcd d1 d2)):=by
          ring
  refine ⟨Nat.gcd d1 d2,d1 / Nat.gcd d1 d2,d2 / Nat.gcd d1 d2,n / Nat.lcm d1 d2,rfl,hga,
    hgb,?_⟩
  rw [← hlcm]
  exact Nat.mul_div_cancel' (Nat.lcm_dvd h1 h2)
theorem comp_le {x y z:ℕ} (hx:0 < x) (hy:0 < y) (hz:0 < z) :
    x≤ x* y* z∧ y≤ x* y* z∧ z≤ x* y* z:=by
  refine ⟨?_,?_,?_⟩
  · calc x= x*1*1:=by ring
      _≤ x* y* z:=Nat.mul_le_mul (Nat.mul_le_mul le_rfl hy) hz
  · calc y= 1* y*1:=by ring
      _≤ x* y* z:=Nat.mul_le_mul (Nat.mul_le_mul hx le_rfl) hz
  · calc z= 1*1* z:=by ring
      _≤ x* y* z:=Nat.mul_le_mul (Nat.mul_le_mul hx hy) le_rfl
theorem sq_le (n D:ℕ) (hn:0 < n) (hD:∀ t:ℕ,t^4≤ n^3→ t≤ D) :
    (n.divisors.card)^2≤4*((small D).filter (fun t => tp t∣ n)).card:=by
  have hspec:∀ p∈ n.divisors ×ˢ n.divisors,delInv n (delMap n p)= p ∧
      delMap n p∈ range 4 ×ˢ (small D).filter (fun t => tp t∣ n):=by
    rintro ⟨d1,d2⟩ hp
    rw [mem_product,Nat.mem_divisors,Nat.mem_divisors] at hp
    obtain ⟨g,a,b,c,hdm,hga,hgb,hprod⟩:=key n hn d1 d2 hp.1.1 hp.2.1
    obtain ⟨hinv,hlt,hp1,hp2,hp3,hdvd,hpow⟩:=pick_spec n g a b c hn hprod
    rw [hdm]
    refine ⟨by rw [hinv,hga,hgb],?_⟩
    have htpD:tp (pick n g a b c).2≤ D:=hD _ hpow
    have hcl:=comp_le hp1 hp2 hp3
    simp only [tp] at htpD
    rw [mem_product,mem_range,mem_filter]
    refine ⟨hlt,?_,hdvd⟩
    unfold small
    rw [mem_filter,mem_product,mem_product,mem_Icc,mem_Icc,mem_Icc]
    exact ⟨⟨⟨hp1,hcl.1.trans htpD⟩,⟨hp2,hcl.2.1.trans htpD⟩,⟨hp3,hcl.2.2.trans htpD⟩⟩,
      htpD⟩
  have hinj:Set.InjOn (delMap n) ↑(n.divisors ×ˢ n.divisors):=by
    intro p hp q hq hpq
    rw [← (hspec p hp).1,← (hspec q hq).1,hpq]
  have hmaps:Set.MapsTo (delMap n) ↑(n.divisors ×ˢ n.divisors)
      ↑(range 4 ×ˢ (small D).filter (fun t => tp t∣ n)) :=
    fun p hp => (hspec p hp).2
  calc (n.divisors.card)^2= (n.divisors ×ˢ n.divisors).card:=by rw [card_product,sq]
    _≤(range 4 ×ˢ (small D).filter (fun t => tp t∣ n)).card :=
        card_le_card_of_injOn _ hmaps hinj
    _= 4*((small D).filter (fun t => tp t∣ n)).card:=by rw [card_product,card_range]
theorem count_le (l:ℕ) (ν:ℤ) (hcop:Int.gcd (l:ℤ) ν= 1) (H d:ℕ) :
    ((Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card≤ H / d+1:=by
  have hc:IsCoprime (l:ℤ) ν:=Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hmod:∀ h∈(Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν),
      ∀ h'∈(Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν),h % d= h' % d:=by
    intro h hh h' hh'
    rw [mem_filter] at hh hh'
    obtain ⟨k,hk⟩:=hh.2
    obtain ⟨u,v,huv⟩:=hc
    have hdl:IsCoprime (d:ℤ) (l:ℤ):=⟨-v* k,u+ v* h,by linear_combination huv+ v* hk⟩
    have h3:(d:ℤ)∣ (l:ℤ)*((h':ℤ) - (h:ℤ)):=by
      have:=dvd_sub hh'.2 hh.2
      convert! this using 1
      ring
    exact Nat.modEq_iff_dvd.mpr (hdl.dvd_of_dvd_mul_left h3)
  have hinj:Set.InjOn (fun h:ℕ => h / d)
      ↑((Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)):=by
    intro h hh h' hh' heq
    have hm:=hmod h hh h' hh'
    have heq':h / d= h' / d:=heq
    rw [← Nat.div_add_mod h d,← Nat.div_add_mod h' d,heq',hm]
  have hmaps:Set.MapsTo (fun h:ℕ => h / d)
      ↑((Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)) ↑(range (H / d+1)):=by
    intro h hh
    have hh':h∈(Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν):=hh
    rw [mem_filter,mem_Icc] at hh'
    show h / d∈ range (H / d+1)
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hh'.1.2)
  calc ((Icc 1 H).filter (fun h:ℕ => (d:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card
      ≤(range (H / d+1)).card:=card_le_card_of_injOn _ hmaps hinj
    _= H / d+1:=card_range _
set_option maxHeartbeats 2200000 in
theorem main_sum (l H:ℕ) (ν:ℤ) (hcop:Int.gcd (l:ℤ) ν= 1) (D:ℕ)
    (hD:∀ h∈ Icc 1 H,∀ t:ℕ,t^4≤((l:ℤ)*(h:ℤ) - ν).toNat^3→ t≤ D) :
    ∑ h∈ Icc 1 H,((Nat.divisors ((l:ℤ)*(h:ℤ) - ν).toNat).card:ℝ)^2 ≤
      4* ∑ t∈ small D,((H:ℝ) / (tp t:ℝ)+1):=by
  have step1:∀ h∈ Icc 1 H,
      ((Nat.divisors ((l:ℤ)*(h:ℤ) - ν).toNat).card:ℝ)^2 ≤
        4*(((small D).filter (fun t =>
          0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ):=by
    intro h hh
    by_cases hz:0 < (l:ℤ)*(h:ℤ) - ν
    · have hn:0 < ((l:ℤ)*(h:ℤ) - ν).toNat:=by omega
      have h1:=sq_le _ D hn (hD h hh)
      have hfilt:(small D).filter (fun t =>
          0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν) =
          (small D).filter (fun t => tp t∣ ((l:ℤ)*(h:ℤ) - ν).toNat):=by
        apply filter_congr
        intro t _
        rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg hz.le]
        exact ⟨fun h2 => h2.2,fun h2 => ⟨hz,h2⟩⟩
      rw [hfilt]
      exact_mod_cast h1
    · have h0:((l:ℤ)*(h:ℤ) - ν).toNat= 0:=by omega
      rw [h0,Nat.divisors_zero,card_empty]
      simp
  have step2:∑ h∈ Icc 1 H,(((small D).filter (fun t =>
        0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ) =
      ∑ t∈ small D,(((Icc 1 H).filter (fun h:ℕ =>
        0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ):=by
    simp only [card_filter]
    push_cast
    exact Finset.sum_comm
  have step3:∀ t∈ small D,(((Icc 1 H).filter (fun h:ℕ =>
        0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ) ≤
      (H:ℝ) / (tp t:ℝ)+1:=by
    intro t _
    have h1:((Icc 1 H).filter (fun h:ℕ =>
        0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card ≤
        ((Icc 1 H).filter (fun h:ℕ => (tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:=by
      apply card_le_card
      intro h
      rw [mem_filter,mem_filter]
      exact fun hh => ⟨hh.1,hh.2.2⟩
    have h2:=count_le l ν hcop H (tp t)
    calc (((Icc 1 H).filter (fun h:ℕ =>
          0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ)
        ≤((H / tp t+1:ℕ):ℝ):=by exact_mod_cast h1.trans h2
      _= ((H / tp t:ℕ):ℝ)+1:=by push_cast; ring
      _≤(H:ℝ) / (tp t:ℝ)+1:=by gcongr; exact Nat.cast_div_le
  calc ∑ h∈ Icc 1 H,((Nat.divisors ((l:ℤ)*(h:ℤ) - ν).toNat).card:ℝ)^2
      ≤ ∑ h∈ Icc 1 H,4*(((small D).filter (fun t =>
          0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ) :=
        sum_le_sum step1
    _= 4* ∑ h∈ Icc 1 H,(((small D).filter (fun t =>
          0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ):=by
        rw [mul_sum]
    _= 4* ∑ t∈ small D,(((Icc 1 H).filter (fun h:ℕ =>
          0 < (l:ℤ)*(h:ℤ) - ν∧(tp t:ℤ)∣ (l:ℤ)*(h:ℤ) - ν)).card:ℝ):=by
        rw [step2]
    _≤4* ∑ t∈ small D,((H:ℝ) / (tp t:ℝ)+1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum step3) (by norm_num)
theorem cube_eq (D:ℕ) :
    ((harmonic D:ℚ):ℝ)^3 =
      ∑ t∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D),(1:ℝ) / (tp t:ℝ):=by
  have hH:((harmonic D:ℚ):ℝ)= ∑ i∈ Icc 1 D,(1:ℝ) / (i:ℝ):=by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hH,Finset.sum_product,pow_three,Finset.sum_mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [tp]
  push_cast
  ring
theorem small_sum (H D:ℕ) :
    ∑ t∈ small D,((H:ℝ) / (tp t:ℝ)+1)≤((H:ℝ)+ D)*((harmonic D:ℚ):ℝ)^3:=by
  have h1:∀ t∈ small D,
      (H:ℝ) / (tp t:ℝ)+1≤((H:ℝ)+ D)*((1:ℝ) / (tp t:ℝ)):=by
    intro t ht
    have hmem:=ht
    unfold small at hmem
    rw [mem_filter,mem_product,mem_product,mem_Icc,mem_Icc,mem_Icc] at hmem
    have htp:0 < tp t:=by
      unfold tp
      have:=hmem.1.1.1; have:=hmem.1.2.1.1; have:=hmem.1.2.2.1
      positivity
    have hpos:(0:ℝ) < (tp t:ℝ):=by exact_mod_cast htp
    have hle:(tp t:ℝ)≤ D:=by exact_mod_cast hmem.2
    have h1D:(1:ℝ)≤(D:ℝ) / (tp t:ℝ):=by rw [le_div_iff₀ hpos]; linarith
    calc (H:ℝ) / (tp t:ℝ)+1≤(H:ℝ) / (tp t:ℝ)+(D:ℝ) / (tp t:ℝ):=by linarith
      _= ((H:ℝ)+ D)*((1:ℝ) / (tp t:ℝ)):=by rw [mul_one_div,add_div]
  calc ∑ t∈ small D,((H:ℝ) / (tp t:ℝ)+1)
      ≤ ∑ t∈ small D,((H:ℝ)+ D)*((1:ℝ) / (tp t:ℝ)):=sum_le_sum h1
    _= ((H:ℝ)+ D)* ∑ t∈ small D,(1:ℝ) / (tp t:ℝ):=by rw [mul_sum]
    _≤((H:ℝ)+ D)* ∑ t∈ Icc 1 D ×ˢ (Icc 1 D ×ˢ Icc 1 D),(1:ℝ) / (tp t:ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => by positivity))
          (by positivity)
    _= ((H:ℝ)+ D)*((harmonic D:ℚ):ℝ)^3:=by rw [cube_eq]
set_option maxHeartbeats 2200000 in
theorem main:EngineHeadPlan.Tau1:=by
  intro l Hh ν _hl hcop
  have hX:(l:ℝ)*(Hh:ℝ)+ |(ν:ℝ)| = ((l* Hh+ ν.natAbs:ℕ):ℝ):=by
    push_cast
    rw [Nat.cast_natAbs,Int.cast_abs]
  rw [hX]
  set Xn:ℕ:=l* Hh+ ν.natAbs with hXn
  set D:ℕ:=⌊(Xn:ℝ)^(3 / 4:ℝ)⌋₊ with hDdef
  have hXnn:(0:ℝ)≤(Xn:ℝ):=Nat.cast_nonneg _
  have hpow:((Xn:ℝ)^(3 / 4:ℝ))^(4:ℕ)= (Xn:ℝ)^(3:ℕ):=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hXnn,← Real.rpow_natCast]
    norm_num
  have hDprop:∀ t:ℕ,t^4≤ Xn^3→ t≤ D:=by
    intro t ht
    apply Nat.le_floor
    by_contra hlt
    have h1:((Xn:ℝ)^(3 / 4:ℝ))^(4:ℕ) < (t:ℝ)^(4:ℕ) :=
      pow_lt_pow_left₀ (not_le.mp hlt) (Real.rpow_nonneg hXnn _) (by norm_num)
    rw [hpow] at h1
    have h2:((Xn^3:ℕ):ℝ) < ((t^4:ℕ):ℝ):=by push_cast; exact h1
    have h3:=Nat.cast_lt.mp h2
    omega
  have hnX:∀ h∈ Icc 1 Hh,((l:ℤ)*(h:ℤ) - ν).toNat≤ Xn:=by
    intro h hh
    rw [mem_Icc] at hh
    have:(l:ℤ)* h≤(l:ℤ)* Hh:=by exact_mod_cast Nat.mul_le_mul_left l hh.2
    omega
  have hD:∀ h∈ Icc 1 Hh,∀ t:ℕ,t^4≤((l:ℤ)*(h:ℤ) - ν).toNat^3→ t≤ D :=
    fun h hh t ht => hDprop t (ht.trans (Nat.pow_le_pow_left (hnX h hh) 3))
  have hDX:(D:ℝ)≤(Xn:ℝ)^(3 / 4:ℝ):=Nat.floor_le (Real.rpow_nonneg hXnn _)
  have hharm0:(0:ℝ)≤((harmonic D:ℚ):ℝ):=by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have hlogX:0≤ Real.log (Xn:ℝ):=Real.log_natCast_nonneg _
  have hharm:((harmonic D:ℚ):ℝ)≤1+ Real.log (Xn:ℝ):=by
    calc ((harmonic D:ℚ):ℝ)≤1+ Real.log D:=harmonic_le_one_add_log D
      _≤1+ Real.log (Xn:ℝ):=by
        rcases Nat.eq_zero_or_pos D with h0 | hpos
        · rw [h0,Nat.cast_zero,Real.log_zero]; linarith
        · have hXn1:1≤ Xn:=by
            by_contra h0
            have hX0:Xn= 0:=by omega
            rw [hX0,Nat.cast_zero,Real.zero_rpow (by norm_num)] at hDX
            have:(1:ℝ)≤ D:=by exact_mod_cast hpos
            linarith
          have hle:(Xn:ℝ)^(3 / 4:ℝ)≤(Xn:ℝ):=by
            calc (Xn:ℝ)^(3 / 4:ℝ)≤(Xn:ℝ)^(1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hXn1) (by norm_num)
              _= Xn:=Real.rpow_one _
          have hDpos:(0:ℝ) < (D:ℝ):=by exact_mod_cast hpos
          have:=Real.log_le_log hDpos (hDX.trans hle)
          linarith
  have hlogX1:(0:ℝ)≤1+ Real.log (Xn:ℝ):=by linarith
  calc ∑ h∈ Icc 1 Hh,((Nat.divisors ((l:ℤ)*(h:ℤ) - ν).toNat).card:ℝ)^2
      ≤4* ∑ t∈ small D,((Hh:ℝ) / (tp t:ℝ)+1):=main_sum l Hh ν hcop D hD
    _≤4*(((Hh:ℝ)+ D)*((harmonic D:ℚ):ℝ)^3) :=
        mul_le_mul_of_nonneg_left (small_sum Hh D) (by norm_num)
    _≤4*(((Hh:ℝ)+(Xn:ℝ)^(3 / 4:ℝ))*(1+ Real.log (Xn:ℝ))^3):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul (by linarith) (pow_le_pow_left₀ hharm0 hharm 3) (by positivity)
        have:=Real.rpow_nonneg hXnn (3 / 4:ℝ)
        positivity
    _= 4*((Hh:ℝ)+(Xn:ℝ)^(3 / 4:ℝ))*(1+ Real.log (Xn:ℝ))^3:=by ring
end Tau1P630
end
section
namespace HeadArcs632
open MeasureTheory Set Metric
open scoped BigOperators
lemma dZ_mul_bound (θ:ℝ) (h:ℤ) (k:ℕ) (hk:k≠ 0) :
    ‖(k:ℤ) • (θ:UnitAddCircle)‖ ≤(k:ℝ)* Dirty.dZ (θ - h / k):=by
  have hh:(((h:ℝ)):UnitAddCircle)= 0:=by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨h,by simp⟩
  have he:k • ((θ - h / k:ℝ):UnitAddCircle)= k • (θ:UnitAddCircle):=by
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
    have he':(k:ℝ)*(θ - h / k)= (k:ℝ)* θ - h:=by
      field_simp [show (k:ℝ)≠ 0 by exact_mod_cast hk]
      <;> ring
    rw [he',AddCircle.coe_sub,hh,sub_zero,← nsmul_eq_mul,AddCircle.coe_nsmul]
  calc
    ‖(k:ℤ) • (θ:UnitAddCircle)‖ = ‖k • ((θ - h / k:ℝ):UnitAddCircle)‖:=by
      simpa only [natCast_zsmul] using congrArg norm he.symm
    _≤(k:ℝ)* ‖((θ - h / k:ℝ):UnitAddCircle)‖:=norm_nsmul_le
    _= (k:ℝ)* Dirty.dZ (θ - h / k):=by rw [UnitAddCircle.norm_eq]; rfl
end HeadArcs632
end
section
namespace HeadHnu632
open MeasureTheory Set Metric
open scoped BigOperators
private def nuArc (ν:ℤ) (q:ℕ) (r:ℝ):Set ℝ :=
  Ico 0 1 ∩ (fun θ:ℝ => (-(q:ℤ)* ν) • (θ:UnitAddCircle)) ⁻¹'
    closedBall 0 ((q:ℝ)* r)
private lemma nuArc_measure (ν:ℤ) (hν:ν≠ 0) (q:ℕ) (hq:q≠ 0)
    (r:ℝ) (hr:0≤ r):volume.real (nuArc ν q r)≤2* q* r:=by
  have hn:-(q:ℤ)* ν≠ 0:=mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hq)) hν
  have hp:=(Measure.measurePreserving_zsmul (volume:Measure UnitAddCircle) hn).comp
    (AddCircle.measurePreserving_mk 1 0)
  have hm:MeasurableSet ((fun θ:ℝ => (-(q:ℤ)* ν) • (θ:UnitAddCircle)) ⁻¹'
      closedBall 0 ((q:ℝ)* r)):=measurableSet_closedBall.preimage hp.measurable
  have he:=hp.measure_preimage
    (s:=closedBall (0:UnitAddCircle) ((q:ℝ)* r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0:ℝ) 1))
      ((fun θ:ℝ => (-(q:ℤ)* ν) • (θ:UnitAddCircle)) ⁻¹'
        closedBall (0:UnitAddCircle) ((q:ℝ)* r))= _ at he
  rw [Measure.restrict_apply hm,inter_comm] at he
  change volume (nuArc ν q r)= _ at he
  rw [Measure.real,he,AddCircle.volume_closedBall,ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)
set_option maxHeartbeats 2200000 in
lemma measure_M1nu_bound (L A0 Y:ℝ) (ν:ℤ) (hν:ν≠ 0) (hL:0≤ L) (hY:0≤ Y) :
    volume.real (Engine.M1nu L A0 Y ν)≤4* L^(3* A0) / Y:=by
  classical
  let Q:=L^ A0
  let r:=2* Q / Y
  let N:=⌊Q⌋₊
  let s:=Finset.Icc 1 N
  have hQ:0≤ Q:=Real.rpow_nonneg hL _
  have hr:0≤ r:=by positivity
  have hs (q:ℕ) (hq:q∈ s):q≠ 0∧(q:ℝ)≤ Q:=by
    have hm:=Finset.mem_Icc.mp hq
    have hqN:(q:ℝ)≤ N:=by exact_mod_cast hm.2
    exact ⟨by omega,hqN.trans (Nat.floor_le hQ)⟩
  have hsub:Engine.M1nu L A0 Y ν ⊆ ⋃ q∈ s,nuArc ν q r:=by
    rintro θ ⟨hθ0,hθ1,hx0,hx1,q,h,hq,hqQ,_hgcd,hd⟩
    have hq0:q≠ 0:=by omega
    have hqs:q∈ s:=Finset.mem_Icc.mpr ⟨hq,(Nat.le_floor_iff' hq0).mpr hqQ⟩
    refine mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqs,?_⟩⟩
    refine ⟨⟨hθ0,hθ1⟩,?_⟩
    change dist ((-(q:ℤ)* ν) • (θ:UnitAddCircle)) 0≤(q:ℝ)* r
    rw [dist_zero_right]
    have he:(q:ℤ) • ((Int.fract (-(ν:ℝ)* θ):ℝ):UnitAddCircle) =
        (-(q:ℤ)* ν) • (θ:UnitAddCircle):=by
      rw [AddCircle.coe_fract,← AddCircle.coe_zsmul,zsmul_eq_mul]
      rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [← he]
    exact (HeadArcs632.dZ_mul_bound (Int.fract (-(ν:ℝ)* θ)) h q hq0).trans
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg q))
  have hunion:(⋃ q∈ s,nuArc ν q r) ⊆ Ico 0 1:=by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨q,hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_,hθ⟩
    exact hθ.1
  have hfin:volume (⋃ q∈ s,nuArc ν q r)≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Engine.M1nu L A0 Y ν)≤ volume.real (⋃ q∈ s,nuArc ν q r) :=
      measureReal_mono hsub hfin
    _≤ ∑ q∈ s,volume.real (nuArc ν q r):=measureReal_biUnion_finset_le _ _
    _≤ ∑ q∈ s,2* Q* r:=by
      apply Finset.sum_le_sum
      intro q hq
      exact (nuArc_measure ν hν q (hs q hq).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs q hq).2) hr])
    _= (N:ℝ)*(2* Q* r):=by simp [s,Nat.card_Icc]
    _≤ Q*(2* Q* r):=mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _= 4* L^(3* A0) / Y:=by
      have he:L^(3* A0)= Q^(3:ℕ):=by
        rw [mul_comm (3:ℝ),Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring
lemma cmpNu_bound (L A0 Y:ℝ) (ν n:ℤ) (hν:ν≠ 0) (hL:0≤ L) (hY:0≤ Y) :
    ‖Engine.cmpNu L A0 Y ν n‖ ≤4* L^(3* A0) / Y:=by
  have hs:Engine.M1nu L A0 Y ν ⊆ Ico (0:ℝ) 1:=fun _ h => ⟨h.1,h.2.1⟩
  have hfin:volume (Engine.M1nu L A0 Y ν) < ⊤ :=
    (measure_mono hs).trans_lt (by simp)
  calc
    ‖Engine.cmpNu L A0 Y ν n‖ ≤1* volume.real (Engine.M1nu L A0 Y ν):=by
      unfold Engine.cmpNu
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro θ _
      simp [Complex.norm_exp]
    _= volume.real (Engine.M1nu L A0 Y ν):=one_mul _
    _≤4* L^(3* A0) / Y:=measure_M1nu_bound L A0 Y ν hν hL hY
theorem main:EngineHeadPlan.HnuBound:=by
  intro k L A0 ψm T0 ν t a b hν hL hY hψ hsupport
  have hνR:(ν:ℝ)≠ 0:=by exact_mod_cast hν
  constructor
  · unfold EngineEnd.Hnu
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hψ _) (cmpNu_bound L A0 k.Y ν _ hν hL hY.le)
      (norm_nonneg _) (le_trans (abs_nonneg _) (hψ 0))
  · intro ht
    have habs:|-(t:ℝ) / k.Y / (ν:ℝ)| = |(t:ℝ)| / (k.Y* |(ν:ℝ)|):=by
      rw [abs_div,abs_div,abs_neg,abs_of_pos hY,div_div]
    have harg:T0 < |-(t:ℝ) / k.Y / (ν:ℝ)|:=by
      rw [habs,lt_div_iff₀ (mul_pos hY (abs_pos.mpr hνR))]
      nlinarith [ht]
    unfold EngineEnd.Hnu
    rw [hsupport _ (by simpa only [neg_div] using harg)]
    simp
end HeadHnu632
end
section
namespace PrimCore635
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
theorem exists_big_prime_dvd (β:ℤ→ ℂ) (Z:ℝ)
    (hβ:∀ s:ℤ,β s≠ 0→ ∀ p:ℕ,p.Prime→(p:ℝ)≤ Z→ ¬ (p:ℤ)∣ s)
    (a b:ℕ) (m kk r s:ℤ) (hkk:β kk≠ 0) (hs:β s≠ 0)
    (hnp:¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1)) :
    ∃ p:ℕ,Z < (p:ℝ)∧(p:ℤ)∣ (b:ℤ)* m* kk - (a:ℤ)* r* s:=by
  rcases not_and_or.mp hnp with h | h
  · obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd h
    have hpd':(p:ℤ)∣ ((Int.gcd m s:ℕ):ℤ):=Int.natCast_dvd_natCast.mpr hpd
    have hm:(p:ℤ)∣ m:=dvd_trans hpd' (Int.gcd_dvd_left m s)
    have hs':(p:ℤ)∣ s:=dvd_trans hpd' (Int.gcd_dvd_right m s)
    refine ⟨p,?_,?_⟩
    · by_contra hle
      exact hβ s hs p hp (not_lt.mp hle) hs'
    · exact dvd_sub ((hm.mul_left (b:ℤ)).mul_right kk) (hs'.mul_left ((a:ℤ)* r))
  · obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd h
    have hpd':(p:ℤ)∣ ((Int.gcd r kk:ℕ):ℤ):=Int.natCast_dvd_natCast.mpr hpd
    have hr:(p:ℤ)∣ r:=dvd_trans hpd' (Int.gcd_dvd_left r kk)
    have hk:(p:ℤ)∣ kk:=dvd_trans hpd' (Int.gcd_dvd_right r kk)
    refine ⟨p,?_,?_⟩
    · by_contra hle
      exact hβ kk hkk p hp (not_lt.mp hle) hk
    · exact dvd_sub (hk.mul_left ((b:ℤ)* m)) ((hr.mul_left (a:ℤ)).mul_right s)
theorem core_term (k:Kern) (L A0:ℝ) (ν:ℤ) (T0 Z:ℝ) (a b:ℕ) (c:ℂ) (t:ℤ)
    (hν:ν≠ 0) (hY:0 < k.Y) (hab:a≠ b)
    (hψ:∀ u:ℝ,T0 < |u| → k.ψ1 u= 0)
    (hT:T0* |(ν:ℝ)| * k.Y < Z)
    (hZ:|(ν:ℝ)*((a:ℝ) - (b:ℝ))| < Z)
    (hp:c≠ 0→ t≠ 0→ ∃ p:ℕ,Z < (p:ℝ)∧(p:ℤ)∣ t) :
    c*((if t= ν*((a:ℤ) - b) then 1 else 0) - Hnu k L A0 ν t a b) =
      (if t= 0 then -(c* Hnu k L A0 ν 0 a b) else 0):=by
  by_cases ht0:t= 0
  · subst ht0
    have hab':(a:ℤ) - b≠ 0:=sub_ne_zero.mpr (by exact_mod_cast hab)
    have hraw:¬ ((0:ℤ)= ν*((a:ℤ) - b)):=fun h => mul_ne_zero hν hab' h.symm
    rw [if_neg hraw,if_pos rfl]
    ring
  · rw [if_neg ht0]
    by_cases hc:c= 0
    · rw [hc,zero_mul]
    · obtain ⟨p,hZp,hpt⟩:=hp hc ht0
      have htabs:(p:ℝ)≤ |(t:ℝ)|:=by
        have h1:(p:ℤ)≤ |t|:=Int.le_of_dvd (abs_pos.mpr ht0) ((dvd_abs _ _).mpr hpt)
        have h2:((p:ℤ):ℝ)≤((|t|:ℤ):ℝ):=by exact_mod_cast h1
        rw [Int.cast_abs] at h2
        exact_mod_cast h2
      have hraw:¬ (t= ν*((a:ℤ) - b)):=by
        intro h
        have h3:|(t:ℝ)| = |(ν:ℝ)*((a:ℝ) - (b:ℝ))|:=by
          rw [h]
          push_cast
          rfl
        linarith
      have hνpos:0 < |(ν:ℝ)|:=abs_pos.mpr (by exact_mod_cast hν)
      have hψ0:k.ψ1 (-(((t:ℝ) / k.Y) / (ν:ℝ)))= 0:=by
        apply hψ
        rw [abs_neg,abs_div,abs_div,abs_of_pos hY,lt_div_iff₀ hνpos,lt_div_iff₀ hY]
        have h4:T0* |(ν:ℝ)| * k.Y= T0* k.Y* |(ν:ℝ)|:=by ring
        linarith
      have hHnu:Hnu k L A0 ν t a b= 0:=by
        unfold Hnu
        rw [hψ0]
        simp
      rw [if_neg hraw,hHnu]
      ring
theorem term_eq (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (T0 Z:ℝ) (a b:ℕ)
    (hν:ν≠ 0) (hY:0 < k.Y) (hab:a≠ b)
    (hψ:∀ u:ℝ,T0 < |u| → k.ψ1 u= 0)
    (hβ:∀ s:ℤ,β s≠ 0→ ∀ p:ℕ,p.Prime→(p:ℝ)≤ Z→ ¬ (p:ℤ)∣ s)
    (hT:T0* |(ν:ℝ)| * k.Y < Z)
    (hZ:|(ν:ℝ)*((a:ℝ) - (b:ℝ))| < Z)
    (m kk r s:ℤ) :
    Dterm k L A0 ν α β a b m kk r s -
        (if Int.gcd m s= 1∧ Int.gcd r kk= 1 then Dterm k L A0 ν α β a b m kk r s else 0) =
      (if ¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1)∧(b:ℤ)* m* kk - (a:ℤ)* r* s= 0 then
        -(α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s)* Hnu k L A0 ν 0 a b)
      else 0):=by
  by_cases hP:Int.gcd m s= 1∧ Int.gcd r kk= 1
  · rw [if_pos hP,sub_self,if_neg (fun h => h.1 hP)]
  · rw [if_neg hP,sub_zero]
    have hcond:(¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1) ∧
        (b:ℤ)* m* kk - (a:ℤ)* r* s= 0)↔ (b:ℤ)* m* kk - (a:ℤ)* r* s= 0 :=
      ⟨fun h => h.2,fun h => ⟨hP,h⟩⟩
    rw [if_congr hcond rfl rfl]
    unfold Dterm
    apply core_term k L A0 ν T0 Z a b _ _ hν hY hab hψ hT hZ
    intro hc _
    have hkk:β kk≠ 0:=by
      intro h0
      apply hc
      rw [h0]
      ring
    have hs:β s≠ 0:=by
      intro h0
      apply hc
      rw [h0]
      simp
    exact exists_big_prime_dvd β Z hβ a b m kk r s hkk hs hP
theorem main:EngineHeadPlan.PrimCore:=by
  intro k L A0 ν α β M N T0 Z a b hν hY hab hψ hβ hT hZ
  unfold Dfull Dprim
  by_cases hE:k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y)= 0
  · rw [hE]
    simp
  · have hZ':=hZ hE
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun kk _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    exact term_eq k L A0 ν α β T0 Z a b hν hY hab hψ hβ hT hZ' m kk r s
end PrimCore635
end
section
namespace Scales631
open Reg Dirty Engine EngineRoot Finset
lemma group_card {X:Data} {G:Finset (Site X)} (hG:IsG (setup X) G) :
    G.card= X.K*(X.J+1):=by
  classical
  have h:=Finset.card_eq_sum_card_fiberwise
    (f:=fun q:Site X => q.1) (s:=G) (t:=Finset.univ) (by simp)
  calc
    G.card= ∑ i:Fin X.K,(G.filter (fun q => q.1= i)).card:=h
    _= ∑ _i:Fin X.K,(X.J+1):=Finset.sum_congr rfl (fun i _ => hG i)
    _= X.K*(X.J+1):=by simp
lemma prime_cap {K0:ℕ} {hK0:1≤ K0} {c κ θ A0 Cflat cY cθ ηm L:ℝ}
    {ψ:ℝ→ ℝ} {X:Data} {hX:X.K= K0} {k:Kern}
    (h:RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k)
    (i:Fin X.K) (p:ℕ) (hp:p∈ P X i) :
    (p:ℝ)≤ Real.exp (L^ θ):=by
  have hb:p∈ X.band i:=(Finset.mem_filter.mp hp).1
  rw [h.1.1 i] at hb
  have hpN:p≤ ⌊Real.exp (c* X.w i)⌋₊:=by
    have:=Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  calc
    (p:ℝ)≤(⌊Real.exp (c* X.w i)⌋₊:ℕ):=by exact_mod_cast hpN
    _≤ Real.exp (c* X.w i):=Nat.floor_le (le_of_lt (Real.exp_pos _))
    _≤ Real.exp (L^ θ):=Real.exp_le_exp.mpr (h.2.1 i)
lemma omission_cap {X:Data} {G:Finset (Site X)} (hG:IsG (setup X) G)
    {B:ℝ} (hB:∀ q:Site X,(val q:ℝ)≤ Real.exp B)
    {D:ℕ} (hD:IsOmission X G D) :
    (D:ℝ)≤ Real.exp ((X.K:ℝ)*(X.J+1)* B):=by
  classical
  rcases hD with ⟨o,ho,rfl⟩
  have hsub:∏ q∈ G \ Finset.univ.image o,val q≤ ∏ q∈ G,val q:=by
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.sdiff_subset (fun _ _ => Nat.zero_le _)
    intro q _ _
    exact (Finset.mem_filter.mp q.2.2).2.one_lt.le
  calc
    ((∏ q∈ G \ Finset.univ.image o,val q:ℕ):ℝ) ≤
        ((∏ q∈ G,val q:ℕ):ℝ):=by exact_mod_cast hsub
    _= ∏ q∈ G,(val q:ℝ):=by simp only [Nat.cast_prod]
    _≤ ∏ _q∈ G,Real.exp B:=Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun q _ => hB q)
    _= Real.exp B^ G.card:=by rw [Finset.prod_const]
    _= Real.exp ((G.card:ℝ)* B):=(Real.exp_nat_mul B G.card).symm
    _= Real.exp ((X.K:ℝ)*(X.J+1)* B):=by rw [group_card hG]; push_cast; rfl
end Scales631
end
section
namespace Scales631
lemma absorption (a s:ℝ) (ha:1≤ a) (hs:s < 1) :
    ∃ L0:ℝ,1≤ L0∧ ∀ L:ℝ,L0≤ L→ a* L^ s≤ L:=by
  let L0:ℝ:=a^((1 - s)⁻¹)
  have hs0:0 < 1 - s:=by linarith
  have ha0:0≤ a:=by linarith
  have hL01:1≤ L0:=Real.one_le_rpow ha (inv_nonneg.mpr hs0.le)
  refine ⟨L0,hL01,?_⟩
  intro L hL
  have hL1:1≤ L:=hL01.trans hL
  have hL0:0 < L:=by linarith
  have hap:a≤ L^(1-s):=by
    calc
      a= L0^(1-s):=(Real.rpow_inv_rpow ha0 (ne_of_gt hs0)).symm
      _≤ L^(1-s):=Real.rpow_le_rpow (by linarith) hL hs0.le
  calc
    a* L^ s≤ L^(1-s)* L^ s:=mul_le_mul_of_nonneg_right hap (Real.rpow_nonneg hL0.le _)
    _= L^((1-s)+s):=(Real.rpow_add hL0 _ _).symm
    _= L:=by rw [sub_add_cancel,Real.rpow_one]
set_option maxHeartbeats 2200000 in
lemma scalar_scales (K:ℕ) (κ θ C:ℝ) (hκ:0 < κ) (hθ:0 < θ)
    (hs:θ+ κ < 1) (hC:0≤ C) :
    ∃ L0:ℝ,1≤ L0∧ ∀ L:ℝ,L0≤ L→ ∀ J:ℕ,(J:ℝ)≤ L^ κ →
      ∃ n:ℕ,(n:ℝ)≤ L ∧
        (K:ℝ)*(J+1)* L^ θ < (n:ℝ)* Real.log 2 ∧
        (n:ℝ)* Real.log 2+ C* L^ θ≤ L / 6:=by
  let a:ℝ:=6*(1+2* K+ C)
  have hK:0≤(K:ℝ):=Nat.cast_nonneg _
  have ha:1≤ a:=by dsimp [a]; linarith
  obtain ⟨L0,hL01,habs⟩:=absorption a (θ+κ) ha hs
  refine ⟨L0,hL01,?_⟩
  intro L hL J hJ
  have hL1:1≤ L:=hL01.trans hL
  have hLpos:0 < L:=by linarith
  have hθ0:0≤ L^ θ:=Real.rpow_nonneg hLpos.le _
  have hκ1:1≤ L^ κ:=Real.one_le_rpow hL1 hκ.le
  have hs1:1≤ L^(θ+κ):=Real.one_le_rpow hL1 (by linarith)
  have hθs:L^ θ≤ L^(θ+κ):=Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  let S:ℝ:=(K:ℝ)*(J+1)* L^ θ
  have hS0:0≤ S:=by dsimp [S]; positivity
  have hScap:S≤2* K* L^(θ+κ):=by
    have hJcap:(J:ℝ)+1≤2* L^ κ:=by linarith
    have hm:=mul_le_mul_of_nonneg_left hJcap hK
    have hm2:=mul_le_mul_of_nonneg_right hm hθ0
    calc
      S≤(K:ℝ)*(2* L^ κ)* L^ θ:=hm2
      _= 2* K* L^(θ+κ):=by rw [Real.rpow_add hLpos]; ring
  have hlog0:0 < Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hloglo:(1/6:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hloghi:Real.log 2≤1:=by linarith [Real.log_two_lt_d9]
  let n:ℕ:=⌊S / Real.log 2⌋₊ +1
  have hstrict:S < (n:ℝ)* Real.log 2:=by
    have hf:=Nat.lt_floor_add_one (S / Real.log 2)
    have hf':S / Real.log 2 < (n:ℝ):=by simpa [n] using hf
    exact (div_lt_iff₀ hlog0).mp hf'
  have hupper:(n:ℝ)* Real.log 2≤ S+ Real.log 2:=by
    have hf:=Nat.floor_le (div_nonneg hS0 hlog0.le)
    have hf':(n:ℝ) - 1≤ S / Real.log 2:=by simpa [n] using hf
    have hm:=(le_div_iff₀ hlog0).mp hf'
    nlinarith only [hm]
  have hbudget:(n:ℝ)* Real.log 2+ C* L^ θ≤ L / 6:=by
    have hmul:=mul_le_mul_of_nonneg_left hθs hC
    have hab:=habs L hL
    dsimp [a] at hab
    nlinarith only [hupper,hScap,hmul,hloghi,hs1,hab]
  have hnL:(n:ℝ)≤ L:=by
    have hcpos:0≤ C* L^ θ:=mul_nonneg hC hθ0
    have hmul:=mul_le_mul_of_nonneg_left hloglo (Nat.cast_nonneg n:(0:ℝ)≤ n)
    nlinarith only [hbudget,hcpos,hmul]
  exact ⟨n,hnL,hstrict,hbudget⟩
end Scales631
end
section
namespace Scales631
open Reg Dirty Engine EngineRoot
set_option maxHeartbeats 2200000 in
theorem main:EngineHeadPlan.Scales:=by
  intro K0 hK0 c κ θ A0 Cflat cY cθ ηm ψ hc hκ hθ hparam hCflat hcY hcθ
  have hs:θ+ κ < 1:=by linarith
  obtain ⟨L0,hL01,hscalar⟩:=scalar_scales K0 κ θ cθ hκ hθ hs hcθ.le
  refine ⟨Real.exp L0,?_⟩
  intro x hx X hX k M N hroot hJ hN hMN
  have hxpos:0 < x:=(Real.exp_pos L0).trans_le hx
  have hL:L0≤ Real.log x:=by
    have hh:=Real.log_le_log (Real.exp_pos L0) hx
    simpa only [Real.log_exp] using hh
  have hL1:1≤ Real.log x:=hL01.trans hL
  obtain ⟨n,hn,hstrict,hbudget⟩ :=
    hscalar (Real.log x) hL X.J hroot.1.2.2.2.1
  have hY1:1≤ k.Y:=hroot.1.2.2.2.2.1
  have hYpos:0 < k.Y:=by linarith
  have htwo:(2:ℝ)^ n* k.Y≤ x^(1/6:ℝ):=by
    calc
      (2:ℝ)^ n* k.Y= Real.exp ((n:ℝ)* Real.log 2+ Real.log k.Y):=by
        rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2),
          Real.exp_log hYpos]
      _≤ Real.exp (Real.log x / 6):=Real.exp_le_exp.mpr (by linarith [hroot.2.2.1])
      _= x^(1/6:ℝ):=by rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  refine ⟨⟨n,hn,?_,?_⟩,?_⟩
  · by_cases hM:0≤ M
    · calc
        (2:ℝ)^ n* k.Y* M≤ N* M:=mul_le_mul_of_nonneg_right (htwo.trans hN) hM
        _= M* N:=mul_comm _ _
        _≤ x^(2:ℝ):=hMN
    · have hM0:M≤0:=le_of_lt (lt_of_not_ge hM)
      calc
        (2:ℝ)^ n* k.Y* M≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hM0
        _≤ x^(2:ℝ):=Real.rpow_nonneg hxpos.le _
  · intro G hG D hD
    have hcap:=omission_cap hG
      (fun q:Site X => prime_cap hroot q.1 q.2.1 q.2.2) hD
    have hreal:(D:ℝ) < (2:ℝ)^ n:=by
      calc
        (D:ℝ)≤ Real.exp ((K0:ℝ)*(X.J+1)* Real.log x^ θ):=by
          simpa only [hX] using hcap
        _ < Real.exp ((n:ℝ)* Real.log 2):=Real.exp_lt_exp.mpr hstrict
        _= (2:ℝ)^ n:=by rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
    exact_mod_cast hreal
  · intro i p hp
    calc
      (p:ℝ)≤ Real.exp (Real.log x^ θ):=prime_cap hroot i p hp
      _≤ Real.exp (Real.log x^(1-κ)):=Real.exp_le_exp.mpr
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
end Scales631
end
section
namespace AvgP637
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead Function
theorem disc_mid (z:ℂ) (hz:‖z‖ ≤1) :
    ∃ u v:ℂ,‖u‖ = 1∧ ‖v‖ = 1∧ z= (u+ v) / 2:=by
  by_cases h0:z= 0
  · refine ⟨1,-1,by simp,by simp,?_⟩
    rw [h0]; ring
  · have hrpos:0 < ‖z‖:=norm_pos_iff.mpr h0
    have hr2:‖z‖ ^2≤1:=by nlinarith [norm_nonneg z]
    have hs2:Real.sqrt (1 - ‖z‖ ^2)^2= 1 - ‖z‖ ^2:=Real.sq_sqrt (by linarith)
    have hrC:((‖z‖:ℝ):ℂ)≠ 0:=Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hwn:‖z / ((‖z‖:ℝ):ℂ)‖ = 1:=by
      rw [norm_div,Complex.norm_of_nonneg (norm_nonneg z)]
      exact div_self hrpos.ne'
    have hwr:z / ((‖z‖:ℝ):ℂ)*((‖z‖:ℝ):ℂ)= z:=div_mul_cancel₀ z hrC
    refine ⟨z / ((‖z‖:ℝ):ℂ)*(((‖z‖:ℝ):ℂ)+((Real.sqrt (1 - ‖z‖ ^2):ℝ):ℂ)* Complex.I),
      z / ((‖z‖:ℝ):ℂ)*(((‖z‖:ℝ):ℂ)+((-Real.sqrt (1 - ‖z‖ ^2):ℝ):ℂ)* Complex.I),
      ?_,?_,?_⟩
    · rw [norm_mul,hwn,Complex.norm_add_mul_I,hs2,
        show ‖z‖ ^2+(1 - ‖z‖ ^2)= 1 by ring,Real.sqrt_one,one_mul]
    · rw [norm_mul,hwn,Complex.norm_add_mul_I,neg_sq,hs2,
        show ‖z‖ ^2+(1 - ‖z‖ ^2)= 1 by ring,Real.sqrt_one,one_mul]
    · have hsum:z / ((‖z‖:ℝ):ℂ) *
            (((‖z‖:ℝ):ℂ)+((Real.sqrt (1 - ‖z‖ ^2):ℝ):ℂ)* Complex.I) +
          z / ((‖z‖:ℝ):ℂ) *
            (((‖z‖:ℝ):ℂ)+((-Real.sqrt (1 - ‖z‖ ^2):ℝ):ℂ)* Complex.I) =
          2*(z / ((‖z‖:ℝ):ℂ)*((‖z‖:ℝ):ℂ)):=by
        push_cast; ring
      rw [hsum,hwr]; ring
theorem norm_le_of_mid {a b c:ℂ} (h:a= (b+ c) / 2):‖a‖ ≤ ‖b‖ ∨ ‖a‖ ≤ ‖c‖:=by
  have h2:‖a‖ ≤(‖b‖ + ‖c‖) / 2:=by
    have hn2:‖(2:ℂ)‖ = 2:=by simp
    rw [h,norm_div,hn2]
    have:=norm_add_le b c
    linarith
  rcases le_total ‖b‖ ‖c‖ with hbc | hbc
  · right; linarith
  · left; linarith
theorem sig_update_notMem (τ:ℕ→ ℂ) {p n:ℕ} (h:p ∉ n.primeFactors) (z:ℂ) :
    sig (update τ p z) n= sig τ n:=by
  unfold sig
  exact Finset.prod_update_of_notMem h τ z
theorem sig_update_mem (τ:ℕ→ ℂ) {p n:ℕ} (h:p∈ n.primeFactors) (z:ℂ) :
    sig (update τ p z) n= z* ∏ q∈ n.primeFactors.erase p,τ q:=by
  unfold sig
  rw [← Finset.mul_prod_erase _ _ h,update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  exact update_of_ne (Finset.ne_of_mem_erase hq) z τ
theorem term_mid (τ:ℕ→ ℂ) (p n m:ℕ) (hnm:Nat.Coprime n m) (D u v:ℂ) :
    sig (update τ p ((u+ v) / 2)) n*(starRingEnd ℂ) (sig (update τ p ((u+ v) / 2)) m)* D =
      (sig (update τ p u) n*(starRingEnd ℂ) (sig (update τ p u) m)* D +
        sig (update τ p v) n*(starRingEnd ℂ) (sig (update τ p v) m)* D) / 2:=by
  by_cases hn:p∈ n.primeFactors
  · have hm:p ∉ m.primeFactors:=Finset.disjoint_left.mp hnm.disjoint_primeFactors hn
    simp only [sig_update_mem τ hn,sig_update_notMem τ hm]
    ring
  · simp only [sig_update_notMem τ hn]
    by_cases hm:p∈ m.primeFactors
    · simp only [sig_update_mem τ hm,map_mul,map_div₀,map_add,map_ofNat]
      ring
    · simp only [sig_update_notMem τ hm]
      ring
theorem copSum_mid (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (α β:ℤ→ ℂ)
    (τ:ℕ→ ℂ) (p:ℕ) (u v:ℂ) :
    copSum X k L A0 ν M N (update τ p ((u+ v) / 2)) α β =
      (copSum X k L A0 ν M N (update τ p u) α β+ copSum X k L A0 ν M N (update τ p v) α β) / 2:=by
  have key:∀ a b:Tup X,
      (if Nat.Coprime (aval a) (aval b) then
        sig (update τ p ((u+ v) / 2)) (aval a) *
          (starRingEnd ℂ) (sig (update τ p ((u+ v) / 2)) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0) =
      ((if Nat.Coprime (aval a) (aval b) then
          sig (update τ p u) (aval a)*(starRingEnd ℂ) (sig (update τ p u) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0) +
        (if Nat.Coprime (aval a) (aval b) then
          sig (update τ p v) (aval a)*(starRingEnd ℂ) (sig (update τ p v) (aval b)) *
            Dfull k L A0 ν α β M N (aval a) (aval b) else 0)) / 2:=by
    intro a b
    split_ifs with h
    · exact term_mid τ p _ _ h _ u v
    · ring
  have hsum:∀ f g:Tup X→ Tup X→ ℂ,
      ∑ a:Tup X,∑ b:Tup X,(f a b+ g a b) / 2 =
        ((∑ a:Tup X,∑ b:Tup X,f a b)+ ∑ a:Tup X,∑ b:Tup X,g a b) / 2:=by
    intro f g
    simp only [Finset.sum_div,Finset.sum_add_distrib,add_div]
  unfold copSum
  simp only [key]
  rw [hsum]
  ring
theorem mid_induct (F:(ℕ→ ℂ)→ ℂ)
    (hF:∀ (τ:ℕ→ ℂ) (p:ℕ) (u v:ℂ),
      F (update τ p ((u+ v) / 2))= (F (update τ p u)+ F (update τ p v)) / 2)
    (S:Finset ℕ) :
    ∀ τ:ℕ→ ℂ,(∀ p∈ S,‖τ p‖ ≤1) →
      ∃ σ:ℕ→ ℂ,(∀ p∈ S,‖σ p‖ = 1)∧(∀ p,p ∉ S→ σ p= τ p)∧ ‖F τ‖ ≤ ‖F σ‖:=by
  induction S using Finset.induction_on with
  | empty =>
    intro τ _
    exact ⟨τ,fun p hp => absurd hp (Finset.notMem_empty p),fun _ _ => rfl,le_rfl⟩
  | insert p S hpS ih =>
    intro τ hτ
    obtain ⟨u,v,hu,hv,huv⟩:=disc_mid (τ p) (hτ p (Finset.mem_insert_self p S))
    have hmid:F τ= (F (update τ p u)+ F (update τ p v)) / 2:=by
      have h:=hF τ p u v
      rwa [← huv,update_eq_self] at h
    have step:∀ w:ℂ,‖w‖ = 1→ ‖F τ‖ ≤ ‖F (update τ p w)‖ →
        ∃ σ:ℕ→ ℂ,(∀ q∈ insert p S,‖σ q‖ = 1)∧(∀ q,q ∉ insert p S→ σ q= τ q) ∧
          ‖F τ‖ ≤ ‖F σ‖:=by
      intro w hw hle
      have hτ':∀ q∈ S,‖update τ p w q‖ ≤1:=by
        intro q hq
        have hqp:q≠ p:=fun e => hpS (e ▸ hq)
        rw [update_of_ne hqp]
        exact hτ q (Finset.mem_insert_of_mem hq)
      obtain ⟨σ,hσ1,hσ2,hσ3⟩:=ih (update τ p w) hτ'
      refine ⟨σ,?_,?_,le_trans hle hσ3⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with h | h
        · rw [h,hσ2 p hpS,update_self]
          exact hw
        · exact hσ1 q h
      · intro q hq
        have hqS:q ∉ S:=fun h => hq (Finset.mem_insert_of_mem h)
        have hqp:q≠ p:=fun e => hq (e ▸ Finset.mem_insert_self p S)
        rw [hσ2 q hqS,update_of_ne hqp]
    rcases norm_le_of_mid hmid with h | h
    · exact step u hu h
    · exact step v hv h
def S0 (X:Data):Finset ℕ:=Finset.univ.biUnion (fun a:Tup X => (aval a).primeFactors)
theorem sig_congr {τ τ':ℕ→ ℂ} {n:ℕ} (h:∀ q∈ n.primeFactors,τ q= τ' q) :
    sig τ n= sig τ' n :=
  Finset.prod_congr rfl h
theorem copSum_congr (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (α β:ℤ→ ℂ)
    {τ τ':ℕ→ ℂ} (h:∀ q∈ S0 X,τ q= τ' q) :
    copSum X k L A0 ν M N τ α β= copSum X k L A0 ν M N τ' α β:=by
  have hs:∀ a:Tup X,sig τ (aval a)= sig τ' (aval a):=fun a =>
    sig_congr (fun q hq => h q (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ a,hq⟩))
  unfold copSum
  simp only [hs]
theorem main:EngineHeadPlan.Avg:=by
  intro X k L A0 ν M N ξ α β hξ
  obtain ⟨σ0,hσ1,-,hσ3⟩:=mid_induct (fun τ => copSum X k L A0 ν M N τ α β)
    (fun τ p u v => copSum_mid X k L A0 ν M N α β τ p u v) (S0 X) ξ (fun p _ => hξ p)
  refine ⟨fun p => if p∈ S0 X then σ0 p else 1,?_,?_⟩
  · intro p
    dsimp only
    split_ifs with hp
    · exact hσ1 p hp
    · exact norm_one
  · have hc:copSum X k L A0 ν M N σ0 α β =
        copSum X k L A0 ν M N (fun p => if p∈ S0 X then σ0 p else 1) α β :=
      copSum_congr X k L A0 ν M N α β (fun q hq => by simp only [hq,↓reduceIte])
    rw [← hc]
    exact hσ3
end AvgP637
end
section
namespace HeadWeights632
open Dirty EngineEnd
open scoped BigOperators
noncomputable section
lemma prime_coord (X:Data) (a:Tup X) (i:Fin X.K):(a i).val.Prime :=
  (Finset.mem_filter.mp (a i).property).2
lemma vb_nonneg (X:Data) (i:Fin X.K):0≤ Vb X i:=by
  unfold Vb
  exact Finset.sum_nonneg fun p _ => by positivity
lemma aval_pos (X:Data) (a:Tup X):0 < aval a:=by
  unfold aval
  exact Finset.prod_pos fun i _ => (prime_coord X a i).pos
def wt (X:Data) (a:Tup X):ℝ:=∏ i,(1:ℝ) / ((a i).val* Vb X i)
lemma wt_nonneg (X:Data) (a:Tup X):0≤ wt X a:=by
  unfold wt
  exact Finset.prod_nonneg fun i _ => one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (vb_nonneg X i))
lemma wt_factor (X:Data) (a:Tup X) :
    wt X a= ((aval a:ℝ)* ∏ i,Vb X i)⁻¹:=by
  simp only [wt,one_div,Finset.prod_inv_distrib,Finset.prod_mul_distrib,
    aval,Nat.cast_prod]
lemma wt_identity (X:Data) (hV:∀ i,0 < Vb X i) (a b:Tup X) :
    ((∏ i,Vb X i^2:ℝ))⁻¹ =
      (aval a:ℝ)*(aval b:ℝ)*(wt X a* wt X b):=by
  have ha:(aval a:ℝ)≠ 0:=by exact_mod_cast (aval_pos X a).ne'
  have hb:(aval b:ℝ)≠ 0:=by exact_mod_cast (aval_pos X b).ne'
  have hv:(∏ i,Vb X i)≠ 0:=(Finset.prod_pos fun i _ => hV i).ne'
  rw [wt_factor,wt_factor,Finset.prod_pow]
  field_simp
lemma coord_mass (X:Data) (hV:∀ i,0 < Vb X i) (i:Fin X.K) :
    (∑ q:{p:ℕ // p∈ P X i},(1:ℝ) / ((q:ℕ)* Vb X i))= 1:=by
  calc
    (∑ q:{p:ℕ // p∈ P X i},(1:ℝ) / ((q:ℕ)* Vb X i)) =
        (∑ q:{p:ℕ // p∈ P X i},(1:ℝ) / (q:ℕ)) / Vb X i:=by
      simp only [div_mul_eq_div_div,Finset.sum_div]
    _= Vb X i / Vb X i:=by
      congr 1
      simpa only [Vb] using (Finset.sum_coe_sort (P X i) (fun p => (1:ℝ) / p))
    _= 1:=div_self (hV i).ne'
lemma total_mass (X:Data) (hV:∀ i,0 < Vb X i) :
    ∑ a:Tup X,wt X a= 1:=by
  simp only [wt]
  rw [← Fintype.prod_sum (fun (i:Fin X.K) (q:{p:ℕ // p∈ P X i}) =>
    (1:ℝ) / ((q:ℕ)* Vb X i))]
  simp only [coord_mass X hV,Finset.prod_const_one]
lemma marginal (X:Data) (hV:∀ i,0 < Vb X i) (i:Fin X.K)
    (p:ℕ) (hp:p∈ P X i) :
    (∑ a:Tup X,if (a i).val= p then wt X a else 0)= (1:ℝ) / (p* Vb X i):=by
  classical
  let g (j:Fin X.K) (q:{p:ℕ // p∈ P X j}):ℝ :=
    if j= i then (if q.val= p then 1 / (q.val* Vb X j) else 0)
    else 1 / (q.val* Vb X j)
  have hg (a:Tup X) :
      (∏ j,g j (a j))= if (a i).val= p then wt X a else 0:=by
    by_cases ha:(a i).val= p
    · rw [if_pos ha]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj:j= i
      · subst j
        simp [g,ha]
      · simp [g,hj]
    · rw [if_neg ha]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g,ha]
  calc
    (∑ a:Tup X,if (a i).val= p then wt X a else 0) =
        ∑ a:Tup X,∏ j,g j (a j):=by
      apply Finset.sum_congr rfl
      intro a _
      exact (hg a).symm
    _= ∏ j,∑ q:{p:ℕ // p∈ P X j},g j q:=(Fintype.prod_sum g).symm
    _= ∑ q:{p:ℕ // p∈ P X i},g i q:=by
      apply Finset.prod_eq_single i
      · intro j _ hji
        simpa only [g,if_neg hji] using coord_mass X hV j
      · simp
    _= (1:ℝ) / (p* Vb X i):=by
      rw [Fintype.sum_eq_single (⟨p,hp⟩:{p:ℕ // p∈ P X i})]
      · simp [g]
      · intro q hq
        have hqp:q.val≠ p:=fun h => hq (Subtype.ext h)
        simp [g,hqp]
lemma shared_prime (X:Data) (a b:Tup X) (hab:¬ Nat.Coprime (aval a) (aval b)) :
    ∃ i j:Fin X.K,∃ p∈ P X i ∩ P X j,(a i).val= p∧(b j).val= p:=by
  classical
  have hg:Nat.gcd (aval a) (aval b)≠ 1:=by simpa only [Nat.coprime_iff_gcd_eq_one] using hab
  obtain ⟨p,hp,hpg⟩:=Nat.exists_prime_and_dvd hg
  have hpa:p∣ aval a:=hpg.trans (Nat.gcd_dvd_left _ _)
  have hpb:p∣ aval b:=hpg.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨i,_,hi⟩:=(hp.prime.dvd_finsetProd_iff (fun i => (a i).val)).mp hpa
  obtain ⟨j,_,hj⟩:=(hp.prime.dvd_finsetProd_iff (fun j => (b j).val)).mp hpb
  have hai:(a i).val= p:=((prime_coord X a i).eq_one_or_self_of_dvd p hi).resolve_left hp.ne_one |>.symm
  have hbj:(b j).val= p:=((prime_coord X b j).eq_one_or_self_of_dvd p hj).resolve_left hp.ne_one |>.symm
  exact ⟨i,j,p,Finset.mem_inter.mpr ⟨hai ▸ (a i).property,hbj ▸ (b j).property⟩,hai,hbj⟩
end
end HeadWeights632
end
section
namespace HeadCollision632
open Dirty EngineEnd HeadWeights632
open scoped BigOperators
noncomputable section
lemma total_pair_mass (X:Data) (hV:∀ i,0 < Vb X i) :
    (∑ ab:Tup X × Tup X,wt X ab.1* wt X ab.2)= 1:=by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,total_mass X hV,mul_one]
  exact total_mass X hV
lemma event_mass (X:Data) (hV:∀ i,0 < Vb X i) (i j:Fin X.K)
    (p:ℕ) (hp:p∈ P X i ∩ P X j) :
    (∑ ab:Tup X × Tup X,
      if (ab.1 i).val= p∧(ab.2 j).val= p then wt X ab.1* wt X ab.2 else 0) =
      (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=by
  classical
  calc
    (∑ ab:Tup X × Tup X,
      if (ab.1 i).val= p∧(ab.2 j).val= p then wt X ab.1* wt X ab.2 else 0) =
        (∑ a:Tup X,if (a i).val= p then wt X a else 0) *
          (∑ b:Tup X,if (b j).val= p then wt X b else 0):=by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha:(a i).val= p <;> by_cases hb:(b j).val= p <;> simp [ha,hb]
    _= (1 / ((p:ℝ)* Vb X i))*(1 / ((p:ℝ)* Vb X j)):=by
      rw [marginal X hV i p (Finset.mem_inter.mp hp).1,
        marginal X hV j p (Finset.mem_inter.mp hp).2]
    _= (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=by
      simp only [one_div,mul_inv_rev,pow_two]
      ring
set_option maxHeartbeats 2200000 in
lemma bad_mass (X:Data) (hV:∀ i,0 < Vb X i) :
    (∑ ab:Tup X × Tup X,
      if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1* wt X ab.2 else 0) ≤
      ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
        (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=by
  classical
  let e (i j:Fin X.K) (p:ℕ) (ab:Tup X × Tup X):ℝ :=
    if (ab.1 i).val= p∧(ab.2 j).val= p then wt X ab.1* wt X ab.2 else 0
  have he (i j:Fin X.K) (p:ℕ) (ab:Tup X × Tup X):0≤ e i j p ab:=by
    dsimp [e]
    split <;> first | exact mul_nonneg (wt_nonneg X _) (wt_nonneg X _) | exact le_rfl
  have hpt (ab:Tup X × Tup X) :
      (if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1* wt X ab.2 else 0) ≤
        ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,e i j p ab:=by
    by_cases hab:¬ Nat.Coprime (aval ab.1) (aval ab.2)
    · rw [if_pos hab]
      obtain ⟨i,j,p,hp,ha,hb⟩:=shared_prime X ab.1 ab.2 hab
      have h1:e i j p ab≤ ∑ q∈ P X i ∩ P X j,e i j q ab :=
        Finset.single_le_sum (fun q _ => he i j q ab) hp
      have h2:(∑ q∈ P X i ∩ P X j,e i j q ab) ≤
          ∑ l:Fin X.K,∑ q∈ P X i ∩ P X l,e i l q ab :=
        Finset.single_le_sum (f:=fun l:Fin X.K =>
          ∑ q∈ P X i ∩ P X l,e i l q ab)
          (fun l _ => Finset.sum_nonneg fun q _ => he i l q ab) (Finset.mem_univ j)
      have h3:(∑ l:Fin X.K,∑ q∈ P X i ∩ P X l,e i l q ab) ≤
          ∑ k:Fin X.K,∑ l:Fin X.K,∑ q∈ P X k ∩ P X l,e k l q ab :=
        Finset.single_le_sum (f:=fun k:Fin X.K =>
          ∑ l:Fin X.K,∑ q∈ P X k ∩ P X l,e k l q ab)
          (fun k _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun q _ => he k l q ab) (Finset.mem_univ i)
      have hei:e i j p ab= wt X ab.1* wt X ab.2:=by simp [e,ha,hb]
      rw [hei] at h1
      exact h1.trans (h2.trans h3)
    · rw [if_neg hab]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.sum_nonneg fun p _ => he i j p ab
  calc
    (∑ ab:Tup X × Tup X,
      if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1* wt X ab.2 else 0) ≤
        ∑ ab:Tup X × Tup X,∑ i:Fin X.K,∑ j:Fin X.K,
          ∑ p∈ P X i ∩ P X j,e i j p ab:=Finset.sum_le_sum fun ab _ => hpt ab
    _= ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
          ∑ ab:Tup X × Tup X,e i j p ab:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _= ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
          (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p hp
      exact event_mass X hV i j p hp
end
end HeadCollision632
end
section
namespace HeadPairs632
open Dirty EngineEnd HeadWeights632 HeadCollision632
open scoped BigOperators
noncomputable section
lemma count_to_mass (X:Data) (hV:∀ i,0 < Vb X i) (Y:ℝ) (hY:0≤ Y)
    (s:Finset (Tup X × Tup X))
    (hs:∀ ab∈ s,(aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y) :
    ((∏ i,Vb X i^2:ℝ))⁻¹*(s.card:ℝ) ≤
      16* Y^2* ∑ ab∈ s,wt X ab.1* wt X ab.2:=by
  classical
  calc
    ((∏ i,Vb X i^2:ℝ))⁻¹*(s.card:ℝ) =
        ∑ _ab∈ s,((∏ i,Vb X i^2:ℝ))⁻¹:=by simp [mul_comm]
    _≤ ∑ ab∈ s,16* Y^2*(wt X ab.1* wt X ab.2):=by
      apply Finset.sum_le_sum
      intro ab hab
      rw [wt_identity X hV ab.1 ab.2]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
      have hmul:=mul_le_mul (hs ab hab).1 (hs ab hab).2
        (Nat.cast_nonneg (aval ab.2)) (by positivity:(0:ℝ)≤4* Y)
      nlinarith
    _= 16* Y^2* ∑ ab∈ s,wt X ab.1* wt X ab.2:=by rw [Finset.mul_sum]
set_option maxHeartbeats 2200000 in
theorem main:EngineHeadPlan.PairCount:=by
  classical
  intro X Y hY
  have hsum0:0≤ ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
      (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply Finset.sum_nonneg
    intro p _
    exact one_div_nonneg.mpr (mul_nonneg (mul_nonneg (sq_nonneg _) (vb_nonneg X i)) (vb_nonneg X j))
  by_cases hv0:∃ i:Fin X.K,Vb X i= 0
  · obtain ⟨i,hi⟩:=hv0
    have hz:(∏ j:Fin X.K,Vb X j^2:ℝ)= 0:=by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp only [hz,inv_zero,zero_mul]
    exact ⟨by positivity,mul_nonneg (by positivity) hsum0⟩
  · have hV:∀ i,0 < Vb X i:=fun i => lt_of_le_of_ne (vb_nonneg X i)
        (Ne.symm (fun hi => hv0 ⟨i,hi⟩))
    constructor
    · let s:=Finset.univ.filter (fun ab:Tup X × Tup X =>
          (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)
      have hs:∀ ab∈ s,(aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y :=
        fun ab hab => (Finset.mem_filter.mp hab).2
      have hm:(∑ ab∈ s,wt X ab.1* wt X ab.2)≤1:=by
        calc
          (∑ ab∈ s,wt X ab.1* wt X ab.2) ≤
              ∑ ab:Tup X × Tup X,wt X ab.1* wt X ab.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ab _ _ => mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
          _= 1:=total_pair_mass X hV
      exact (count_to_mass X hV Y hY s hs).trans
        (by simpa using mul_le_mul_of_nonneg_left hm (by positivity:(0:ℝ)≤16* Y^2))
    · let s:=Finset.univ.filter (fun ab:Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
          (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)
      let b:=Finset.univ.filter (fun ab:Tup X × Tup X =>
          ¬ Nat.Coprime (aval ab.1) (aval ab.2))
      have hs:∀ ab∈ s,(aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y :=
        fun ab hab => (Finset.mem_filter.mp hab).2.2
      have hsb:s ⊆ b:=by
        intro ab hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hab).2.1⟩
      have hm:(∑ ab∈ s,wt X ab.1* wt X ab.2) ≤
          ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
            (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=by
        calc
          (∑ ab∈ s,wt X ab.1* wt X ab.2)≤ ∑ ab∈ b,wt X ab.1* wt X ab.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsb
              (fun ab _ _ => mul_nonneg (wt_nonneg X _) (wt_nonneg X _))
          _= (∑ ab:Tup X × Tup X,
              if ¬ Nat.Coprime (aval ab.1) (aval ab.2) then wt X ab.1* wt X ab.2 else 0):=by
            exact Finset.sum_filter _ _
          _≤ _:=bad_mass X hV
      exact (count_to_mass X hV Y hY s hs).trans
        (mul_le_mul_of_nonneg_left hm (by positivity))
end
end HeadPairs632
end
section
namespace Prim635
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
theorem scalar_bound (θ δ cθ B L:ℝ) (hθ:0 < θ) (hδ:0 < δ) (hcθ:0 < cθ)
    (hL:(cθ+ |Real.log B| +1)^ δ⁻¹+1≤ L) :
    cθ* L^ θ+ Real.log B < L^(θ+ δ):=by
  set C:ℝ:=cθ+ |Real.log B| +1 with hC
  have hC0:0 < C:=by
    have:=abs_nonneg (Real.log B)
    linarith
  have hR0:0≤ C^ δ⁻¹:=Real.rpow_nonneg hC0.le _
  have hL1:1≤ L:=by linarith
  have hL0:0 < L:=by linarith
  have hLδ:C < L^ δ:=by
    have h1:(C^ δ⁻¹)^ δ < L^ δ:=Real.rpow_lt_rpow hR0 (by linarith) hδ
    rwa [Real.rpow_inv_rpow hC0.le hδ.ne'] at h1
  have hLθ:1≤ L^ θ:=Real.one_le_rpow hL1 hθ.le
  rw [Real.rpow_add hL0]
  have h2:L^ θ* C < L^ θ* L^ δ:=mul_lt_mul_of_pos_left hLδ (by linarith)
  have h3:|Real.log B| +1≤(|Real.log B| +1)* L^ θ:=by
    have h4:0≤ |Real.log B| +1:=by
      have:=abs_nonneg (Real.log B)
      linarith
    nlinarith
  have h5:Real.log B≤ |Real.log B|:=le_abs_self _
  have h6:L^ θ* C= cθ* L^ θ+(|Real.log B| +1)* L^ θ:=by
    rw [hC]
    ring
  linarith
theorem exp_bound (θ δ cθ B L Y:ℝ) (hθ:0 < θ) (hδ:0 < δ) (hcθ:0 < cθ) (hB:0 < B)
    (hY:0 < Y) (hlogY:Real.log Y≤ cθ* L^ θ)
    (hL:(cθ+ |Real.log B| +1)^ δ⁻¹+1≤ L) :
    B* Y < Real.exp (L^(θ+ δ)):=by
  have h1:=scalar_bound θ δ cθ B L hθ hδ hcθ hL
  have h2:Real.exp (cθ* L^ θ+ Real.log B) < Real.exp (L^(θ+ δ)):=Real.exp_lt_exp.mpr h1
  rw [Real.exp_add,Real.exp_log hB] at h2
  have h3:Y≤ Real.exp (cθ* L^ θ):=by
    rw [← Real.exp_log hY]
    exact Real.exp_le_exp.mpr hlogY
  have h4:B* Y≤ B* Real.exp (cθ* L^ θ):=mul_le_mul_of_nonneg_left h3 hB.le
  have h5:B* Real.exp (cθ* L^ θ)= Real.exp (cθ* L^ θ)* B:=by ring
  linarith
theorem aval_ne_one (X:Data) (hK:0 < X.K) (a:Tup X):aval a≠ 1:=by
  intro h1
  let i0:Fin X.K:=⟨0,hK⟩
  have hmem:(a i0).1∈ P X i0:=(a i0).2
  have hp:(a i0).1.Prime:=(Finset.mem_filter.mp hmem).2
  have hd:(a i0).1∣ aval a:=Finset.dvd_prod_of_mem (fun i => (a i).1) (Finset.mem_univ i0)
  rw [h1] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)
theorem supp_bounds (η:ℝ→ ℝ) (Y n:ℝ) (hY:0 < Y)
    (hη:∀ x,(x < 1 ∨ 4 < x)→ η x= 0) (hn:η (n / Y)≠ 0) :
    Y≤ n∧ n≤4* Y:=by
  have h1:1≤ n / Y:=by
    by_contra h
    exact hn (hη _ (Or.inl (not_le.mp h)))
  have h2:n / Y≤4:=by
    by_contra h
    exact hn (hη _ (Or.inr (not_le.mp h)))
  rw [le_div_iff₀ hY,one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1,h2⟩
set_option maxHeartbeats 2200000 in
theorem main (hcore:EngineHeadPlan.PrimCore):EngineHeadPlan.Prim:=by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ _hsm _hcs _hψm hψT _hψ4 hν _hc hκ hθ hθκ
    _hE0 _hA0 _hKE _hCf _hcY hcθ _hv0
  have hνpos:0 < |(ν:ℝ)|:=abs_pos.mpr (by exact_mod_cast hν)
  set B:ℝ:=(|T0| +3)* |(ν:ℝ)| with hBdef
  have hB:0 < B:=by
    have:=abs_nonneg T0
    have h3:0 < |T0| +3:=by linarith
    exact mul_pos h3 hνpos
  set δ:ℝ:=1 - κ - θ with hδdef
  have hδ:0 < δ:=by
    rw [hδdef]
    linarith
  refine ⟨Real.exp ((cθ+ |Real.log B| +1)^ δ⁻¹+1),?_⟩
  intro x hx X hX k M N Sa Sb α β hR _hJ _hV _hM _hN _hMN _hα _hSa hβ _hSb a b hab
  obtain ⟨hBH,_hw,hlogY,_hcmp,_hηm,hηs,hψeq⟩:=hR
  have hY1:1≤ k.Y:=hBH.2.2.2.2.1
  have hY:0 < k.Y:=by linarith
  have hxpos:0 < x:=lt_of_lt_of_le (Real.exp_pos _) hx
  have hL:(cθ+ |Real.log B| +1)^ δ⁻¹+1≤ Real.log x:=by
    have:=Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hexp:1 - κ= θ+ δ:=by
    rw [hδdef]
    ring
  have hkey:B* k.Y < Real.exp (Real.log x^(1 - κ)):=by
    rw [hexp]
    exact exp_bound θ δ cθ B (Real.log x) k.Y hθ hδ hcθ hB hY hlogY hL
  have hBY:|(ν:ℝ)| *(|T0| * k.Y)+ |(ν:ℝ)| *(3* k.Y)= B* k.Y:=by
    rw [hBdef]
    ring
  have hTY:0≤ |(ν:ℝ)| *(|T0| * k.Y) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) hY.le)
  have h3Y:0≤ |(ν:ℝ)| *(3* k.Y):=mul_nonneg (abs_nonneg _) (by linarith)
  apply hcore k (Real.log x) A0 ν α β M N T0 (Real.exp (Real.log x^(1 - κ))) (aval a) (aval b)
    hν hY
  ·
    intro hEq
    rw [hEq,Nat.coprime_self] at hab
    exact aval_ne_one X (by omega) b hab
  ·
    intro u hu
    rw [hψeq]
    exact hψT u hu
  ·
    intro s hs p hp hpZ
    exact (hβ s hs).2.2 p hp hpZ
  ·
    have h1:T0* |(ν:ℝ)| * k.Y≤ |(ν:ℝ)| *(|T0| * k.Y):=by
      have h2:T0≤ |T0|:=le_abs_self T0
      have h3:0≤ |(ν:ℝ)| * k.Y:=mul_nonneg (abs_nonneg _) hY.le
      nlinarith
    linarith
  ·
    intro hE
    have ha:=supp_bounds k.η k.Y (aval a:ℝ) hY hηs (left_ne_zero_of_mul hE)
    have hb:=supp_bounds k.η k.Y (aval b:ℝ) hY hηs (right_ne_zero_of_mul hE)
    have hd:|(aval a:ℝ) - (aval b:ℝ)| ≤3* k.Y:=by
      rw [abs_sub_le_iff]
      constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
    have h1:|(ν:ℝ)*((aval a:ℝ) - (aval b:ℝ))| ≤ |(ν:ℝ)| *(3* k.Y):=by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    linarith
end Prim635
end
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
abbrev PairPos:=(ℕ × ℕ) × (ℕ × ℕ)
noncomputable def tau (n:ℕ):ℝ:=(Nat.divisors n).card
noncomputable def A (M:ℝ):Finset ℕ:=Finset.Icc 1 ⌊2*M⌋₊
noncomputable def Pbox (M N:ℝ):Finset (ℕ × ℕ):=(A M).product (A N)
noncomputable def Bbox (M N:ℝ):Finset PairPos :=
  (Pbox M N).product (Pbox M N)
def prod1 (q:PairPos):ℕ:=q.1.1*q.1.2
def prod2 (q:PairPos):ℕ:=q.2.1*q.2.2
noncomputable def wt (α β:ℤ→ ℂ) (q:PairPos):ℝ :=
  ‖α (q.1.1:ℤ)‖ * ‖α (q.2.1:ℤ)‖ *
    ‖β (q.1.2:ℤ)‖ * ‖β (q.2.2:ℤ)‖
def detval (a b:ℕ) (q:PairPos):ℤ :=
  (b:ℤ)*(prod1 q:ℤ) - (a:ℤ)*(prod2 q:ℤ)
def Raw (ν:ℤ) (a b:ℕ) (q:PairPos):Prop :=
  rawQ ν a b (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ)
def Det (ν:ℤ) (a b:ℕ) (q:PairPos):Prop :=
  Nat.Coprime a b∧ detval a b q= ν*((a:ℤ)-b)
noncomputable def RF (M N:ℝ) (ν:ℤ) (l h:ℕ):Finset (ℕ × ℕ) :=
  (Pbox M N).filter (fun p => ((p.1*p.2:ℕ):ℤ)= (l:ℤ)*(h:ℤ)-ν)
noncomputable def CF (M N:ℝ) (n:ℕ):Finset (ℕ × ℕ) :=
  (Pbox M N).filter (fun p => p.1*p.2= n)
noncomputable def E (D a b:ℕ) (W:ℝ):Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 D).product (Finset.Icc 1 D)).filter
    (fun uv => |(b:ℝ)*(uv.1:ℝ)-(a:ℝ)*(uv.2:ℝ)| ≤ W)
end PairBound641
end
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
lemma int_nat_Icc (T:ℝ) (hT:0≤ T) :
    Finset.Icc (1:ℤ) ⌊T⌋ = (Finset.Icc (1:ℕ) ⌊T⌋₊).map
      ⟨fun n:ℕ => (n:ℤ),Nat.cast_injective⟩:=by
  ext z
  simp only [Finset.mem_Icc,Finset.mem_map,Function.Embedding.coeFn_mk]
  rw [← Int.natCast_floor_eq_floor hT]
  constructor
  · intro h
    refine ⟨z.toNat,?_,Int.toNat_of_nonneg (by omega)⟩
    omega
  · rintro ⟨n,hn,rfl⟩
    exact_mod_cast hn
lemma box_cast_sum (M N:ℝ) (hM:0≤ M) (hN:0≤ N)
    (F:ℤ→ ℤ→ ℤ→ ℤ→ ℝ) :
  (∑ m∈ Finset.Icc (1:ℤ) ⌊2*M⌋,
    ∑ kk∈ Finset.Icc (1:ℤ) ⌊2*N⌋,
    ∑ r∈ Finset.Icc (1:ℤ) ⌊2*M⌋,
    ∑ s∈ Finset.Icc (1:ℤ) ⌊2*N⌋,F m kk r s) =
  ∑ q∈ Bbox M N,F (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ):=by
  rw [int_nat_Icc (2*M) (by positivity),int_nat_Icc (2*N) (by positivity)]
  simp only [Finset.sum_map,Function.Embedding.coeFn_mk,Bbox,Pbox,A,
    Finset.product_eq_sprod]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
lemma wt_nonneg (α β:ℤ→ ℂ) (q:PairPos):0≤ wt α β q:=by
  unfold wt
  positivity
lemma wt_le (Sa Sb:ℝ) (α β:ℤ→ ℂ)
    (hα:∀ z,‖α z‖ ≤ Sa) (hβ:∀ z,‖β z‖ ≤ Sb) (q:PairPos) :
    wt α β q≤(Sa*Sb)^2:=by
  have ha:0≤ Sa:=(norm_nonneg _).trans (hα 0)
  have hb:0≤ Sb:=(norm_nonneg _).trans (hβ 0)
  calc
    _≤ Sa* Sa* Sb* Sb:=by
      exact mul_le_mul (mul_le_mul (mul_le_mul (hα _) (hα _) (norm_nonneg _) ha)
        (hβ _) (norm_nonneg _) (by positivity)) (hβ _) (norm_nonneg _) (by positivity)
    _= _:=by ring
lemma nu_one (ν:ℤ) (hν:ν≠ 0):1≤ |(ν:ℝ)|:=by
  have h:1≤ ν.natAbs:=Int.natAbs_pos.mpr hν
  have hh:(1:ℤ)≤ |ν|:=by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  exact_mod_cast hh
lemma pair_products (M N:ℝ) (hM:0 < M) (hN:0 < N)
    (p:ℕ × ℕ) (hp:p∈ Pbox M N) :
    1≤ p.1* p.2∧(p.1* p.2:ℕ)≤ ⌊4*(M*N)⌋₊ ∧
    ((p.1*p.2:ℕ):ℝ)≤4*(M*N):=by
  rcases Finset.mem_product.mp hp with ⟨hm,hk⟩
  rcases Finset.mem_Icc.mp hm with ⟨hm0,hm1⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk0,hk1⟩
  have hm2:(p.1:ℝ)≤2*M:=(Nat.le_floor_iff (by positivity)).mp hm1
  have hk2:(p.2:ℝ)≤2*N:=(Nat.le_floor_iff (by positivity)).mp hk1
  have hb:((p.1*p.2:ℕ):ℝ)≤4*(M*N):=by
    push_cast
    nlinarith [mul_le_mul hm2 hk2 (Nat.cast_nonneg p.2) (by positivity:0≤2*M)]
  exact ⟨Nat.mul_pos hm0 hk0,(Nat.le_floor_iff (by positivity)).mpr hb,hb⟩
lemma CF_le_tau (M N:ℝ) (n:ℕ):((CF M N n).card:ℝ)≤ tau n:=by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun p:ℕ × ℕ => p.1)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
    rcases Finset.mem_product.mp hp with ⟨hm,hk⟩
    have hm0:=(Finset.mem_Icc.mp hm).1
    have hk0:=(Finset.mem_Icc.mp hk).1
    exact Nat.mem_divisors.mpr ⟨⟨p.2,he.symm⟩,by nlinarith⟩
  · intro p hp q hq heq
    have ep:=(Finset.mem_filter.mp hp).2
    have eq:=(Finset.mem_filter.mp hq).2
    have hp0:=(Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hp).1).1).1
    apply Prod.ext heq
    apply Nat.eq_of_mul_eq_mul_left hp0
    simpa only [heq] using ep.trans eq.symm
lemma RF_le_tau (M N:ℝ) (ν:ℤ) (l h:ℕ) :
    ((RF M N ν l h).card:ℝ)≤ tau (((l:ℤ)*(h:ℤ)-ν).toNat):=by
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (CF_le_tau M N _)
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp,he⟩
  apply Finset.mem_filter.mpr ⟨hp,?_⟩
  rw [← he,Int.toNat_natCast]
lemma weighted_indicator_le {ι:Type*} (s:Finset ι) (P:ι→ Prop)
    (w:ι→ ℝ) (C:ℝ) (hw:∀ q∈ s,w q≤ C) :
    (∑ q∈ s,w q*(if P q then 1 else 0))≤ C*(s.filter P).card:=by
  calc
    _= ∑ q∈ s.filter P,w q:=by simp [Finset.sum_filter]
    _≤ ∑ _q∈ s.filter P,C:=Finset.sum_le_sum fun q hq => hw q (Finset.mem_filter.mp hq).1
    _= _:=by simp [mul_comm]
end PairBound641
end
section
namespace PairBound641
open Classical
lemma log21_lt_four:Real.log (21:ℝ) < 4:=by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  have h:=Real.sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤4) 4
  norm_num [Finset.sum_range_succ] at h
  linarith
lemma log_cube_scale (X U:ℝ) (hX:1 < X)
    (hU:1≤ U) (hUX:U≤21*X) :
    0≤1+Real.log U∧(1+Real.log U)^3≤(5+Real.log X)^3:=by
  have hp:0≤1+Real.log U:=by linarith [Real.log_nonneg hU]
  refine ⟨hp,pow_le_pow_left₀ hp ?_ 3⟩
  have hl:=Real.log_le_log (by linarith:0 < U) hUX
  rw [Real.log_mul (by norm_num:(21:ℝ)≠ 0) (by linarith:X≠ 0)] at hl
  linarith [log21_lt_four]
lemma power_scale (X Y:ℝ) (hX:0 < X) (hY:0 < Y) (hYX:Y^4≤ X) :
    (21*X)^(3/4:ℝ)≤10*(X/Y):=by
  have hyroot:Y≤ X^(1/4:ℝ):=by
    have h:=Real.rpow_le_rpow (by positivity:0≤ Y^4) hYX (by norm_num:(0:ℝ)≤1/4)
    rw [← Real.rpow_natCast_mul hY.le 4 (1/4:ℝ)] at h
    norm_num at h
    exact h
  have hprod:X^(3/4:ℝ)* Y≤ X:=by
    calc
      _≤ X^(3/4:ℝ)* X^(1/4:ℝ):=mul_le_mul_of_nonneg_left hyroot (Real.rpow_nonneg hX.le _)
      _= X:=by rw [← Real.rpow_add hX]; norm_num
  have hsmall:X^(3/4:ℝ)≤ X/Y:=(le_div_iff₀ hY).mpr hprod
  have hconst:(21:ℝ)^(3/4:ℝ)≤10:=by
    have h:=Real.rpow_le_rpow (by norm_num:(0:ℝ)≤21^3)
      (by norm_num:(21:ℝ)^3≤10^4) (by norm_num:(0:ℝ)≤1/4)
    rw [← Real.rpow_natCast_mul (by norm_num:(0:ℝ)≤21) 3 (1/4:ℝ),
      ← Real.rpow_natCast_mul (by norm_num:(0:ℝ)≤10) 4 (1/4:ℝ)] at h
    norm_num at h ⊢
    exact h
  rw [Real.mul_rpow (by norm_num:(0:ℝ)≤21) hX.le]
  exact mul_le_mul hconst hsmall (Real.rpow_nonneg hX.le _) (by norm_num)
lemma shifted_square_bound (hTau1:EngineHeadPlan.Tau1)
    (X Y:ℝ) (ν:ℤ) (l:ℕ)
    (hX:1 < X) (hY:1≤ Y) (hYX:Y^4≤ X)
    (hνX:|(ν:ℝ)| < X) (hl:1≤ l) (hlY:(l:ℝ)≤4*Y)
    (hgcd:Int.gcd (l:ℤ) ν= 1) :
    (∑ h∈ Finset.Icc 1 ⌊5*X/Y⌋₊,tau (((l:ℤ)*(h:ℤ)-ν).toNat)^2) ≤
      60*(X/Y)*(5+Real.log X)^3:=by
  have hY0:0 < Y:=by linarith
  have hX0:0 < X:=by linarith
  have hYX':Y≤ X:=by
    have h1:Y≤ Y^4:=by nlinarith [sq_nonneg (Y^2-1),sq_nonneg (Y-1)]
    exact h1.trans hYX
  have hXY:1≤ X/Y:=(le_div_iff₀ hY0).mpr (by simpa using hYX')
  let H:ℕ:=⌊5*X/Y⌋₊
  have hH:(H:ℝ)≤5*X/Y:=Nat.floor_le (by positivity)
  rw [mul_div_assoc] at hH
  have hH1:1≤ H:=(Nat.le_floor_iff (by positivity)).mpr (by
    have:1≤5*X/Y:=by rw [mul_div_assoc]; nlinarith
    simpa using this)
  have hl1:(1:ℝ)≤ l:=by exact_mod_cast hl
  have hH1r:(1:ℝ)≤ H:=by exact_mod_cast hH1
  have hU1:1≤(l:ℝ)*(H:ℝ)+|(ν:ℝ)|:=by
    nlinarith [abs_nonneg (ν:ℝ)]
  have hU:(l:ℝ)*(H:ℝ)+|(ν:ℝ)| ≤21*X:=by
    have hm:=mul_le_mul hlY hH (Nat.cast_nonneg H) (by positivity:0≤4*Y)
    have he:4*Y*(5*(X/Y))= 20*X:=by field_simp; ring
    rw [he] at hm
    linarith
  have hp:=(Real.rpow_le_rpow (by positivity) hU (by norm_num:(0:ℝ)≤3/4)).trans
    (power_scale X Y hX0 hY0 hYX)
  have hlog:=log_cube_scale X _ hX hU1 hU
  have hc:=hlog.2
  have hc0:0≤(1+Real.log ((l:ℝ)*(H:ℝ)+|(ν:ℝ)|))^3:=pow_nonneg hlog.1 3
  have hsum:=hTau1 l H ν hl hgcd
  change (∑ h∈ Finset.Icc 1 H,tau (((l:ℤ)*(h:ℤ)-ν).toNat)^2)≤ _ at hsum
  apply hsum.trans
  calc
    _≤(60*(X/Y))*(5+Real.log X)^3:=by
      apply mul_le_mul _ hc hc0
        (by positivity)
      nlinarith
    _= _:=rfl
lemma unshifted_square_bound (hTau2:Tau2Stmt.Tau2) (X:ℝ) (hX:1 < X) :
    (∑ j∈ Finset.Icc 1 ⌊4*X⌋₊,(tau j)^2)≤4*X*(5+Real.log X)^3:=by
  have h:=hTau2 (4*X) (by linarith)
  apply h.trans
  exact mul_le_mul_of_nonneg_left
    (log_cube_scale X (4*X) hX (by linarith) (by linarith)).2 (by linarith)
end PairBound641
end
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
lemma raw_quotient (M N Y:ℝ) (ν:ℤ) (a b:ℕ)
    (hM:0 < M) (hN:0 < N) (hY:0 < Y)
    (ha:Y≤(a:ℝ)) (hνX:|(ν:ℝ)| < M*N)
    (q:PairPos) (hq:q∈ Bbox M N) (hr:Raw ν a b q) :
    ∃ h:ℕ,h∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊ ∧
      q.1∈ RF M N ν a h∧ q.2∈ RF M N ν b h:=by
  rcases Finset.mem_product.mp hq with ⟨hqp,hqr⟩
  obtain ⟨j,hj,he1,he2⟩:=hr
  let h:=j.toNat
  have hjc:(h:ℤ)= j:=Int.toNat_of_nonneg hj.le
  have h1:1≤ h:=by omega
  have he1r:(a:ℝ)*(h:ℝ)= ((q.1.1*q.1.2:ℕ):ℝ)+(ν:ℝ):=by
    have hh:(a:ℤ)*(h:ℤ)= ((q.1.1*q.1.2:ℕ):ℤ)+ν:=by
      simpa only [hjc,Nat.cast_mul] using he1.symm
    exact_mod_cast hh
  have hup:=(pair_products M N hM hN q.1 hqp).2.2
  have hbound:(h:ℝ)≤5*(M*N)/Y:=by
    apply (le_div_iff₀ hY).mpr
    have haH:=mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg h)
    have hv:=le_abs_self (ν:ℝ)
    nlinarith
  refine ⟨h,Finset.mem_Icc.mpr ⟨h1,(Nat.le_floor_iff (by positivity)).mpr hbound⟩,?_,?_⟩
  · apply Finset.mem_filter.mpr ⟨hqp,?_⟩
    simp only [hjc,Nat.cast_mul]
    linear_combination he1
  · apply Finset.mem_filter.mpr ⟨hqr,?_⟩
    simp only [hjc,Nat.cast_mul]
    linear_combination he2
lemma raw_card_le_divisor_squares (M N Y:ℝ) (ν:ℤ) (a b:ℕ)
    (hM:0 < M) (hN:0 < N) (hY:0 < Y)
    (ha:Y≤(a:ℝ)) (hνX:|(ν:ℝ)| < M*N) :
    (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      ((∑ h∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊,tau (((a:ℤ)*(h:ℤ)-ν).toNat)^2) +
       (∑ h∈ Finset.Icc 1 ⌊5*(M*N)/Y⌋₊,tau (((b:ℤ)*(h:ℤ)-ν).toNat)^2)) / 2:=by
  let I:=Finset.Icc 1 ⌊5*(M*N)/Y⌋₊
  have hs:(Bbox M N).filter (Raw ν a b) ⊆ I.biUnion
      (fun h => (RF M N ν a h).product (RF M N ν b h)):=by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq,hr⟩
    obtain ⟨h,hi,ha,hb⟩:=raw_quotient M N Y ν a b hM hN hY ha hνX q hq hr
    exact Finset.mem_biUnion.mpr ⟨h,hi,Finset.mem_product.mpr ⟨ha,hb⟩⟩
  have hh:=(Finset.card_le_card hs).trans Finset.card_biUnion_le
  have hreal:(((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      ∑ h∈ I,((RF M N ν a h).card:ℝ)*((RF M N ν b h).card:ℝ):=by
    simp only [Finset.product_eq_sprod,Finset.card_product] at hh
    exact_mod_cast hh
  apply hreal.trans
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  have hh:=mul_le_mul (RF_le_tau M N ν a h) (RF_le_tau M N ν b h)
    (Nat.cast_nonneg _) (by unfold tau; positivity)
  nlinarith [sq_nonneg (tau (((a:ℤ)*(h:ℤ)-ν).toNat)-tau (((b:ℤ)*(h:ℤ)-ν).toNat))]
lemma raw_card_bound (hTau1:EngineHeadPlan.Tau1)
    (M N Y:ℝ) (ν:ℤ) (a b:ℕ)
    (hν:ν≠ 0) (hM:0 < M) (hN:0 < N)
    (hνX:|(ν:ℝ)| < M*N) (hY:1≤ Y) (hYX:Y^4≤ M*N)
    (ha0:Y≤(a:ℝ)) (ha1:(a:ℝ)≤4*Y)
    (hb0:Y≤(b:ℝ)) (hb1:(b:ℝ)≤4*Y)
    (hga:Int.gcd (a:ℤ) ν= 1) (hgb:Int.gcd (b:ℤ) ν= 1) :
    (((Bbox M N).filter (Raw ν a b)).card:ℝ) ≤
      60*((M*N)/Y)*(5+Real.log (M*N))^3:=by
  have hX:1 < M*N:=lt_of_le_of_lt (nu_one ν hν) hνX
  have ha:1≤ a:=by exact_mod_cast (hY.trans ha0)
  have hb:1≤ b:=by exact_mod_cast (hY.trans hb0)
  have h1:=shifted_square_bound hTau1 (M*N) Y ν a hX hY hYX hνX ha ha1 hga
  have h2:=shifted_square_bound hTau1 (M*N) Y ν b hX hY hYX hνX hb hb1 hgb
  have h3:=raw_card_le_divisor_squares M N Y ν a b hM hN (by linarith) ha0 hνX
  linarith
lemma weighted_raw_bound (hTau1:EngineHeadPlan.Tau1)
    (M N Y Sa Sb:ℝ) (ν:ℤ) (a b:ℕ) (α β:ℤ→ ℂ)
    (hν:ν≠ 0) (hM:0 < M) (hN:0 < N)
    (hνX:|(ν:ℝ)| < M*N) (hY:1≤ Y) (hYX:Y^4≤ M*N)
    (ha0:Y≤(a:ℝ)) (ha1:(a:ℝ)≤4*Y)
    (hb0:Y≤(b:ℝ)) (hb1:(b:ℝ)≤4*Y)
    (hga:Int.gcd (a:ℤ) ν= 1) (hgb:Int.gcd (b:ℤ) ν= 1)
    (hα:∀ z,‖α z‖ ≤ Sa) (hβ:∀ z,‖β z‖ ≤ Sb) :
    (∑ q∈ Bbox M N,wt α β q*(if Raw ν a b q then 1 else 0)) ≤
      60*(Sa*Sb)^2*((M*N)/Y)*(5+Real.log (M*N))^3:=by
  apply (weighted_indicator_le _ _ _ ((Sa*Sb)^2) (fun q _ => wt_le Sa Sb α β hα hβ q)).trans
  have h:=mul_le_mul_of_nonneg_left
    (raw_card_bound hTau1 M N Y ν a b hν hM hN hνX hY hYX ha0 ha1 hb0 hb1 hga hgb)
    (sq_nonneg (Sa*Sb))
  convert! h using 1 <;> ring
end PairBound641
end
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
lemma raw_cross (ν:ℤ) (a b:ℕ) (m kk r s:ℤ)
    (h:rawQ ν a b m kk r s) :
    (b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b):=by
  obtain ⟨h,_hp,hm,hr⟩:=h
  have hc:(b:ℤ)*(m* kk+ ν)= (a:ℤ)*(r* s+ ν):=by
    rw [hm,hr]
    ring
  linear_combination hc
lemma raw_iff_cross (ν:ℤ) (a b:ℕ) (m kk r s:ℤ)
    (ha:0 < a) (hab:Nat.Coprime a b) (hp:0 < m* kk+ ν) :
    rawQ ν a b m kk r s ↔
      (b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b):=by
  constructor
  · exact raw_cross ν a b m kk r s
  · intro hx
    have hc:(b:ℤ)*(m* kk+ ν)= (a:ℤ)*(r* s+ ν):=by
      linear_combination hx
    have hd:(a:ℤ)∣ (b:ℤ)*(m* kk+ ν):=⟨r* s+ ν,hc⟩
    have hg:Int.gcd (a:ℤ) (b:ℤ)= 1:=by
      simpa only [Int.gcd_natCast_natCast] using hab
    obtain ⟨h,hm⟩:=Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    have haZ:0 < (a:ℤ):=by exact_mod_cast ha
    have hh:0 < h:=by
      by_contra hn
      have hn':h≤0:=le_of_not_gt hn
      have hnp:=mul_nonpos_of_nonneg_of_nonpos haZ.le hn'
      omega
    refine ⟨h,hh,hm,?_⟩
    apply mul_left_cancel₀ (ne_of_gt haZ)
    calc
      (a:ℤ)*(r* s+ ν)= (b:ℤ)*(m* kk+ ν):=hc.symm
      _= (a:ℤ)*((b:ℤ)* h):=by rw [hm]; ring
lemma supported_positive (ν:ℤ) (M N:ℝ) (m kk:ℤ)
    (hM:0 < M) (hN:0 < N) (hν:|(ν:ℝ)| < M* N)
    (hm:M≤(m:ℝ)) (hk:N≤(kk:ℝ)) :
    0 < m* kk+ ν:=by
  have hprod:M* N≤(m:ℝ)*(kk:ℝ) :=
    mul_le_mul hm hk hN.le (hM.le.trans hm)
  have habs:-(ν:ℝ)≤ |(ν:ℝ)|:=neg_le_abs _
  have hreal:(0:ℝ) < (m:ℝ)*(kk:ℝ)+(ν:ℝ):=by linarith
  exact_mod_cast hreal
lemma weighted_det_le_raw (M N Y:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (a b:ℕ)
    (hM:0 < M) (hN:0 < N) (hY:1≤ Y)
    (ha:Y≤(a:ℝ)) (hνX:|(ν:ℝ)| < M*N)
    (hsα:∀ m,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2*M)
    (hsβ:∀ s,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2*N) (q:PairPos) :
    wt α β q*(if Det ν a b q then 1 else 0) ≤
      wt α β q*(if Raw ν a b q then 1 else 0):=by
  by_cases hw:wt α β q= 0
  · simp [hw]
  by_cases hd:Det ν a b q
  · have ham:α (q.1.1:ℤ)≠ 0:=by intro h; simp [wt,h] at hw
    have hbk:β (q.1.2:ℤ)≠ 0:=by intro h; simp [wt,h] at hw
    have hp:=supported_positive ν M N (q.1.1:ℤ) (q.1.2:ℤ)
      hM hN hνX (hsα _ ham).1 (hsβ _ hbk).1
    have ha0:0 < a:=by exact_mod_cast (lt_of_lt_of_le (by linarith:(0:ℝ) < Y) ha)
    have hr:Raw ν a b q:=by
      apply (raw_iff_cross ν a b _ _ _ _ ha0 hd.1 hp).mpr
      simpa only [detval,prod1,prod2,Nat.cast_mul,mul_assoc] using hd.2
    simp [hd,hr]
  · simp only [hd,if_false,mul_zero]
    exact mul_nonneg (wt_nonneg α β q) (by split <;> norm_num)
lemma two_raw_bound (hTau1:EngineHeadPlan.Tau1)
    (M N Y Sa Sb:ℝ) (ν:ℤ) (a b:ℕ) (α β:ℤ→ ℂ)
    (hν:ν≠ 0) (hM:0 < M) (hN:0 < N)
    (hνX:|(ν:ℝ)| < M*N) (hY:1≤ Y) (hYX:Y^4≤ M*N)
    (ha0:Y≤(a:ℝ)) (ha1:(a:ℝ)≤4*Y)
    (hb0:Y≤(b:ℝ)) (hb1:(b:ℝ)≤4*Y)
    (hga:Int.gcd (a:ℤ) ν= 1) (hgb:Int.gcd (b:ℤ) ν= 1)
    (hα:∀ z,‖α z‖ ≤ Sa) (hβ:∀ z,‖β z‖ ≤ Sb)
    (hsα:∀ m,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2*M)
    (hsβ:∀ s,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2*N) :
    (∑ q∈ Bbox M N,wt α β q *
      ((if Raw ν a b q then 1 else 0)+(if Det ν a b q then 1 else 0))) ≤
      120*(Sa*Sb)^2*((M*N)/Y)*(5+Real.log (M*N))^3:=by
  have hr:=weighted_raw_bound hTau1 M N Y Sa Sb ν a b α β hν hM hN hνX hY hYX
    ha0 ha1 hb0 hb1 hga hgb hα hβ
  have hd:(∑ q∈ Bbox M N,wt α β q*(if Det ν a b q then 1 else 0)) ≤
      ∑ q∈ Bbox M N,wt α β q*(if Raw ν a b q then 1 else 0):=by
    apply Finset.sum_le_sum
    intro q _
    exact weighted_det_le_raw M N Y ν α β a b hM hN hY ha0 hνX hsα hsβ q
  simp only [mul_add,Finset.sum_add_distrib]
  linarith
end PairBound641
end
section
namespace PairBound641
open Classical
lemma nat_card_le_diameter (s:Finset ℕ) (d:ℝ) (hd:0≤ d)
    (hdiam:∀ x∈ s,∀ y∈ s,(y:ℝ)-(x:ℝ)≤ d):(s.card:ℝ)≤ d+1:=by
  by_cases hs:s.Nonempty
  · let p:=s.min' hs
    let q:=s.max' hs
    have hp:p∈ s:=Finset.min'_mem s hs
    have hq:q∈ s:=Finset.max'_mem s hs
    have hpq:p≤ q:=Finset.min'_le s q hq
    have hsub:s ⊆ Finset.Icc p q:=by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le s x hx,Finset.le_max' s x hx⟩
    have hcard:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hnat:s.card+ p≤ q+1:=by omega
    have hr:(s.card:ℝ)+(p:ℝ)≤(q:ℝ)+1:=by exact_mod_cast hnat
    have hd':=hdiam p hp q hq
    linarith
  · have:s= ∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp [this]
    linarith
lemma strip_degree (D c d u:ℕ) (Y W:ℝ)
    (hY:0 < Y) (hd:Y≤(d:ℝ)) (hW:0≤ W) :
    (((Finset.Icc 1 D).filter
      (fun v:ℕ => |(c:ℝ)*(u:ℝ)-(d:ℝ)*(v:ℝ)| ≤ W)).card:ℝ)≤2*W/Y+1:=by
  apply nat_card_le_diameter _ _ (by positivity)
  intro v hv w hw
  have hv':=abs_le.mp (Finset.mem_filter.mp hv).2
  have hw':=abs_le.mp (Finset.mem_filter.mp hw).2
  apply (le_div_iff₀ hY).mpr
  by_cases h:(v:ℝ)≤ w
  · have hm:=mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)
    nlinarith
  · have:(w:ℝ)-(v:ℝ)≤0:=by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg this hY.le]
lemma window_degrees (D a b:ℕ) (Y T0 nν:ℝ)
    (hY:0 < Y) (hT0:0≤ T0) (hn:0≤ nν)
    (ha:Y≤(a:ℝ)) (hb:Y≤(b:ℝ)) :
    (∀ u∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter
        (fun v:ℕ => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)).card:ℝ)≤2*T0*nν+1) ∧
    (∀ v∈ Finset.Icc 1 D,
      (((Finset.Icc 1 D).filter
        (fun u:ℕ => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)).card:ℝ)≤2*T0*nν+1):=by
  have he:2*(T0*nν*Y)/Y+1= 2*T0*nν+1:=by field_simp
  constructor
  · intro u _
    simpa only [he] using strip_degree D b a u Y (T0*nν*Y) hY ha (by positivity)
  · intro v _
    have h:=strip_degree D a b v Y (T0*nν*Y) hY hb (by positivity)
    simpa only [abs_sub_comm,he] using h
lemma edge_square_bound (I:Finset ℕ) (rel:ℕ→ ℕ→ Prop)
    (C0:ℝ) (f:ℕ→ ℝ)
    (hrow:∀ u∈ I,((I.filter (rel u)).card:ℝ)≤ C0)
    (hcol:∀ v∈ I,((I.filter (fun u => rel u v)).card:ℝ)≤ C0) :
    (∑ uv∈(I.product I).filter (fun uv => rel uv.1 uv.2),f uv.1*f uv.2) ≤
      C0* ∑ j∈ I,(f j)^2:=by
  let E:=(I.product I).filter (fun uv => rel uv.1 uv.2)
  have hleft:(∑ uv∈ E,(f uv.1)^2)≤ C0* ∑ j∈ I,(f j)^2:=by
    calc
      _= ∑ u∈ I,((I.filter (rel u)).card:ℝ)*(f u)^2:=by
        simp only [E,Finset.sum_filter,Finset.product_eq_sprod]
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_filter]
        simp
      _≤ ∑ u∈ I,C0*(f u)^2:=Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_right (hrow u hu) (sq_nonneg _)
      _= _:=(Finset.mul_sum ..).symm
  have hright:(∑ uv∈ E,(f uv.2)^2)≤ C0* ∑ j∈ I,(f j)^2:=by
    calc
      _= ∑ v∈ I,((I.filter (fun u => rel u v)).card:ℝ)*(f v)^2:=by
        simp only [E,Finset.sum_filter,Finset.product_eq_sprod]
        rw [Finset.sum_product,Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp
      _≤ ∑ v∈ I,C0*(f v)^2:=Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_right (hcol v hv) (sq_nonneg _)
      _= _:=(Finset.mul_sum ..).symm
  have hpt:(∑ uv∈ E,2*(f uv.1*f uv.2)) ≤
      ∑ uv∈ E,((f uv.1)^2+(f uv.2)^2):=by
    apply Finset.sum_le_sum
    intro uv _
    nlinarith [sq_nonneg (f uv.1-f uv.2)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hpt
  change (∑ uv∈ E,_)≤ _
  linarith
lemma box_relation_le (M N:ℝ) (hM:0 < M) (hN:0 < N)
    (rel:ℕ→ ℕ→ Prop) :
    (((Bbox M N).filter (fun q => rel (prod1 q) (prod2 q))).card:ℝ) ≤
      ∑ uv∈((Finset.Icc 1 ⌊4*(M*N)⌋₊).product (Finset.Icc 1 ⌊4*(M*N)⌋₊)).filter
        (fun uv => rel uv.1 uv.2),tau uv.1* tau uv.2:=by
  let I:=Finset.Icc 1 ⌊4*(M*N)⌋₊
  let E:=(I.product I).filter (fun uv => rel uv.1 uv.2)
  have hsub:(Bbox M N).filter (fun q => rel (prod1 q) (prod2 q)) ⊆
      E.biUnion (fun uv => (CF M N uv.1).product (CF M N uv.2)):=by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq,hr⟩
    rcases Finset.mem_product.mp hq with ⟨h1,h2⟩
    have hp1:=pair_products M N hM hN q.1 h1
    have hp2:=pair_products M N hM hN q.2 h2
    refine Finset.mem_biUnion.mpr ⟨(prod1 q,prod2 q),?_,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp1.1,hp1.2.1⟩,Finset.mem_Icc.mpr ⟨hp2.1,hp2.2.1⟩⟩,hr⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1,rfl⟩,
        Finset.mem_filter.mpr ⟨h2,rfl⟩⟩
  have hc:=(Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hr:(((Bbox M N).filter (fun q => rel (prod1 q) (prod2 q))).card:ℝ) ≤
      ∑ uv∈ E,((CF M N uv.1).card:ℝ)*((CF M N uv.2).card:ℝ):=by
    simp only [Finset.product_eq_sprod,Finset.card_product] at hc
    exact_mod_cast hc
  apply hr.trans
  apply Finset.sum_le_sum
  intro uv _
  exact mul_le_mul (CF_le_tau M N _) (CF_le_tau M N _) (Nat.cast_nonneg _) (by unfold tau; positivity)
lemma window_count_bound (M N Y T0 nν:ℝ) (a b:ℕ)
    (hM:0 < M) (hN:0 < N) (hY:0 < Y)
    (hT0:0≤ T0) (hn:0≤ nν)
    (ha:Y≤(a:ℝ)) (hb:Y≤(b:ℝ)) :
    (((Bbox M N).filter (fun q => |(detval a b q:ℝ)| ≤ T0*nν*Y)).card:ℝ) ≤
      (2*T0*nν+1)* ∑ j∈ Finset.Icc 1 ⌊4*(M*N)⌋₊,(tau j)^2:=by
  have h1:=box_relation_le M N hM hN
    (fun u v => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y)
  have hd:=window_degrees ⌊4*(M*N)⌋₊ a b Y T0 nν hY hT0 hn ha hb
  have h2:=edge_square_bound (Finset.Icc 1 ⌊4*(M*N)⌋₊)
    (fun u v => |(b:ℝ)*u-(a:ℝ)*v| ≤ T0*nν*Y) (2*T0*nν+1) tau hd.1 hd.2
  simpa only [detval,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using h1.trans h2
end PairBound641
end
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
lemma Hnu_pointwise (hHnu:EngineHeadPlan.HnuBound)
    (k:Kern) (L A0 ψm T0:ℝ) (ν:ℤ) (a b:ℕ)
    (hν:ν≠ 0) (hL:0≤ L) (hY:0 < k.Y)
    (hψ:∀ u,|k.ψ1 u| ≤ ψm)
    (hcut:∀ u,T0 < |u| → k.ψ1 u= 0) :
    0≤ ψm∧0≤ L^(3*A0:ℝ)∧0≤ ψm*(4*L^(3*A0:ℝ)/k.Y) ∧
    ∀ t:ℤ,‖Hnu k L A0 ν t a b‖ ≤
      ψm*(4*L^(3*A0:ℝ)/k.Y) *
        (if |(t:ℝ)| ≤ T0* |(ν:ℝ)| * k.Y then 1 else 0):=by
  have hψ0:0≤ ψm:=(abs_nonneg _).trans (hψ 0)
  have hR:0≤ L^(3*A0:ℝ):=Real.rpow_nonneg hL _
  refine ⟨hψ0,hR,by positivity,?_⟩
  intro t
  have h:=hHnu k L A0 ψm T0 ν t a b hν hL hY hψ hcut
  split_ifs with ht
  · simpa using h.1
  · rw [h.2 (lt_of_not_ge ht)]
    simp
set_option maxHeartbeats 2200000 in
lemma weighted_comparison_bound
    (hTau2:Tau2Stmt.Tau2) (hHnu:EngineHeadPlan.HnuBound)
    (k:Kern) (L A0 ψm T0:ℝ) (ν:ℤ) (M N Sa Sb:ℝ)
    (α β:ℤ→ ℂ) (a b:ℕ)
    (hν:ν≠ 0) (hL:0≤ L) (hY:1≤ k.Y) (hT0:0≤ T0)
    (hψ:∀ u,|k.ψ1 u| ≤ ψm)
    (hcut:∀ u,T0 < |u| → k.ψ1 u= 0)
    (hM:0 < M) (hN:0 < N) (hνX:|(ν:ℝ)| < M*N)
    (hα:∀ z,‖α z‖ ≤ Sa) (hβ:∀ z,‖β z‖ ≤ Sb)
    (ha:k.Y≤(a:ℝ)) (hb:k.Y≤(b:ℝ)) :
    (∑ q∈ Bbox M N,wt α β q* ‖Hnu k L A0 ν (detval a b q) a b‖) ≤
      16*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 *
        ψm*(2*T0*|(ν:ℝ)|+1)*L^(3*A0:ℝ):=by
  have hY0:0 < k.Y:=by linarith
  have hX:1 < M*N:=lt_of_le_of_lt (nu_one ν hν) hνX
  obtain ⟨hψ0,hR0,hC0,hpt⟩:=Hnu_pointwise hHnu k L A0 ψm T0 ν a b hν hL hY0 hψ hcut
  let S:ℝ:=(Sa*Sb)^2
  let C:ℝ:=ψm*(4*L^(3*A0:ℝ)/k.Y)
  let P:PairPos→ Prop:=fun q => |(detval a b q:ℝ)| ≤ T0* |(ν:ℝ)| * k.Y
  have hSC:0≤ S*C:=mul_nonneg (sq_nonneg _) hC0
  have hB:(∑ q∈ Bbox M N,wt α β q* ‖Hnu k L A0 ν (detval a b q) a b‖) ≤
      S*C*((Bbox M N).filter P).card:=by
    calc
      _≤ ∑ q∈ Bbox M N,(S*C)*(if P q then 1 else 0):=by
        apply Finset.sum_le_sum
        intro q _
        have h:=mul_le_mul (wt_le Sa Sb α β hα hβ q) (hpt (detval a b q))
          (norm_nonneg _) (sq_nonneg _)
        simpa only [S,C,P,mul_assoc] using h
      _= ∑ q∈(Bbox M N).filter P,S*C:=by simp only [Finset.sum_filter,mul_ite,mul_one,mul_zero]
      _= _:=by simp [mul_comm]
  have hc:=window_count_bound M N k.Y T0 |(ν:ℝ)| a b hM hN hY0 hT0 (abs_nonneg _) ha hb
  have ht:=unshifted_square_bound hTau2 (M*N) hX
  have hB0:0≤2*T0*|(ν:ℝ)|+1:=by positivity
  calc
    _≤ S*C*((Bbox M N).filter P).card:=hB
    _≤ S*C*((2*T0*|(ν:ℝ)|+1)* ∑ j∈ Finset.Icc 1 ⌊4*(M*N)⌋₊,(tau j)^2) :=
      mul_le_mul_of_nonneg_left hc hSC
    _≤ S*C*((2*T0*|(ν:ℝ)|+1)*(4*(M*N)*(5+Real.log (M*N))^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hB0) hSC
    _= _:=by dsimp [S,C]; ring
end PairBound641
end
section
namespace PairBound641
open Classical
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
theorem pairBound_of (hTau1:EngineHeadPlan.Tau1) (hTau2:Tau2Stmt.Tau2)
    (hHnu:EngineHeadPlan.HnuBound):EngineHeadPlan.PairBound:=by
  intro k L A0 ψm T0 ν M N Sa Sb α β a b hν hL hY hT0 hψ hcut hM hN hνX hYX hsα hα hsβ hβ
    ha0 ha1 hb0 hb1 hga hgb
  have h16:=two_raw_bound hTau1 M N k.Y Sa Sb ν a b α β hν hM hN hνX hY hYX ha0 ha1 hb0 hb1
    hga hgb hα hβ hsα hsβ
  have h24:=weighted_comparison_bound hTau2 hHnu k L A0 ψm T0 ν M N Sa Sb α β a b hν hL hY hT0
    hψ hcut hM hN hνX hα hβ ha0 hb0
  rw [box_cast_sum M N hM.le hN.le]
  calc _= ∑ q∈ Bbox M N,
          (wt α β q*((if Raw ν a b q then (1:ℝ) else 0)+(if Det ν a b q then 1 else 0)) +
            wt α β q* ‖Hnu k L A0 ν (detval a b q) a b‖):=by
        apply Finset.sum_congr rfl
        intro q _
        have hdet:((b:ℤ)*(q.1.1:ℤ)*(q.1.2:ℤ) - (a:ℤ)*(q.2.1:ℤ)*(q.2.2:ℤ)) =
            detval a b q:=by
          simp only [detval,prod1,prod2]; push_cast; ring
        have e1:(if rawQ ν a b (q.1.1:ℤ) (q.1.2:ℤ) (q.2.1:ℤ) (q.2.2:ℤ) then (1:ℝ) else 0) =
            (if Raw ν a b q then 1 else 0):=if_congr Iff.rfl rfl rfl
        have e2:(if Nat.Coprime a b∧(b:ℤ)*(q.1.1:ℤ)*(q.1.2:ℤ) - (a:ℤ)*(q.2.1:ℤ)*(q.2.2:ℤ)
              = ν*((a:ℤ) - b) then (1:ℝ) else 0)= (if Det ν a b q then 1 else 0) :=
          if_congr (by rw [hdet]; rfl) rfl rfl
        rw [e1,e2,hdet]
        simp only [wt]
        ring
    _= (∑ q∈ Bbox M N,
          wt α β q*((if Raw ν a b q then (1:ℝ) else 0)+(if Det ν a b q then 1 else 0))) +
        ∑ q∈ Bbox M N,wt α β q* ‖Hnu k L A0 ν (detval a b q) a b‖:=Finset.sum_add_distrib
    _≤120*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3 +
        16*(Sa*Sb)^2*((M*N)/k.Y)*(5+Real.log (M*N))^3* ψm*(2*T0*|(ν:ℝ)|+1)*L^(3*A0:ℝ) :=
          add_le_add h16 h24
    _= _:=by ring
end PairBound641
end
section
namespace T0Cnt643
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
theorem tau_mul_le (m n:ℕ) :
    (m* n).divisors.card≤ m.divisors.card* n.divisors.card:=by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le
theorem tau_prod_le {ι:Type} [DecidableEq ι] (s:Finset ι) (f:ι→ ℕ)
    (hf:∀ i∈ s,(f i).Prime):(∏ i∈ s,f i).divisors.card≤2^ s.card:=by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    have hp:(f i).Prime:=hf i (Finset.mem_insert_self i s)
    have h2:(f i).divisors.card= 2:=by
      rw [Nat.Prime.divisors hp,Finset.card_pair hp.one_lt.ne]
    have ih':=ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    calc ((f i)* ∏ j∈ s,f j).divisors.card
        ≤(f i).divisors.card*(∏ j∈ s,f j).divisors.card:=tau_mul_le _ _
      _≤2*2^ s.card:=by rw [h2]; exact Nat.mul_le_mul_left 2 ih'
      _= 2^ s.card*2:=by ring
theorem tau_aval_le (X:Data) (a:Tup X):(aval a).divisors.card≤2^ X.K:=by
  have hpr:∀ i∈(Finset.univ:Finset (Fin X.K)),((a i).1).Prime:=by
    intro i _
    have h:=(a i).2
    simp only [Dirty.P,Finset.mem_filter] at h
    exact h.2
  have:=tau_prod_le (Finset.univ:Finset (Fin X.K)) (fun i => (a i).1) hpr
  simpa [aval] using this
set_option maxHeartbeats 2200000 in
theorem count_le (A B:ℕ) (hcop:Nat.Coprime A B) (hA:1≤ A) (p q:ℤ) (T:ℕ)
    (hT:∀ j:ℕ,(A:ℤ)*(j:ℤ)≤ p* q→ j≤ T) :
    (∑ m∈ Finset.Icc (1:ℤ) p,∑ kk∈ Finset.Icc (1:ℤ) q,∑ r∈ Finset.Icc (1:ℤ) p,
      ∑ s∈ Finset.Icc (1:ℤ) q,
        (if (B:ℤ)* m* kk - (A:ℤ)* r* s= 0 then (1:ℝ) else 0)) ≤
    ∑ j∈ Finset.Icc 1 T,((A* j).divisors.card:ℝ)*((B* j).divisors.card:ℝ):=by
  classical
  set box:Finset (ℤ × ℤ × ℤ × ℤ) :=
    Finset.Icc (1:ℤ) p ×ˢ (Finset.Icc (1:ℤ) q ×ˢ (Finset.Icc (1:ℤ) p ×ˢ Finset.Icc (1:ℤ) q))
    with hbox
  set S:=box.filter
    (fun x:ℤ × ℤ × ℤ × ℤ => (B:ℤ)* x.1* x.2.1 - (A:ℤ)* x.2.2.1* x.2.2.2= 0) with hS
  have hsum:(∑ m∈ Finset.Icc (1:ℤ) p,∑ kk∈ Finset.Icc (1:ℤ) q,∑ r∈ Finset.Icc (1:ℤ) p,
      ∑ s∈ Finset.Icc (1:ℤ) q,
        (if (B:ℤ)* m* kk - (A:ℤ)* r* s= 0 then (1:ℝ) else 0))= (S.card:ℝ):=by
    rw [hS,← Finset.sum_boole,hbox]
    simp only [Finset.sum_product]
  rw [hsum]
  have hApos:(0:ℤ) < A:=by exact_mod_cast hA
  have hcopZ:IsCoprime (A:ℤ) (B:ℤ):=Nat.isCoprime_iff_coprime.mpr hcop
  let jf:ℤ × ℤ × ℤ × ℤ→ ℕ:=fun x => (x.1* x.2.1).toNat / A
  have key:∀ x∈ S,1≤ x.1∧1≤ x.2.1∧1≤ x.2.2.1∧1≤ x.2.2.2 ∧
      x.1* x.2.1= (A:ℤ)*(jf x:ℤ)∧ x.2.2.1* x.2.2.2= (B:ℤ)*(jf x:ℤ) ∧
      1≤ jf x∧ jf x≤ T:=by
    intro x hx
    rw [hS,Finset.mem_filter,hbox] at hx
    simp only [Finset.mem_product,Finset.mem_Icc] at hx
    obtain ⟨⟨⟨hm1,hmp⟩,⟨hk1,hkq⟩,⟨hr1,hrp⟩,⟨hs1,hsq⟩⟩,heq⟩:=hx
    have heq':(B:ℤ)*(x.1* x.2.1)= (A:ℤ)*(x.2.2.1* x.2.2.2):=by linear_combination heq
    have hdvd:(A:ℤ)∣ x.1* x.2.1:=by
      have h1:(A:ℤ)∣ (B:ℤ)*(x.1* x.2.1):=⟨x.2.2.1* x.2.2.2,heq'⟩
      exact hcopZ.dvd_of_dvd_mul_left h1
    obtain ⟨c,hc⟩:=hdvd
    have hmk:0 < x.1* x.2.1:=by positivity
    have hcpos:0 < c:=by
      by_contra h
      have h:c≤0:=not_lt.mp h
      have:(A:ℤ)* c≤0:=mul_nonpos_of_nonneg_of_nonpos hApos.le h
      linarith
    have hjf:jf x= c.toNat:=by
      show (x.1* x.2.1).toNat / A= c.toNat
      rw [hc]
      have h2:((A:ℤ)* c).toNat= A* c.toNat:=by
        have h3:(((A* c.toNat:ℕ):ℤ))= (A:ℤ)* c:=by
          push_cast
          rw [Int.toNat_of_nonneg hcpos.le]
        rw [← h3,Int.toNat_natCast]
      rw [h2,Nat.mul_div_cancel_left _ (by omega)]
    have hcj:(jf x:ℤ)= c:=by rw [hjf]; exact Int.toNat_of_nonneg hcpos.le
    refine ⟨hm1,hk1,hr1,hs1,by rw [hcj]; exact hc,?_,?_,?_⟩
    · rw [hcj]
      have h1:(A:ℤ)*(x.2.2.1* x.2.2.2)= (A:ℤ)*((B:ℤ)* c):=by
        rw [← heq',hc]; ring
      exact mul_left_cancel₀ hApos.ne' h1
    · have:(1:ℤ)≤(jf x:ℤ):=by rw [hcj]; omega
      exact_mod_cast this
    · apply hT
      rw [hcj,← hc]
      exact mul_le_mul hmp hkq (by omega) (by omega)
  have hmaps:Set.MapsTo jf (S:Set (ℤ × ℤ × ℤ × ℤ)) (Finset.Icc 1 T:Set ℕ):=by
    intro x hx
    obtain ⟨-,-,-,-,-,-,h1,h2⟩:=key x hx
    simp only [Finset.coe_Icc,Set.mem_Icc]
    exact ⟨h1,h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  apply Finset.sum_le_sum
  intro j hj
  have hj1:1≤ j:=(Finset.mem_Icc.1 hj).1
  let g:ℤ × ℤ × ℤ × ℤ→ ℕ × ℕ:=fun x => (x.1.toNat,x.2.2.1.toNat)
  have hfib:∀ x∈ S.filter (fun x => jf x= j),1≤ x.1∧1≤ x.2.1∧1≤ x.2.2.1 ∧
      1≤ x.2.2.2∧ x.1* x.2.1= (A:ℤ)*(j:ℤ)∧ x.2.2.1* x.2.2.2= (B:ℤ)*(j:ℤ):=by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨h1,h2,h3,h4,h5,h6,-,-⟩:=key x hx.1
    rw [hx.2] at h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  have hcard:(S.filter (fun x => jf x= j)).card ≤
      ((A* j).divisors ×ˢ (B* j).divisors).card:=by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hfib x hx
      simp only [Finset.coe_product,Set.mem_prod,Finset.mem_coe,Nat.mem_divisors]
      have e1:((x.1.toNat:ℕ):ℤ)= x.1:=Int.toNat_of_nonneg (by omega)
      have e2:((x.2.1.toNat:ℕ):ℤ)= x.2.1:=Int.toNat_of_nonneg (by omega)
      have e3:((x.2.2.1.toNat:ℕ):ℤ)= x.2.2.1:=Int.toNat_of_nonneg (by omega)
      have e4:((x.2.2.2.toNat:ℕ):ℤ)= x.2.2.2:=Int.toNat_of_nonneg (by omega)
      have hA':A* j= x.1.toNat* x.2.1.toNat:=by
        have:((A* j:ℕ):ℤ)= ((x.1.toNat* x.2.1.toNat:ℕ):ℤ):=by
          push_cast; rw [e1,e2,h5]
        exact_mod_cast this
      have hB':B* j= x.2.2.1.toNat* x.2.2.2.toNat:=by
        have:((B* j:ℕ):ℤ)= ((x.2.2.1.toNat* x.2.2.2.toNat:ℕ):ℤ):=by
          push_cast; rw [e3,e4,h6]
        exact_mod_cast this
      have p1:0 < x.1.toNat:=Int.lt_toNat.mpr (by omega)
      have p2:0 < x.2.1.toNat:=Int.lt_toNat.mpr (by omega)
      have p3:0 < x.2.2.1.toNat:=Int.lt_toNat.mpr (by omega)
      have p4:0 < x.2.2.2.toNat:=Int.lt_toNat.mpr (by omega)
      have hpos1:0 < x.1.toNat* x.2.1.toNat:=Nat.mul_pos p1 p2
      have hpos2:0 < x.2.2.1.toNat* x.2.2.2.toNat:=Nat.mul_pos p3 p4
      refine ⟨⟨⟨x.2.1.toNat,hA'⟩,by rw [hA']; exact hpos1.ne'⟩,
        ⟨⟨x.2.2.2.toNat,hB'⟩,by rw [hB']; exact hpos2.ne'⟩⟩
    · intro x hx y hy hxy
      obtain ⟨hx1,hx2,hx3,hx4,hx5,hx6⟩:=hfib x hx
      obtain ⟨hy1,hy2,hy3,hy4,hy5,hy6⟩:=hfib y hy
      simp only [g,Prod.mk.injEq] at hxy
      obtain ⟨h1,h3⟩:=hxy
      have e1:x.1= y.1:=by
        have h:=congrArg (fun n:ℕ => (n:ℤ)) h1
        rwa [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at h
      have e3:x.2.2.1= y.2.2.1:=by
        have h:=congrArg (fun n:ℕ => (n:ℤ)) h3
        rwa [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)] at h
      have e2:x.2.1= y.2.1:=by
        have h:x.1* x.2.1= x.1* y.2.1:=by rw [hx5,e1,hy5]
        exact mul_left_cancel₀ (by omega) h
      have e4:x.2.2.2= y.2.2.2:=by
        have h:x.2.2.1* x.2.2.2= x.2.2.1* y.2.2.2:=by rw [hx6,e3,hy6]
        exact mul_left_cancel₀ (by omega) h
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard
end T0Cnt643
end
section
namespace T0B643
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead EngineHeadPlan
set_option maxHeartbeats 2200000 in
theorem tau_sum_le (hTau:Tau2Stmt.Tau2) (x M N Y:ℝ) (hx:4* Real.exp 1≤ x) (hY:1≤ Y)
    (hM:1≤ M) (hN:1≤ N) (hMN:M* N≤ x^(2:ℝ)) :
    (∑ j∈ Finset.Icc 1 ⌊4* M* N / Y⌋₊,((j.divisors.card:ℕ):ℝ)^2) ≤
      108*(M* N)* Real.log x^3 / Y:=by
  have hx0:0 < x:=lt_of_lt_of_le (by positivity) hx
  have hL:1+ Real.log 4≤ Real.log x:=by
    have h1:Real.log (4* Real.exp 1)= Real.log 4+1:=by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne',Real.log_exp]
    have h2:=Real.log_le_log (by positivity) hx
    linarith
  have hlog4:0 < Real.log 4:=Real.log_pos (by norm_num)
  have hY0:0 < Y:=by linarith
  have hMN1:1≤ M* N:=by nlinarith
  have hL0:0≤ Real.log x:=by linarith
  by_cases hU:4* M* N / Y < 1
  · have h0:⌊4* M* N / Y⌋₊ = 0:=Nat.floor_eq_zero.mpr hU
    rw [h0]
    simp only [zero_lt_one,Finset.Icc_eq_empty_of_lt,Finset.sum_empty]
    have:0≤108*(M* N)* Real.log x^3:=by positivity
    exact div_nonneg this hY0.le
  · have hU':1≤4* M* N / Y:=not_lt.mp hU
    refine (hTau (4* M* N / Y) hU').trans ?_
    have hUle:4* M* N / Y≤4*(M* N):=by
      rw [← mul_assoc]; exact div_le_self (by positivity) hY
    have hlogU:Real.log (4* M* N / Y)≤ Real.log (4*(M* N)) :=
      Real.log_le_log (by linarith) hUle
    have hlogMN:Real.log (M* N)≤2* Real.log x:=by
      have h:=Real.log_le_log (by linarith) hMN
      rwa [Real.log_rpow hx0] at h
    have hlog4MN:Real.log (4*(M* N))= Real.log 4+ Real.log (M* N) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlogU0:0≤ Real.log (4* M* N / Y):=Real.log_nonneg hU'
    have hb:1+ Real.log (4* M* N / Y)≤3* Real.log x:=by linarith
    have hb0:0≤1+ Real.log (4* M* N / Y):=by linarith
    have hUnn:0≤4* M* N / Y:=by linarith
    calc 4* M* N / Y*(1+ Real.log (4* M* N / Y))^3
        ≤4* M* N / Y*(3* Real.log x)^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 3) hUnn
      _= 108*(M* N)* Real.log x^3 / Y:=by ring
theorem norm_sig (σ:ℕ→ ℂ) (hσ:∀ p:ℕ,‖σ p‖ = 1) (n:ℕ):‖sig σ n‖ = 1:=by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)
set_option maxHeartbeats 2200000 in
theorem main (hPrim:EngineHeadPlan.Prim) (hTau:Tau2Stmt.Tau2) (hHnu:EngineHeadPlan.HnuBound)
    (hPC:EngineHeadPlan.PairCount):EngineHeadPlan.T0Bound:=by
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hKE hCf hcY hcθ hv0
  obtain ⟨x1,hP⟩:=hPrim ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ hψs hψc hψm hψT hψ4 hν hc
    hκ hθ hθκ hE0 hA0 hKE hCf hcY hcθ hv0
  refine ⟨6912*4^ K0* ηm^2* ψm,max x1 (4* Real.exp 1),?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR hJ hV hM hN hMN hσ hαs hα hβs hβ
  have hPx:=hP x (le_trans (le_max_left _ _) hx) X hX k M N Sa Sb α β hR hJ hV hM hN hMN hαs hα
    hβs hβ
  have hx4:4* Real.exp 1≤ x:=le_trans (le_max_right _ _) hx
  obtain ⟨hB,-,-,-,hη,hηs,hψeq⟩:=hR
  obtain ⟨-,-,-,-,hY1,-⟩:=hB
  have hY0:0 < k.Y:=by linarith
  have hx0:0 < x:=lt_of_lt_of_le (by positivity) hx4
  have hx1:1≤ x:=by
    have:(1:ℝ)≤4* Real.exp 1:=by
      have:=Real.add_one_le_exp (1:ℝ)
      linarith
    linarith
  have hL:1+ Real.log 4≤ Real.log x:=by
    have h1:Real.log (4* Real.exp 1)= Real.log 4+1:=by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne',Real.log_exp]
    have h2:=Real.log_le_log (by positivity) hx4
    linarith
  have hlog4:0 < Real.log 4:=Real.log_pos (by norm_num)
  have hLpos:0 < Real.log x:=by linarith
  have hL0:0≤ Real.log x:=hLpos.le
  have hM1:1≤ M:=le_trans (Real.one_le_rpow hx1 (by norm_num)) hM
  have hN1:1≤ N:=le_trans (Real.one_le_rpow hx1 (by norm_num)) hN
  have hψm0:0≤ ψm:=le_trans (abs_nonneg _) (hψm 0)
  have hηm0:0≤ ηm:=le_trans (abs_nonneg _) (hη 0)
  have hψ1m:∀ u,|k.ψ1 u| ≤ ψm:=by rw [hψeq]; exact hψm
  have hψ1T:∀ u,T0 < |u| → k.ψ1 u= 0:=by rw [hψeq]; exact hψT
  set L:=Real.log x with hLdef
  set H0:ℝ:=ψm*(4* L^(3* A0) / k.Y) with hH0
  have hLA:0≤ L^(3* A0):=Real.rpow_nonneg hL0 _
  have hH0nn:0≤ H0:=by
    have:0≤4* L^(3* A0) / k.Y:=div_nonneg (by linarith) hY0.le
    exact mul_nonneg hψm0 this
  have hHnuB:∀ a b:ℕ,‖Hnu k L A0 ν 0 a b‖ ≤ H0:=fun a b =>
    (hHnu k L A0 ψm T0 ν 0 a b hν hL0 hY0 hψ1m hψ1T).1
  set F:ℝ:=4^ K0*(108*(M* N)* L^3 / k.Y) with hF
  have hFnn:0≤ F:=by
    have:0≤108*(M* N)* L^3:=by
      have:0≤ M* N:=by nlinarith
      positivity
    exact mul_nonneg (by positivity) (div_nonneg this hY0.le)
  set E:ℝ:=ηm^2*((Sa* Sb)^2* H0* F) with hE
  have hEnn:0≤ E:=by positivity
  have hpair:∀ a b:Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b)) *
            (Dfull k L A0 ν α β M N (aval a) (aval b) - Dprim k L A0 ν α β M N (aval a) (aval b))
        else 0)‖ ≤
        E*(if (aval a:ℝ)≤4* k.Y∧(aval b:ℝ)≤4* k.Y then 1 else 0):=by
    intro a b
    by_cases hcop:Nat.Coprime (aval a) (aval b)
    · rw [if_pos hcop,norm_mul,norm_mul,Complex.norm_conj,norm_sig σ hσ,norm_sig σ hσ,
        one_mul,one_mul,hPx a b hcop,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      by_cases hη0:k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)= 0
      · rw [hη0,abs_zero,zero_mul]
        exact mul_nonneg hEnn (by split_ifs <;> norm_num)
      · have ha_ne:k.η ((aval a:ℝ) / k.Y)≠ 0:=left_ne_zero_of_mul hη0
        have hb_ne:k.η ((aval b:ℝ) / k.Y)≠ 0:=right_ne_zero_of_mul hη0
        have haY:k.Y≤(aval a:ℝ)∧(aval a:ℝ)≤4* k.Y:=by
          have h:=mt (hηs _) ha_ne
          rw [not_or,not_lt,not_lt] at h
          constructor
          · have:=h.1; rwa [le_div_iff₀ hY0,one_mul] at this
          · have:=h.2; rwa [div_le_iff₀ hY0] at this
        have hbY:k.Y≤(aval b:ℝ)∧(aval b:ℝ)≤4* k.Y:=by
          have h:=mt (hηs _) hb_ne
          rw [not_or,not_lt,not_lt] at h
          constructor
          · have:=h.1; rwa [le_div_iff₀ hY0,one_mul] at this
          · have:=h.2; rwa [div_le_iff₀ hY0] at this
        rw [if_pos ⟨haY.2,hbY.2⟩,mul_one]
        have habs:|k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)| ≤ ηm^2:=by
          rw [abs_mul,sq]
          exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm0
        have hterm:∀ m kk r s:ℤ,
            ‖(if ¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1) ∧
                (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then
              -(α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
                Hnu k L A0 ν 0 (aval a) (aval b))
            else 0)‖ ≤
              (Sa* Sb)^2* H0 *
                (if (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then (1:ℝ) else 0):=by
          intro m kk r s
          by_cases h1:¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1) ∧
              (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0
          · rw [if_pos h1,if_pos h1.2,mul_one,norm_neg,norm_mul,norm_mul,norm_mul,norm_mul,
              Complex.norm_conj,Complex.norm_conj]
            have h2:=hα m
            have h3:=hα r
            have h4:=hβ kk
            have h5:=hβ s
            have h6:=hHnuB (aval a) (aval b)
            calc ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ * ‖Hnu k L A0 ν 0 (aval a) (aval b)‖
                ≤ Sa* Sa* Sb* Sb* H0:=by
                  have hSa0:0≤ Sa:=le_trans (norm_nonneg _) h2
                  have hSb0:0≤ Sb:=le_trans (norm_nonneg _) h4
                  gcongr
              _= (Sa* Sb)^2* H0:=by ring
          · rw [if_neg h1,norm_zero]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) hH0nn) (by split_ifs <;> norm_num)
        have hT:∀ j:ℕ,((aval a:ℕ):ℤ)*(j:ℤ)≤ ⌊2* M⌋ * ⌊2* N⌋ →
            j≤ ⌊4* M* N / k.Y⌋₊:=by
          intro j hj
          apply Nat.le_floor
          have hj':(((aval a:ℕ):ℤ)*(j:ℤ):ℝ)≤((⌊2* M⌋ * ⌊2* N⌋:ℤ):ℝ):=by
            exact_mod_cast hj
          push_cast at hj'
          have hfM:(⌊2* M⌋:ℝ)≤2* M:=Int.floor_le _
          have hfN:(⌊2* N⌋:ℝ)≤2* N:=Int.floor_le _
          have hfM0:(0:ℝ)≤(⌊2* M⌋:ℝ):=by
            have:(0:ℤ)≤ ⌊2* M⌋:=Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hfN0:(0:ℝ)≤(⌊2* N⌋:ℝ):=by
            have:(0:ℤ)≤ ⌊2* N⌋:=Int.floor_nonneg.mpr (by linarith)
            exact_mod_cast this
          have hprod:(⌊2* M⌋:ℝ)*(⌊2* N⌋:ℝ)≤(2* M)*(2* N) :=
            mul_le_mul hfM hfN hfN0 (by linarith)
          have hj0:(0:ℝ)≤(j:ℝ):=Nat.cast_nonneg j
          rw [le_div_iff₀ hY0]
          have h7:(j:ℝ)* k.Y≤(j:ℝ)*(aval a:ℝ):=mul_le_mul_of_nonneg_left haY.1 hj0
          nlinarith
        have hA1:1≤ aval a:=by
          have:(1:ℝ)≤(aval a:ℝ):=le_trans hY1 haY.1
          exact_mod_cast this
        have hcnt:=T0Cnt643.count_le (aval a) (aval b) hcop hA1 ⌊2* M⌋ ⌊2* N⌋
          ⌊4* M* N / k.Y⌋₊ hT
        have htau:∀ j:ℕ,((aval a* j).divisors.card:ℝ)*((aval b* j).divisors.card:ℝ) ≤
            4^ K0*((j.divisors.card:ℕ):ℝ)^2:=by
          intro j
          have ha:=(T0Cnt643.tau_mul_le (aval a) j).trans
            (Nat.mul_le_mul_right _ (T0Cnt643.tau_aval_le X a))
          have hb:=(T0Cnt643.tau_mul_le (aval b) j).trans
            (Nat.mul_le_mul_right _ (T0Cnt643.tau_aval_le X b))
          rw [hX] at ha hb
          have h8:(aval a* j).divisors.card*(aval b* j).divisors.card ≤
              4^ K0* j.divisors.card^2:=by
            calc (aval a* j).divisors.card*(aval b* j).divisors.card
                ≤(2^ K0* j.divisors.card)*(2^ K0* j.divisors.card):=Nat.mul_le_mul ha hb
              _= 4^ K0* j.divisors.card^2:=by
                rw [show (4:ℕ)= 2*2 from rfl,mul_pow]; ring
          exact_mod_cast h8
        have hcount:(∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
            ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
              (if (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then (1:ℝ) else 0))≤ F:=by
          refine hcnt.trans ?_
          refine (Finset.sum_le_sum (fun j _ => htau j)).trans ?_
          rw [← Finset.mul_sum,hF]
          exact mul_le_mul_of_nonneg_left (tau_sum_le hTau x M N k.Y hx4 hY1 hM1 hN1 hMN)
            (by positivity)
        have hsum:‖∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
            ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
              (if ¬ (Int.gcd m s= 1∧ Int.gcd r kk= 1) ∧
                  (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then
                -(α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
                  Hnu k L A0 ν 0 (aval a) (aval b))
              else 0)‖ ≤(Sa* Sb)^2* H0* F:=by
          calc _≤ ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
                ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
                  (Sa* Sb)^2* H0 *
                    (if (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then (1:ℝ) else 0):=by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
                exact hterm m kk r s
            _= (Sa* Sb)^2* H0* ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,
                  ∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
                  ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
                    (if (aval b:ℤ)* m* kk - (aval a:ℤ)* r* s= 0 then (1:ℝ) else 0):=by
                simp only [Finset.mul_sum]
            _≤(Sa* Sb)^2* H0* F :=
                mul_le_mul_of_nonneg_left hcount (mul_nonneg (sq_nonneg _) hH0nn)
        calc |k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)| * ‖_‖
            ≤ ηm^2*((Sa* Sb)^2* H0* F) :=
              mul_le_mul habs hsum (norm_nonneg _) (sq_nonneg _)
          _= E:=rfl
    · rw [if_neg hcop,norm_zero]
      exact mul_nonneg hEnn (by split_ifs <;> norm_num)
  have hV0:0≤(∏ i:Fin X.K,Vb X i^2:ℝ):=Finset.prod_nonneg (fun i _ => sq_nonneg _)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hV0]
  have hPC1:=(hPC X k.Y hY0.le).1
  have hsumE:(∑ a:Tup X,∑ b:Tup X,
      E*(if (aval a:ℝ)≤4* k.Y∧(aval b:ℝ)≤4* k.Y then (1:ℝ) else 0)) =
      E*((Finset.univ.filter (fun ab:Tup X × Tup X =>
          (aval ab.1:ℝ)≤4* k.Y∧(aval ab.2:ℝ)≤4* k.Y)).card:ℝ):=by
    simp only [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_boole,← Finset.univ_product_univ,Finset.sum_product]
  have hrp:L^(3* A0+3)= L^(3* A0)* L^3:=by
    rw [Real.rpow_add hLpos]; norm_num
  calc (∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹* ‖_‖
      ≤(∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹* ∑ a:Tup X,∑ b:Tup X,
          E*(if (aval a:ℝ)≤4* k.Y∧(aval b:ℝ)≤4* k.Y then (1:ℝ) else 0):=by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV0)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact hpair a b
    _= E*((∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹*((Finset.univ.filter (fun ab:Tup X × Tup X =>
          (aval ab.1:ℝ)≤4* k.Y∧(aval ab.2:ℝ)≤4* k.Y)).card:ℝ)):=by
        rw [hsumE]; ring
    _≤ E*(16* k.Y^2):=by
        apply mul_le_mul_of_nonneg_left _ hEnn
        convert! hPC1 using 4
    _= 6912*4^ K0* ηm^2* ψm*(M* N)*(Sa* Sb)^2* L^(3* A0+3):=by
        rw [hrp,hE,hH0,hF]
        field_simp
        ring
end T0B643
end
section
namespace HeadGcd642
open Real
set_option maxHeartbeats 2200000 in
lemma size_bounds (q cθ θ x M N Y:ℝ) (hq:0≤ q) (hcθ:0 < cθ)
    (hθ:θ≤1 / 2) (hx:exp (2+3* q+144* cθ^2)≤ x)
    (hY:0 < Y) (hlogY:log Y≤ cθ* log x^ θ)
    (hM:x^(1 / 6:ℝ)≤ M) (hN:x^(1 / 6:ℝ)≤ N)
    (hMN:M* N≤ x^(2:ℝ)) :
    1≤ log x∧0 < M∧0 < N∧ q < M* N∧ Y^4≤ M* N ∧
      0≤ log (M* N)∧(5+ log (M* N))^3≤343* log x^(3:ℕ):=by
  have hx0:0 < x:=(exp_pos _).trans_le hx
  have hL:2+3* q+144* cθ^2≤ log x:=by
    simpa only [log_exp] using log_le_log (exp_pos _) hx
  have hL1:1≤ log x:=by nlinarith [sq_nonneg cθ]
  have hL0:0 < log x:=by linarith
  have hM0:0 < M:=(rpow_pos_of_pos hx0 _).trans_le hM
  have hN0:0 < N:=(rpow_pos_of_pos hx0 _).trans_le hN
  have hprod:exp (log x / 3)≤ M* N:=by
    have hh:=mul_le_mul hM hN (le_of_lt (rpow_pos_of_pos hx0 _)) (le_of_lt hM0)
    have hid:x^(1 / 6:ℝ)* x^(1 / 6:ℝ)= exp (log x / 3):=by
      rw [rpow_def_of_pos hx0,← exp_add]
      congr 1 <;> ring
    rwa [hid] at hh
  have hqMN:q < M* N:=by
    have he:=add_one_le_exp (log x / 3)
    have hqL:q≤ log x / 3:=by nlinarith [sq_nonneg cθ]
    exact (lt_of_le_of_lt hqL (by linarith:log x / 3 < exp (log x / 3))).trans_le hprod
  have hsqrt:12* cθ≤ sqrt (log x):=by
    apply (le_sqrt (by positivity) hL0.le).mpr
    nlinarith
  have hpow:log x^ θ≤ sqrt (log x):=by
    exact (rpow_le_rpow_of_exponent_le hL1 hθ).trans_eq (Real.sqrt_eq_rpow _).symm
  have hlog4:4* log Y≤ log x / 3:=by
    have hmul:=mul_le_mul_of_nonneg_left hpow (by positivity:0≤ cθ)
    have hsq:=sq_sqrt hL0.le
    have hmul2:=mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg (log x))
    nlinarith
  have hY4:Y^4≤ M* N:=by
    calc
      Y^4= exp (4* log Y):=by rw [show (4:ℝ)= (4:ℕ) by norm_num,exp_nat_mul,exp_log hY]
      _≤ exp (log x / 3):=exp_le_exp.mpr hlog4
      _≤ M* N:=hprod
  have hMN1:1≤ M* N:=by
    have he:1≤ exp (log x / 3):=one_le_exp_iff.mpr (by positivity)
    exact he.trans hprod
  have hlogMN0:=log_nonneg hMN1
  have hlogMN:log (M* N)≤2* log x:=by
    have hh:=log_le_log (mul_pos hM0 hN0) hMN
    rwa [log_rpow hx0] at hh
  have hcube:(5+ log (M* N))^3≤343* log x^(3:ℕ):=by
    have hb:5+ log (M* N)≤7* log x:=by linarith
    have hh:=pow_le_pow_left₀ (by linarith:0≤5+ log (M* N)) hb 3
    nlinarith [hh]
  exact ⟨hL1,hM0,hN0,hqMN,hY4,hlogMN0,hcube⟩
lemma envelope_bound (L A0 ψm T0 q M N Y Sa Sb:ℝ)
    (hL:1≤ L) (hA:0≤ A0) (hψ:0≤ ψm) (hT:0≤ T0)
    (hq:0≤ q) (hM:0≤ M) (hN:0≤ N) (hY:0 < Y)
    (hlog:0≤ Real.log (M* N))
    (hcube:(5+ Real.log (M* N))^3≤343* L^(3:ℕ)) :
    (Sa* Sb)^2*(M* N / Y)*(5+ Real.log (M* N))^3 *
      (120+16* ψm*(2* T0* q+1)* L^(3* A0)) ≤
    343*(120+16* ψm*(2* T0* q+1))*(Sa* Sb)^2 *
      (M* N / Y)* L^(3* A0+3):=by
  have hL0:0 < L:=by linarith
  have hp:1≤ L^(3* A0):=one_le_rpow hL (by positivity)
  have hb:120+16* ψm*(2* T0* q+1)* L^(3* A0) ≤
      (120+16* ψm*(2* T0* q+1))* L^(3* A0):=by nlinarith
  have he:L^(3:ℕ)* L^(3* A0)= L^(3* A0+3):=by
    rw [show (3* A0+3:ℝ)= 3+3* A0 by ring,rpow_add hL0]
    norm_num
  calc
    _≤(Sa* Sb)^2*(M* N / Y)*(343* L^(3:ℕ)) *
        ((120+16* ψm*(2* T0* q+1))* L^(3* A0)):=by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hcube (by positivity)
      · exact hb
      · positivity
      · positivity
    _= _:=by rw [← he]; ring
end HeadGcd642
end
section
namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd
open scoped BigOperators
noncomputable section
lemma width_mono {n:ℕ} (w:Fin n→ ℝ) (c:ℝ) (hc:2≤ c)
    (hw:∀ i,0≤ w i)
    (hs:∀ i j:Fin n,i.val+1= j.val→8* c* w i≤ w j):Monotone w:=by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hh:=hs i.castSucc i.succ rfl
    have hp:=mul_nonneg (show 0≤8* c - 1 by linarith) (hw i.castSucc)
    nlinarith
lemma width_sep {n:ℕ} (w:Fin n→ ℝ) (c:ℝ) (hc:2≤ c)
    (hw:∀ i,0≤ w i)
    (hs:∀ i j:Fin n,i.val+1= j.val→8* c* w i≤ w j)
    (i j:Fin n) (hij:i < j):c* w i≤ w j:=by
  let s:Fin n:=⟨i.val+1,by have:=j.isLt; exact lt_of_le_of_lt hij this⟩
  have hsj:s≤ j:=hij
  have hh:=hs i s rfl
  have hm:=width_mono w c hc hw hs hsj
  have hp:=mul_nonneg (show 0≤7* c by linarith) (hw i)
  nlinarith
lemma prime_band {K0:ℕ} {hK0:1≤ K0} {c κ Cflat cY L:ℝ}
    {X:Data} {hX:X.K= K0} {k:Kern}
    (hB:BHyp K0 hK0 c κ Cflat cY L X hX k)
    (i:Fin X.K) (p:ℕ) (hp:p∈ P X i) :
    p.Prime∧ Real.exp (X.w i) < (p:ℝ)∧(p:ℝ)≤ Real.exp (c* X.w i):=by
  have hb:=(Finset.mem_filter.mp hp).1
  have hprime:=(Finset.mem_filter.mp hp).2
  rw [hB.1 i] at hb
  have hn:p≤ ⌊Real.exp (c* X.w i)⌋₊:=by
    have:=Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  exact ⟨hprime,(Finset.mem_filter.mp hb).2.2,
    (show (p:ℝ)≤(⌊Real.exp (c* X.w i)⌋₊:ℕ) by exact_mod_cast hn).trans
      (Nat.floor_le (Real.exp_pos _).le)⟩
lemma bands_info {K0:ℕ} {hK0:1≤ K0} {c κ Cflat cY L:ℝ}
    {X:Data} {hX:X.K= K0} {k:Kern}
    (hB:BHyp K0 hK0 c κ Cflat cY L X hX k)
    (hc:2≤ c) (hL:1≤ L) (hC:1≤ Cflat) :
    (∀ i j:Fin X.K,i≠ j→ Disjoint (P X i) (P X j)) ∧
    L≤ BFirst K0 hK0 X hX ∧
    (∀ i:Fin X.K,∀ p∈ P X i,BFirst K0 hK0 X hX < (p:ℝ)):=by
  have hL0:0 < L:=by linarith
  have hw:∀ i:Fin X.K,0≤ X.w i:=fun i =>
    (mul_nonneg (by linarith:0≤ Cflat) (Real.log_nonneg hL)).trans (hB.2.2.1 i)
  have hmono:=width_mono X.w c hc hw hB.2.1
  have hdis:∀ i j:Fin X.K,i≠ j→ Disjoint (P X i) (P X j):=by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hpi hpj
    have hi:=prime_band hB i p hpi
    have hj:=prime_band hB j p hpj
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hs:=width_sep X.w c hc hw hB.2.1 i j hij
      have he:=Real.exp_le_exp.mpr hs
      linarith
    · have hs:=width_sep X.w c hc hw hB.2.1 j i hji
      have he:=Real.exp_le_exp.mpr hs
      linarith
  let i0:Fin X.K:=Fin.cast hX.symm (⟨0,hK0⟩:Fin K0)
  have hf:L≤ BFirst K0 hK0 X hX:=by
    calc
      L= L^(1:ℝ):=(Real.rpow_one _).symm
      _≤ L^ Cflat:=Real.rpow_le_rpow_of_exponent_le hL hC
      _= Real.exp (Cflat* Real.log L):=by rw [Real.rpow_def_of_pos hL0]; congr 1 <;> ring
      _≤ Real.exp (X.w i0):=Real.exp_le_exp.mpr (hB.2.2.1 i0)
      _= BFirst K0 hK0 X hX:=rfl
  refine ⟨hdis,hf,?_⟩
  intro i p hp
  have hm:X.w i0≤ X.w i:=hmono (show i0≤ i by exact Nat.zero_le _)
  exact (Real.exp_le_exp.mpr hm).trans_lt (prime_band hB i p hp).2.1
lemma tuple_coprime {X:Data} (ν:ℤ)
    (hν:ν≠ 0) (hf:∀ i:Fin X.K,∀ p∈ P X i,|(ν:ℝ)| < (p:ℝ))
    (a:Tup X):Int.gcd (aval a:ℤ) ν= 1:=by
  have hν0:0 < ν.natAbs:=Int.natAbs_pos.mpr hν
  have hcop:Nat.Coprime (aval a) ν.natAbs:=by
    apply Nat.coprime_prod_left_iff.mpr
    intro i _
    have hp:=(Finset.mem_filter.mp (a i).2).2
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle:=Nat.le_of_dvd hν0 hd
    have hreal:((a i).1:ℝ)≤ |(ν:ℝ)|:=by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using
        (show ((a i).1:ℝ)≤(ν.natAbs:ℝ) by exact_mod_cast hle)
    exact (not_lt_of_ge hreal) (hf i (a i).1 (a i).2)
  simpa [Int.gcd_def] using hcop
lemma collision_bound (X:Data) (f v0:ℝ) (hf:0 < f) (hv0:0 < v0)
    (hV:∀ i:Fin X.K,v0≤ Vb X i)
    (hdis:∀ i j:Fin X.K,i≠ j→ Disjoint (P X i) (P X j))
    (hp:∀ i:Fin X.K,∀ p∈ P X i,f < (p:ℝ)) :
    (∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
      (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j))≤(X.K:ℝ) / (v0* f):=by
  classical
  have hVp:∀ i:Fin X.K,0 < Vb X i:=fun i => hv0.trans_le (hV i)
  have hdiag:(∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
      (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j)) =
      ∑ i:Fin X.K,∑ p∈ P X i,(1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X i):=by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j (Ne.symm hji))]
      simp
    · simp
  rw [hdiag]
  calc
    _≤ ∑ i:Fin X.K,(1 / f)*(1 / v0):=by
      apply Finset.sum_le_sum
      intro i _
      have hVi:=hVp i
      calc
        _≤ ∑ p∈ P X i,((1 / f)*(1 / (Vb X i* Vb X i)))*(1 / (p:ℝ)):=by
          apply Finset.sum_le_sum
          intro p hpi
          have hp0:0 < (p:ℝ):=hf.trans (hp i p hpi)
          have hinv:=one_div_le_one_div_of_le hf (hp i p hpi).le
          calc
            _= (1 / (p:ℝ))*((1 / (Vb X i* Vb X i))*(1 / (p:ℝ))):=by
              field_simp <;> ring
            _≤(1 / f)*((1 / (Vb X i* Vb X i))*(1 / (p:ℝ))) :=
              mul_le_mul_of_nonneg_right hinv (by positivity)
            _= _:=by ring
        _= (1 / f)*(1 / Vb X i):=by
          rw [← Finset.mul_sum]
          change (1 / f*(1 / (Vb X i* Vb X i)))* Vb X i= _
          field_simp
        _≤(1 / f)*(1 / v0) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hv0 (hV i)) (by positivity)
    _= (X.K:ℝ) / (v0* f):=by simp; ring
end
end HeadGcd642
end
section
namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd EngineHead
open scoped BigOperators
noncomputable section
open Classical in
def boxSum (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (α β:ℤ→ ℂ) (a b:ℕ):ℂ :=
  ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
    ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
      α m*(starRingEnd ℂ) (α r)* β kk*(starRingEnd ℂ) (β s) *
        ((if rawQ ν a b m kk r s then 1 else 0) -
          Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b)
open Classical in
def boxAbs (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (α β:ℤ→ ℂ) (a b:ℕ):ℝ :=
  ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
    ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
      ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
        ((if rawQ ν a b m kk r s then 1 else 0) +
          (if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
            then 1 else 0) +
          ‖Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b‖)
lemma norm_box_le (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ)
    (α β:ℤ→ ℂ) (a b:ℕ):‖boxSum k L A0 ν M N α β a b‖ ≤ boxAbs k L A0 ν M N α β a b:=by
  classical
  unfold boxSum boxAbs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun kk _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  simp only [norm_mul,Complex.norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht:=norm_sub_le ((if rawQ ν a b m kk r s then 1 else 0):ℂ)
    (Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b)
  have hi:‖((if rawQ ν a b m kk r s then 1 else 0):ℂ)‖ =
      (if rawQ ν a b m kk r s then 1 else 0:ℝ):=by split_ifs <;> simp
  rw [hi] at ht
  have haux:(0:ℝ) ≤
      if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
        then 1 else 0:=by split_ifs <;> norm_num
  linarith
lemma sig_norm_le (ξ:ℕ→ ℂ) (hξ:∀ p,‖ξ p‖ ≤1) (n:ℕ):‖sig ξ n‖ ≤1:=by
  classical
  unfold sig
  rw [norm_prod]
  calc
    _≤ ∏ _p∈ n.primeFactors,(1:ℝ) :=
      Finset.prod_le_prod (fun p _ => norm_nonneg _) (fun p _ => hξ p)
    _= 1:=by simp
lemma eta_support (k:Kern) (hY:0 < k.Y)
    (hsupp:∀ u,u < 1 ∨ 4 < u→ k.η u= 0)
    (a:ℕ) (ha:k.η ((a:ℝ) / k.Y)≠ 0) :
    k.Y≤(a:ℝ)∧(a:ℝ)≤4* k.Y:=by
  have hlo:1≤(a:ℝ) / k.Y:=le_of_not_gt (fun h => ha (hsupp _ (Or.inl h)))
  have hhi:(a:ℝ) / k.Y≤4:=le_of_not_gt (fun h => ha (hsupp _ (Or.inr h)))
  constructor
  · simpa only [one_mul] using (le_div_iff₀ hY).mp hlo
  · exact (div_le_iff₀ hY).mp hhi
open Classical in
def badPairs (X:Data) (Y:ℝ):Finset (Tup X × Tup X) :=
  Finset.univ.filter (fun ab => ¬ Nat.Coprime (aval ab.1) (aval ab.2) ∧
    (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)
open Classical in
def pairTerm (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (ξ:ℕ→ ℂ)
    (α β:ℤ→ ℂ) (a b:Tup X):ℂ :=
  if Nat.Coprime (aval a) (aval b) then 0 else
    sig ξ (aval a)*(starRingEnd ℂ) (sig ξ (aval b)) *
      ((k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y):ℝ):ℂ) *
        boxSum k L A0 ν M N α β (aval a) (aval b)
set_option maxHeartbeats 2200000 in
lemma normalized_bound (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N ηm R:ℝ)
    (ξ:ℕ→ ℂ) (α β:ℤ→ ℂ) (hY:0 < k.Y) (hR:0≤ R)
    (hξ:∀ p,‖ξ p‖ ≤1) (hη:∀ u,|k.η u| ≤ ηm)
    (hsupp:∀ u,u < 1 ∨ 4 < u→ k.η u= 0)
    (hbox:∀ a b:Tup X,
      k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)≠ 0 →
      ‖boxSum k L A0 ν M N α β (aval a) (aval b)‖ ≤ R) :
    ‖gcdSum X k L A0 ν M N ξ α β‖ ≤
      (∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹*((badPairs X k.Y).card:ℝ)* ηm^2* R:=by
  classical
  have hη0:0≤ ηm:=(abs_nonneg _).trans (hη 0)
  have hterm (a b:Tup X):‖pairTerm X k L A0 ν M N ξ α β a b‖ ≤
      if (a,b)∈ badPairs X k.Y then ηm^2* R else 0:=by
    by_cases hcp:Nat.Coprime (aval a) (aval b)
    · simp only [pairTerm,if_pos hcp,norm_zero]
      split_ifs <;> positivity
    by_cases he:k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)= 0
    · simp only [pairTerm,if_neg hcp,he,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
      split_ifs <;> positivity
    have ha:=eta_support k hY hsupp (aval a) (left_ne_zero_of_mul he)
    have hb:=eta_support k hY hsupp (aval b) (right_ne_zero_of_mul he)
    have hab:(a,b)∈ badPairs X k.Y:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcp,ha.2,hb.2⟩
    rw [if_pos hab]
    unfold pairTerm
    rw [if_neg hcp]
    simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    have hs:‖sig ξ (aval a)‖ * ‖sig ξ (aval b)‖ ≤1:=by
      nlinarith [sig_norm_le ξ hξ (aval a),sig_norm_le ξ hξ (aval b),
        norm_nonneg (sig ξ (aval a)),norm_nonneg (sig ξ (aval b)),
        mul_le_mul (sig_norm_le ξ hξ (aval a)) (sig_norm_le ξ hξ (aval b))
          (norm_nonneg _) (by norm_num:(0:ℝ)≤1)]
    have heη:|k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)| ≤ ηm^2:=by
      rw [abs_mul]
      nlinarith [mul_le_mul (hη ((aval a:ℝ) / k.Y)) (hη ((aval b:ℝ) / k.Y))
        (abs_nonneg _) hη0]
    calc
      _≤1* ηm^2* R:=by
        apply mul_le_mul
        · exact mul_le_mul hs (by simpa only [abs_mul] using heη) (by positivity) (by norm_num)
        · exact hbox a b he
        · exact norm_nonneg _
        · positivity
      _= _:=by ring
  have hp:0≤ ∏ i:Fin X.K,Vb X i^2:=Finset.prod_nonneg (fun i _ => sq_nonneg _)
  have heq:gcdSum X k L A0 ν M N ξ α β =
      ((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹ *
        ∑ ab:Tup X × Tup X,pairTerm X k L A0 ν M N ξ α β ab.1 ab.2:=by
    rw [Fintype.sum_prod_type]
    rfl
  calc
    _= (∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹ *
        ‖∑ ab:Tup X × Tup X,pairTerm X k L A0 ν M N ξ α β ab.1 ab.2‖:=by
      rw [heq,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    _≤(∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹ *
        (∑ ab:Tup X × Tup X,if ab∈ badPairs X k.Y then ηm^2* R else 0):=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => hterm ab.1 ab.2)
    _= _:=by
      rw [← Finset.sum_filter]
      simp [mul_assoc]
end
end HeadGcd642
end
section
namespace HeadGcd642
open Reg Dirty Engine EngineRoot EngineEnd EngineHead
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000 in
theorem main (hPB:EngineHeadPlan.PairBound) (hPC:EngineHeadPlan.PairCount) :
    EngineHeadPlan.GcdBound:=by
  classical
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ
    _hsmooth _hcompact hψbound hψcut hplateau hν hc hκ hθ hθκ hE hA _hKsum hflat hcY hcθ hv0
  have hA0:0≤ A0:=by linarith
  have hC:1≤ Cflat:=by
    have hKr:(1:ℝ)≤ K0:=by exact_mod_cast hK0
    linarith
  have hθhalf:θ≤1 / 2:=by linarith
  have hψm:1≤ ψm:=by
    have hh:=hψbound 0
    rw [hplateau 0 (by norm_num)] at hh
    simpa only [abs_one] using hh
  have hT:0≤ T0:=by
    by_contra ht
    have hh:=hψcut 0 (by simpa only [abs_zero] using lt_of_not_ge ht)
    rw [hplateau 0 (by norm_num)] at hh
    norm_num at hh
  let q:ℝ:=|(ν:ℝ)|
  let B0:ℝ:=120+16* ψm*(2* T0* q+1)
  have hq:0≤ q:=abs_nonneg _
  have hB0:0≤ B0:=by dsimp [B0]; positivity
  refine ⟨5488* ηm^2* B0*(K0:ℝ) / v0,Real.exp (2+3* q+144* cθ^2),?_⟩
  intro x hx X hX k M N Sa Sb ξ α β hRoot _hJ hV hM hN hMN hξ hαsupp hαnorm hβsupp hβnorm
  let L:ℝ:=Real.log x
  let f:ℝ:=BFirst K0 hK0 X hX
  have hY:1≤ k.Y:=hRoot.1.2.2.2.2.1
  have hY0:0 < k.Y:=by linarith
  have hsize:=size_bounds q cθ θ x M N k.Y hq hcθ hθhalf hx hY0 hRoot.2.2.1 hM hN hMN
  obtain ⟨hL,hM0,hN0,hqMN,hY4,hlogMN,hcube⟩:=hsize
  have hx0:0 < x:=(Real.exp_pos _).trans_le hx
  have hLlow:2+3* q+144* cθ^2≤ L:=by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hqL:q < L:=by nlinarith [sq_nonneg cθ]
  have hband:=bands_info hRoot.1 hc hL hC
  have hf:0 < f:=Real.exp_pos _
  have hgcd:∀ a:Tup X,Int.gcd (aval a:ℤ) ν= 1:=by
    apply tuple_coprime ν hν
    intro i p hp
    exact hqL.trans_le hband.2.1 |>.trans (hband.2.2 i p hp)
  have hcoll:=collision_bound X f v0 hf hv0 hV hband.1 hband.2.2
  have hcount:(∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹*((badPairs X k.Y).card:ℝ) ≤
      16* k.Y^2*(K0:ℝ) / (v0* f):=by
    calc
      _≤16* k.Y^2* ∑ i:Fin X.K,∑ j:Fin X.K,∑ p∈ P X i ∩ P X j,
          (1:ℝ) / ((p:ℝ)^2* Vb X i* Vb X j):=(hPC X k.Y hY0.le).2
      _≤16* k.Y^2*((X.K:ℝ) / (v0* f)) :=
        mul_le_mul_of_nonneg_left hcoll (by positivity)
      _= _:=by rw [hX]; ring
  let R:ℝ:=343* B0*(Sa* Sb)^2*(M* N / k.Y)* L^(3* A0+3)
  have hL0:0 < L:=by dsimp [L]; linarith
  have hR0:0≤ R:=by dsimp [R]; positivity
  have hbox:∀ a b:Tup X,
      k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)≠ 0 →
      ‖boxSum k L A0 ν M N α β (aval a) (aval b)‖ ≤ R:=by
    intro a b he
    have ha:=eta_support k hY0 hRoot.2.2.2.2.2.1 (aval a) (left_ne_zero_of_mul he)
    have hb:=eta_support k hY0 hRoot.2.2.2.2.2.1 (aval b) (right_ne_zero_of_mul he)
    have habs:boxAbs k L A0 ν M N α β (aval a) (aval b) ≤
        (Sa* Sb)^2*(M* N / k.Y)*(5+ Real.log (M* N))^3 *
          (120+16* ψm*(2* T0* q+1)* L^(3* A0)):=by
      apply hPB k L A0 ψm T0 ν M N Sa Sb α β (aval a) (aval b)
        hν hL0.le hY hT
      · simpa only [hRoot.2.2.2.2.2.2] using hψbound
      · simpa only [hRoot.2.2.2.2.2.2] using hψcut
      · exact hM0
      · exact hN0
      · exact hqMN
      · exact hY4
      · exact hαsupp
      · exact hαnorm
      · intro s hs
        exact ⟨(hβsupp s hs).1,(hβsupp s hs).2.1⟩
      · exact hβnorm
      · exact ha.1
      · exact ha.2
      · exact hb.1
      · exact hb.2
      · exact hgcd a
      · exact hgcd b
    exact (norm_box_le k L A0 ν M N α β (aval a) (aval b)).trans
      (habs.trans (envelope_bound L A0 ψm T0 q M N k.Y Sa Sb hL hA0 (by linarith)
        hT hq hM0.le hN0.le hY0 hlogMN hcube))
  have hn:=normalized_bound X k L A0 ν M N ηm R ξ α β hY0 hR0 hξ
    hRoot.2.2.2.2.1 hRoot.2.2.2.2.2.1 hbox
  calc
    ‖gcdSum X k (Real.log x) A0 ν M N ξ α β‖ ≤
        (∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹*((badPairs X k.Y).card:ℝ)* ηm^2* R:=hn
    _≤(16* k.Y^2*(K0:ℝ) / (v0* f))* ηm^2* R:=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) hR0
    _= (5488* ηm^2* B0*(K0:ℝ) / v0)*(k.Y* M* N)*(Sa* Sb)^2 *
        Real.log x^(3* A0+3)*(BFirst K0 hK0 X hX)⁻¹:=by
      dsimp [R,L,f]
      field_simp
      <;> ring
end
end HeadGcd642
end
section
namespace WIns636
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
theorem supp_bounds (η:ℝ→ ℝ) (Y n:ℝ) (hY:0 < Y)
    (hη:∀ x,(x < 1 ∨ 4 < x)→ η x= 0) (hn:η (n / Y)≠ 0) :
    Y≤ n∧ n≤4* Y:=by
  have h1:1≤ n / Y:=by
    by_contra h
    exact hn (hη _ (Or.inl (not_le.mp h)))
  have h2:n / Y≤4:=by
    by_contra h
    exact hn (hη _ (Or.inr (not_le.mp h)))
  rw [le_div_iff₀ hY,one_mul] at h1
  rw [div_le_iff₀ hY] at h2
  exact ⟨h1,h2⟩
theorem norm_sig (σ:ℕ→ ℂ) (hσ:∀ p:ℕ,‖σ p‖ = 1) (n:ℕ):‖sig σ n‖ = 1:=by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)
open Classical in
theorem point_le (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (a b:ℕ) (hab:Nat.Coprime a b)
    (m kk r s:ℤ) :
    ‖(if Int.gcd m s= 1∧ Int.gcd r kk= 1 then Dterm k L A0 ν α β a b m kk r s else 0)‖ ≤
      ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
        ((if rawQ ν a b m kk r s then 1 else 0) +
          (if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
            then 1 else 0) +
          ‖Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b‖):=by
  have hA:0≤ ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖:=by positivity
  have hR:(0:ℝ)≤(if rawQ ν a b m kk r s then 1 else 0):=by
    split_ifs <;> norm_num
  have hC:(0:ℝ)≤(if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
      then 1 else 0):=by
    split_ifs <;> norm_num
  have hH:0≤ ‖Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b‖:=norm_nonneg _
  by_cases hp:Int.gcd m s= 1∧ Int.gcd r kk= 1
  · rw [if_pos hp]
    unfold Dterm
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
    apply mul_le_mul_of_nonneg_left _ hA
    refine le_trans (norm_sub_le _ _) ?_
    by_cases ht:(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
    · have hc1:(if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
          then (1:ℝ) else 0)= 1:=if_pos ⟨hab,ht⟩
      rw [if_pos ht,norm_one]
      linarith
    · rw [if_neg ht,norm_zero]
      linarith
  · rw [if_neg hp,norm_zero]
    exact mul_nonneg hA (by linarith)
open Classical in
theorem dprim_le (k:Kern) (L A0:ℝ) (ν:ℤ) (α β:ℤ→ ℂ) (M N ηm:ℝ) (a b:ℕ)
    (hab:Nat.Coprime a b) (hη:∀ x,|k.η x| ≤ ηm) :
    ‖Dprim k L A0 ν α β M N a b‖ ≤ ηm^2 *
      (∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
          ‖α m‖ * ‖α r‖ * ‖β kk‖ * ‖β s‖ *
            ((if rawQ ν a b m kk r s then 1 else 0) +
              (if Nat.Coprime a b∧(b:ℤ)* m* kk - (a:ℤ)* r* s= ν*((a:ℤ) - b)
                then 1 else 0) +
              ‖Hnu k L A0 ν ((b:ℤ)* m* kk - (a:ℤ)* r* s) a b‖)):=by
  unfold Dprim
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hηm:0≤ ηm:=le_trans (abs_nonneg _) (hη 0)
  have h1:|k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y)| ≤ ηm^2:=by
    rw [abs_mul,sq]
    exact mul_le_mul (hη _) (hη _) (abs_nonneg _) hηm
  refine mul_le_mul h1 ?_ (norm_nonneg _) (sq_nonneg _)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun kk _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun s _ => ?_)
  exact point_le k L A0 ν α β a b hab m kk r s
set_option maxHeartbeats 2200000 in
theorem one_sub_w_le (hW:WIn) (X:Data) (a b:Tup X) (f v0:ℝ) (hf:0 < f) (hv0:0 < v0)
    (hV:∀ i:Fin X.K,v0≤ Vb X i) (hP:∀ i:Fin X.K,∀ p∈ P X i,f≤(p:ℝ)) :
    1 - wAB X a b≤(X.K:ℝ)*(((X.J:ℝ)^2+3* X.J) / 2*(1 / (f* v0))):=by
  obtain ⟨_,_,h⟩:=hW X a b
  refine le_trans h ?_
  have hJ:0≤(X.J:ℝ):=Nat.cast_nonneg _
  have hJJ:0≤(X.J:ℝ)*((X.J:ℝ) - 1) / 2:=by
    rcases Nat.eq_zero_or_pos X.J with h0 | h0
    · rw [h0]
      simp
    · have h1:(1:ℝ)≤ X.J:=by exact_mod_cast h0
      have h2:0≤(X.J:ℝ) - 1:=by linarith
      have h3:0≤(X.J:ℝ)*((X.J:ℝ) - 1):=mul_nonneg hJ h2
      linarith
  have hterm:∀ i:Fin X.K,
      (X.J:ℝ)*(1 / ((a i).1* Vb X i)+1 / ((b i).1* Vb X i)) +
          (X.J:ℝ)*((X.J:ℝ) - 1) / 2* ∑ p∈ P X i,(1 / ((p:ℝ)* Vb X i))^2 ≤
        ((X.J:ℝ)^2+3* X.J) / 2*(1 / (f* v0)):=by
    intro i
    have hVi:0 < Vb X i:=lt_of_lt_of_le hv0 (hV i)
    have hone:∀ p∈ P X i,1 / ((p:ℝ)* Vb X i)≤1 / (f* v0):=by
      intro p hp
      apply one_div_le_one_div_of_le (mul_pos hf hv0)
      exact mul_le_mul (hP i p hp) (hV i) hv0.le (le_trans hf.le (hP i p hp))
    have ha:=hone _ (a i).2
    have hb:=hone _ (b i).2
    have hsum1:∑ p∈ P X i,1 / ((p:ℝ)* Vb X i)= 1:=by
      have h1:∑ p∈ P X i,1 / ((p:ℝ)* Vb X i)= (∑ p∈ P X i,(1:ℝ) / p) / Vb X i:=by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_div]
      rw [h1]
      exact div_self hVi.ne'
    have hsq:∑ p∈ P X i,(1 / ((p:ℝ)* Vb X i))^2≤1 / (f* v0):=by
      calc ∑ p∈ P X i,(1 / ((p:ℝ)* Vb X i))^2
          ≤ ∑ p∈ P X i,1 / (f* v0)*(1 / ((p:ℝ)* Vb X i)):=by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp0:0 < (p:ℝ):=lt_of_lt_of_le hf (hP i p hp)
            have h2:0≤1 / ((p:ℝ)* Vb X i):=by positivity
            rw [sq]
            exact mul_le_mul_of_nonneg_right (hone p hp) h2
        _= 1 / (f* v0):=by rw [← Finset.mul_sum,hsum1,mul_one]
    have e1:=mul_le_mul_of_nonneg_left (add_le_add ha hb) hJ
    have e2:=mul_le_mul_of_nonneg_left hsq hJJ
    have e3:(X.J:ℝ)*(1 / (f* v0)+1 / (f* v0)) +
        (X.J:ℝ)*((X.J:ℝ) - 1) / 2*(1 / (f* v0)) =
        ((X.J:ℝ)^2+3* X.J) / 2*(1 / (f* v0)):=by ring
    linarith
  calc _≤ ∑ i:Fin X.K,((X.J:ℝ)^2+3* X.J) / 2*(1 / (f* v0)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _= _:=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
theorem w_first_le (K0:ℕ) (hK0:1≤ K0) (c:ℝ) (X:Data) (hX:X.K= K0) (hc:2≤ c)
    (hsp:∀ i j:Fin X.K,(i:ℕ)+1= (j:ℕ)→8* c* X.w i≤ X.w j)
    (hw0:∀ i:Fin X.K,0≤ X.w i) :
    ∀ i:Fin X.K,X.w (Fin.cast hX.symm (⟨0,hK0⟩:Fin K0))≤ X.w i:=by
  have key:∀ n:ℕ,∀ hn:n < X.K,
      X.w (Fin.cast hX.symm (⟨0,hK0⟩:Fin K0))≤ X.w ⟨n,hn⟩:=by
    intro n
    induction n with
    | zero =>
      intro hn
      exact le_of_eq (congrArg X.w (Fin.ext rfl))
    | succ n ih =>
      intro hn
      have hn':n < X.K:=by omega
      have h1:=ih hn'
      have h2:=hsp ⟨n,hn'⟩ ⟨n+1,hn⟩ rfl
      have h3:=hw0 ⟨n,hn'⟩
      have h4:X.w ⟨n,hn'⟩≤8* c* X.w ⟨n,hn'⟩:=by nlinarith
      linarith
  intro i
  exact key i.1 i.2
theorem band_gt (X:Data) (c:ℝ)
    (hband:∀ i:Fin X.K,X.band i= (Finset.range (⌊Real.exp (c* X.w i)⌋₊ +1)).filter
      (fun p:ℕ => p.Prime∧ Real.exp (X.w i) < (p:ℝ)))
    (i:Fin X.K) (p:ℕ) (hp:p∈ P X i):Real.exp (X.w i) < (p:ℝ):=by
  have h1:p∈ X.band i:=(Finset.mem_filter.mp hp).1
  rw [hband i] at h1
  exact (Finset.mem_filter.mp h1).2.2
theorem gcd_aval (X:Data) (a:Tup X) (ν:ℤ) (hν:ν≠ 0)
    (hbig:∀ i:Fin X.K,|(ν:ℝ)| < ((a i).1:ℝ)) :
    Int.gcd (aval a:ℤ) ν= 1:=by
  have hcop:Nat.Coprime (aval a) ν.natAbs:=by
    unfold aval
    refine Nat.Coprime.prod_left fun i _ => ?_
    have hp:(a i).1.Prime:=(Finset.mem_filter.mp (a i).2).2
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => ?_
    have hpos:0 < ν.natAbs:=Int.natAbs_pos.mpr hν
    have hle:(a i).1≤ ν.natAbs:=Nat.le_of_dvd hpos hd
    have hle':((a i).1:ℝ)≤(ν.natAbs:ℝ):=by exact_mod_cast hle
    have hcast:(ν.natAbs:ℝ)= |(ν:ℝ)|:=by
      rw [Nat.cast_natAbs,Int.cast_abs]
    linarith [hbig i]
  show Nat.gcd (aval a:ℤ).natAbs ν.natAbs= 1
  rw [Int.natAbs_natCast]
  exact hcop
end WIns636
end
section
namespace WIns636
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
set_option maxHeartbeats 2200000 in
theorem regime (ν:ℤ) (θ cθ x M N Y:ℝ) (hθ2:θ+ θ≤1)
    (hx:Real.exp (1+3* |(ν:ℝ)| +144* cθ^2)≤ x)
    (hM:x^(1 / 6:ℝ)≤ M) (hN:x^(1 / 6:ℝ)≤ N) (hMN:M* N≤ x^(2:ℝ))
    (hY1:1≤ Y) (hlogY:Real.log Y≤ cθ* Real.log x^ θ) :
    1+3* |(ν:ℝ)| ≤ Real.log x∧0 < M∧0 < N∧ Real.log x / 3≤ Real.log (M* N) ∧
      Real.log (M* N)≤2* Real.log x∧ |(ν:ℝ)| < M* N∧ Y^4≤ M* N:=by
  have hxpos:0 < x:=lt_of_lt_of_le (Real.exp_pos _) hx
  have hL:1+3* |(ν:ℝ)| +144* cθ^2≤ Real.log x:=by
    have h1:=Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h1
  have hcθ2:0≤ cθ^2:=sq_nonneg _
  have hνabs:0≤ |(ν:ℝ)|:=abs_nonneg _
  have hL1:1≤ Real.log x:=by linarith
  have hL0:0 < Real.log x:=by linarith
  have hx6:0 < x^(1 / 6:ℝ):=Real.rpow_pos_of_pos hxpos _
  have hM0:0 < M:=lt_of_lt_of_le hx6 hM
  have hN0:0 < N:=lt_of_lt_of_le hx6 hN
  have hMN0:0 < M* N:=mul_pos hM0 hN0
  have hlogx6:Real.log (x^(1 / 6:ℝ))= 1 / 6* Real.log x:=Real.log_rpow hxpos _
  have hlogM:1 / 6* Real.log x≤ Real.log M:=by
    rw [← hlogx6]
    exact Real.log_le_log hx6 hM
  have hlogN:1 / 6* Real.log x≤ Real.log N:=by
    rw [← hlogx6]
    exact Real.log_le_log hx6 hN
  have hlogMN:Real.log (M* N)= Real.log M+ Real.log N:=Real.log_mul hM0.ne' hN0.ne'
  have hlogMN_lo:Real.log x / 3≤ Real.log (M* N):=by
    rw [hlogMN]
    linarith
  have hlogMN_hi:Real.log (M* N)≤2* Real.log x:=by
    have h1:=Real.log_le_log hMN0 hMN
    rwa [Real.log_rpow hxpos] at h1
  have hνMN:|(ν:ℝ)| < M* N:=by
    have h1:Real.log (M* N)+1≤ M* N:=by
      have h2:=Real.add_one_le_exp (Real.log (M* N))
      rwa [Real.exp_log hMN0] at h2
    linarith
  have hY4:Y^4≤ M* N:=by
    have hu:Real.log x^ θ* Real.log x^ θ≤ Real.log x:=by
      rw [← Real.rpow_add hL0]
      calc Real.log x^(θ+ θ)≤ Real.log x^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 hθ2
        _= Real.log x:=Real.rpow_one _
    have h144:144* cθ^2≤ Real.log x:=by linarith
    have h12:12* cθ* Real.log x^ θ≤ Real.log x:=by
      nlinarith [sq_nonneg (12* cθ - Real.log x^ θ)]
    have hlog4:Real.log (Y^4)≤ Real.log (M* N):=by
      rw [Real.log_pow]
      push_cast
      linarith
    have hY0:0 < Y^4:=by positivity
    exact (Real.log_le_log_iff hY0 hMN0).mp hlog4
  exact ⟨by linarith,hM0,hN0,hlogMN_lo,hlogMN_hi,hνMN,hY4⟩
theorem jbound (J L κ:ℝ) (hJ0:0≤ J) (hJL:J≤ L^ κ) (hL1:1≤ L) (hκ2:κ+ κ≤1)
    (hκ:0 < κ):J≤ L∧ J^2≤ L:=by
  have hL0:0 < L:=by linarith
  have h1:J^2≤(L^ κ)^2:=pow_le_pow_left₀ hJ0 hJL 2
  have h2:(L^ κ)^2≤ L:=by
    rw [sq,← Real.rpow_add hL0]
    calc L^(κ+ κ)≤ L^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hL1 hκ2
      _= L:=Real.rpow_one _
  have h3:L^ κ≤ L:=by
    calc L^ κ≤ L^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _= L:=Real.rpow_one _
  exact ⟨le_trans hJL h3,le_trans h1 h2⟩
theorem band_facts (K0:ℕ) (hK0:1≤ K0) (c Cflat L:ℝ) (X:Data) (hX:X.K= K0) (hc:2≤ c)
    (hCf1:1≤ Cflat) (hL1:1≤ L)
    (hband:∀ i:Fin X.K,X.band i= (Finset.range (⌊Real.exp (c* X.w i)⌋₊ +1)).filter
      (fun p:ℕ => p.Prime∧ Real.exp (X.w i) < (p:ℝ)))
    (hsp:∀ i j:Fin X.K,(i:ℕ)+1= (j:ℕ)→8* c* X.w i≤ X.w j)
    (hflat:∀ i:Fin X.K,Cflat* Real.log L≤ X.w i) :
    (∀ i:Fin X.K,∀ p∈ P X i,BFirst K0 hK0 X hX≤(p:ℝ)) ∧
      (∀ i:Fin X.K,∀ p∈ P X i,L < (p:ℝ)):=by
  have hL0:0 < L:=by linarith
  have hlogL:0≤ Real.log L:=Real.log_nonneg hL1
  have hw0:∀ i:Fin X.K,0≤ X.w i:=fun i =>
    le_trans (mul_nonneg (by linarith) hlogL) (hflat i)
  have hwL:∀ i:Fin X.K,Real.log L≤ X.w i:=fun i => by
    have h1:=hflat i
    have h2:0≤(Cflat - 1)* Real.log L:=mul_nonneg (by linarith) hlogL
    linarith
  have hfirst:=w_first_le K0 hK0 c X hX hc hsp hw0
  refine ⟨fun i p hp => ?_,fun i p hp => ?_⟩
  · have h1:=band_gt X c hband i p hp
    have h2:BFirst K0 hK0 X hX≤ Real.exp (X.w i):=Real.exp_le_exp.mpr (hfirst i)
    linarith
  · have h1:=band_gt X c hband i p hp
    have h2:L≤ Real.exp (X.w i):=by
      calc L= Real.exp (Real.log L):=(Real.exp_log hL0).symm
        _≤ Real.exp (X.w i):=Real.exp_le_exp.mpr (hwL i)
    linarith
theorem weight_le (hW:WIn) (K0:ℕ) (hK0:1≤ K0) (X:Data) (hX:X.K= K0) (v0 L:ℝ)
    (hv0:0 < v0) (hV:∀ i:Fin X.K,v0≤ Vb X i)
    (hPf:∀ i:Fin X.K,∀ p∈ P X i,BFirst K0 hK0 X hX≤(p:ℝ))
    (hJ1:(X.J:ℝ)≤ L) (hJ2:(X.J:ℝ)^2≤ L) (a b:Tup X) :
    0≤1 - wAB X a b∧1 - wAB X a b≤2* K0* L / (BFirst K0 hK0 X hX* v0):=by
  have hf0:0 < BFirst K0 hK0 X hX:=Real.exp_pos _
  obtain ⟨_,hw1,_⟩:=hW X a b
  refine ⟨by linarith,?_⟩
  have h1:=one_sub_w_le hW X a b (BFirst K0 hK0 X hX) v0 hf0 hv0 hV hPf
  have hK:(X.K:ℝ)= K0:=by exact_mod_cast hX
  rw [hK] at h1
  have h2:((X.J:ℝ)^2+3* X.J) / 2≤2* L:=by linarith
  have hfv:0 < BFirst K0 hK0 X hX* v0:=mul_pos hf0 hv0
  have h3:0 < 1 / (BFirst K0 hK0 X hX* v0):=by positivity
  have hK0r:(0:ℝ)≤ K0:=Nat.cast_nonneg _
  calc 1 - wAB X a b
      ≤(K0:ℝ)*(((X.J:ℝ)^2+3* X.J) / 2*(1 / (BFirst K0 hK0 X hX* v0))):=h1
    _≤(K0:ℝ)*(2* L*(1 / (BFirst K0 hK0 X hX* v0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3.le) hK0r
    _= 2* K0* L / (BFirst K0 hK0 X hX* v0):=by ring
theorem bnd_le (Sa Sb M N Y L A0 ψm T0 v:ℝ) (hMNY:0≤ M* N / Y) (hL1:1≤ L)
    (hlo:0≤ Real.log (M* N)) (hhi:Real.log (M* N)≤2* L) (hA0:0≤ A0)
    (hψm:0≤ ψm) (hT0:0≤ T0) (hv:0≤ v) :
    (Sa* Sb)^2*(M* N / Y)*(5+ Real.log (M* N))^3 *
        (120+16* ψm*(2* T0* v+1)* L^(3* A0)) ≤
      (Sa* Sb)^2*(M* N / Y)*(343* L^3) *
        ((120+16* ψm*(2* T0* v+1))* L^(3* A0)):=by
  have h5:0≤5+ Real.log (M* N):=by linarith
  have h7:5+ Real.log (M* N)≤7* L:=by linarith
  have h3:(5+ Real.log (M* N))^3≤343* L^3:=by
    calc (5+ Real.log (M* N))^3≤(7* L)^3:=pow_le_pow_left₀ h5 h7 3
      _= 343* L^3:=by ring
  have hLA1:1≤ L^(3* A0):=Real.one_le_rpow hL1 (by linarith)
  have hQ:0≤16* ψm*(2* T0* v+1):=by
    have:0≤2* T0* v+1:=by
      have:=mul_nonneg hT0 hv
      linarith
    have h16:0≤16* ψm:=by linarith
    exact mul_nonneg h16 this
  have hP:120+16* ψm*(2* T0* v+1)* L^(3* A0) ≤
      (120+16* ψm*(2* T0* v+1))* L^(3* A0):=by
    nlinarith
  have hP1:0≤120+16* ψm*(2* T0* v+1)* L^(3* A0):=by
    have:0≤16* ψm*(2* T0* v+1)* L^(3* A0):=mul_nonneg hQ (by linarith)
    linarith
  have hSS:0≤(Sa* Sb)^2*(M* N / Y):=mul_nonneg (sq_nonneg _) hMNY
  have hL3:0≤343* L^3:=by
    have:0≤ L:=by linarith
    positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hSS) hP hP1 (mul_nonneg hSS hL3)
theorem final_eq (K0 ηm P0 v0 Y M N Sa Sb L A0 f:ℝ) (hY:0 < Y) (hL:0 < L) (hf:0 < f)
    (hv0:0 < v0) :
    16* Y^2*(2* K0* L / (f* v0) *
        (ηm^2*((Sa* Sb)^2*(M* N / Y)*(343* L^3)*(P0* L^(3* A0))))) =
      10976* K0* ηm^2* P0 / v0*(Y* M* N)*(Sa* Sb)^2* L^(3* A0+4)* f⁻¹:=by
  have hLpow:L^(3* A0+4)= L^(3* A0)* L^(4:ℕ):=by
    rw [Real.rpow_add hL,Real.rpow_ofNat]
  rw [hLpow]
  field_simp
  ring
open Classical in
set_option maxHeartbeats 2200000 in
theorem sum_le (hPC:EngineHeadPlan.PairCount) (X:Data) (Y c0:ℝ) (hY:0≤ Y) (hc0:0≤ c0)
    (hV:∀ i:Fin X.K,0 < Vb X i) (F:Tup X→ Tup X→ ℂ)
    (hF:∀ a b:Tup X,‖F a b‖ ≤
      if (aval a:ℝ)≤4* Y∧(aval b:ℝ)≤4* Y then c0 else 0) :
    ‖((∏ i:Fin X.K,Vb X i^2:ℝ):ℂ)⁻¹* ∑ a:Tup X,∑ b:Tup X,F a b‖ ≤
      16* Y^2* c0:=by
  have hPi:0 < (∏ i:Fin X.K,Vb X i^2:ℝ) :=
    Finset.prod_pos fun i _ => pow_pos (hV i) 2
  have hcount:=(hPC X Y hY).1
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPi]
  have hsum:‖∑ a:Tup X,∑ b:Tup X,F a b‖ ≤
      ((Finset.univ.filter (fun ab:Tup X × Tup X =>
        (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)).card:ℝ)* c0:=by
    calc ‖∑ a:Tup X,∑ b:Tup X,F a b‖
        ≤ ∑ a:Tup X,∑ b:Tup X,
            (if (aval a:ℝ)≤4* Y∧(aval b:ℝ)≤4* Y then c0 else 0):=by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
          exact hF a b
      _= ((Finset.univ.filter (fun ab:Tup X × Tup X =>
            (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)).card:ℝ)* c0:=by
          rw [Finset.card_filter,Nat.cast_sum,Finset.sum_mul,Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
  calc (∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹* ‖∑ a:Tup X,∑ b:Tup X,F a b‖
      ≤(∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹ *
          (((Finset.univ.filter (fun ab:Tup X × Tup X =>
            (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)).card:ℝ)* c0) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hPi.le)
    _= ((∏ i:Fin X.K,Vb X i^2:ℝ)⁻¹ *
          ((Finset.univ.filter (fun ab:Tup X × Tup X =>
            (aval ab.1:ℝ)≤4* Y∧(aval ab.2:ℝ)≤4* Y)).card:ℝ))* c0:=by ring
    _≤16* Y^2* c0:=mul_le_mul_of_nonneg_right hcount hc0
end WIns636
end
section
namespace WIns636
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineHead
open Classical in
set_option maxHeartbeats 2200000 in
theorem main (hPB:EngineHeadPlan.PairBound) (hPC:EngineHeadPlan.PairCount) :
    EngineHeadPlan.WIns:=by
  intro hW ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ _hsm _hcs hψm hψT hψ4 hν hc hκ hθ hθκ
    hE0 hA0 _hKE hCf _hcY _hcθ hv0
  have hT0:0≤ T0:=by
    by_contra h
    have h1:ψ 0= 0:=hψT 0 (by rw [abs_zero]; linarith)
    have h2:ψ 0= 1:=hψ4 0 (by rw [abs_zero]; norm_num)
    rw [h1] at h2
    exact zero_ne_one h2
  have hψm0:0≤ ψm:=le_trans (abs_nonneg _) (hψm 0)
  have hνabs:0≤ |(ν:ℝ)|:=abs_nonneg _
  have hK0r:(1:ℝ)≤ K0:=by exact_mod_cast hK0
  have hCf1:1≤ Cflat:=by linarith
  have hθ2:θ+ θ≤1:=by linarith
  have hκ2:κ+ κ≤1:=by linarith
  have hA00:0≤ A0:=by linarith
  refine ⟨10976* K0* ηm^2*(120+16* ψm*(2* T0* |(ν:ℝ)| +1)) / v0,
    Real.exp (1+3* |(ν:ℝ)| +144* cθ^2),?_⟩
  intro x hx X hX k M N Sa Sb σ α β hR _hJ hV hM hN hMN hσ hα hSa hβ hSb
  obtain ⟨hBH,_hcw,hlogY,_hcmp,hηm,hηs,hψeq⟩:=hR
  obtain ⟨hband,hsp,hflat,hJL,hY1,_hfY⟩:=hBH
  obtain ⟨hL,hM0,hN0,hlo,hhi,hνMN,hY4⟩:=regime ν θ cθ x M N k.Y hθ2 hx hM hN hMN hY1 hlogY
  have hL1:1≤ Real.log x:=by linarith
  have hL0:0 < Real.log x:=by linarith
  have hY0:0 < k.Y:=by linarith
  have hηm0:0≤ ηm:=le_trans (abs_nonneg _) (hηm 0)
  have hf0:0 < BFirst K0 hK0 X hX:=Real.exp_pos _
  obtain ⟨hPf,hPL⟩:=band_facts K0 hK0 c Cflat (Real.log x) X hX hc hCf1 hL1 hband hsp hflat
  have hPν:∀ i:Fin X.K,∀ p∈ P X i,|(ν:ℝ)| < (p:ℝ):=fun i p hp => by
    have:=hPL i p hp
    linarith
  obtain ⟨hJ1,hJ2⟩:=jbound (X.J:ℝ) (Real.log x) κ (Nat.cast_nonneg _) hJL hL1 hκ2 hκ
  have hw:=weight_le hW K0 hK0 X hX v0 (Real.log x) hv0 hV hPf hJ1 hJ2
  have hW0:0≤2* K0* Real.log x / (BFirst K0 hK0 X hX* v0):=by
    have h1:0≤2*(K0:ℝ)* Real.log x:=by positivity
    exact div_nonneg h1 (mul_pos hf0 hv0).le
  have hMNY:0≤ M* N / k.Y:=div_nonneg (mul_pos hM0 hN0).le hY0.le
  have hlo':0≤ Real.log (M* N):=by linarith
  have hB:=bnd_le Sa Sb M N k.Y (Real.log x) A0 ψm T0 |(ν:ℝ)| hMNY hL1 hlo' hhi hA00 hψm0 hT0
    hνabs
  have hBnd0:0≤(Sa* Sb)^2*(M* N / k.Y)*(5+ Real.log (M* N))^3 *
      (120+16* ψm*(2* T0* |(ν:ℝ)| +1)* Real.log x^(3* A0)):=by
    have hLA:0≤ Real.log x^(3* A0):=Real.rpow_nonneg hL0.le _
    have h5:0≤5+ Real.log (M* N):=by linarith
    have hP1:0≤120+16* ψm*(2* T0* |(ν:ℝ)| +1)* Real.log x^(3* A0):=by
      have h1:0≤2* T0* |(ν:ℝ)| +1:=by
        have:=mul_nonneg hT0 hνabs
        linarith
      have h2:0≤16* ψm*(2* T0* |(ν:ℝ)| +1)* Real.log x^(3* A0) :=
        mul_nonneg (mul_nonneg (by linarith) h1) hLA
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hMNY) (pow_nonneg h5 3)) hP1
  have hpair:∀ a b:Tup X,
      ‖(if Nat.Coprime (aval a) (aval b) then
          sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b))*((1 - wAB X a b:ℝ):ℂ) *
            Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)
        else 0)‖ ≤
        (if (aval a:ℝ)≤4* k.Y∧(aval b:ℝ)≤4* k.Y then
          2* K0* Real.log x / (BFirst K0 hK0 X hX* v0) *
            (ηm^2*((Sa* Sb)^2*(M* N / k.Y)*(5+ Real.log (M* N))^3 *
              (120+16* ψm*(2* T0* |(ν:ℝ)| +1)* Real.log x^(3* A0))))
        else 0):=by
    intro a b
    have hc0:0≤2* K0* Real.log x / (BFirst K0 hK0 X hX* v0) *
        (ηm^2*((Sa* Sb)^2*(M* N / k.Y)*(5+ Real.log (M* N))^3 *
          (120+16* ψm*(2* T0* |(ν:ℝ)| +1)* Real.log x^(3* A0)))) :=
      mul_nonneg hW0 (mul_nonneg (sq_nonneg _) hBnd0)
    by_cases hab:Nat.Coprime (aval a) (aval b)
    · rw [if_pos hab]
      rw [norm_mul,norm_mul,norm_mul,Complex.norm_conj,norm_sig σ hσ,norm_sig σ hσ,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw a b).1,one_mul,one_mul]
      by_cases hE:k.η ((aval a:ℝ) / k.Y)* k.η ((aval b:ℝ) / k.Y)= 0
      · have hD:Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)= 0:=by
          unfold Dprim
          rw [hE]
          simp
        rw [hD,norm_zero,mul_zero]
        split_ifs
        · exact hc0
        · exact le_refl 0
      · have ha:=supp_bounds k.η k.Y (aval a:ℝ) hY0 hηs (left_ne_zero_of_mul hE)
        have hb:=supp_bounds k.η k.Y (aval b:ℝ) hY0 hηs (right_ne_zero_of_mul hE)
        rw [if_pos ⟨ha.2,hb.2⟩]
        have hD:=dprim_le k (Real.log x) A0 ν α β M N ηm (aval a) (aval b) hab hηm
        have hPBab:=hPB k (Real.log x) A0 ψm T0 ν M N Sa Sb α β (aval a) (aval b) hν hL0.le
          hY1 hT0 (by intro u; rw [hψeq]; exact hψm u) (by intro u hu; rw [hψeq]; exact hψT u hu)
          hM0 hN0 hνMN hY4 hα hSa (fun s hs => ⟨(hβ s hs).1,(hβ s hs).2.1⟩) hSb
          ha.1 ha.2 hb.1 hb.2 (gcd_aval X a ν hν (fun i => hPν i _ (a i).2))
          (gcd_aval X b ν hν (fun i => hPν i _ (b i).2))
        have h1:‖Dprim k (Real.log x) A0 ν α β M N (aval a) (aval b)‖ ≤
            ηm^2*((Sa* Sb)^2*(M* N / k.Y)*(5+ Real.log (M* N))^3 *
              (120+16* ψm*(2* T0* |(ν:ℝ)| +1)* Real.log x^(3* A0))) :=
          le_trans hD (mul_le_mul_of_nonneg_left hPBab (sq_nonneg _))
        exact mul_le_mul (hw a b).2 h1 (norm_nonneg _) hW0
    · rw [if_neg hab,norm_zero]
      split_ifs
      · exact hc0
      · exact le_refl 0
  have hVpos:∀ i:Fin X.K,0 < Vb X i:=fun i => lt_of_lt_of_le hv0 (hV i)
  have hS:=sum_le hPC X k.Y _ hY0.le
    (mul_nonneg hW0 (mul_nonneg (sq_nonneg _) hBnd0)) hVpos _ hpair
  refine le_trans hS ?_
  rw [← final_eq K0 ηm (120+16* ψm*(2* T0* |(ν:ℝ)| +1)) v0 k.Y M N Sa Sb (Real.log x) A0
    (BFirst K0 hK0 X hX) hY0 hL0 hf0 hv0]
  have hY2:0≤16* k.Y^2:=by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) hW0) hY2
end WIns636
end
section
namespace AuditHead
theorem n41:Tau2Stmt.Tau2:=Tau2Proof.main
theorem n24:EngineHead.Split:=Split608.split
theorem n51:EngineHeadPlan.Tau1:=Tau1P630.main
theorem n54:EngineHeadPlan.HnuBound:=HeadHnu632.main
theorem n61:EngineHeadPlan.PrimCore:=PrimCore635.main
theorem n65:EngineHeadPlan.Scales:=Scales631.main
theorem n52:EngineHeadPlan.Avg:=AvgP637.main
theorem n70:EngineHeadPlan.PairCount:=HeadPairs632.main
theorem n60:EngineHeadPlan.Prim:=Prim635.main n61
theorem n66:EngineHeadPlan.PairBound:=PairBound641.pairBound_of n51 n41 n54
theorem n68:EngineHeadPlan.T0Bound:=T0B643.main n60 n41 n54 n70
theorem n67:EngineHeadPlan.GcdBound:=HeadGcd642.main n66 n70
theorem n69:EngineHeadPlan.WIns:=WIns636.main n66 n70
theorem n26:EngineHead.H:=H617.h_of n24 n52 n65 n67 n68 n69
end AuditHead
end
section
namespace EngineEnd
open Reg Count Dirty Engine EngineRoot EnginePair
def Bij:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (n:ℕ),
    ν≠ 0→0 < k.Y→0 < M→0 < N →
    (∀ q q':Site X,val q= val q'→ q= q') →
    (∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4)→(∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1) →
    (∀ p:ℕ,‖σ p‖ = 1) →
    (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M) →
    (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N∧ ∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) →
    (∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,IsOmission X G Dd→ Dd < 2^ n) →
    opSum X k L A0 ν M N σ α β n= pairSum X k L A0 ν M N σ α β
def W:Prop :=
  ∀ (X:Data) (a b:Tup X),
    0≤ wAB X a b∧ wAB X a b≤1 ∧
    1 - wAB X a b≤ ∑ i:Fin X.K,
      ((X.J:ℝ)*(1 / ((a i).1* Vb X i)+1 / ((b i).1* Vb X i)) +
        (X.J:ℝ)*((X.J:ℝ) - 1) / 2* ∑ p∈ P X i,(1 / ((p:ℝ)* Vb X i))^2)
def OBody:Prop :=
  ∀ (ν:ℤ) (K0:ℕ) (hK0:1≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0:ℝ) (ψ:ℝ→ ℝ),
    ContDiff ℝ (⊤:ℕ∞) ψ→ HasCompactSupport ψ →
    (∀ x,|ψ x| ≤ ψm)→(∀ x,T0 < |x| → ψ x= 0)→(∀ x,|x| ≤4→ ψ x= 1) →
    ν≠ 0→2≤ c→0 < κ→0 < θ→2* θ+3* κ < 1→0 < E0 →
    E0+1 < A0→2* E0+2≤ κ* K0→20*(K0+3* A0+ E0+2)≤ Cflat →
    0 < cY→0 < cθ →
    ∃ Ch x0:ℝ,∀ x:ℝ,x0≤ x →
      ∀ (X:Data) (hX:X.K= K0) (k:Kern) (M N Sa Sb:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (n:ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J= ⌊Real.log x^ κ⌋₊ →
        0 < M→ x^(1 / 6:ℝ)≤ k.Y* M→ x^(1 / 6:ℝ)≤ N→2^ n* k.Y* M≤ x^(2:ℝ) →
        (∀ p:ℕ,‖σ p‖ = 1) →
        (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M)→(∀ m:ℤ,‖α m‖ ≤ Sa) →
        (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N∧ ∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) →
        (∀ s:ℤ,‖β s‖ ≤ Sb) →
        (∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,IsOmission X G Dd→ Dd < 2^ n) →
        ‖pairSum X k (Real.log x) A0 ν M N σ α β‖ ≤
          Ch*(n:ℝ)*(k.Y* M* N)*(Sa* Sb)^2*(Real.log x^(-E0) +
            (Real.log x^(3* A0)* BFirst K0 hK0 X hX^(-(1 / 3:ℝ))+ x^(-(1 / 4000:ℝ))))
def O:Prop:=Inputs→ OBody
end EngineEnd
end
section
namespace EngineEndO566
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
theorem rootHyp_kAt {K0:ℕ} {hK0:1≤ K0} {c κ θ A0 Cflat cY cθ ηm L:ℝ} {ψ:ℝ→ ℝ}
    {X:Data} {hX:X.K= K0} {k:Kern} (j:ℕ)
    (h:RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k) :
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX (kAt k j):=h
theorem norm_sig {σ:ℕ→ ℂ} (hσ:∀ p:ℕ,‖σ p‖ = 1) (n:ℕ):‖sig σ n‖ = 1:=by
  unfold sig
  rw [norm_prod]
  exact Finset.prod_eq_one (fun p _ => hσ p)
theorem fSig_norm_le {X:Data} {A B:ℝ} {σ:ℕ→ ℂ} {α β:ℤ→ ℂ} {Sa Sb:ℝ}
    (hσ:∀ p:ℕ,‖σ p‖ = 1) (hα:∀ m:ℤ,‖α m‖ ≤ Sa) (hβ:∀ s:ℤ,‖β s‖ ≤ Sb)
    (y:AState X A B):‖fSig X A B σ α β y‖ ≤ Sa* Sb:=by
  unfold fSig
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,norm_sig hσ,one_mul]
  exact mul_le_mul (hα _) (hβ _) (norm_nonneg _) ((norm_nonneg _).trans (hα 0))
theorem sum_scales {n:ℕ} {Y M N Ck S F:ℝ} (z:ℕ→ ℂ)
    (hz:∀ j < n,‖z j‖ ≤ Ck*(2^ j* Y* M* N)* S^2* F) :
    ‖∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹* z j‖ ≤ Ck*(n:ℝ)*(Y* M* N)* S^2* F:=by
  calc ‖∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹* z j‖
      ≤ ∑ j∈ Finset.range n,‖((2:ℂ)^ j)⁻¹* z j‖:=norm_sum_le _ _
    _≤ ∑ j∈ Finset.range n,Ck*(Y* M* N)* S^2* F:=by
        apply Finset.sum_le_sum
        intro j hj
        have hjn:j < n:=Finset.mem_range.1 hj
        rw [norm_mul,norm_inv,norm_pow,Complex.norm_two]
        have h2:(0:ℝ) < 2^ j:=by positivity
        calc ((2:ℝ)^ j)⁻¹* ‖z j‖ ≤((2:ℝ)^ j)⁻¹*(Ck*(2^ j* Y* M* N)* S^2* F) :=
              mul_le_mul_of_nonneg_left (hz j hjn) (inv_nonneg.2 h2.le)
          _= Ck*(Y* M* N)* S^2* F:=by field_simp
    _= Ck*(n:ℝ)*(Y* M* N)* S^2* F:=by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
set_option maxHeartbeats 2200000 in
theorem o_of_bij (hBij:Bij):O:=by
  rintro ⟨hK,hRH⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψs hψc hψm hψT hψ4 hν hc hκ hθ hθκ hE0 hA0
    hEK hCf hcY hcθ
  obtain ⟨Ck,x0,hCk⟩:=hK ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hψs hψc hψm hψT hν hc hκ hθ
    hθκ hE0 hA0 hEK hCf hcY hcθ
  refine ⟨Ck,max x0 3,?_⟩
  intro x hx X hX k M N Sa Sb σ α β n hRoot hJ hM hYM hN hcap hσ hαs hαb hβs hβb hom
  have hx0:x0≤ x:=le_trans (le_max_left _ _) hx
  have hx3:(3:ℝ)≤ x:=le_trans (le_max_right _ _) hx
  have hxpos:0 < x:=by linarith
  have h6:0 < x^(1 / 6:ℝ):=Real.rpow_pos_of_pos hxpos _
  have hNpos:0 < N:=lt_of_lt_of_le h6 hN
  have hR:=hRoot
  unfold RootHyp BHyp at hR
  obtain ⟨⟨_,_,_,_,hY1,_⟩,_,_,_,_,hηs,hψeq⟩:=hR
  have hYpos:0 < k.Y:=by linarith
  have hlog:1 < Real.log x:=by
    rw [Real.lt_log_iff_exp_lt hxpos]
    have:=Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hCfpos:0 < Cflat:=by
    have hK0r:(1:ℝ)≤(K0:ℝ):=by exact_mod_cast hK0
    linarith
  have hsite:=(hRH K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k hRoot).1 hc hCfpos hlog
  have hη:∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4:=by
    intro u hu
    by_contra hcon
    refine hu (hηs u ?_)
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (not_le.1 h)
    · exact Or.inr (not_le.1 h)
  have hψ1:∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1:=by
    intro u hu
    rw [hψeq]
    exact hψ4 u hu
  rw [← hBij X k (Real.log x) A0 ν M N σ α β n hν hYpos hM hNpos hsite hη hψ1 hσ hαs hβs hom]
  unfold opSum
  apply sum_scales
  intro j hjn
  have h2j:(1:ℝ)≤2^ j:=one_le_pow₀ (by norm_num)
  have h2jn:(2:ℝ)^ j≤2^ n:=pow_le_pow_right₀ (by norm_num) hjn.le
  have hYMpos:0 < k.Y* M:=mul_pos hYpos hM
  have hA6:x^(1 / 6:ℝ)≤2^ j* k.Y* M:=by
    rw [mul_assoc]
    nlinarith
  have hA2:2^ j* k.Y* M≤ x^(2:ℝ):=by
    calc (2:ℝ)^ j* k.Y* M= 2^ j*(k.Y* M):=by ring
      _≤2^ n*(k.Y* M):=mul_le_mul_of_nonneg_right h2jn hYMpos.le
      _= 2^ n* k.Y* M:=by ring
      _≤ x^(2:ℝ):=hcap
  exact hCk x hx0 X hX (kAt k j) (2^ j* k.Y* M) N (Sa* Sb) (fSig X (2^ j* k.Y* M) N σ α β)
    (rootHyp_kAt j hRoot) hJ hA6 hN hA2 (fSig_norm_le hσ hαb hβb)
end EngineEndO566
end
section
namespace EngineEnd
def CmpNuReal:Prop :=
  ∀ (L A0 Y:ℝ) (ν n:ℤ),(starRingEnd ℂ) (Engine.cmpNu L A0 Y ν n)= Engine.cmpNu L A0 Y ν n
end EngineEnd
end
section
open MeasureTheory
namespace CmpRealReview
lemma dZ_neg (x:ℝ):Dirty.dZ (-x)= Dirty.dZ x:=by
  unfold Dirty.dZ
  apply le_antisymm
  · calc |-x - (round (-x):ℝ)| ≤ |-x - ((-round x:ℤ):ℝ)|:=round_le (-x) (-round x)
      _= |x - (round x:ℝ)|:=by
        rw [← abs_neg]; congr 1; push_cast; ring
  · calc |x - (round x:ℝ)| ≤ |x - ((-round (-x):ℤ):ℝ)|:=round_le x (-round (-x))
      _= |-x - (round (-x):ℝ)|:=by
        rw [← abs_neg]; congr 1; push_cast; ring
lemma dZ_add_int (x:ℝ) (m:ℤ):Dirty.dZ (x+ m)= Dirty.dZ x:=by
  unfold Dirty.dZ
  rw [round_add_intCast]
  congr 1; push_cast; ring
def B (L A0 Y:ℝ) (x:ℝ):Prop :=
  ∃ kk:ℕ,∃ h:ℤ,1≤ kk∧(kk:ℝ)≤ L^ A0∧ Int.gcd h kk= 1 ∧
    Dirty.dZ (x - h / kk)≤2* L^ A0 / Y
lemma B_add_int (L A0 Y x:ℝ) (m:ℤ):B L A0 Y (x+ m)↔ B L A0 Y x:=by
  unfold B
  constructor
  · rintro ⟨kk,h,h1,h2,h3,h4⟩
    refine ⟨kk,h,h1,h2,h3,?_⟩
    have e:x+(m:ℝ) - (h:ℝ) / (kk:ℝ)= (x - (h:ℝ) / (kk:ℝ))+(m:ℝ):=by ring
    rw [e,dZ_add_int] at h4
    exact h4
  · rintro ⟨kk,h,h1,h2,h3,h4⟩
    refine ⟨kk,h,h1,h2,h3,?_⟩
    have e:x+(m:ℝ) - (h:ℝ) / (kk:ℝ)= (x - (h:ℝ) / (kk:ℝ))+(m:ℝ):=by ring
    rw [e,dZ_add_int]
    exact h4
lemma gcd_neg_left' (h:ℤ) (k:ℤ):Int.gcd (-h) k= Int.gcd h k:=by
  simp [Int.gcd,Int.natAbs_neg]
lemma B_neg (L A0 Y x:ℝ):B L A0 Y (-x)↔ B L A0 Y x:=by
  have key:∀ y,B L A0 Y y→ B L A0 Y (-y):=by
    rintro y ⟨kk,h,h1,h2,h3,h4⟩
    refine ⟨kk,-h,h1,h2,?_,?_⟩
    · rw [gcd_neg_left']; exact h3
    · have e:-y - ((-h:ℤ):ℝ) / (kk:ℝ)= -(y - (h:ℝ) / (kk:ℝ)):=by push_cast; ring
      rw [e,dZ_neg]; exact h4
  constructor
  · intro hx
    have:=key (-x) hx
    rwa [neg_neg] at this
  · exact key x
lemma fract_mem_M1 (L A0 Y x:ℝ):Int.fract x∈ Dirty.M1 L A0 Y↔ B L A0 Y x:=by
  have hx:B L A0 Y (Int.fract x)↔ B L A0 Y x:=by
    rw [← B_add_int L A0 Y (Int.fract x) (⌊x⌋),Int.fract_add_floor]
  show (0≤ Int.fract x∧ Int.fract x < 1∧ B L A0 Y (Int.fract x))↔ _
  rw [hx]
  exact ⟨fun h => h.2.2,fun h => ⟨Int.fract_nonneg x,Int.fract_lt_one x,h⟩⟩
lemma mem_M1nu_iff (L A0 Y:ℝ) (ν:ℤ) (θ:ℝ) :
    θ∈ Engine.M1nu L A0 Y ν↔ (0≤ θ∧ θ < 1)∧ B L A0 Y (-(ν:ℝ)* θ):=by
  show (0≤ θ∧ θ < 1∧ Int.fract (-(ν:ℝ)* θ)∈ Dirty.M1 L A0 Y)↔ _
  rw [fract_mem_M1]
  exact and_assoc.symm
lemma refl_mem (L A0 Y:ℝ) (ν:ℤ) (θ:ℝ) (h0:θ≠ 0) (h1:θ≠ 1) :
    (1 - θ)∈ Engine.M1nu L A0 Y ν↔ θ∈ Engine.M1nu L A0 Y ν:=by
  rw [mem_M1nu_iff,mem_M1nu_iff]
  have hB:B L A0 Y (-(ν:ℝ)*(1 - θ))↔ B L A0 Y (-(ν:ℝ)* θ):=by
    have e:-(ν:ℝ)*(1 - θ)= -(-(ν:ℝ)* θ)+((-ν:ℤ):ℝ):=by push_cast; ring
    rw [e,B_add_int,B_neg]
  rw [hB]
  have hI:(0≤1 - θ∧1 - θ < 1)↔ (0≤ θ∧ θ < 1):=by
    constructor
    · rintro ⟨a,b⟩
      refine ⟨by linarith,?_⟩
      rcases lt_or_eq_of_le (show θ≤1 by linarith) with h | h
      · exact h
      · exact absurd h h1
    · rintro ⟨a,b⟩
      refine ⟨by linarith,?_⟩
      rcases lt_or_eq_of_le a with h | h
      · linarith
      · exact absurd h.symm h0
  rw [hI]
lemma ae_refl (L A0 Y:ℝ) (ν:ℤ) :
    ((fun t:ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν) =ᵐ[volume] Engine.M1nu L A0 Y ν:=by
  have h01:(volume:Measure ℝ) ({0,1}:Set ℝ)= 0:=(Set.toFinite _).measure_zero _
  have hae:∀ᵐ θ ∂(volume:Measure ℝ),θ≠ 0∧ θ≠ 1:=by
    rw [ae_iff]
    apply measure_mono_null _ h01
    intro θ hθ
    simp only [Set.mem_ofPred_eq,ne_eq,not_and_or,not_not] at hθ
    rcases hθ with h | h <;> simp [h]
  filter_upwards [hae] with θ hθ
  exact propext (refl_mem L A0 Y ν θ hθ.1 hθ.2)
lemma conj_char (θ:ℝ) (n:ℤ) :
    (starRingEnd ℂ) (Complex.exp (2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ))) =
      Complex.exp (2* Real.pi* Complex.I*((1 - θ:ℝ):ℂ)*(n:ℂ)):=by
  rw [← Complex.exp_conj]
  have h1:(starRingEnd ℂ) (2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ)) =
      -(2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ)):=by
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,map_intCast,map_ofNat]
    ring
  have h2:2* Real.pi* Complex.I*((1 - θ:ℝ):ℂ)*(n:ℂ) =
      (n:ℂ)*(2* Real.pi* Complex.I)+ -(2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ)):=by
    push_cast; ring
  rw [h1,h2,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,one_mul]
theorem cmpNu_real (L A0 Y:ℝ) (ν n:ℤ) :
    (starRingEnd ℂ) (Engine.cmpNu L A0 Y ν n)= Engine.cmpNu L A0 Y ν n:=by
  unfold Engine.cmpNu
  have hR:MeasurePreserving (fun t:ℝ => 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume 1
  have hE:MeasurableEmbedding (fun t:ℝ => 1 - t) :=
    (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding
  let f:ℝ→ ℂ:=fun θ => Complex.exp (2* Real.pi* Complex.I*(θ:ℂ)*(n:ℂ))
  have step1:(starRingEnd ℂ) (∫ θ in Engine.M1nu L A0 Y ν,f θ) =
      ∫ θ in Engine.M1nu L A0 Y ν,(starRingEnd ℂ) (f θ):=integral_conj.symm
  have step2:(∫ θ in Engine.M1nu L A0 Y ν,(starRingEnd ℂ) (f θ)) =
      ∫ θ in Engine.M1nu L A0 Y ν,f (1 - θ):=by
    congr 1
    ext θ
    exact conj_char θ n
  have step3:(∫ θ in Engine.M1nu L A0 Y ν,f (1 - θ)) =
      ∫ θ in (fun t:ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν,f (1 - θ) :=
    (setIntegral_congr_set (ae_refl L A0 Y ν)).symm
  have step4:(∫ θ in (fun t:ℝ => 1 - t) ⁻¹' Engine.M1nu L A0 Y ν,f (1 - θ)) =
      ∫ θ in Engine.M1nu L A0 Y ν,f θ :=
    hR.setIntegral_preimage_emb hE f (Engine.M1nu L A0 Y ν)
  exact step1.trans (step2.trans (step3.trans step4))
end CmpRealReview
end
section
namespace CmpRealGate
theorem cmpNuReal:EngineEnd.CmpNuReal:=CmpRealReview.cmpNu_real
end CmpRealGate
end
section
namespace W578
open Finset
noncomputable def esum (q:ℕ→ ℝ) (J:ℕ) (A:Finset ℕ):ℝ :=
  ∑ S∈ A.powersetCard J,∏ p∈ S,q p
noncomputable def wJ (q:ℕ→ ℝ) (J:ℕ) (A:Finset ℕ):ℝ :=
  (J.factorial:ℝ)* esum q J A
theorem mul_esum_erase (q:ℕ→ ℝ) (J:ℕ) (A:Finset ℕ) (p:ℕ) (hp:p∈ A) :
    q p* esum q J (A.erase p) =
      ∑ T∈(A.powersetCard (J+1)).filter (fun T => p∈ T),∏ x∈ T,q x:=by
  unfold esum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => insert p S) (fun T => T.erase p) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS:p ∉ S:=fun h => (Finset.notMem_erase p A) (hS.1 h)
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    refine ⟨⟨Finset.insert_subset hp (hS.1.trans (Finset.erase_subset p A)),?_⟩,
      Finset.mem_insert_self p S⟩
    rw [Finset.card_insert_of_notMem hpS,hS.2]
  · intro T hT
    simp only [Finset.mem_filter,Finset.mem_powersetCard] at hT
    simp only [Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase p hT.1.1,?_⟩
    rw [Finset.card_erase_of_mem hT.2,hT.1.2]
    rfl
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS:p ∉ S:=fun h => (Finset.notMem_erase p A) (hS.1 h)
    exact Finset.erase_insert hpS
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.insert_erase hT.2
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    have hpS:p ∉ S:=fun h => (Finset.notMem_erase p A) (hS.1 h)
    rw [Finset.prod_insert hpS]
theorem succ_mul_esum (q:ℕ→ ℝ) (J:ℕ) (A:Finset ℕ) :
    ((J:ℝ)+1)* esum q (J+1) A= ∑ p∈ A,q p* esum q J (A.erase p):=by
  rw [Finset.sum_congr rfl (fun p hp => mul_esum_erase q J A p hp)]
  rw [Finset.sum_comm' (t':=A.powersetCard (J+1)) (s':=fun T => T)
    (f:=fun _ T => ∏ x∈ T,q x)]
  · unfold esum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_const,hT.2,nsmul_eq_mul]
    push_cast
    ring
  · intro p T
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨_,⟨hTA,hc⟩,hpT⟩
      exact ⟨hpT,hTA,hc⟩
    · rintro ⟨hpT,hTA,hc⟩
      exact ⟨hTA hpT,⟨hTA,hc⟩,hpT⟩
theorem wJ_zero (q:ℕ→ ℝ) (A:Finset ℕ):wJ q 0 A= 1:=by
  simp [wJ,esum]
theorem wJ_succ (q:ℕ→ ℝ) (J:ℕ) (A:Finset ℕ) :
    wJ q (J+1) A= ∑ p∈ A,q p* wJ q J (A.erase p):=by
  unfold wJ
  calc (((J+1).factorial:ℕ):ℝ)* esum q (J+1) A
      = (J.factorial:ℝ)*(((J:ℝ)+1)* esum q (J+1) A):=by
        rw [Nat.factorial_succ]
        push_cast
        ring
    _= (J.factorial:ℝ)* ∑ p∈ A,q p* esum q J (A.erase p):=by
        rw [succ_mul_esum]
    _= ∑ p∈ A,q p*((J.factorial:ℝ)* esum q J (A.erase p)):=by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
theorem wJ_range (q:ℕ→ ℝ) (hq:∀ p,0≤ q p) (J:ℕ) :
    ∀ A:Finset ℕ,0≤ wJ q J A∧ wJ q J A≤(∑ p∈ A,q p)^ J:=by
  induction J with
  | zero =>
    intro A
    simp [wJ_zero]
  | succ J ih =>
    intro A
    rw [wJ_succ]
    constructor
    · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hq p) (ih _).1)
    · calc ∑ p∈ A,q p* wJ q J (A.erase p)
          ≤ ∑ p∈ A,q p*(∑ x∈ A,q x)^ J:=by
            refine Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left ?_ (hq p))
            refine (ih _).2.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun x _ => hq x)) ?_ J)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p A)
              (fun x _ _ => hq x)
        _= (∑ p∈ A,q p)^(J+1):=by
            rw [← Finset.sum_mul]
            ring
theorem half_coef_nonneg (J:ℕ):0≤(J:ℝ)*((J:ℝ) - 1) / 2:=by
  rcases Nat.eq_zero_or_pos J with h | h
  · simp [h]
  · have h1:(1:ℝ)≤ J:=by exact_mod_cast h
    have h2:0≤(J:ℝ) - 1:=by linarith
    have h3:0≤(J:ℝ):=by linarith
    have:=mul_nonneg h3 h2
    linarith
theorem wJ_deficit (q:ℕ→ ℝ) (hq:∀ p,0≤ q p) (J:ℕ) :
    ∀ A:Finset ℕ,(∑ p∈ A,q p)≤1 →
      1 - wJ q J A≤(J:ℝ)*(1 - ∑ p∈ A,q p) +
        (J:ℝ)*((J:ℝ) - 1) / 2* ∑ p∈ A,q p^2:=by
  induction J with
  | zero =>
    intro A _
    simp [wJ_zero]
  | succ J ih =>
    intro A hA
    rw [wJ_succ]
    have hs0:0≤ ∑ p∈ A,q p:=Finset.sum_nonneg (fun p _ => hq p)
    have hT0:0≤ ∑ p∈ A,q p^2:=Finset.sum_nonneg (fun p _ => sq_nonneg (q p))
    have hc0:=half_coef_nonneg J
    have hJ0:(0:ℝ)≤ J:=Nat.cast_nonneg J
    obtain ⟨C,hC⟩:∃ C:ℝ,C= 1 - (J:ℝ)*(1 - ∑ x∈ A,q x) -
        (J:ℝ)*((J:ℝ) - 1) / 2* ∑ x∈ A,q x^2:=⟨_,rfl⟩
    have hstep:∀ p∈ A,q p* C - (J:ℝ)* q p^2≤ q p* wJ q J (A.erase p):=by
      intro p hpA
      have hsub:∑ x∈ A.erase p,q x= (∑ x∈ A,q x) - q p:=by
        rw [← Finset.sum_erase_add A q hpA]
        ring
      have hle:∑ x∈ A.erase p,q x≤1:=by
        rw [hsub]
        linarith [hq p]
      have hT':∑ x∈ A.erase p,q x^2≤ ∑ x∈ A,q x^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p A)
          (fun x _ _ => sq_nonneg (q x))
      have hih:=ih (A.erase p) hle
      rw [hsub] at hih
      have hCp:C - (J:ℝ)* q p≤ wJ q J (A.erase p):=by
        rw [hC]
        nlinarith [mul_le_mul_of_nonneg_left hT' hc0]
      nlinarith [mul_le_mul_of_nonneg_left hCp (hq p)]
    have hsum:=Finset.sum_le_sum hstep
    have hrw:∑ p∈ A,(q p* C - (J:ℝ)* q p^2) =
        (∑ p∈ A,q p)* C - (J:ℝ)* ∑ p∈ A,q p^2:=by
      rw [Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    rw [hrw,hC] at hsum
    push_cast
    have h1s:0≤1 - ∑ p∈ A,q p:=sub_nonneg.2 hA
    nlinarith [mul_nonneg (mul_nonneg hJ0 h1s) h1s,mul_nonneg (mul_nonneg hc0 hT0) h1s]
theorem one_sub_prod_le_sum {ι:Type*} (s:Finset ι) (f:ι→ ℝ)
    (h0:∀ i∈ s,0≤ f i) (h1:∀ i∈ s,f i≤1) :
    1 - ∏ i∈ s,f i≤ ∑ i∈ s,(1 - f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    have h0':∀ i∈ s,0≤ f i:=fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1':∀ i∈ s,f i≤1:=fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP1:∏ i∈ s,f i≤1:=Finset.prod_le_one h0' h1'
    have hih:=ih h0' h1'
    have hx0:=h0 x (Finset.mem_insert_self x s)
    have hx1:=h1 x (Finset.mem_insert_self x s)
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hP1)]
theorem sum_le_add_sum_erase (q:ℕ→ ℝ) (B:Finset ℕ) (b:ℕ) (hb:0≤ q b) :
    ∑ p∈ B,q p≤ q b+ ∑ p∈ B.erase b,q p:=by
  by_cases h:b∈ B
  · rw [Finset.add_sum_erase B q h]
  · rw [Finset.erase_eq_of_notMem h]
    linarith
set_option maxHeartbeats 2200000 in
theorem local_bound (P:Finset ℕ) (hP:∀ p∈ P,0 < p) (a b:ℕ) (ha:a∈ P)
    (J:ℕ) (V:ℝ) (hV:V= ∑ p∈ P,(1:ℝ) / p) (w:ℝ)
    (hw:w= (V^ J)⁻¹*(J.factorial:ℝ) *
      ∑ S∈((P.erase a).erase b).powersetCard J,∏ p∈ S,(1:ℝ) / p) :
    0≤ w∧ w≤1 ∧
      1 - w≤(J:ℝ)*(1 / ((a:ℝ)* V)+1 / ((b:ℝ)* V)) +
        (J:ℝ)*((J:ℝ) - 1) / 2* ∑ p∈ P,(1 / ((p:ℝ)* V))^2:=by
  have hV0:0≤ V:=by
    rw [hV]
    exact Finset.sum_nonneg (fun p _ => by positivity)
  have hVpos:0 < V:=by
    have ha0:(0:ℝ) < 1 / (a:ℝ):=by
      have:(0:ℝ) < a:=by exact_mod_cast hP a ha
      positivity
    have hle:(1:ℝ) / (a:ℝ)≤ ∑ p∈ P,(1:ℝ) / p :=
      Finset.single_le_sum (f:=fun p:ℕ => (1:ℝ) / p) (fun p _ => by positivity) ha
    rw [hV]
    linarith
  set q:ℕ→ ℝ:=fun p => 1 / ((p:ℝ)* V) with hqdef
  have hq:∀ p,0≤ q p:=fun p => by
    simp only [hqdef]
    positivity
  have hqsplit:∀ p:ℕ,q p= (1:ℝ) / p* V⁻¹:=fun p => by
    simp only [hqdef]
    rw [one_div,one_div,mul_inv]
  have hsumP:∑ p∈ P,q p= 1:=by
    rw [Finset.sum_congr rfl (fun p _ => hqsplit p),← Finset.sum_mul,← hV]
    exact mul_inv_cancel₀ hVpos.ne'
  set A:=(P.erase a).erase b with hAdef
  have hwJ:w= wJ q J A:=by
    rw [hw]
    unfold wJ esum
    rw [mul_comm ((V^ J)⁻¹),mul_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.prod_congr rfl (fun p _ => hqsplit p),Finset.prod_mul_distrib,Finset.prod_const,
      hS.2,inv_pow]
    ring
  have hAsub:A ⊆ P:=(Finset.erase_subset b _).trans (Finset.erase_subset a P)
  have hsA1:∑ p∈ A,q p≤1:=by
    rw [← hsumP]
    exact Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun x _ _ => hq x)
  have hsA0:0≤ ∑ p∈ A,q p:=Finset.sum_nonneg (fun p _ => hq p)
  have hdef:1 - ∑ p∈ A,q p≤ q a+ q b:=by
    have h1:∑ p∈ P,q p= q a+ ∑ p∈ P.erase a,q p:=(Finset.add_sum_erase P q ha).symm
    have h2:=sum_le_add_sum_erase q (P.erase a) b (hq b)
    rw [hAdef]
    linarith
  have hTA:∑ p∈ A,q p^2≤ ∑ p∈ P,q p^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun x _ _ => sq_nonneg (q x))
  obtain ⟨hr0,hr1⟩:=wJ_range q hq J A
  have hdeficit:=wJ_deficit q hq J A hsA1
  have hc0:=half_coef_nonneg J
  have hJ0:(0:ℝ)≤ J:=Nat.cast_nonneg J
  refine ⟨?_,?_,?_⟩
  · rw [hwJ]
    exact hr0
  · rw [hwJ]
    exact hr1.trans (pow_le_one₀ hsA0 hsA1)
  · rw [hwJ]
    have e1:(1 / ((a:ℝ)* V)+1 / ((b:ℝ)* V))= q a+ q b:=rfl
    have e2:∑ p∈ P,(1 / ((p:ℝ)* V))^2= ∑ p∈ P,q p^2:=rfl
    rw [e1,e2]
    nlinarith [mul_le_mul_of_nonneg_left hdef hJ0,mul_le_mul_of_nonneg_left hTA hc0]
end W578
end
section
namespace W578
open Dirty EngineEnd
theorem W_holds:EngineEnd.W:=by
  intro X a b
  have hloc:=fun i:Fin X.K =>
    local_bound (P X i) (fun p hp => (Finset.mem_filter.1 hp).2.pos) (a i).1 (b i).1 (a i).2
      X.J (Vb X i) rfl _ rfl
  unfold wAB
  refine ⟨Finset.prod_nonneg (fun i _ => (hloc i).1),
    Finset.prod_le_one (fun i _ => (hloc i).1) (fun i _ => (hloc i).2.1),?_⟩
  exact (one_sub_prod_le_sum _ _ (fun i _ => (hloc i).1) (fun i _ => (hloc i).2.1)).trans
    (Finset.sum_le_sum (fun i _ => (hloc i).2.2))
end W578
end
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
open Classical in
noncomputable def listSum (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ):ℂ :=
  ∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
    ∑ G'∈ Finset.univ.filter (fun G':Finset (Site X) => IsG (setup X) G'∧ JoinedG X G G'),
      ((C (setup X)^2* edgeC X / (DprodG X G G':ℝ):ℝ):ℂ) *
        sig σ (aprodG X G G')*(starRingEnd ℂ) (sig σ (bprodG X G G')) *
          Dprim k L A0 ν α β M N (aprodG X G G') (bprodG X G G')
open Classical in
noncomputable def scaleSum (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (j:ℕ):ℂ :=
      ∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
        ∑ G'∈ Finset.univ.filter (fun G':Finset (Site X) =>
            IsG (setup X) G'∧ JoinedG X G G' ∧
              (2:ℝ)^ j≤ DprodG X G G'∧(DprodG X G G':ℝ) < 2*2^ j),
          ((C (setup X)^2* edgeC X*((2:ℝ)^ j / (DprodG X G G':ℝ)):ℝ):ℂ) *
            sig σ (aprodG X G G')*(starRingEnd ℂ) (sig σ (bprodG X G G')) *
              Dprim k L A0 ν α β M N (aprodG X G G') (bprodG X G G')
end EngineEndPlan
end
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
open Classical in
def KKConj:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (A B:ℝ) (x y:AState X A B),
    (starRingEnd ℂ) (KK X k L A0 ν A B x y)= KK X k L A0 ν A B x y
end EngineEndPlan
end
section
namespace ComposeKK577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
theorem kk (hr:CmpNuReal):KKConj:=by
  unfold CmpNuReal at hr
  intro X k L A0 ν A B x y
  unfold KK kNuRaw kNuComp PsiRawNu PsiCompNu
  split_ifs <;> simp [map_sub,map_mul,hr]
end ComposeKK577
end
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
open Classical in
def ScaleId:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (j:ℕ),
    ν≠ 0→0 < k.Y→0 < M→0 < N →
    (∀ q q':Site X,val q= val q'→ q= q') →
    (∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4)→(∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1) →
    (∀ p:ℕ,‖σ p‖ = 1) →
    (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M) →
    (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N∧ ∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) →
    pairStar X (KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N) (fSig X (2^ j* k.Y* M) N σ α β) =
      scaleSum X k L A0 ν M N σ α β j
end EngineEndPlan
end
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
open Classical in
def Collapse:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (n:ℕ),
    (∀ G:Finset (Site X),IsG (setup X) G→ ∀ Dd:ℕ,IsOmission X G Dd→ Dd < 2^ n) →
    ∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹* scaleSum X k L A0 ν M N σ α β j =
      listSum X k L A0 ν M N σ α β
open Classical in
def ListPair:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ),
    (∀ q q':Site X,val q= val q'→ q= q') →
    listSum X k L A0 ν M N σ α β= pairSum X k L A0 ν M N σ α β
open Classical in
def JoinedOmission:Prop :=
  ∀ (X:Data) (G G':Finset (Site X)),IsG (setup X) G→ IsG (setup X) G'→ JoinedG X G G' →
    IsOmission X G (DprodG X G G')
open Classical in
def FiberStates:Prop :=
  ∀ (X:Data) (A M N:ℝ) (G:Finset (Site X)) (F:ℤ→ ℤ→ ℂ),
    IsG (setup X) G→(∀ q q':Site X,val q= val q'→ q= q')→0 < M→0 < N →
    (∀ m s:ℤ,F m s≠ 0 →
      M≤(m:ℝ)∧(m:ℝ)≤2* M∧ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
      (∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) ∧
      A≤((prodG X G:ℤ)* m:ℤ)∧((((prodG X G:ℤ)* m:ℤ)):ℝ)≤16* A) →
    ∑ x∈ Finset.univ.filter (fun x:AState X A N => grpA x= G),
        F ((posA x).1 / (prodG X G:ℤ)) (posA x).2 =
      ∑ m∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ s∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
        if Int.gcd m s= 1 then F m s else 0
open Classical in
def FiberKernel:Prop :=
  ∀ (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (j:ℕ) (G H:Finset (Site X)),
    ν≠ 0→0 < k.Y→0 < M→0 < N →
    (∀ q q':Site X,val q= val q'→ q= q') →
    (∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4)→(∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1) →
    (∀ p:ℕ,‖σ p‖ = 1) →
    (∀ m:ℤ,α m≠ 0→ M≤(m:ℝ)∧(m:ℝ)≤2* M) →
    (∀ s:ℤ,β s≠ 0→ N≤(s:ℝ)∧(s:ℝ)≤2* N∧ ∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) →
    IsG (setup X) G→ IsG (setup X) H →
    ((C (setup X)^2:ℝ):ℂ) *
      (∑ x∈ Finset.univ.filter
          (fun x:AState X (2^ j* k.Y* M) N => grpA x= G),
        ∑ y∈ Finset.univ.filter
          (fun y:AState X (2^ j* k.Y* M) N => grpA y= H),
          fSig X (2^ j* k.Y* M) N σ α β x *
            KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N x y *
              (starRingEnd ℂ) (fSig X (2^ j* k.Y* M) N σ α β y)) =
    if JoinedG X G H∧(2:ℝ)^ j≤ DprodG X G H ∧
        (DprodG X G H:ℝ) < 2*2^ j then
      ((C (setup X)^2* edgeC X*((2:ℝ)^ j / (DprodG X G H:ℝ)):ℝ):ℂ) *
        sig σ (aprodG X G H)*(starRingEnd ℂ) (sig σ (bprodG X G H)) *
          Dprim k L A0 ν α β M N (aprodG X G H) (bprodG X G H)
    else 0
open Classical in
def JoinedTupleMass:Prop :=
  ∀ (X:Data) (F:ℕ→ ℕ→ ℂ),
    (∀ q q':Site X,val q= val q'→ q= q') →
    (∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
      ∑ H∈ Finset.univ.filter (fun H:Finset (Site X) => IsG (setup X) H∧ JoinedG X G H),
        (1 / (DprodG X G H:ℂ))* F (aprodG X G H) (bprodG X G H)) =
    ∑ a:Tup X,∑ b:Tup X,if Nat.Coprime (aval a) (aval b) then
      ((∏ i:Fin X.K,
        ∑ S∈(((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p∈ S,(1:ℝ) / p:ℝ):ℂ)* F (aval a) (aval b)
    else 0
end EngineEndPlan
end
section
namespace ComposeBij577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
theorem bij (hs:ScaleId) (hc:Collapse) (hl:ListPair):Bij:=by
  intro X k L A0 ν M N σ α β n hν hY hM hN hi hη hψ hσ hα hβ hD
  unfold opSum
  calc
    _= ∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹ *
        scaleSum X k L A0 ν M N σ α β j:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hs X k L A0 ν M N σ α β j hν hY hM hN hi hη hψ hσ hα hβ]
    _= listSum X k L A0 ν M N σ α β:=hc X k L A0 ν M N σ α β n hD
    _= pairSum X k L A0 ν M N σ α β:=hl X k L A0 ν M N σ α β hi
end ComposeBij577
end
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
open Classical in
def Weights:Prop :=
  ∀ X:Data,C (setup X)^2* edgeC X= ∏ i:Fin X.K,(Vb X i^(X.J+2))⁻¹*(X.J.factorial:ℝ)
end EngineEndPlan
end
section
namespace EngineEndWeights588
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
theorem vb_nonneg (X:Data) (i:Fin X.K):0≤ Vb X i :=
  Finset.sum_nonneg (fun p _ => by positivity)
theorem c_sq (X:Data) :
    C (setup X)^2= ∏ i:Fin X.K,((Vb X i^(X.J+1))⁻¹*((X.J+1).factorial:ℝ)):=by
  show (∏ i:Fin X.K,Real.sqrt ((Vb X i^(X.J+1))⁻¹*((X.J+1).factorial:ℝ)))^2= _
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact Real.sq_sqrt (mul_nonneg (inv_nonneg.2 (pow_nonneg (vb_nonneg X i) _)) (by positivity))
theorem band_id (V:ℝ) (J:ℕ) :
    (V^(J+1))⁻¹*((J+1).factorial:ℝ)*(V*((J:ℝ)+1))⁻¹
      = (V^(J+2))⁻¹*(J.factorial:ℝ):=by
  have hJ:((J:ℝ)+1)≠ 0:=by positivity
  have h1:((J:ℝ)+1)*((J:ℝ)+1)⁻¹= 1:=mul_inv_cancel₀ hJ
  have h2:(V^(J+2))⁻¹= (V^(J+1))⁻¹* V⁻¹:=by
    rw [show J+2= (J+1)+1 from rfl,pow_succ,mul_inv]
  rw [h2,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv]
  calc (V^(J+1))⁻¹*(((J:ℝ)+1)*(J.factorial:ℝ))*(V⁻¹*((J:ℝ)+1)⁻¹)
      = (V^(J+1))⁻¹* V⁻¹*(J.factorial:ℝ)*(((J:ℝ)+1)*((J:ℝ)+1)⁻¹):=by ring
    _= (V^(J+1))⁻¹* V⁻¹*(J.factorial:ℝ):=by rw [h1,mul_one]
theorem weights:EngineEndPlan.Weights:=by
  intro X
  rw [c_sq X]
  unfold edgeC
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => band_id (Vb X i) X.J)
end EngineEndWeights588
end
section
namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd
open Classical in
def Window:Prop :=
  ∀ (n D:ℕ),1≤ D→ D < 2^ n →
    ∑ j∈ Finset.range n,((2:ℝ)^ j)⁻¹ *
      ((2:ℝ)^ j / D*(if (2:ℝ)^ j≤ D∧(D:ℝ) < 2*2^ j then 1 else 0))= 1 / D
end EngineEndPlan
end
section
namespace EngineEndWindow588
theorem window_iff (j D:ℕ) :
    ((2:ℝ)^ j≤ D∧(D:ℝ) < 2*2^ j)↔ (2^ j≤ D∧ D < 2^(j+1)):=by
  have e1:((2:ℝ)^ j≤ D)↔ 2^ j≤ D:=by
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  have e2:((D:ℝ) < 2*2^ j)↔ D < 2^(j+1):=by
    rw [pow_succ,mul_comm (2^ j) 2]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  rw [e1,e2]
theorem window:EngineEndPlan.Window:=by
  intro n D hD hDn
  have hD0:D≠ 0:=by omega
  have hlo:2^ Nat.log 2 D≤ D:=Nat.pow_log_le_self 2 hD0
  have hhi:D < 2^(Nat.log 2 D+1):=Nat.lt_pow_succ_log_self (by norm_num) D
  have hjn:Nat.log 2 D < n:=Nat.log_lt_of_lt_pow hD0 hDn
  rw [Finset.sum_eq_single_of_mem (Nat.log 2 D) (Finset.mem_range.2 hjn)]
  · rw [if_pos ((window_iff _ _).2 ⟨hlo,hhi⟩)]
    have h2:(2:ℝ)^ Nat.log 2 D≠ 0:=by positivity
    have hDr:(D:ℝ)≠ 0:=by exact_mod_cast hD0
    field_simp
  · intro j _ hne
    have hc:¬((2:ℝ)^ j≤ D∧(D:ℝ) < 2*2^ j):=by
      intro hc
      obtain ⟨h1,h2⟩:=(window_iff _ _).1 hc
      exact hne (Nat.log_eq_of_pow_le_of_lt_pow h1 h2).symm
    rw [if_neg hc,mul_zero,mul_zero]
end EngineEndWindow588
end
section
namespace Joined593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
theorem diff_card (X:Data) (G H:Finset (Site X))
    (hG:IsG (setup X) G) (hJ:JoinedG X G H) (i:Fin X.K) :
    ((G \ H).filter (fun q => q.1= i)).card= 1:=by
  classical
  have hg:(G.filter (fun q => q.1= i)).card= X.J+1:=hG i
  have hj:=hJ i
  have he:G.filter (fun q => q.1= i) =
      ((G ∩ H).filter (fun q => q.1= i)) ∪
      ((G \ H).filter (fun q => q.1= i)):=by
    ext q
    simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have hd:Disjoint ((G ∩ H).filter (fun q => q.1= i))
      ((G \ H).filter (fun q => q.1= i)):=by
    apply Finset.disjoint_left.mpr
    intro q hq hr
    simp only [Finset.mem_filter,Finset.mem_inter,Finset.mem_sdiff] at hq hr
    exact hr.1.2 hq.1.2
  have hc:=Finset.card_union_of_disjoint hd
  rw [← he,hg,hj] at hc
  omega
theorem omission_strong (X:Data) (G H:Finset (Site X))
    (hG:IsG (setup X) G) (hJ:JoinedG X G H) :
    IsOmission X G (DprodG X G H):=by
  classical
  have hs:∀ i:Fin X.K,∃ q:Site X,
      (G \ H).filter (fun q => q.1= i)= {q}:=by
    intro i
    exact Finset.card_eq_one.mp (diff_card X G H hG hJ i)
  choose o ho using hs
  have hom:∀ i,o i∈ G \ H∧(o i).1= i:=by
    intro i
    have hm:o i∈(G \ H).filter (fun q => q.1= i):=by
      rw [ho i]
      exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  have hi:Finset.univ.image o= G \ H:=by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hq
      exact (hom i).1
    · intro hq
      have hm:q∈(G \ H).filter (fun p => p.1= q.1) :=
        Finset.mem_filter.mpr ⟨hq,rfl⟩
      rw [ho q.1] at hm
      exact Finset.mem_image.mpr ⟨q.1,Finset.mem_univ _,(Finset.mem_singleton.mp hm).symm⟩
  refine ⟨o,?_,?_⟩
  · intro i
    exact ⟨(Finset.mem_sdiff.mp (hom i).1).1,(hom i).2⟩
  · have he:G \ Finset.univ.image o= G ∩ H:=by
      rw [hi]
      ext q
      simp only [Finset.mem_sdiff,Finset.mem_inter]
      tauto
    rw [he]
    rfl
theorem joinedOmission:JoinedOmission:=by
  intro X G H hG _hH hJ
  exact omission_strong X G H hG hJ
end Joined593
end
section
namespace EngineEndFK591
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
section Basic
variable {X:Data}
theorem val_prime (q:Site X):Nat.Prime (val q):=(Finset.mem_filter.1 q.2.2).2
theorem prod_val_pos (S:Finset (Site X)):0 < ∏ q∈ S,val q :=
  Finset.prod_pos (fun q _ => (val_prime q).pos)
theorem prodG_eq_Db (G H:Finset (Site X)):prodG X G= DprodG X G H* bprodG X G H:=by
  unfold prodG DprodG bprodG
  exact (Finset.prod_inter_mul_prod_sdiff G H _).symm
theorem prodG_eq_Da (G H:Finset (Site X)):prodG X H= DprodG X G H* aprodG X G H:=by
  unfold prodG DprodG aprodG
  rw [Finset.inter_comm]
  exact (Finset.prod_inter_mul_prod_sdiff H G _).symm
theorem prodG_dvd (hinj:∀ q q':Site X,val q= val q'→ q= q') {A B:ℝ} (x:AState X A B) :
    (prodG X (grpA x):ℤ)∣ (posA x).1:=by
  unfold prodG
  push_cast
  apply Finset.prod_dvd_of_coprime
  · intro q _ q' _ hne
    show IsCoprime ((val q:ℕ):ℤ) ((val q':ℕ):ℤ)
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_primes (val_prime q) (val_prime q')).2 (fun h => hne (hinj q q' h))
  · intro q hq
    exact x.2.2 q hq
theorem sig_prod (hinj:∀ q q':Site X,val q= val q'→ q= q') (σ:ℕ→ ℂ) (S:Finset (Site X)) :
    sig σ (∏ q∈ S,val q)= ∏ q∈ S,σ (val q):=by
  have hinj':Set.InjOn (fun q:Site X => val q) (S:Set (Site X)) :=
    fun q _ q' _ h => hinj q q' h
  have h1:∏ q∈ S,val q= ∏ p∈ S.image (fun q => val q),p :=
    (Finset.prod_image (f:=fun p:ℕ => p) hinj').symm
  unfold sig
  rw [h1,Nat.primeFactors_prod]
  · exact Finset.prod_image hinj'
  · intro p hp
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.1 hp
    exact val_prime q
theorem phase (hinj:∀ q q':Site X,val q= val q'→ q= q') (σ:ℕ→ ℂ) (hσ:∀ p:ℕ,‖σ p‖ = 1)
    (G H:Finset (Site X)) :
    (starRingEnd ℂ) (sig σ (prodG X G))* sig σ (prodG X H) =
      sig σ (aprodG X G H)*(starRingEnd ℂ) (sig σ (bprodG X G H)):=by
  unfold prodG aprodG bprodG
  rw [sig_prod hinj,sig_prod hinj,sig_prod hinj,sig_prod hinj]
  rw [← Finset.prod_inter_mul_prod_sdiff G H (fun q => σ (val q)),
    ← Finset.prod_inter_mul_prod_sdiff H G (fun q => σ (val q)),Finset.inter_comm H G]
  have hP:(starRingEnd ℂ) (∏ q∈ G ∩ H,σ (val q))*(∏ q∈ G ∩ H,σ (val q))= 1:=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_prod,
      Finset.prod_eq_one (fun q _ => hσ (val q))]
    norm_num
  rw [map_mul]
  linear_combination (∏ q∈ H \ G,σ (val q))*(starRingEnd ℂ) (∏ q∈ G \ H,σ (val q))* hP
end Basic
theorem psi_raw (k:Kern) (ν:ℤ) (a b:ℕ) (hν:ν≠ 0) (hY:0 < k.Y)
    (hη:∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4) (hψ:∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1)
    (hne:k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y)≠ 0) :
    k.ψ1 (-((((ν*((a:ℤ) - b):ℤ):ℝ) / k.Y) / (ν:ℝ)))= 1:=by
  have ha:=hη _ (left_ne_zero_of_mul hne)
  have hb:=hη _ (right_ne_zero_of_mul hne)
  have hν':(ν:ℝ)≠ 0:=by exact_mod_cast hν
  have hY':k.Y≠ 0:=hY.ne'
  apply hψ
  have heq:-((((ν*((a:ℤ) - b):ℤ):ℝ) / k.Y) / (ν:ℝ)) =
      (b:ℝ) / k.Y - (a:ℝ) / k.Y:=by
    push_cast
    field_simp
    ring
  rw [heq,abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
theorem raw_cut (k:Kern) (ν:ℤ) (a b:ℕ) (hν:ν≠ 0) (hY:0 < k.Y)
    (hη:∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4) (hψ:∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1) (t:ℤ) :
    ((k.η ((a:ℝ) / k.Y):ℝ):ℂ)*((k.η ((b:ℝ) / k.Y):ℝ):ℂ) *
        ((k.ψ1 (-(((t:ℝ) / k.Y) / (ν:ℝ))):ℝ):ℂ) *
          (if t= ν*((a:ℤ) - b) then (1:ℂ) else 0) =
      ((k.η ((a:ℝ) / k.Y):ℝ):ℂ)*((k.η ((b:ℝ) / k.Y):ℝ):ℂ) *
        (if t= ν*((a:ℤ) - b) then (1:ℂ) else 0):=by
  by_cases ht:t= ν*((a:ℤ) - b)
  · rw [if_pos ht]
    by_cases h0:k.η ((a:ℝ) / k.Y)* k.η ((b:ℝ) / k.Y)= 0
    · have h0':((k.η ((a:ℝ) / k.Y):ℝ):ℂ)*((k.η ((b:ℝ) / k.Y):ℝ):ℂ)= 0:=by
        exact_mod_cast h0
      rw [h0']
      ring
    · subst ht
      rw [psi_raw k ν a b hν hY hη hψ h0]
      simp
  · rw [if_neg ht]
    ring
theorem kk_fiber (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (j:ℕ) (G H:Finset (Site X))
    (hν:ν≠ 0) (hY:0 < k.Y)
    (hη:∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4) (hψ:∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1)
    (hJ:JoinedG X G H) (hw1:(2:ℝ)^ j≤ DprodG X G H) (hw2:(DprodG X G H:ℝ) < 2*2^ j)
    (x y:AState X (2^ j* k.Y* M) N) (hx:grpA x= G) (hy:grpA y= H) (t:ℤ)
    (hdet:det (posA x) (posA y)= (DprodG X G H:ℤ)* t) :
    KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N x y =
      ((edgeC X*((2:ℝ)^ j / (DprodG X G H:ℝ)) *
          (k.η ((aprodG X G H:ℝ) / k.Y)* k.η ((bprodG X G H:ℝ) / k.Y)):ℝ):ℂ) *
        ((if t= ν*((aprodG X G H:ℤ) - bprodG X G H) then (1:ℂ) else 0) -
          Hnu k L A0 ν t (aprodG X G H) (bprodG X G H)):=by
  have hD0:(DprodG X G H:ℤ)≠ 0:=by
    have:=prod_val_pos (G ∩ H)
    unfold DprodG
    exact_mod_cast this.ne'
  have hq:det (posA x) (posA y) / (DprodG X G H:ℤ)= t:=by
    rw [hdet,Int.mul_ediv_cancel_left _ hD0]
  have hdvd:(DprodG X G H:ℤ)∣ det (posA x) (posA y):=by
    rw [hdet]
    exact dvd_mul_right _ _
  have henv:envNu (kAt k j) ν (posA x) (posA y) (DprodG X G H) (aprodG X G H) (bprodG X G H) =
      (2:ℝ)^ j / (DprodG X G H:ℝ) *
        (k.η ((aprodG X G H:ℝ) / k.Y)* k.η ((bprodG X G H:ℝ) / k.Y)) *
          k.ψ1 (-(((t:ℝ) / k.Y) / (ν:ℝ))):=by
    have hw':(kAt k j).d0≤(DprodG X G H:ℝ)∧(DprodG X G H:ℝ) < 2*(kAt k j).d0 :=
      ⟨hw1,hw2⟩
    unfold envNu
    rw [if_pos hdvd,hq,if_pos hw']
    simp only [kAt]
    ring
  show kNuRaw X (kAt k j) ν _ N x y - kNuComp X (kAt k j) L A0 ν _ N x y= _
  unfold kNuRaw kNuComp
  rw [hx,hy,if_pos hJ,if_pos hJ]
  unfold PsiRawNu PsiCompNu
  rw [henv,hq]
  simp only [kAt,Hnu]
  push_cast
  linear_combination ((edgeC X:ℂ)*((2:ℂ)^ j / (DprodG X G H:ℂ))) *
    raw_cut k ν (aprodG X G H) (bprodG X G H) hν hY hη hψ t
noncomputable def cK (X:Data) (k:Kern) (σ:ℕ→ ℂ) (j:ℕ) (G H:Finset (Site X)):ℂ :=
  ((edgeC X*((2:ℝ)^ j / (DprodG X G H:ℝ)) *
      (k.η ((aprodG X G H:ℝ) / k.Y)* k.η ((bprodG X G H:ℝ) / k.Y)):ℝ):ℂ) *
    sig σ (aprodG X G H)*(starRingEnd ℂ) (sig σ (bprodG X G H))
noncomputable def TT (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (j:ℕ)
    (G H:Finset (Site X)) (m s r kk:ℤ):ℂ :=
  cK X k σ j G H* Dterm k L A0 ν α β (aprodG X G H) (bprodG X G H) m kk r s
noncomputable def UU (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ)
    (j:ℕ) (G H:Finset (Site X)) (m s:ℤ):ℂ :=
  ∑ r∈ Finset.Icc (1:ℤ) ⌊2* M⌋,∑ kk∈ Finset.Icc (1:ℤ) ⌊2* N⌋,
    if Int.gcd r kk= 1 then TT X k L A0 ν σ α β j G H m s r kk else 0
theorem alg4 (cg sh sa csb am cbs E Bk car bk:ℂ) (h:cg* sh= sa* csb) :
    cg* am* cbs*(E* Bk)*(sh* car* bk)= E* sa* csb*(am* car* bk* cbs* Bk):=by
  linear_combination (am* cbs* E* Bk* car* bk)* h
theorem point (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (M N:ℝ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (j:ℕ)
    (G H:Finset (Site X)) (hν:ν≠ 0) (hY:0 < k.Y)
    (hinj:∀ q q':Site X,val q= val q'→ q= q')
    (hη:∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4) (hψ:∀ u:ℝ,|u| ≤4→ k.ψ1 u= 1)
    (hσ:∀ p:ℕ,‖σ p‖ = 1)
    (hJ:JoinedG X G H) (hw1:(2:ℝ)^ j≤ DprodG X G H) (hw2:(DprodG X G H:ℝ) < 2*2^ j)
    (x y:AState X (2^ j* k.Y* M) N) (hx:grpA x= G) (hy:grpA y= H) :
    fSig X (2^ j* k.Y* M) N σ α β x* KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N x y *
        (starRingEnd ℂ) (fSig X (2^ j* k.Y* M) N σ α β y) =
      TT X k L A0 ν σ α β j G H ((posA x).1 / (prodG X G:ℤ)) (posA x).2
        ((posA y).1 / (prodG X H:ℤ)) (posA y).2:=by
  obtain ⟨m,hm⟩:(prodG X G:ℤ)∣ (posA x).1:=by
    rw [← hx]
    exact prodG_dvd hinj x
  obtain ⟨r,hr⟩:(prodG X H:ℤ)∣ (posA y).1:=by
    rw [← hy]
    exact prodG_dvd hinj y
  have hg0:(prodG X G:ℤ)≠ 0:=by exact_mod_cast (prod_val_pos G).ne'
  have hh0:(prodG X H:ℤ)≠ 0:=by exact_mod_cast (prod_val_pos H).ne'
  have hmq:(posA x).1 / (prodG X G:ℤ)= m:=by rw [hm,Int.mul_ediv_cancel_left _ hg0]
  have hrq:(posA y).1 / (prodG X H:ℤ)= r:=by rw [hr,Int.mul_ediv_cancel_left _ hh0]
  have hdet:det (posA x) (posA y)= (DprodG X G H:ℤ) *
      ((bprodG X G H:ℤ)* m*(posA y).2 - (aprodG X G H:ℤ)* r*(posA x).2):=by
    unfold det
    rw [hm,hr,prodG_eq_Db G H,prodG_eq_Da G H]
    push_cast
    ring
  rw [kk_fiber X k L A0 ν M N j G H hν hY hη hψ hJ hw1 hw2 x y hx hy _ hdet]
  unfold fSig TT cK Dterm
  rw [hx,hy,hmq,hrq]
  simp only [map_mul,Complex.conj_conj]
  exact alg4 _ _ _ _ _ _ _ _ _ _ (phase hinj σ hσ G H)
theorem T_support (X:Data) (k:Kern) (L A0:ℝ) (ν:ℤ) (σ:ℕ→ ℂ) (α β:ℤ→ ℂ) (j:ℕ)
    (G H:Finset (Site X)) (m s r kk:ℤ) (hT:TT X k L A0 ν σ α β j G H m s r kk≠ 0) :
    k.η ((aprodG X G H:ℝ) / k.Y)≠ 0∧ k.η ((bprodG X G H:ℝ) / k.Y)≠ 0 ∧
      α m≠ 0∧ α r≠ 0∧ β kk≠ 0∧ β s≠ 0:=by
  unfold TT cK Dterm at hT
  have h1:=left_ne_zero_of_mul hT
  have h2:=right_ne_zero_of_mul hT
  have hE:=left_ne_zero_of_mul (left_ne_zero_of_mul h1)
  have hE':=Complex.ofReal_ne_zero.1 hE
  have hηη:=right_ne_zero_of_mul hE'
  have h3:=left_ne_zero_of_mul h2
  have hcbs:=right_ne_zero_of_mul h3
  have h4:=left_ne_zero_of_mul h3
  have hbk:=right_ne_zero_of_mul h4
  have h5:=left_ne_zero_of_mul h4
  have ham:=left_ne_zero_of_mul h5
  have hcar:=right_ne_zero_of_mul h5
  refine ⟨left_ne_zero_of_mul hηη,right_ne_zero_of_mul hηη,ham,?_,hbk,?_⟩
  · intro h
    apply hcar
    rw [h,map_zero]
  · intro h
    apply hcbs
    rw [h,map_zero]
theorem box_bounds {d Y M D a r:ℝ} (hd:0≤ d) (hY:0≤ Y) (hM:0≤ M) (h1:d≤ D)
    (h2:D≤2* d) (ha1:Y≤ a) (ha2:a≤4* Y) (hr1:M≤ r) (hr2:r≤2* M) :
    d* Y* M≤ D* a* r∧ D* a* r≤16*(d* Y* M):=by
  have hD:0≤ D:=hd.trans h1
  have ha:0≤ a:=hY.trans ha1
  have hr:0≤ r:=hM.trans hr1
  constructor
  · exact mul_le_mul (mul_le_mul h1 ha1 hY hD) hr1 hM (mul_nonneg hD ha)
  · calc D* a* r≤(2* d)*(4* Y)*(2* M) :=
          mul_le_mul (mul_le_mul h2 ha2 ha (by linarith)) hr2 hr (by positivity)
      _= 16*(d* Y* M):=by ring
theorem eta_bounds (k:Kern) (hY:0 < k.Y) (hη:∀ u:ℝ,k.η u≠ 0→1≤ u∧ u≤4) (a:ℕ)
    (ha:k.η ((a:ℝ) / k.Y)≠ 0):k.Y≤(a:ℝ)∧(a:ℝ)≤4* k.Y:=by
  obtain ⟨h1,h2⟩:=hη _ ha
  rw [le_div_iff₀ hY] at h1
  rw [div_le_iff₀ hY] at h2
  constructor <;> linarith
theorem reorder (f:ℤ→ ℤ→ ℤ→ ℂ) (S1 S2 S3:Finset ℤ) :
    ∑ s∈ S1,∑ r∈ S2,∑ kk∈ S3,f s r kk= ∑ kk∈ S3,∑ r∈ S2,∑ s∈ S1,f s r kk:=by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
theorem merge (I J:Finset ℤ) (c:ℂ) (f:ℤ→ ℤ→ ℤ→ ℤ→ ℂ) :
    ∑ m∈ I,∑ s∈ J,(if Int.gcd m s= 1 then
        ∑ r∈ I,∑ kk∈ J,(if Int.gcd r kk= 1 then c* f m kk r s else 0) else 0) =
      c* ∑ m∈ I,∑ kk∈ J,∑ r∈ I,∑ s∈ J,
        (if Int.gcd m s= 1∧ Int.gcd r kk= 1 then f m kk r s else 0):=by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h1:∀ s,(if Int.gcd m s= 1 then
        ∑ r∈ I,∑ kk∈ J,(if Int.gcd r kk= 1 then c* f m kk r s else 0) else 0) =
      ∑ r∈ I,∑ kk∈ J,(if Int.gcd m s= 1∧ Int.gcd r kk= 1 then c* f m kk r s else 0):=by
    intro s
    by_cases hp:Int.gcd m s= 1
    · simp [hp]
    · simp [hp]
  rw [Finset.sum_congr rfl (fun s _ => h1 s)]
  rw [reorder (fun s r kk => if Int.gcd m s= 1∧ Int.gcd r kk= 1 then c* f m kk r s else 0) J I J]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun kk _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs <;> simp
set_option maxHeartbeats 2200000 in
theorem fiberKernel (hFS:FiberStates):FiberKernel:=by
  intro X k L A0 ν M N σ α β j G H hν hY hM hN hinj hη hψ hσ hα hβ hG hH
  by_cases hc:JoinedG X G H∧(2:ℝ)^ j≤ DprodG X G H∧(DprodG X G H:ℝ) < 2*2^ j
  · obtain ⟨hJ,hw1,hw2⟩:=hc
    rw [if_pos ⟨hJ,hw1,hw2⟩]
    have h2j:(0:ℝ)≤2^ j:=by positivity
    have suppH:∀ m0 s0 r kk:ℤ,TT X k L A0 ν σ α β j G H m0 s0 r kk≠ 0 →
        M≤(r:ℝ)∧(r:ℝ)≤2* M∧ N≤(kk:ℝ)∧(kk:ℝ)≤2* N ∧
        (∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ kk) ∧
        2^ j* k.Y* M≤((prodG X H:ℤ)* r:ℤ) ∧
          ((((prodG X H:ℤ)* r:ℤ)):ℝ)≤16*(2^ j* k.Y* M):=by
      intro m0 s0 r kk hT
      obtain ⟨hηa,_,_,har,hbk,_⟩:=T_support X k L A0 ν σ α β j G H m0 s0 r kk hT
      obtain ⟨ha1,ha2⟩:=eta_bounds k hY hη _ hηa
      obtain ⟨hr1,hr2⟩:=hα r har
      obtain ⟨hk1,hk2,hkr⟩:=hβ kk hbk
      have hcast:((((prodG X H:ℤ)* r:ℤ)):ℝ) =
          (DprodG X G H:ℝ)*(aprodG X G H:ℝ)*(r:ℝ):=by
        rw [prodG_eq_Da G H]
        push_cast
        ring
      have hbb:=box_bounds h2j hY.le hM.le hw1 hw2.le ha1 ha2 hr1 hr2
      refine ⟨hr1,hr2,hk1,hk2,hkr,?_,?_⟩
      · rw [hcast]
        exact hbb.1
      · rw [hcast]
        exact hbb.2
    have suppG:∀ m s:ℤ,UU X k L A0 ν M N σ α β j G H m s≠ 0 →
        M≤(m:ℝ)∧(m:ℝ)≤2* M∧ N≤(s:ℝ)∧(s:ℝ)≤2* N ∧
        (∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s) ∧
        2^ j* k.Y* M≤((prodG X G:ℤ)* m:ℤ) ∧
          ((((prodG X G:ℤ)* m:ℤ)):ℝ)≤16*(2^ j* k.Y* M):=by
      intro m s hU
      unfold UU at hU
      obtain ⟨r,_,hr⟩:=Finset.exists_ne_zero_of_sum_ne_zero hU
      obtain ⟨kk,_,hkk⟩:=Finset.exists_ne_zero_of_sum_ne_zero hr
      have hT:TT X k L A0 ν σ α β j G H m s r kk≠ 0:=by
        intro h
        apply hkk
        simp [h]
      obtain ⟨_,hηb,ham,_,_,hbs⟩:=T_support X k L A0 ν σ α β j G H m s r kk hT
      obtain ⟨hb1,hb2⟩:=eta_bounds k hY hη _ hηb
      obtain ⟨hm1,hm2⟩:=hα m ham
      obtain ⟨hs1,hs2,hsr⟩:=hβ s hbs
      have hcast:((((prodG X G:ℤ)* m:ℤ)):ℝ) =
          (DprodG X G H:ℝ)*(bprodG X G H:ℝ)*(m:ℝ):=by
        rw [prodG_eq_Db G H]
        push_cast
        ring
      have hbb:=box_bounds h2j hY.le hM.le hw1 hw2.le hb1 hb2 hm1 hm2
      refine ⟨hm1,hm2,hs1,hs2,hsr,?_,?_⟩
      · rw [hcast]
        exact hbb.1
      · rw [hcast]
        exact hbb.2
    have hU:∀ x∈ Finset.univ.filter (fun x:AState X (2^ j* k.Y* M) N => grpA x= G),
        ∑ y∈ Finset.univ.filter (fun y:AState X (2^ j* k.Y* M) N => grpA y= H),
          fSig X (2^ j* k.Y* M) N σ α β x* KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N x y *
            (starRingEnd ℂ) (fSig X (2^ j* k.Y* M) N σ α β y) =
        UU X k L A0 ν M N σ α β j G H ((posA x).1 / (prodG X G:ℤ)) (posA x).2:=by
      intro x hx
      have hxG:=(Finset.mem_filter.1 hx).2
      rw [Finset.sum_congr rfl (fun y hy => point X k L A0 ν M N σ α β j G H hν hY hinj hη hψ hσ
        hJ hw1 hw2 x y hxG (Finset.mem_filter.1 hy).2)]
      exact hFS X (2^ j* k.Y* M) M N H
        (TT X k L A0 ν σ α β j G H ((posA x).1 / (prodG X G:ℤ)) (posA x).2) hH hinj hM hN
        (suppH ((posA x).1 / (prodG X G:ℤ)) (posA x).2)
    rw [Finset.sum_congr rfl hU]
    rw [hFS X (2^ j* k.Y* M) M N G (UU X k L A0 ν M N σ α β j G H) hG hinj hM hN suppG]
    unfold UU TT
    rw [merge]
    unfold Dprim cK
    push_cast
    ring
  · rw [if_neg hc]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    have hxG:=(Finset.mem_filter.1 hx).2
    have hyH:=(Finset.mem_filter.1 hy).2
    have hK:KK X (kAt k j) L A0 ν (2^ j* k.Y* M) N x y= 0:=by
      show kNuRaw X (kAt k j) ν _ N x y - kNuComp X (kAt k j) L A0 ν _ N x y= 0
      unfold kNuRaw kNuComp
      rw [hxG,hyH]
      by_cases hJ:JoinedG X G H
      · have hnw:¬ ((kAt k j).d0≤(DprodG X G H:ℝ) ∧
            (DprodG X G H:ℝ) < 2*(kAt k j).d0):=by
          simp only [kAt]
          exact fun h => hc ⟨hJ,h⟩
        rw [if_pos hJ,if_pos hJ]
        unfold PsiRawNu PsiCompNu envNu
        rw [if_neg hnw]
        simp
      · rw [if_neg hJ,if_neg hJ]
        simp
    rw [hK,mul_zero,zero_mul]
end EngineEndFK591
end
section
namespace ComposeCollapse577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
private theorem dpos (X:Data) (G H:Finset (Site X)):0 < DprodG X G H:=by
  unfold DprodG
  apply Finset.prod_pos
  intro q hq
  exact (Finset.mem_filter.mp q.2.2).2.pos
private theorem windowC (hw:Window) (n D:ℕ) (hD:1≤ D) (hn:D < 2^ n) :
    ∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹ *
      (((2:ℂ)^ j / D) *
        (if (2:ℝ)^ j≤ D∧(D:ℝ) < 2*2^ j then 1 else 0))= 1 / D:=by
  have h:=congrArg (fun r:ℝ => (r:ℂ)) (hw n D hD hn)
  push_cast at h
  simpa only [apply_ite,Complex.ofReal_one,Complex.ofReal_zero] using h
theorem collapse (hw:Window) (ho:JoinedOmission):Collapse:=by
  classical
  intro X k L A0 ν M N σ α β n hb
  simp only [scaleSum,listSum,Finset.sum_filter]
  simp_rw [Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro G hGmem
  by_cases hG:IsG (setup X) G
  · simp only [hG,ite_true]
    simp_rw [Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro H hHmem
    by_cases hH:IsG (setup X) H∧ JoinedG X G H
    · simp only [hH.1,hH.2,true_and,if_true]
      have hD:1≤ DprodG X G H:=dpos X G H
      have hn:=hb G hG (DprodG X G H) (ho X G H hG hH.1 hH.2)
      have ht:=windowC hw n (DprodG X G H) hD hn
      let c:ℂ:=(C (setup X)^2* edgeC X:ℝ)
      let z:ℂ:=sig σ (aprodG X G H) *
        (starRingEnd ℂ) (sig σ (bprodG X G H)) *
          Dprim k L A0 ν α β M N (aprodG X G H) (bprodG X G H)
      calc
        _= (∑ j∈ Finset.range n,((2:ℂ)^ j)⁻¹ *
              (((2:ℂ)^ j / (DprodG X G H:ℂ)) *
                (if (2:ℝ)^ j≤ DprodG X G H ∧
                  (DprodG X G H:ℝ) < 2*2^ j then 1 else 0)))*(c* z):=by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          split_ifs <;> simp [c,z] <;> ring
        _= _:=by rw [ht]; simp [c,z]; ring
    · have hh:¬ (IsG (setup X) H∧ JoinedG X G H):=hH
      simp only [hH,if_false]
      apply Finset.sum_eq_zero
      intro j hj
      have:¬ (IsG (setup X) H∧ JoinedG X G H ∧
          (2:ℝ)^ j≤ DprodG X G H∧(DprodG X G H:ℝ) < 2*2^ j):=by
        intro h
        exact hh ⟨h.1,h.2.1⟩
      simp only [this,if_false]
  · simp only [hG,ite_false,Finset.sum_const_zero]
end ComposeCollapse577
end
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators
noncomputable def slices (X:Data) (G:Finset (Site X)) (i:Fin X.K):Finset ℕ :=
  (G.filter (fun q => q.1= i)).image val
noncomputable def liftSets (X:Data) (T:Fin X.K→ Finset ℕ):Finset (Site X) :=
  Finset.univ.filter (fun q => val q∈ T q.1)
theorem slices_sub (X:Data) (G:Finset (Site X)) (i:Fin X.K) :
    slices X G i ⊆ P X i:=by
  classical
  intro p hp
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨_,hqi⟩:=Finset.mem_filter.mp hq
  exact hqi ▸ q.2.2
theorem slices_card (X:Data) (hv:Function.Injective (val (X:=X)))
    (G:Finset (Site X)) (i:Fin X.K) :
    (slices X G i).card= (G.filter (fun q => q.1= i)).card:=by
  classical
  exact Finset.card_image_of_injective _ hv
theorem slices_mem (X:Data) (hv:Function.Injective (val (X:=X)))
    (G:Finset (Site X)) (q:Site X):val q∈ slices X G q.1↔ q∈ G:=by
  classical
  constructor
  · intro h
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp h
    have:r= q:=hv he
    subst r
    exact (Finset.mem_filter.mp hr).1
  · intro h
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩
theorem slices_injective (X:Data) (hv:Function.Injective (val (X:=X))) :
    Function.Injective (slices X):=by
  intro G H he
  ext q
  rw [← slices_mem X hv G q,← slices_mem X hv H q,he]
theorem slices_lift (X:Data) (T:Fin X.K→ Finset ℕ)
    (hT:∀ i,T i ⊆ P X i):slices X (liftSets X T)= T:=by
  classical
  funext i
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hq,hi⟩:=Finset.mem_filter.mp hq
    have hm:val q∈ T q.1:=(Finset.mem_filter.mp hq).2
    exact hi ▸ hm
  · intro hp
    let q:Site X:=⟨i,⟨p,hT i hp⟩⟩
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q,hp⟩
theorem slices_inter (X:Data) (hv:Function.Injective (val (X:=X)))
    (G H:Finset (Site X)) (i:Fin X.K) :
    slices X (G ∩ H) i= slices X G i ∩ slices X H i:=by
  classical
  ext p
  simp only [slices,Finset.mem_image,Finset.mem_filter,Finset.mem_inter]
  constructor
  · rintro ⟨q,⟨⟨hG,hH⟩,hi⟩,he⟩
    exact ⟨⟨q,⟨hG,hi⟩,he⟩,⟨q,⟨hH,hi⟩,he⟩⟩
  · rintro ⟨⟨q,⟨hG,hi⟩,he⟩,⟨r,⟨hH,_⟩,hr⟩⟩
    have:r= q:=hv (hr.trans he.symm)
    subst r
    exact ⟨q,⟨⟨hG,hH⟩,hi⟩,he⟩
theorem lift_inter (X:Data) (S T:Fin X.K→ Finset ℕ) :
    liftSets X S ∩ liftSets X T= liftSets X (fun i => S i ∩ T i):=by
  classical
  ext q
  simp [liftSets]
theorem lift_sdiff (X:Data) (S T:Fin X.K→ Finset ℕ) :
    liftSets X S \ liftSets X T= liftSets X (fun i => S i \ T i):=by
  classical
  ext q
  simp [liftSets]
theorem prod_slices (X:Data) (hv:Function.Injective (val (X:=X)))
    (G:Finset (Site X)) :
    (∏ i,∏ p∈ slices X G i,p)= ∏ q∈ G,val q:=by
  classical
  calc
    _= ∏ i,∏ q∈ G.filter (fun q => q.1= i),val q:=by
      apply Finset.prod_congr rfl
      intro i _
      exact Finset.prod_image (fun _ _ _ _ h => hv h)
    _= _:=Finset.prod_fiberwise G (fun q => q.1) val
theorem prod_lift (X:Data) (hv:Function.Injective (val (X:=X)))
    (T:Fin X.K→ Finset ℕ) (hT:∀ i,T i ⊆ P X i) :
    (∏ q∈ liftSets X T,val q)= ∏ i,∏ p∈ T i,p:=by
  rw [← prod_slices X hv,slices_lift X T hT]
theorem lift_card (X:Data) (hv:Function.Injective (val (X:=X)))
    (T:Fin X.K→ Finset ℕ) (hT:∀ i,T i ⊆ P X i) (i:Fin X.K) :
    ((liftSets X T).filter (fun q => q.1= i)).card= (T i).card:=by
  rw [← slices_card X hv,congrFun (slices_lift X T hT) i]
theorem coprime_iff (X:Data) (hv:Function.Injective (val (X:=X)))
    (a b:Tup X) :
    Nat.Coprime (aval a) (aval b)↔ ∀ i,(a i).1≠ (b i).1:=by
  classical
  have hp:∀ (c:Tup X) i,Nat.Prime (c i).1 :=
    fun c i => (Finset.mem_filter.mp (c i).2).2
  simp only [aval,Nat.coprime_prod_left_iff,Nat.coprime_prod_right_iff,
    Finset.mem_univ,forall_true_left]
  constructor
  · intro h i
    exact (Nat.coprime_primes (hp a i) (hp b i)).mp (h i i)
  · intro h j i
    apply (Nat.coprime_primes (hp a i) (hp b j)).mpr
    intro he
    have hq:(⟨i,a i⟩:Site X)= ⟨j,b j⟩:=hv he
    have hij:i= j:=congrArg Sigma.fst hq
    subst j
    exact h i he
end Mass593
end
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators
open Classical in
def choices (X:Data) (a b:Tup X) (i:Fin X.K):Finset (Finset ℕ) :=
  (((P X i).erase (a i).1).erase (b i).1).powersetCard X.J
abbrev Joined (X:Data):={gh:Finset (Site X) × Finset (Site X) //
  IsG (setup X) gh.1∧ IsG (setup X) gh.2∧ JoinedG X gh.1 gh.2}
abbrev Target (X:Data):=Σ ab:{ab:Tup X × Tup X //
  ∀ i,(ab.1 i).1≠ (ab.2 i).1},(i:Fin X.K)→ ↥(choices X ab.1.1 ab.1.2 i)
def ta {X:Data} (z:Target X):Tup X:=z.1.1.1
def tb {X:Data} (z:Target X):Tup X:=z.1.1.2
def ts {X:Data} (z:Target X) (i:Fin X.K):Finset ℕ:=(z.2 i).1
theorem target_ne {X:Data} (z:Target X) (i:Fin X.K) :
    (ta z i).1≠ (tb z i).1:=z.1.2 i
theorem target_s {X:Data} (z:Target X) (i:Fin X.K) :
    ts z i ⊆ P X i∧(ts z i).card= X.J ∧
      (ta z i).1 ∉ ts z i∧(tb z i).1 ∉ ts z i:=by
  classical
  have h:=Finset.mem_powersetCard.mp (z.2 i).2
  refine ⟨?_,h.2,?_,?_⟩
  · intro p hp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hp)).2).2
  · intro hp
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp (h.1 hp)).2).1 rfl
  · intro hp
    exact (Finset.mem_erase.mp (h.1 hp)).1 rfl
theorem inter_inserts {a b:ℕ} {S:Finset ℕ}
    (hab:a≠ b) (_ha:a ∉ S) (_hb:b ∉ S) :
    insert b S ∩ insert a S= S:=by
  classical
  ext p
  simp only [Finset.mem_inter,Finset.mem_insert]
  grind
theorem diff_inserts {a b:ℕ} {S:Finset ℕ}
    (hab:a≠ b) (ha:a ∉ S) (_hb:b ∉ S) :
    insert a S \ insert b S= {a}:=by
  classical
  ext p
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  grind
noncomputable def gset {X:Data} (z:Target X):Finset (Site X) :=
  liftSets X (fun i => insert (tb z i).1 (ts z i))
noncomputable def hset {X:Data} (z:Target X):Finset (Site X) :=
  liftSets X (fun i => insert (ta z i).1 (ts z i))
theorem gsub {X:Data} (z:Target X) (i:Fin X.K) :
    insert (tb z i).1 (ts z i) ⊆ P X i :=
  Finset.insert_subset (tb z i).2 (target_s z i).1
theorem hsub {X:Data} (z:Target X) (i:Fin X.K) :
    insert (ta z i).1 (ts z i) ⊆ P X i :=
  Finset.insert_subset (ta z i).2 (target_s z i).1
theorem common {X:Data} (z:Target X) :
    gset z ∩ hset z= liftSets X (ts z):=by
  rw [gset,hset,lift_inter]
  congr 1
  funext i
  exact inter_inserts (target_ne z i) (target_s z i).2.2.1 (target_s z i).2.2.2
theorem adiff {X:Data} (z:Target X) :
    hset z \ gset z= liftSets X (fun i => {(ta z i).1}):=by
  rw [gset,hset,lift_sdiff]
  congr 1
  funext i
  exact diff_inserts (target_ne z i) (target_s z i).2.2.1 (target_s z i).2.2.2
theorem bdiff {X:Data} (z:Target X) :
    gset z \ hset z= liftSets X (fun i => {(tb z i).1}):=by
  rw [gset,hset,lift_sdiff]
  congr 1
  funext i
  exact diff_inserts (target_ne z i).symm (target_s z i).2.2.2 (target_s z i).2.2.1
theorem g_admissible {X:Data} (hv:Function.Injective (val (X:=X)))
    (z:Target X):IsG (setup X) (gset z):=by
  classical
  change ∀ i:Fin X.K,((gset z).filter (fun q => q.1= i)).card= X.J+1
  intro i
  rw [gset,lift_card X hv _ (gsub z)]
  simp [(target_s z i).2.2.2,(target_s z i).2.1]
theorem h_admissible {X:Data} (hv:Function.Injective (val (X:=X)))
    (z:Target X):IsG (setup X) (hset z):=by
  classical
  change ∀ i:Fin X.K,((hset z).filter (fun q => q.1= i)).card= X.J+1
  intro i
  rw [hset,lift_card X hv _ (hsub z)]
  simp [(target_s z i).2.2.1,(target_s z i).2.1]
theorem joined_sets {X:Data} (hv:Function.Injective (val (X:=X)))
    (z:Target X):JoinedG X (gset z) (hset z):=by
  classical
  intro i
  rw [common,lift_card X hv _ (fun i => (target_s z i).1)]
  exact (target_s z i).2.1
noncomputable def assemble {X:Data} (hv:Function.Injective (val (X:=X)))
    (z:Target X):Joined X :=
  ⟨(gset z,hset z),g_admissible hv z,h_admissible hv z,joined_sets hv z⟩
theorem slice_adiff {X:Data} (z:Target X) (i:Fin X.K) :
    slices X (hset z \ gset z) i= {(ta z i).1}:=by
  rw [adiff,congrFun (slices_lift X _ (fun j => Finset.singleton_subset_iff.mpr (ta z j).2)) i]
theorem slice_bdiff {X:Data} (z:Target X) (i:Fin X.K) :
    slices X (gset z \ hset z) i= {(tb z i).1}:=by
  rw [bdiff,congrFun (slices_lift X _ (fun j => Finset.singleton_subset_iff.mpr (tb z j).2)) i]
theorem slice_common {X:Data} (z:Target X) (i:Fin X.K) :
    slices X (gset z ∩ hset z) i= ts z i:=by
  rw [common,congrFun (slices_lift X _ (fun j => (target_s z j).1)) i]
theorem assemble_injective {X:Data} (hv:Function.Injective (val (X:=X))) :
    Function.Injective (assemble hv):=by
  intro z w he
  have hG:gset z= gset w:=congrArg (fun u:Joined X => u.1.1) he
  have hH:hset z= hset w:=congrArg (fun u:Joined X => u.1.2) he
  have ha:ta z= ta w:=by
    funext i
    apply Subtype.ext
    have hx:slices X (hset z \ gset z) i= slices X (hset w \ gset w) i:=by rw [hG,hH]
    simpa only [slice_adiff,Finset.singleton_inj] using hx
  have hb:tb z= tb w:=by
    funext i
    apply Subtype.ext
    have hx:slices X (gset z \ hset z) i= slices X (gset w \ hset w) i:=by rw [hG,hH]
    simpa only [slice_bdiff,Finset.singleton_inj] using hx
  have hs:∀ i,ts z i= ts w i:=by
    intro i
    have hx:slices X (gset z ∩ hset z) i= slices X (gset w ∩ hset w) i:=by rw [hG,hH]
    simpa only [slice_common] using hx
  rcases z with ⟨ab,S⟩
  rcases w with ⟨ab',S'⟩
  have hab:ab= ab':=Subtype.ext (Prod.ext ha hb)
  subst ab'
  congr 1
  funext i
  exact Subtype.ext (hs i)
theorem product_common {X:Data} (hv:Function.Injective (val (X:=X))) (z:Target X) :
    DprodG X (gset z) (hset z)= ∏ i,∏ p∈ ts z i,p:=by
  rw [DprodG,common,prod_lift X hv _ (fun i => (target_s z i).1)]
theorem product_a {X:Data} (hv:Function.Injective (val (X:=X))) (z:Target X) :
    aprodG X (gset z) (hset z)= aval (ta z):=by
  rw [aprodG,adiff,prod_lift X hv _ (fun i => Finset.singleton_subset_iff.mpr (ta z i).2)]
  simp [aval]
theorem product_b {X:Data} (hv:Function.Injective (val (X:=X))) (z:Target X) :
    bprodG X (gset z) (hset z)= aval (tb z):=by
  rw [bprodG,bdiff,prod_lift X hv _ (fun i => Finset.singleton_subset_iff.mpr (tb z i).2)]
  simp [aval]
end Mass593
end
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
theorem diff_singleton_reconstruct {U V:Finset ℕ} {p:ℕ}
    (h:U \ V= {p}):U= insert p (U ∩ V):=by
  classical
  ext q
  have he:q∈ U \ V↔ q= p:=by rw [h]; simp
  simp only [Finset.mem_sdiff] at he
  simp only [Finset.mem_insert,Finset.mem_inter]
  tauto
theorem slice_diff_card {X:Data} (hv:Function.Injective (val (X:=X)))
    (G H:Finset (Site X)) (hG:IsG (setup X) G)
    (hJ:JoinedG X G H) (i:Fin X.K) :
    (slices X G i \ slices X H i).card= 1:=by
  classical
  have hg:(slices X G i).card= X.J+1:=(slices_card X hv G i).trans (hG i)
  have hj:(slices X G i ∩ slices X H i).card= X.J:=by
    rw [← slices_inter X hv,slices_card X hv]
    exact hJ i
  have hc:=Finset.card_sdiff_add_card_inter (slices X G i) (slices X H i)
  omega
set_option maxHeartbeats 2200000 in
theorem assemble_surjective {X:Data} (hv:Function.Injective (val (X:=X))) :
    Function.Surjective (assemble hv):=by
  classical
  intro gh
  let G:=gh.1.1
  let H:=gh.1.2
  have hG:IsG (setup X) G:=gh.2.1
  have hH:IsG (setup X) H:=gh.2.2.1
  have hj:JoinedG X G H:=gh.2.2.2
  have hj':JoinedG X H G:=by simpa only [JoinedG,Finset.inter_comm] using hj
  have ha:∀ i:Fin X.K,∃ p:ℕ,slices X H i \ slices X G i= {p} :=
    fun i => Finset.card_eq_one.mp (slice_diff_card hv H G hH hj' i)
  have hb:∀ i:Fin X.K,∃ p:ℕ,slices X G i \ slices X H i= {p} :=
    fun i => Finset.card_eq_one.mp (slice_diff_card hv G H hG hj i)
  choose ar har using ha
  choose br hbr using hb
  have ham:∀ i,ar i∈ slices X H i \ slices X G i:=by
    intro i
    rw [har i]
    exact Finset.mem_singleton_self _
  have hbm:∀ i,br i∈ slices X G i \ slices X H i:=by
    intro i
    rw [hbr i]
    exact Finset.mem_singleton_self _
  let a:Tup X:=fun i => ⟨ar i,slices_sub X H i (Finset.mem_sdiff.mp (ham i)).1⟩
  let b:Tup X:=fun i => ⟨br i,slices_sub X G i (Finset.mem_sdiff.mp (hbm i)).1⟩
  let S:Fin X.K→ Finset ℕ:=slices X (G ∩ H)
  have hab:∀ i,(a i).1≠ (b i).1:=by
    intro i he
    change ar i= br i at he
    have hn:=(Finset.mem_sdiff.mp (ham i)).2
    apply hn
    rw [he]
    exact (Finset.mem_sdiff.mp (hbm i)).1
  have hS:∀ i,S i∈ choices X a b i:=by
    intro i
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    · intro p hp
      have hmem:p∈ slices X G i ∩ slices X H i:=by
        simpa only [S,slices_inter X hv] using hp
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_erase.mpr ⟨?_,slices_sub X (G ∩ H) i hp⟩⟩
      · intro he
        change p= br i at he
        exact (Finset.mem_sdiff.mp (hbm i)).2 (he ▸ (Finset.mem_inter.mp hmem).2)
      · intro he
        change p= ar i at he
        exact (Finset.mem_sdiff.mp (ham i)).2 (he ▸ (Finset.mem_inter.mp hmem).1)
    · dsimp only [S]
      rw [slices_card X hv]
      exact hj i
  let z:Target X:=⟨⟨(a,b),hab⟩,fun i => ⟨S i,hS i⟩⟩
  have hzG:gset z= G:=by
    apply slices_injective X hv
    rw [gset,slices_lift X _ (gsub z)]
    funext i
    change insert (br i) (slices X (G ∩ H) i)= slices X G i
    rw [slices_inter X hv]
    exact (diff_singleton_reconstruct (hbr i)).symm
  have hzH:hset z= H:=by
    apply slices_injective X hv
    rw [hset,slices_lift X _ (hsub z)]
    funext i
    change insert (ar i) (slices X (G ∩ H) i)= slices X H i
    rw [slices_inter X hv,Finset.inter_comm]
    exact (diff_singleton_reconstruct (har i)).symm
  exact ⟨z,Subtype.ext (Prod.ext hzG hzH)⟩
noncomputable def dataEquiv {X:Data} (hv:Function.Injective (val (X:=X))) :
    Target X ≃ Joined X:=Equiv.ofBijective (assemble hv)
      ⟨assemble_injective hv,assemble_surjective hv⟩
end Mass593
end
section
namespace Mass593
open Reg Dirty EngineRoot EngineEnd EngineEndPlan
open scoped BigOperators
open Classical
theorem reciprocal_common {X:Data} (hv:Function.Injective (val (X:=X)))
    (z:Target X) :
    1 / (DprodG X (gset z) (hset z):ℂ) =
      ((∏ i,∏ p∈ ts z i,(1:ℝ) / p:ℝ):ℂ):=by
  rw [product_common hv]
  push_cast
  simp only [one_div,Finset.prod_inv_distrib]
theorem sum_pair_subtype {A B:Type} [Fintype A] [Fintype B]
    (p:A→ B→ Prop) [Fintype {ab:A × B // p ab.1 ab.2}] (f:A→ B→ ℂ) :
    (∑ z:{ab:A × B // p ab.1 ab.2},f z.1.1 z.1.2) =
      ∑ a,∑ b,if p a b then f a b else 0:=by
  classical
  rw [← Finset.sum_subtype (p:=fun ab:A × B => p ab.1 ab.2)
    (Finset.univ.filter (fun ab => p ab.1 ab.2)) (fun _ => by simp)
    (fun ab => f ab.1 ab.2)]
  rw [Finset.sum_filter,Fintype.sum_prod_type]
noncomputable def sourceTerm (X:Data) (F:ℕ→ ℕ→ ℂ)
    (G H:Finset (Site X)):ℂ :=
  (1 / (DprodG X G H:ℂ))* F (aprodG X G H) (bprodG X G H)
theorem sum_joined (X:Data) (F:ℕ→ ℕ→ ℂ) :
    (∑ z:Joined X,sourceTerm X F z.1.1 z.1.2) =
    ∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
      ∑ H∈ Finset.univ.filter (fun H:Finset (Site X) =>
        IsG (setup X) H∧ JoinedG X G H),sourceTerm X F G H:=by
  classical
  rw [sum_pair_subtype (fun G H:Finset (Site X) =>
    IsG (setup X) G∧ IsG (setup X) H∧ JoinedG X G H) (sourceTerm X F)]
  erw [Finset.sum_filter]
  simp_rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro G _
  by_cases hG:IsG (setup X) G
  · simp only [hG,true_and,ite_true]
  · simp [hG]
noncomputable def targetTerm {X:Data} (F:ℕ→ ℕ→ ℂ) (z:Target X):ℂ :=
  ((∏ i,∏ p∈ ts z i,(1:ℝ) / p:ℝ):ℂ)* F (aval (ta z)) (aval (tb z))
theorem sum_choices (X:Data) (a b:Tup X) (c:ℂ) :
    (∑ S:(i:Fin X.K)→ ↥(choices X a b i),
      ((∏ i,∏ p∈(S i).1,(1:ℝ) / p:ℝ):ℂ)* c) =
    ((∏ i,∑ S∈ choices X a b i,∏ p∈ S,(1:ℝ) / p:ℝ):ℂ)* c:=by
  classical
  have hs:(∑ S:(i:Fin X.K)→ ↥(choices X a b i),
      ∏ i,∏ p∈(S i).1,(1:ℝ) / p) =
      ∏ i,∑ S∈ choices X a b i,∏ p∈ S,(1:ℝ) / p:=by
    rw [← Fintype.prod_sum (fun (i:Fin X.K) (S:↥(choices X a b i)) =>
      ∏ p∈ S.1,(1:ℝ) / p)]
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.sum_coe_sort (choices X a b i) (fun S => ∏ p∈ S,(1:ℝ) / p)
  rw [← Finset.sum_mul,← Complex.ofReal_sum,hs]
theorem sum_target (X:Data) (hv:Function.Injective (val (X:=X)))
    (F:ℕ→ ℕ→ ℂ) :
    (∑ z:Target X,targetTerm F z) =
    ∑ a:Tup X,∑ b:Tup X,if Nat.Coprime (aval a) (aval b) then
      ((∏ i:Fin X.K,
        ∑ S∈(((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p∈ S,(1:ℝ) / p:ℝ):ℂ)* F (aval a) (aval b)
    else 0:=by
  classical
  rw [Fintype.sum_sigma]
  simp only [targetTerm,ta,tb,ts]
  simp_rw [sum_choices]
  rw [sum_pair_subtype (fun a b:Tup X => ∀ i,(a i).1≠ (b i).1)
    (fun a b => ((∏ i,∑ S∈ choices X a b i,∏ p∈ S,(1:ℝ) / p:ℝ):ℂ) *
      F (aval a) (aval b))]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [coprime_iff X hv,choices]
  by_cases h:∀ i,(a i).1≠ (b i).1
  · simp [h]
  · simp
theorem joinedTupleMass:JoinedTupleMass:=by
  classical
  intro X F hv
  change Function.Injective (val (X:=X)) at hv
  calc
    _= ∑ z:Joined X,sourceTerm X F z.1.1 z.1.2:=(sum_joined X F).symm
    _= ∑ z:Target X,targetTerm F z:=by
      symm
      apply Fintype.sum_equiv (dataEquiv hv)
      intro z
      change targetTerm F z= sourceTerm X F (gset z) (hset z)
      dsimp only [sourceTerm,targetTerm]
      rw [reciprocal_common hv,product_a hv,product_b hv]
    _= _:=sum_target X hv F
end Mass593
end
section
namespace ComposeList577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
private theorem coefficient (hw:Weights) (X:Data) (a b:Tup X) :
    (C (setup X)^2* edgeC X) *
      (∏ i:Fin X.K,
        ∑ S∈(((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
          ∏ p∈ S,(1:ℝ) / p)= (∏ i:Fin X.K,Vb X i^2)⁻¹* wAB X a b:=by
  rw [hw X]
  simp only [wAB,pow_add,mul_inv_rev,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  ring
theorem lists (hw:Weights) (hm:JoinedTupleMass):ListPair:=by
  classical
  intro X k L A0 ν M N σ α β hi
  let z:ℕ→ ℕ→ ℂ:=fun a b =>
    sig σ a*(starRingEnd ℂ) (sig σ b)* Dprim k L A0 ν α β M N a b
  let c:ℂ:=(C (setup X)^2* edgeC X:ℝ)
  calc
    listSum X k L A0 ν M N σ α β= c *
      (∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
        ∑ H∈ Finset.univ.filter (fun H:Finset (Site X) => IsG (setup X) H∧ JoinedG X G H),
          (1 / (DprodG X G H:ℂ))* z (aprodG X G H) (bprodG X G H)):=by
      unfold listSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro G hG
      apply Finset.sum_congr (by ext; simp)
      intro H hH
      dsimp [c,z]
      push_cast
      ring
    _= c*(∑ a:Tup X,∑ b:Tup X,if Nat.Coprime (aval a) (aval b) then
        ((∏ i:Fin X.K,
          ∑ S∈(((P X i).erase (a i).1).erase (b i).1).powersetCard X.J,
            ∏ p∈ S,(1:ℝ) / p:ℝ):ℂ)* z (aval a) (aval b) else 0):=by
      apply congrArg (fun t:ℂ => c* t)
      convert! hm X z hi using 1 <;>
        apply Finset.sum_congr (by ext; simp) <;>
        intro u hu <;>
        apply Finset.sum_congr (by ext; simp) <;>
        intro v hv <;>
        first | rfl | (split_ifs <;> rfl)
    _= pairSum X k L A0 ν M N σ α β:=by
      unfold pairSum
      simp only [Finset.mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro a ha
      apply Finset.sum_congr (by ext; simp)
      intro b hb
      split_ifs with h
      · have hc:=congrArg (fun r:ℝ => (r:ℂ)) (coefficient hw X a b)
        push_cast at hc
        dsimp [c,z]
        push_cast
        linear_combination hc *
          (sig σ (aval a)*(starRingEnd ℂ) (sig σ (aval b)) *
            Dprim k L A0 ν α β M N (aval a) (aval b))
      · simp only [mul_zero]
end ComposeList577
end
section
namespace Fable596FS
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
theorem val_prime {X:Data} (q:Site X):Nat.Prime (val q) :=
  (Finset.mem_filter.mp q.2.2).2
theorem prodG_cast (X:Data) (G:Finset (Site X)) :
    ((prodG X G:ℕ):ℤ)= ∏ q∈ G,((val q:ℕ):ℤ):=by
  unfold prodG
  exact Nat.cast_prod _ _
theorem prodG_ne_zero (X:Data) (G:Finset (Site X)):((prodG X G:ℕ):ℤ)≠ 0:=by
  rw [prodG_cast]
  exact Finset.prod_ne_zero_iff.mpr (fun q _ => by exact_mod_cast (val_prime q).ne_zero)
theorem val_dvd_prodG {X:Data} {G:Finset (Site X)} {q:Site X} (hq:q∈ G) :
    ((val q:ℕ):ℤ)∣ ((prodG X G:ℕ):ℤ):=by
  rw [prodG_cast]
  exact Finset.dvd_prod_of_mem (fun q:Site X => ((val q:ℕ):ℤ)) hq
theorem prodG_dvd {X:Data} {G:Finset (Site X)}
    (hinj:∀ q q':Site X,val q= val q'→ q= q')
    {z:ℤ} (h:∀ q∈ G,((val q:ℕ):ℤ)∣ z):((prodG X G:ℕ):ℤ)∣ z:=by
  rw [prodG_cast]
  apply Finset.prod_dvd_of_coprime _ h
  intro q _ q' _ hne
  show IsCoprime ((val q:ℕ):ℤ) ((val q':ℕ):ℤ)
  rw [Nat.isCoprime_iff_coprime]
  exact (Nat.coprime_primes (val_prime q) (val_prime q')).mpr (fun hv => hne (hinj q q' hv))
theorem prodG_coprime {X:Data} (G:Finset (Site X)) {s:ℤ}
    (h:∀ q:Site X,¬ ((val q:ℕ):ℤ)∣ s):IsCoprime ((prodG X G:ℕ):ℤ) s:=by
  rw [prodG_cast]
  apply IsCoprime.prod_left
  intro q _
  exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp (val_prime q))).mpr (h q)
open Classical in
set_option maxHeartbeats 2200000 in
theorem fiberStates:EngineEndPlan.FiberStates:=by
  intro X A M N G F hG hinj hM hN hF
  have hd0:((prodG X G:ℕ):ℤ)≠ 0:=prodG_ne_zero X G
  rw [← Finset.sum_product' (f:=fun m s => if Int.gcd m s= 1 then F m s else 0)]
  refine Finset.sum_bij_ne_zero
    (fun x _ _ => ((posA x).1 / ((prodG X G:ℕ):ℤ),(posA x).2)) ?_ ?_ ?_ ?_
  ·
    intro x _ hx
    obtain ⟨hm1,hm2,hs1,hs2,-,-,-⟩:=hF _ _ hx
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    have hm0:(0:ℝ) < (((posA x).1 / ((prodG X G:ℕ):ℤ):ℤ):ℝ):=lt_of_lt_of_le hM hm1
    have hs0:(0:ℝ) < (((posA x).2:ℤ):ℝ):=lt_of_lt_of_le hN hs1
    have hm0':0 < (posA x).1 / ((prodG X G:ℕ):ℤ):=Int.cast_pos.mp hm0
    have hs0':0 < (posA x).2:=Int.cast_pos.mp hs0
    exact ⟨⟨by linarith,Int.le_floor.mpr hm2⟩,⟨by linarith,Int.le_floor.mpr hs2⟩⟩
  ·
    intro x hx _ y hy _ hxy
    have hxG:grpA x= G:=(Finset.mem_filter.mp hx).2
    have hyG:grpA y= G:=(Finset.mem_filter.mp hy).2
    obtain ⟨h1,h2⟩:=Prod.mk.inj hxy
    have hdx:((prodG X G:ℕ):ℤ)∣ (posA x).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hxG] at hq; exact x.2.2 q hq)
    have hdy:((prodG X G:ℕ):ℤ)∣ (posA y).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hyG] at hq; exact y.2.2 q hq)
    have e1:(posA x).1= (posA y).1:=by
      rw [← Int.mul_ediv_cancel' hdx,← Int.mul_ediv_cancel' hdy,h1]
    have epos:posA x= posA y:=Prod.ext e1 h2
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext epos
    · exact hxG.trans hyG.symm
  ·
    rintro ⟨m,s⟩ _ hg
    have hgcd:Int.gcd m s= 1:=by
      by_contra hc
      exact hg (by simp [hc])
    have hFms:F m s≠ 0:=by
      intro h0
      exact hg (by simp [h0])
    obtain ⟨-,-,hs1,hs2,hrough,hA1,hA2⟩:=hF m s hFms
    have hcop:IsCoprime ((prodG X G:ℕ):ℤ) s:=prodG_coprime G hrough
    have hprim:Int.gcd (((prodG X G:ℕ):ℤ)* m) s= 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp
        (IsCoprime.mul_left hcop (Int.isCoprime_iff_gcd_eq_one.mpr hgcd))
    have hbox:((((prodG X G:ℕ):ℤ)* m,s):Vec)∈ boxPts A N:=by
      unfold boxPts
      rw [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
      exact ⟨⟨⟨Int.ceil_le.mpr hA1,Int.le_floor.mpr hA2⟩,
        ⟨Int.ceil_le.mpr hs1,Int.le_floor.mpr hs2⟩⟩,hprim⟩
    let x:AState X A N:=⟨(⟨(((prodG X G:ℕ):ℤ)* m,s),hbox⟩,G),hG,
      fun q hq => Dvd.dvd.mul_right (val_dvd_prodG hq) m⟩
    have hdiv:(((prodG X G:ℕ):ℤ)* m) / ((prodG X G:ℕ):ℤ)= m :=
      Int.mul_ediv_cancel_left m hd0
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,?_,?_⟩
    · show F ((((prodG X G:ℕ):ℤ)* m) / ((prodG X G:ℕ):ℤ)) s≠ 0
      rw [hdiv]
      exact hFms
    · show ((((prodG X G:ℕ):ℤ)* m) / ((prodG X G:ℕ):ℤ),s)= (m,s)
      rw [hdiv]
  ·
    intro x hx _
    have hxG:grpA x= G:=(Finset.mem_filter.mp hx).2
    have hdx:((prodG X G:ℕ):ℤ)∣ (posA x).1 :=
      prodG_dvd hinj (fun q hq => by rw [← hxG] at hq; exact x.2.2 q hq)
    have hprimx:Int.gcd (posA x).1 (posA x).2= 1:=(Finset.mem_filter.mp x.1.1.2).2
    have hcopx:Int.gcd ((posA x).1 / ((prodG X G:ℕ):ℤ)) (posA x).2= 1:=by
      have h1:IsCoprime (((prodG X G:ℕ):ℤ)*((posA x).1 / ((prodG X G:ℕ):ℤ)))
          (posA x).2:=by
        rw [Int.mul_ediv_cancel' hdx]
        exact Int.isCoprime_iff_gcd_eq_one.mpr hprimx
      exact Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left_iff.mp h1).2
    dsimp only
    simp only [hcopx,↓reduceIte]
end Fable596FS
end
section
namespace ComposeScale577
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd EngineEndPlan
open Classical in
private theorem partition (X:Data) (A B:ℝ) (f:AState X A B→ ℂ) :
    (∑ x,f x)= ∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
      ∑ x∈ Finset.univ.filter (fun x:AState X A B => grpA x= G),f x:=by
  classical
  symm
  calc
    _= ∑ G:Finset (Site X),∑ x:AState X A B,
        if IsG (setup X) G∧ grpA x= G then f x else 0:=by
      simp only [Finset.sum_filter]
      apply Finset.sum_congr (by ext; simp)
      intro G hG
      by_cases hg:IsG (setup X) G <;> simp [hg]
    _= ∑ x:AState X A B,f x:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      have hg:IsG (setup X) (grpA x):=x.2.1
      have he:∀ G,(IsG (setup X) G∧ grpA x= G)↔ grpA x= G:=by
        intro G
        constructor
        · exact And.right
        · intro h
          exact ⟨h ▸ hg,h⟩
      simp_rw [he]
      simp
open Classical in
private theorem double_partition (X:Data) (A B:ℝ) (f:AState X A B→ AState X A B→ ℂ) :
    (∑ x,∑ y,f x y) =
      ∑ G∈ Finset.univ.filter (fun G:Finset (Site X) => IsG (setup X) G),
        ∑ H∈ Finset.univ.filter (fun H:Finset (Site X) => IsG (setup X) H),
          ∑ x∈ Finset.univ.filter (fun x:AState X A B => grpA x= G),
            ∑ y∈ Finset.univ.filter (fun y:AState X A B => grpA y= H),f x y:=by
  classical
  rw [partition X A B (fun x => ∑ y,f x y)]
  apply Finset.sum_congr (by ext; simp)
  intro G hG
  calc
    _= ∑ x∈ Finset.univ.filter (fun x:AState X A B => grpA x= G),
        ∑ H∈ Finset.univ.filter (fun H:Finset (Site X) => IsG (setup X) H),
          ∑ y∈ Finset.univ.filter (fun y:AState X A B => grpA y= H),f x y:=by
      apply Finset.sum_congr (by ext; simp)
      intro x hx
      exact partition X A B (f x)
    _= _:=Finset.sum_comm
theorem scale (hk:KKConj) (hf:FiberKernel):ScaleId:=by
  classical
  unfold KKConj at hk
  intro X k L A0 ν M N σ α β j hν hY hM hN hi hη hψ hσ hα hβ
  unfold pairStar
  simp_rw [map_sum,map_mul,hk,Finset.mul_sum,← mul_assoc]
  rw [double_partition X (2^ j* k.Y* M) N]
  unfold scaleSum
  apply Finset.sum_congr (by ext; simp)
  intro G hG
  have hg:IsG (setup X) G:=by
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hG
  simp only [Finset.sum_filter]
  apply Finset.sum_congr (by ext; simp)
  intro H hH
  by_cases hh:IsG (setup X) H
  · simp only [hh,true_and,if_true]
    have hb:=hf X k L A0 ν M N σ α β j G H hν hY hM hN hi hη hψ hσ hα hβ hg hh
    simpa only [Finset.mul_sum,← mul_assoc,Finset.sum_filter,mul_ite,mul_zero] using hb
  · simp only [hh,false_and,if_false]
end ComposeScale577
end
section
namespace AuditEnd
theorem n30:EngineEnd.CmpNuReal:=CmpRealGate.cmpNuReal
theorem n34:EngineEnd.W:=W578.W_holds
theorem n72:EngineEndPlan.KKConj:=ComposeKK577.kk n30
theorem n75:EngineEndPlan.Weights:=EngineEndWeights588.weights
theorem n76:EngineEndPlan.Window:=EngineEndWindow588.window
theorem n82:EngineEndPlan.JoinedOmission:=Joined593.joinedOmission
theorem n86:EngineEndPlan.FiberStates:=Fable596FS.fiberStates
theorem n89:EngineEndPlan.FiberKernel:=EngineEndFK591.fiberKernel n86
theorem n90:EngineEndPlan.JoinedTupleMass:=Mass593.joinedTupleMass
theorem n77:EngineEndPlan.Collapse:=ComposeCollapse577.collapse n76 n82
theorem n80:EngineEndPlan.ListPair:=ComposeList577.lists n75 n90
theorem n88:EngineEndPlan.ScaleId:=ComposeScale577.scale n72 n89
theorem n28:EngineEnd.Bij:=ComposeBij577.bij n88 n77 n80
theorem n37:EngineEnd.O:=EngineEndO566.o_of_bij n28
end AuditEnd
end
section
namespace EnginePairPlan
open Reg Count Dirty Engine EngineRoot
lemma rh_prime {X:Data} (q:Site X):(val q).Prime :=
  (Finset.mem_filter.mp q.2.property).2
lemma rh_bounds {K0:ℕ} {hK0:1≤ K0} {c κ Cflat cY L:ℝ}
    {X:Data} {hX:X.K= K0} {k:Kern}
    (h:BHyp K0 hK0 c κ Cflat cY L X hX k) (q:Site X) :
    Real.exp (X.w q.1) < (val q:ℝ) ∧
      (val q:ℝ)≤ Real.exp (c* X.w q.1):=by
  have hm:=(Finset.mem_filter.mp q.2.property).1
  change val q∈ X.band q.1 at hm
  rw [h.1 q.1] at hm
  obtain ⟨hr,hp,hl⟩:=Finset.mem_filter.mp hm
  refine ⟨hl,?_⟩
  have hn:val q≤ ⌊Real.exp (c* X.w q.1)⌋₊:=by
    have:=Finset.mem_range.mp hr
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)
lemma rh_mono {n:ℕ} {w:Fin n→ ℝ}
    (h:∀ i j:Fin n,(i:ℕ)+1= (j:ℕ)→ w i≤ w j):Monotone w:=by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact h i.castSucc i.succ rfl
lemma rh_card {X:Data} {G:Finset (Site X)} (hG:IsG (setup X) G) :
    G.card= X.K*(X.J+1):=by
  classical
  calc
    G.card= ∑ i:Fin X.K,(G.filter (fun q => q.1= i)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _= ∑ _i:Fin X.K,(X.J+1):=by
      apply Finset.sum_congr rfl
      intro i hi
      exact hG i
    _= X.K*(X.J+1):=by simp
set_option maxHeartbeats 2200000 in
theorem rh_main:RH:=by
  classical
  intro K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k h
  have hb:=h.1
  constructor
  · intro hc hC hL
    have hw:∀ i:Fin X.K,0 < X.w i:=by
      intro i
      exact lt_of_lt_of_le (mul_pos hC (Real.log_pos hL)) (hb.2.2.1 i)
    have hm:Monotone X.w:=rh_mono (fun i j hij => by
      have hs:=hb.2.1 i j hij
      have hi:=hw i
      nlinarith)
    have hsep:∀ i j:Fin X.K,i < j→ c* X.w i≤ X.w j:=by
      intro i j hij
      let t:Fin X.K:=⟨i.val+1,by have:=j.isLt; exact lt_of_le_of_lt hij this⟩
      have hs:=hb.2.1 i t rfl
      have ht:t≤ j:=hij
      have hm':=hm ht
      have hi:=hw i
      have hcw:0≤ c* X.w i:=mul_nonneg (by linarith) hi.le
      linarith
    intro q q' heq
    have hq:=rh_bounds hb q
    have hq':=rh_bounds hb q'
    have hi:q.1= q'.1:=by
      rcases lt_trichotomy q.1 q'.1 with hlt | he | hgt
      · have hs:=Real.exp_le_exp.mpr (hsep q.1 q'.1 hlt)
        have hv:(val q:ℝ)= (val q':ℝ):=congrArg Nat.cast heq
        linarith
      · exact he
      · have hs:=Real.exp_le_exp.mpr (hsep q'.1 q.1 hgt)
        have hv:(val q:ℝ)= (val q':ℝ):=congrArg Nat.cast heq
        linarith
    rcases q with ⟨i,p⟩
    rcases q' with ⟨j,p'⟩
    dsimp at hi
    subst j
    have hp:p= p':=Subtype.ext heq
    exact congrArg (Sigma.mk i) hp
  · intro G hG Dd ho
    obtain ⟨o,ho,rfl⟩:=ho
    have hv:∀ q:Site X,1≤ val q:=fun q => (rh_prime q).one_le
    constructor
    · exact Finset.one_le_prod (fun q _ => hv q)
    · have hsub:G \ Finset.univ.image o ⊆ G:=Finset.sdiff_subset
      have hprod:(∏ q∈ G \ Finset.univ.image o,(val q:ℝ)) ≤
          ∏ q∈ G,(val q:ℝ) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun q _ => Nat.cast_nonneg _) (fun q _ _ => by exact_mod_cast hv q)
      have hbnd:∀ q:Site X,(val q:ℝ)≤ Real.exp (L^ θ):=by
        intro q
        exact (rh_bounds hb q).2.trans (Real.exp_le_exp.mpr (h.2.1 q.1))
      have hprod':(∏ q∈ G,(val q:ℝ))≤ Real.exp (L^ θ)^ G.card:=by
        calc
          _≤ ∏ _q∈ G,Real.exp (L^ θ) :=
            Finset.prod_le_prod (fun q _ => Nat.cast_nonneg _) (fun q _ => hbnd q)
          _= _:=by simp
      push_cast
      calc
        _≤ Real.exp (L^ θ)^ G.card:=hprod.trans hprod'
        _= Real.exp ((X.K:ℝ)*((X.J:ℝ)+1)* L^ θ):=by
          rw [← Real.exp_nat_mul,rh_card hG]
          push_cast
          rfl
end EnginePairPlan
end
section
namespace AuditPair
theorem n32:EnginePairPlan.RH:=EnginePairPlan.rh_main
end AuditPair
end
section
namespace BNonVacProof
def onePosition:Count.PositionSet 0 where
  points:={Count.e1}
  primitive:=by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    rfl
  root_mem:=Finset.mem_singleton_self _
  ratio_bounds:=by
    intro z hz z' hz'
    rw [Finset.mem_singleton] at hz hz'
    subst hz; subst hz'
    norm_num [Count.tau,Count.e1]
def oneCompanion:Count.CompanionChoice onePosition where
  w:=fun _ => (0,1)
  det_one:=by
    rintro ⟨z,hz⟩
    have hz':z= Count.e1:=Finset.mem_singleton.1 hz
    subst hz'
    norm_num [Count.det,Count.e1]
end BNonVacProof
end

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_arxiv_2401_00270_R3_H3_R1.H3 := by
  refine ⟨RootcountCopies507.target,?_⟩
  intro FL
  have hOp : EngineEnd.KBound := by
    intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    obtain ⟨Ck,x0,h⟩ := FL ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact ⟨Ck,x0,fun x hx X hX k A B S f => h x hx X.K X.J X.band X.w hX k.Y k.d0 k.η k.ψ1 k.cmp A B S f (EngineRoot.instFintypeAState X A B)⟩
  have hBody := AuditHead.n26 ⟨AuditEnd.n37 ⟨hOp,AuditPair.n32⟩,AuditEnd.n34⟩
  intro ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  obtain ⟨C,x0,h⟩ := hBody ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
  exact ⟨C,x0,fun x hx K J P w hX Y d η ψ1 cmp =>
    h x hx ⟨K,J,P,w,0,BNonVacProof.onePosition,BNonVacProof.oneCompanion⟩ hX ⟨Y,d,η,ψ1,cmp⟩⟩
end
