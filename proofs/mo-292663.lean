import OMAStatements.S_mo_292663
import Mathlib

namespace TDProof
open OMA.S_mo_292663 Module
noncomputable section
variable {H k V : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [IsTDGroup H] [Field k] [CharZero k] [AddCommGroup V] [Module k V]
  (p : SmoothRep H k V) (K : Subgroup H)

lemma finiteOrbit (v : V) {C : Set H} (hc : IsCompact C) :
    ((fun g => p.toFun g v) '' C).Finite := by
  obtain ⟨L, _, ho, hl⟩ := p.smooth v
  have := QuotientGroup.discreteTopology ho
  refine ((hc.image QuotientGroup.continuous_mk).finite_of_discrete.image
    fun q : H ⧸ L => p.toFun q.out v).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul L g
  exact ⟨_, ⟨g, hg, rfl⟩, by simp [e, hl n n.2]⟩

def diff : Submodule k V :=
  .span k (.range fun x : K × V => x.2 - p.toFun x.1 x.2)

lemma avg (hc : IsCompact (K : Set H)) (S : Finset V) : ∃ A : V →ₗ[k] V,
    (∀ x ∈ fixedSubspace p K, A x = x) ∧ ∀ v ∈ S, A v ∈ fixedSubspace p K ∧
      v - A v ∈ diff p K ∧ (∀ g ∈ K, A (p.toFun g v) = A v) ∧
      ∀ W : Submodule k V, (∀ g ∈ K, p.toFun g v ∈ W) → A v ∈ W := by
  choose L _ ho hl using p.smooth
  have := isCompact_iff_compactSpace.1 hc
  have (v : V) : ((L v).subgroupOf K).FiniteIndex :=
    have := Subgroup.quotient_finite_of_isOpen ((L v).subgroupOf K)
      ((ho v).preimage continuous_subtype_val)
    Subgroup.finiteIndex_of_finite_quotient
  let N := ⨅ v : S, ((L v).subgroupOf K).normalCore
  have : N.Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  have : N.FiniteIndex := Subgroup.finiteIndex_iInf fun _ => inferInstance
  have := Fintype.ofFinite (K ⧸ N)
  let n : k := Fintype.card (K ⧸ N)
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have av (x : V) : n⁻¹ • ∑ _q : K ⧸ N, x = x := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ hn x
  refine ⟨n⁻¹ • ∑ q : K ⧸ N, p.toFun q.out, fun x hx => ?_, fun v hv => ?_⟩
  · simp [hx _ (Subtype.coe_prop _), ← Nat.cast_smul_eq_nsmul k, n, inv_smul_smul₀ hn]
  have e (g : K) : p.toFun (g : K ⧸ N).out v = p.toFun g v := by
    obtain ⟨m, e⟩ := QuotientGroup.mk_out_eq_mul N g
    rw [e, Subgroup.coe_mul, map_mul, End.mul_apply,
      hl v m.1.1 (Subgroup.normalCore_le ((L v).subgroupOf K) (Subgroup.mem_iInf.1 m.2 ⟨v, hv⟩))]
  have r (a b : K) : ∑ q : K ⧸ N, p.toFun (a * q.out * b : K) v = ∑ q : K ⧸ N, p.toFun q.out v := by
    rw [← Equiv.sum_comp ((Equiv.mulLeft (a : K ⧸ N)).trans (Equiv.mulRight b))
      fun q => p.toFun q.out v]
    exact Finset.sum_congr rfl fun q _ => by rw [← e]; simp
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  refine ⟨fun g hg => ?_, ?_, fun g hg => ?_, fun W h => W.smul_mem _ (W.sum_mem fun q _ => h _ q.out.2)⟩
  · rw [map_smul, map_sum]
    congr 1
    simpa using r ⟨g, hg⟩ 1
  · have := (diff p K).smul_mem n⁻¹ (sum_mem (t := .univ) fun (q : K ⧸ N) _ =>
      show v - p.toFun q.out v ∈ diff p K from Submodule.subset_span ⟨(q.out, v), rfl⟩)
    rwa [Finset.sum_sub_distrib, smul_sub, av] at this
  · congr 1
    simpa using r 1 ⟨g, hg⟩

lemma proj (hc : IsCompact (K : Set H)) :
    ∃ P : V →ₗ[k] fixedSubspace p K,
      (∀ v : fixedSubspace p K, P v = v) ∧ ∀ g ∈ K, ∀ v, P (p.toFun g v) = P v := by
  classical
  have C : IsCompl (fixedSubspace p K) (diff p K) := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hd => ?_,
      codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun v => ?_)⟩
    · obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hd
      obtain ⟨A, hA, h⟩ := avg p K hc (c.support.image Prod.snd)
      rw [← hA x hx, ← e, map_finsuppSum]
      exact Finset.sum_eq_zero fun z hz => by
        dsimp only
        rw [map_smul, map_sub, (h _ (Finset.mem_image_of_mem _ hz)).2.2.1 _ z.1.2, sub_self, smul_zero]
    · obtain ⟨A, _, h⟩ := avg p K hc {v}
      have h := h v (Finset.mem_singleton_self v)
      exact Submodule.mem_sup.2 ⟨_, h.1, _, h.2.1, add_sub_cancel ..⟩
  refine ⟨_, Submodule.projectionOnto_apply_left C, fun g hg v => ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  exact Submodule.projectionOnto_apply_of_mem_right C (Submodule.subset_span ⟨(⟨g, hg⟩, v), rfl⟩)

lemma vanish (L : Dual k V) (hl : ∀ g ∈ K, ∀ v, L (p.toFun g v) = L v)
    {x y : V} (h : x - y ∈ diff p K) : L x = L y := by
  have : diff p K ≤ L.ker := Submodule.span_le.2 (by rintro _ ⟨⟨g, v⟩, rfl⟩; simp [hl _ g.2])
  simpa [sub_eq_zero] using this h

abbrev D := fixedSubspace (smoothDualRep p) K

def res : D p K →ₗ[k] Dual k (fixedSubspace p K) :=
  (fixedSubspace p K).subtype.dualMap ∘ₗ (SmoothDual p).subtype ∘ₗ (D p K).subtype

lemma injRes (hc : IsCompact (K : Set H)) : Function.Injective (res p K) := by
  intro l t h
  refine Subtype.ext (Subtype.ext (LinearMap.ext fun v => ?_))
  obtain ⟨A, _, hA⟩ := avg p K hc {v}
  have hA := hA v (Finset.mem_singleton_self v)
  have aux (f : D p K) : f.val.val v = res p K f ⟨_, hA.1⟩ :=
    vanish p K _ (fun g hg x => by
      simpa using show f.1.1 (p.toFun g⁻¹⁻¹ x) = f.1.1 x from
        congr($(f.2 _ (inv_mem hg)).1 x)) hA.2.1
  rw [aux l, aux t, h]

lemma extend (ho : IsOpen (K : Set H)) (hc : IsCompact (K : Set H))
    (P : V →ₗ[k] fixedSubspace p K) (hi : ∀ g ∈ K, ∀ v, P (p.toFun g v) = P v)
    (l : Dual k (fixedSubspace p K)) : ∃ f : D p K, f.val.val = l.comp P := by
  have e : ∀ g ∈ K, contragredientAction p g (l.comp P) = l.comp P := fun g hg =>
    LinearMap.ext fun x => congrArg l (hi _ (inv_mem hg) x)
  exact ⟨⟨⟨_, K, hc, ho, e⟩, fun g hg => Subtype.ext (e g hg)⟩, rfl⟩

lemma duality (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H)) :
    Nonempty (D p K ≃ₗ[k] Dual k (fixedSubspace p K)) := by
  obtain ⟨P, hp, hi⟩ := proj p K hc
  refine ⟨.ofBijective (res p K) ⟨injRes p K hc, fun l => ?_⟩⟩
  obtain ⟨f, hf⟩ := extend p K ho hc P hi l
  exact ⟨f, LinearMap.ext fun v => (congr($hf v.1)).trans (congrArg l (hp v))⟩

lemma irreducible (ir : IsIrreducible p) (ad : IsAdmissible p) :
    IsIrreducible (smoothDualRep p) := by
  constructor
  · have := ir.1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨L, hc, ho, h⟩ := p.smooth v
    have : Nontrivial (fixedSubspace p L) := nontrivial_of_ne ⟨v, h⟩ 0 fun e => hv (congrArg Subtype.val e)
    obtain ⟨e⟩ := duality p L hc ho
    have := e.toEquiv.nontrivial
    exact (D p L).injective_subtype.nontrivial
  intro W hw
  let A := (W.map (SmoothDual p).subtype).dualCoannihilator
  have ha (v : V) : v ∈ A ↔ ∀ f ∈ W, f.val v = 0 := by
    simp [A, Submodule.mem_dualCoannihilator]
  rcases ir.2 A fun g v hv => (ha _).2 fun f hf => by
    simpa using show f.val (p.toFun g⁻¹⁻¹ v) = 0 from (ha v).1 hv _ (hw g⁻¹ f hf) with bot | top
  · right
    refine eq_top_iff.2 fun l _ => ?_
    obtain ⟨L, hc, ho, hl⟩ := (smoothDualRep p).smooth l
    let B := (W.comap (D p L).subtype).map (res p L)
    have := ad L hc ho
    have : Module.Finite k (Dual k (fixedSubspace p L)) := inferInstance
    have : Module.Finite k B := .of_injective B.subtype B.subtype_injective
    have bz : B.dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      rw [Submodule.mem_dualCoannihilator] at hx
      have m : x.val ∈ A := by
        refine (ha _).2 fun f hf => ?_
        obtain ⟨T, _, hT⟩ := avg (smoothDualRep p) L hc {f}
        have h := hT f (Finset.mem_singleton_self f)
        exact (vanish (smoothDualRep p) L ((Dual.eval k V x.val).comp (SmoothDual p).subtype)
          (fun g hg t => congrArg t.val (x.2 _ (inv_mem hg))) h.2.1).trans
          (hx _ ⟨⟨_, h.1⟩, h.2.2.2 W fun g _ => hw g f hf, rfl⟩)
      rw [bot, Submodule.mem_bot] at m
      exact Subtype.ext m
    have bt : B = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := B), bz, Submodule.dualAnnihilator_bot]
    obtain ⟨t, ht, et⟩ : res p L ⟨l, hl⟩ ∈ B := bt ▸ trivial
    exact (injRes p L hc et ▸ ht :)
  · left
    exact (Submodule.eq_bot_iff _).2 fun f hf =>
      Subtype.ext (LinearMap.ext fun x => (ha x).1 (top ▸ trivial) f hf)

lemma cyclic (ir : IsIrreducible p) (v : V) (hv : v ≠ 0) (W : Submodule k V)
    (h : ∀ g : H, p.toFun g v ∈ W) : W = ⊤ := by
  let S := Submodule.span k (.range fun g => p.toFun g v)
  have s g : S ≤ S.comap (p.toFun g) := Submodule.span_le.2 <| Set.range_subset_iff.2 fun a =>
    Submodule.subset_span ⟨g * a, by simp⟩
  exact top_unique (((ir.2 S s).resolve_left fun e => hv <| (Submodule.eq_bot_iff _).1 e v <|
    Submodule.subset_span ⟨1, by simp⟩).ge.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 h)

abbrev Good (f : H → k) := HasCompactSupportModCenter f

def compactSpace {X : Type} [AddCommGroup X] [Module k X]
    (F : H → X →ₗ[k] k) : Submodule k X where
  carrier := {x | Good fun g => F g x}
  zero_mem' := ⟨∅, isCompact_empty, fun g h => (h (map_zero _)).elim⟩
  add_mem' := by
    rintro x y ⟨C, hc, h⟩ ⟨C', hd, j⟩
    refine ⟨C ∪ C', hc.union hd, fun g hg => ?_⟩
    obtain e | e : F g x ≠ 0 ∨ F g y ≠ 0 := by contrapose! hg; simp [hg]
    · obtain ⟨z, hz, c, m, r⟩ := h g e
      exact ⟨z, hz, c, .inl m, r⟩
    · obtain ⟨z, hz, c, m, r⟩ := j g e
      exact ⟨z, hz, c, .inr m, r⟩
  smul_mem' := fun a x ⟨C, hc, h⟩ => ⟨C, hc, fun g hg => h g fun e => hg (by simp [e])⟩

lemma spread (ir : IsIrreducible p) (v : V) (hv : v ≠ 0) (l : SmoothDual p)
    (h : Good (matrixCoeff p v l)) (x : V) : Good (matrixCoeff p x l) := by
  obtain ⟨C, hc, h⟩ := h
  refine Submodule.eq_top_iff'.1 (cyclic p ir v hv (compactSpace fun g => l.val.comp (p.toFun g))
    fun a => show Good _ from ⟨_, hc.image (continuous_mul_const a⁻¹), fun g hg => ?_⟩) x
  obtain ⟨z, hz, c, m, e⟩ := h (g * a) (by simpa [matrixCoeff] using hg)
  exact ⟨z, hz, _, ⟨c, m, rfl⟩, by simp [← mul_assoc, ← e]⟩

lemma allGood (ir : IsIrreducible p) (ad : IsAdmissible p)
    (v : V) (l : SmoothDual p) (nz : ∃ g, matrixCoeff p v l g ≠ 0)
    (h : Good (matrixCoeff p v l)) (x : V) (f : SmoothDual p) :
    Good (matrixCoeff p x f) := by
  obtain ⟨b, hb⟩ := nz
  have hv : v ≠ 0 := fun e => hb (by simp [e, matrixCoeff])
  have hl : l ≠ 0 := fun e => hb (by simp [e, matrixCoeff])
  obtain ⟨C, hc, j⟩ := spread p ir v hv l h x
  refine Submodule.eq_top_iff'.1 (cyclic _ (irreducible p ir ad) l hl
    (compactSpace (X := SmoothDual p) fun g => (Dual.eval k V (p.toFun g x)).comp (SmoothDual p).subtype)
    fun a => show Good _ from ⟨_, hc.image (continuous_const_mul a), fun g hg => ?_⟩) f
  obtain ⟨z, hz, c, m, e⟩ := j (a⁻¹ * g) (by rw [matrixCoeff, map_mul]; exact hg)
  exact ⟨z, hz, _, ⟨c, m, rfl⟩, by
    rw [← mul_assoc, ← Subgroup.mem_center_iff.1 hz, mul_assoc, ← e, mul_inv_cancel_left]⟩

lemma admissible (ir : IsIrreducible p)
    (ω : Subgroup.center H →* kˣ) (hw : HasCentralCharacter p ω)
    (v : V) (hv : v ≠ 0) (h : ∀ l, Good (matrixCoeff p v l)) :
    IsAdmissible p := by
  intro L hc ho
  obtain ⟨P, hp, hi⟩ := proj p L hc
  have st : ⊤ ≤ Submodule.span k (P '' .range fun g => p.toFun g v) := by
    rw [Submodule.span_image, cyclic p ir v hv (.span k (.range fun g => p.toFun g v))
      fun g => Submodule.subset_span ⟨g, rfl⟩, Submodule.map_top]
    exact fun x _ => ⟨x, hp x⟩
  let b := Basis.ofSpan st
  obtain ⟨f, ef⟩ := extend p L ho hc P hi (b.constr k fun _ => 1)
  obtain ⟨C, hC, j⟩ := h f
  refine ⟨Submodule.fg_def.2 ⟨_, (finiteOrbit p v hC).image P,
    top_unique (b.span_eq.ge.trans (Submodule.span_le.2 ?_))⟩⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨_, ⟨g, rfl⟩, e⟩ := Basis.ofSpan_subset st ⟨i, rfl⟩
  obtain ⟨z, hz, c, m, rfl⟩ := j g (by
    rw [matrixCoeff, ef, LinearMap.comp_apply, e, b.constr_basis]
    exact one_ne_zero)
  change P (p.toFun _ v) = b i at e
  rw [← e, map_mul, End.mul_apply, hw ⟨z, hz⟩, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, m, rfl⟩, rfl⟩)

end
end TDProof

theorem OMA.solution : type_of% @OMA.S_mo_292663.main := by
  intro H _ _ _ _ k _ _ V _ _ p
  exact ⟨TDProof.duality p, TDProof.irreducible p,
    fun ir ad ⟨v, l, nz, h⟩ => TDProof.allGood p ir ad v l nz h,
    fun ir ⟨ω, hw⟩ ⟨v, hv, h⟩ => ⟨TDProof.admissible p ir ω hw v hv h,
      fun x l => TDProof.spread p ir v hv l (h l) x⟩⟩
