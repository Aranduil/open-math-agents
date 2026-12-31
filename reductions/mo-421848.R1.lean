import OMAStatements.S_mo_421848
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- https://mathoverflow.net/questions/421848
-- https://github.com/mjkang-estrella/open-math-agents/blob/6f8eb6fde063e769e94c141eac19a2e7c1d58c40/research/gln-applications/Below.md
-- The prime ideal theorem and an algebraic construction of auxiliary fields
-- suffice for *both* natural densities. In particular no density in F is
-- used to infer one in Q at primes of higher residue degree.

universe u v
namespace OMA.R_mo_421848_R1
open Polynomial IsLocalRing WeierstrassCurve Filter IsDedekindDomain NumberField OMA.S_mo_421848
open scoped Classical Topology

/-- Prime ideal theorem, normalized by the rational prime counting function. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    Tendsto (fun X : ℕ =>
      ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ X}.ncard : ℝ) /
        (Nat.primeCounting X : ℝ)) atTop (𝓝 1)

/-- For each curve a bounded number of auxiliary fields can force an
arbitrarily large number of degree-one places above every sufficiently
large rational prime below a supersingular place. The exceptional primes
and fields may depend on M. Repetitions can pad the list.

Construction on paper: take the projective division fields of the conjugates.
The commutator over the normal closure is a product of simple diagonal
factors. A supersingular Frobenius has a return map of bounded order on
some cycle of the factors. Act on tuples of unordered pairs of lines and
on tuples of tangent directions modulo roots of unity, allowing blanks.
Each action has a bounded number of orbits. A fixed direction or a
transposed pair on the cycle gives a fixed tuple. The orbit stabilizers
supply the desired fields by the Frobenius description of splitting.

The polynomial condition means W.j is a specialization of z. For almost
all p this is exactly reduction at a place of ℚ(z), since away from a
fixed integer ℤ[z] is an order after inverting that integer. Supersingularity
is geometric, and an elliptic curve of invariant z over ℚ(z) has good
reduction away from finitely many places. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (z : F),
    (¬ ∃ (σ : F →+* ℂ) (τ : UpperHalfPlane),
      (minpoly ℚ (τ : ℂ)).natDegree = 2 ∧
      σ z = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) →
    ∃ C : ℕ, ∀ M : ℕ, ∃ (K : Fin C → Type)
      (_ : ∀ i, Field (K i)) (_ : ∀ i, NumberField (K i)),
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p]
          (W : WeierstrassCurve k) [W.IsElliptic], IsSupersingular W →
        (∀ P : ℤ[X], aeval z P = 0 → aeval W.j P = 0) →
        M ≤ ∑ i, {w : HeightOneSpectrum (𝓞 (K i)) |
          Ideal.absNorm w.asIdeal = p}.ncard

/-- A finite set of coefficients always lies in a countable subfield. -/
theorem field_of_coeffs {k : Type u} [Field k] (s : Set k) (hs : s.Countable) :
    ∃ L : Subfield k, Countable L ∧ s ⊆ L := by
  let step := fun A : Set k => A ∪ (Set.image2 (· + ·) A A ∪ Set.image2 (· * ·) A A ∪
    ((fun x => -x) '' A) ∪ ((fun x => x⁻¹) '' A))
  let S : ℕ → Set k := Nat.rec (insert 0 (insert 1 s)) (fun _ A => step A)
  have h0 : S 0 = insert 0 (insert 1 s) := rfl
  have hn (n : ℕ) : S (n+1) = step (S n) := rfl
  have hc (n) : (S n).Countable := by
    induction n with
    | zero => rw [h0]; exact (hs.insert _).insert _
    | succ n ih =>
      rw [hn]
      exact ih.union ((((ih.image2 ih _).union (ih.image2 ih _)).union (ih.image _)).union
        (ih.image _))
  have hm : Monotone S := monotone_nat_of_le_succ fun n x hx =>
    (hn n).symm ▸ (Or.inl hx : x ∈ step (S n))
  let T := ⋃ n, S n
  have sub : insert 0 (insert 1 s) ⊆ T := Set.subset_iUnion S 0
  have hb (f : k → k → k) (hf : ∀ A, Set.image2 f A A ⊆ step A) :
      ∀ {x y}, x ∈ T → y ∈ T → f x y ∈ T := by
    intro x y hx hy
    obtain ⟨n,hn'⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m,hm'⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max n m + 1, hf _ ⟨x,hm (le_max_left n m) hn',
      y, hm (le_max_right n m) hm',rfl⟩⟩
  have hu (f : k → k) (hf : ∀ A, f '' A ⊆ step A) :
      ∀ {x}, x ∈ T → f x ∈ T := by
    intro x hx
    obtain ⟨n,hn'⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n+1,hf _ ⟨x,hn',rfl⟩⟩
  let L : Subfield k :=
    { carrier := T
      zero_mem' := sub (by simp)
      one_mem' := sub (by simp)
      add_mem' := hb (· + ·) (fun _ _ h => .inr (.inl (.inl (.inl h))))
      mul_mem' := hb (· * ·) (fun _ _ h => .inr (.inl (.inl (.inr h))))
      neg_mem' := hu (fun x => -x) (fun _ _ h => .inr (.inl (.inr h)))
      inv_mem' := fun _ => hu (fun x => x⁻¹) (fun _ _ h => .inr (.inr h)) }
  exact ⟨L,(Set.countable_iUnion hc).to_subtype,fun x hx => sub (.inr (.inr hx))⟩

theorem count_ideals_congr {F : Type u} {K : Type v} [Field F] [NumberField F]
    [Field K] [NumberField K] (e : F ≃+* K) (X : ℕ) :
    {w : HeightOneSpectrum (𝓞 F) | Ideal.absNorm w.asIdeal ≤ X}.ncard =
      {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal ≤ X}.ncard := by
  let f := RingOfIntegers.mapRingEquiv e
  let g := HeightOneSpectrum.equivOfRingEquiv f
  have h (w : HeightOneSpectrum (𝓞 F)) :
      Ideal.absNorm (g w).asIdeal = Ideal.absNorm w.asIdeal := by
    have he : (g w).asIdeal = Ideal.map f w.asIdeal := Ideal.comap_symm f
    rw [Ideal.absNorm_apply,Ideal.absNorm_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv _ _ f he).toEquiv).symm
  refine Set.ncard_congr (fun w _ => g w) (fun w hw => (h w).trans_le hw)
    (fun _ _ _ _ h => g.injective h) ?_
  intro y hy
  obtain ⟨w,rfl⟩ := g.surjective y
  exact ⟨w,(h w).symm.trans_le hy,rfl⟩

theorem residue_char (F : Type u) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 F) ∈ w.asIdeal) :
    CharP (ResidueField (w.adicCompletionIntegers F)) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  let R := w.adicCompletionIntegers F
  rw [← map_natCast (residue R) p,residue_eq_zero_iff,← map_natCast (algebraMap (𝓞 F) R) p]
  apply (Valuation.mem_maximalIdeal_iff (w.adicCompletion F) Valued.v).mpr
  change Valued.v (↑(algebraMap (𝓞 F) F (p:𝓞 F)) : w.adicCompletion F).toCompletion < 1
  rw [Valued.valuedCompletion_apply]
  exact (w.valuation_lt_one_iff_mem (K:=F) _).mpr hm

theorem ss_descends {l : Type v} {k : Type u} [Field l] [Field k] (ι : l →+* k)
    (W : WeierstrassCurve l) (h : IsSupersingular (W.map ι)) : IsSupersingular W := by
  constructor
  · have ha := (W.map ι).isElliptic_iff.mp h.1
    rw [map_Δ, isUnit_iff_ne_zero, map_ne_zero_iff ι ι.injective] at ha
    exact W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr ha)
  · let _ : Algebra l (AlgebraicClosure k) := ((algebraMap k (AlgebraicClosure k)).comp ι).toAlgebra
    let f : AlgebraicClosure l →ₐ[l] AlgebraicClosure k := IsAlgClosed.lift
    have e : (W.map ι).baseChange (AlgebraicClosure k) =
        W.baseChange (AlgebraicClosure k) := W.map_map ι _
    have h' := h.2
    have : CharP l (ringChar k) := ι.charP ι.injective _
    rw [e, ← ringChar.eq l (ringChar k)] at h'
    intro P hP
    let φ := Affine.Point.map (W' := W.toAffine) f
    apply Affine.Point.map_injective (W' := W.toAffine) f
    rw [map_zero]
    exact h' (φ P) (by rw [← map_nsmul, hP, map_zero])

theorem small_curve {k : Type u} [Field k] (C : WeierstrassCurve k) :
    ∃ (l : Type) (_ : Field l) (ι : l →+* k) (W : WeierstrassCurve l), W.map ι = C := by
  let s := ({C.a₁,C.a₂,C.a₃,C.a₄,C.a₆} : Set k)
  obtain ⟨L,hL,hs⟩ := field_of_coeffs s (by simp [s])
  let D : WeierstrassCurve L :=
    ⟨⟨C.a₁,hs (by simp [s])⟩,⟨C.a₂,hs (by simp [s])⟩,⟨C.a₃,hs (by simp [s])⟩,
      ⟨C.a₄,hs (by simp [s])⟩,⟨C.a₆,hs (by simp [s])⟩⟩
  let e := Shrink.ringEquiv.{0} L
  refine ⟨Shrink.{0} L,inferInstance,L.subtype.comp e.toRingHom,D.map e.symm.toRingHom,?_⟩
  have hs' : (L.subtype.comp e.toRingHom).comp e.symm.toRingHom = L.subtype := by
    ext x
    simp
  rw [WeierstrassCurve.map_map,hs']
  rfl

theorem eval_hom_int {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (z : A) (P : ℤ[X]) :
    aeval (f z) P = f (aeval z P) :=
  Polynomial.aeval_algHom_apply f.toIntAlgHom z P

theorem j_congr {k : Type u} [Field k] {E E' : WeierstrassCurve k}
    [E.IsElliptic] [E'.IsElliptic] (he : E = E') : E.j = E'.j := by
  subst E'; rfl

theorem eval_reduction (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    [h : ((E.minimal R).reduction R).IsElliptic]
    (P : ℤ[X]) (hP : aeval E.j P = 0) : aeval ((E.minimal R).reduction R).j P = 0 := by
  let D := (E.minimal R).integralModel R
  have hi : D.IsElliptic := by
    have hr : (D.map (residue R)).IsElliptic := h
    rw [isElliptic_iff,map_Δ,isUnit_iff_ne_zero,residue_ne_zero_iff_isUnit] at hr
    exact D.isElliptic_iff.mpr hr
  have hbase : D.map (algebraMap R K) = (E.exists_isMinimal R).choose • E :=
    baseChange_integralModel_eq R (E.minimal R)
  have hj : algebraMap R K D.j = E.j := by
    rw [← map_j, j_congr hbase,variableChange_j]
  have hD : aeval D.j P = 0 := by
    apply IsFractionRing.injective R K
    rw [← eval_hom_int, hj, hP,map_zero]
  change aeval (D.map (residue R)).j P = 0
  rw [map_j]
  exact (eval_hom_int (residue R) D.j P).trans (by rw [hD,map_zero])

theorem small_supersingular {k : Type u} [Field k] (C : WeierstrassCurve k)
    [C.IsElliptic] (h : IsSupersingular C) (p : ℕ) [CharP k p] :
    ∃ (l : Type) (_ : Field l) (_ : CharP l p) (W : WeierstrassCurve l) (_ : W.IsElliptic),
      IsSupersingular W ∧ ∀ P : ℤ[X], aeval C.j P = 0 → aeval W.j P = 0 := by
  obtain ⟨l,fl,ι,W,rfl⟩ := small_curve C
  have hW := ss_descends ι W h
  have hE := hW.1
  refine ⟨l,fl,ι.charP ι.injective p,W,hE,hW,?_⟩
  intro P hP
  apply ι.injective
  rwa [map_zero,← eval_hom_int, ← map_j]

theorem ideal_limit (h : H1) (F : Type u) [Field F] [NumberField F] :
    Tendsto (fun X : ℕ =>
      ({v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ X}.ncard : ℝ) /
        (Nat.primeCounting X : ℝ)) atTop (𝓝 1) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let e := (Shrink.ringEquiv.{0} F).symm
  have : NumberField (Shrink.{0} F) := NumberField.of_ringEquiv F _ e
  simp_rw [count_ideals_congr e]
  exact h _

set_option maxHeartbeats 600000 in
theorem aux_lifts (h : H2) (F : Type u) [Field F] [NumberField F]
    (E : WeierstrassCurve F) [E.IsElliptic] (hne : ¬ HasCM E) :
    ∃ C : ℕ, ∀ M : ℕ, ∃ (K : Fin C → Type)
      (_ : ∀ i, Field (K i)) (_ : ∀ i, NumberField (K i)),
      ∀ᶠ p : ℕ in atTop, LiesBelowSupersingular E p →
        M ≤ ∑ i, {w : HeightOneSpectrum (𝓞 (K i)) |
          Ideal.absNorm w.asIdeal = p}.ncard := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let e := (Shrink.ringEquiv.{0} F).symm
  have : NumberField (Shrink.{0} F) := NumberField.of_ringEquiv F _ e
  obtain ⟨C,hC⟩ := h _ (e E.j) (fun ⟨σ,τ,ht,hj⟩ => hne ⟨σ.comp e.toRingHom,τ,ht,hj⟩)
  refine ⟨C,fun M => ?_⟩
  obtain ⟨K,hf,hn,hK⟩ := hC M
  refine ⟨K,hf,hn,?_⟩
  filter_upwards [hK] with p hp
  rintro ⟨hprime,w,hm,hs⟩
  let R := w.adicCompletionIntegers F
  let L := w.adicCompletion F
  let D := ((E.baseChange L).minimal R).reduction R
  have hc := residue_char F w p hprime hm
  have hi : D.IsElliptic := hs.1
  obtain ⟨k,fk,ck,W,hW,hss,he⟩ := small_supersingular D hs p
  refine hp hprime k W hss fun P hP => he P ?_
  have hj : aeval E.j P = 0 := by
    apply e.injective
    exact ((eval_hom_int e.toRingHom E.j P).symm.trans hP).trans (map_zero e).symm
  refine eval_reduction R (E.map (algebraMap F L)) (h := hi) P ?_
  rw [map_j]
  exact (eval_hom_int (algebraMap F L) E.j P).trans (by rw [hj,map_zero])

theorem norm_fibres (K : Type u) [Field K] [NumberField K]
    (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p ≤ X) :
    (∑ p ∈ P, {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal = p}.ncard) ≤
        {w : HeightOneSpectrum (𝓞 K) | Ideal.absNorm w.asIdeal ≤ X}.ncard := by
  let f := fun w : HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal
  have ht : {w | f w ≤ X}.Finite :=
    Ring.HasFiniteQuotients.finite_absNorm_heightOneSpectrum_le X
  let S := ht.toFinset
  have eq (p) (hp : p ∈ P) : {w | f w = p} = ↑(S.filter fun w => f w = p) := by
    ext w
    simp only [S, Finset.mem_coe, Set.mem_ofPred_eq, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨h.le.trans (hP _ hp),h⟩,fun h => h.2⟩
  calc
    _ = ∑ p ∈ P, (S.filter fun w => f w = p).card := by
      apply Finset.sum_congr rfl
      intro p hp
      change {w | f w = p}.ncard = _
      rw [eq p hp,Set.ncard_coe_finset]
    _ ≤ S.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _
    _ = _ := (Set.ncard_eq_toFinset_card _ ht).symm

theorem bounded_lifts (K : Type u) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    {w : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ w.asIdeal}.Finite ∧
    {w : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ w.asIdeal}.ncard ≤ Module.finrank ℚ K := by
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI : I ≠ ⊥ := by simp [I,hp.ne_zero]
  have hmax : I.IsMaximal :=
    ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime).isMaximal hI
  let T := IsDedekindDomain.primesOverFinset I (𝓞 K)
  let A := {w : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ w.asIdeal}
  have hm : Set.MapsTo HeightOneSpectrum.asIdeal A (↑T : Set _) := by
    intro w hw
    refine (IsDedekindDomain.mem_primesOverFinset_iff hI _).mpr ⟨w.isPrime,?_⟩
    rw [Ideal.liesOver_iff]
    apply hmax.eq_of_le (Ideal.IsMaximal.ne_top (Ideal.IsMaximal.under ℤ w.asIdeal))
    rw [show I = Ideal.span {(p:ℤ)} from rfl, Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
    simpa using (show (p : 𝓞 K) ∈ w.asIdeal from hw)
  refine ⟨(T.finite_toSet.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset hm,?_⟩
  refine (Set.ncard_le_ncard_of_injOn _ hm HeightOneSpectrum.asIdeal_injective.injOn
    T.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  exact Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hI

theorem places_le (F : Type u) [Field F] [NumberField F] (E : WeierstrassCurve F)
    (X : ℕ) :
    {v : HeightOneSpectrum (𝓞 F) |
      Ideal.absNorm v.asIdeal ≤ X ∧ SupersingularAt E v}.ncard ≤
    Module.finrank ℚ F * {p : ℕ | p ≤ X ∧ LiesBelowSupersingular E p}.ncard := by
  let P := {p : ℕ | p ≤ X ∧ LiesBelowSupersingular E p}
  have hP : P.Finite := (Set.finite_Iic X).subset fun _ h => h.1
  let V (p : ℕ) := {w : HeightOneSpectrum (𝓞 F) | (p : 𝓞 F) ∈ w.asIdeal}
  have hv (p) (hp : p ∈ hP.toFinset) : (V p).Finite ∧ (V p).ncard ≤ Module.finrank ℚ F :=
    bounded_lifts F p ((hP.mem_toFinset.mp hp).2.1)
  have hu : (⋃ p ∈ hP.toFinset, V p).Finite :=
    hP.toFinset.finite_toSet.biUnion (fun p hp => (hv p hp).1)
  refine (Set.ncard_le_ncard ?_ hu).trans ((hP.toFinset.set_ncard_biUnion_le V).trans ?_)
  · rintro v ⟨h,hv'⟩
    obtain ⟨p,n,hn,hmem,hp,hpow⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    refine Set.mem_iUnion₂.mpr ⟨p,hP.mem_toFinset.mpr ⟨?_,hp,v,hmem,hv'⟩,hmem⟩
    exact (Nat.le_self_pow hn.ne' p).trans (hpow ▸ h)
  · refine (Finset.sum_le_sum fun p hp => (hv p hp).2).trans ?_
    rw [Finset.sum_const,smul_eq_mul, mul_comm, ← Set.ncard_eq_toFinset_card _ hP]

theorem count_cover (C M B : ℕ) (K : Fin C → Type u)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] (T : ℕ → Prop)
    (hc : ∀ p, B ≤ p → T p →
      M ≤ ∑ i, {w : HeightOneSpectrum (𝓞 (K i)) | Ideal.absNorm w.asIdeal = p}.ncard)
    (X : ℕ) :
    M * {p : ℕ | p ≤ X ∧ T p}.ncard ≤ M * B +
      ∑ i, {w : HeightOneSpectrum (𝓞 (K i)) | Ideal.absNorm w.asIdeal ≤ X}.ncard := by
  have hf : {p : ℕ | p ≤ X ∧ T p}.Finite := (Set.finite_Iic X).subset fun _ h => h.1
  let P := hf.toFinset
  let f (p : ℕ) (i : Fin C) :=
    {w : HeightOneSpectrum (𝓞 (K i)) | Ideal.absNorm w.asIdeal = p}.ncard
  rw [Set.ncard_eq_toFinset_card _ hf]
  calc
    _ = ∑ _p ∈ P, M := by simp [P, mul_comm]
    _ ≤ ∑ p ∈ P, ((if p < B then M else 0) + ∑ i, f p i) := by
      apply Finset.sum_le_sum
      intro p hp
      split_ifs with h
      · exact Nat.le_add_right _ _
      · rw [zero_add]
        exact hc p (le_of_not_gt h) (hf.mem_toFinset.mp hp).2
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_comm (s := P) (t := Finset.univ)]
      apply Nat.add_le_add
      · have hs : P.filter (fun p => p < B) ⊆ Finset.range B :=
          fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        rw [Finset.sum_const,smul_eq_mul,mul_comm]
        exact Nat.mul_le_mul_left _ ((Finset.card_le_card hs).trans_eq (Finset.card_range B))
      · exact Finset.sum_le_sum (fun i _ => norm_fibres (K i) X P
          (fun p hp => (hf.mem_toFinset.mp hp).1))

theorem below_limit (h₁ : H1) (h₂ : H2)
    (F : Type u) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
    (hne : ¬ HasCM E) :
    Tendsto (fun X : ℕ =>
      ({p : ℕ | p ≤ X ∧ LiesBelowSupersingular E p}.ncard : ℝ) /
        (Nat.primeCounting X : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := aux_lifts h₂ F E hne
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun x => ha.trans_le
    (by positivity),?_⟩
  intro b hb
  obtain ⟨M,hM⟩ := exists_nat_gt ((C:ℝ) / b)
  have hlt := (div_lt_iff₀ hb).mp hM
  have hpos : (0:ℝ) < M := (div_nonneg (Nat.cast_nonneg _) hb.le).trans_lt hM
  obtain ⟨K,fi,nf,h⟩ := hC M
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  let g := fun i : Fin C => fun X : ℕ =>
    ({w : HeightOneSpectrum (𝓞 (K i)) | Ideal.absNorm w.asIdeal ≤ X}.ncard : ℝ) /
      (Nat.primeCounting X : ℝ)
  have sum_lim : Tendsto (fun X => ∑ i, g i X) atTop (𝓝 (C:ℝ)) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      using (tendsto_finsetSum (f:=g) (a:=fun _ => (1:ℝ)) Finset.univ
        (fun i _ => h₁ (K i)))
  have lim : Tendsto (fun X : ℕ => (M:ℝ) * B / (Nat.primeCounting X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  have hnear : 0+(C:ℝ) < M*b := by simpa using hlt
  filter_upwards [(lim.add sum_lim).eventually (gt_mem_nhds hnear)] with X hx
  simp only [g, ← Finset.sum_div, ← add_div] at hx
  have hbound := count_cover C M B K (LiesBelowSupersingular E) hB X
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [← mul_div_assoc]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hx
  exact_mod_cast hbound

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_421848.main := by
  intro h₁ h₂ F _ _ E _ hne
  have hq := below_limit h₁ h₂ F E hne
  refine ⟨?_,hq⟩
  have ht := (hq.const_mul (Module.finrank ℚ F : ℝ)).div (ideal_limit h₁ F) (by norm_num)
  rw [mul_zero,zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun x => by positivity) ?_
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with X hx
  have hp : (0:ℝ) < Nat.primeCounting X := by exact_mod_cast hx
  simp only [Pi.div_apply]
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hp.ne']
  exact div_le_div_of_nonneg_right (by exact_mod_cast places_le F E X) (Nat.cast_nonneg _)

end OMA.R_mo_421848_R1
