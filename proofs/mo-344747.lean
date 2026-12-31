import OMAStatements.S_mo_344747
import Mathlib

-- Credit: @pankajarm

namespace X121w5
open Polynomial OMA.S_mo_344747

lemma maxl_iff_comap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (K : Ideal S) : K.IsMaximal ↔ (K.comap φ).IsMaximal := by
  refine ⟨fun h => Ideal.comap_isMaximal_of_surjective φ hφ, fun h => ?_⟩
  have := Ideal.IsMaximal.map_of_surjective_of_ker_le hφ (m := K.comap φ) (Ideal.comap_mono bot_le)
  rwa [Ideal.map_comap_of_surjective φ hφ] at this

lemma pa (f : ℤ[X]) (p : ℕ) (g : ℤ[X]) :
    primeAt f p g = (Ideal.span {C (p : ℤ), g}).map (AdjoinRoot.mk f) := by
  simp [primeAt, Ideal.map_span, Set.image_insert_eq]

lemma comap_mod (p : ℕ) (I : Ideal ℤ[X]) :
    (I.map (mapRingHom (Int.castRingHom (ZMod p)))).comap
      (mapRingHom (Int.castRingHom (ZMod p))) = I ⊔ Ideal.span {C (p : ℤ)} := by
  rw [Ideal.comap_map_of_surjective _ (map_surjective _ ZMod.intCast_surjective),
    ← RingHom.ker_eq_comap_bot, ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span,
    Set.image_singleton]

lemma comap_primeAt' (f : ℤ[X]) (p : ℕ) (g : ℤ[X]) :
    (primeAt f p g).comap (AdjoinRoot.mk f) =
      (Ideal.span {f.map (Int.castRingHom (ZMod p)), g.map (Int.castRingHom (ZMod p))}).comap
      (mapRingHom (Int.castRingHom (ZMod p))) := by
  have : Ideal.span {f.map (Int.castRingHom (ZMod p)), g.map (Int.castRingHom (ZMod p))} =
      (Ideal.span {f, g}).map (mapRingHom (Int.castRingHom (ZMod p))) := by
    simp [Ideal.map_span, Set.image_insert_eq]
  have h0 : (⊥ : Ideal (Order f)).comap (AdjoinRoot.mk f) = Ideal.span {f} := Ideal.mk_ker
  rw [this, comap_mod, pa, Ideal.comap_map_of_surjective _ AdjoinRoot.mk_surjective, h0]
  simp only [Ideal.span_insert]
  ac_rfl

lemma part4 (f : ℤ[X]) (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    ((primeAt f p g).IsMaximal ↔ Irreducible (GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
          (g.map (Int.castRingHom (ZMod p))))) ∧
        (∀ h : ℤ[X], AdjoinRoot.mk f h ∈ primeAt f p g ↔
          GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p))) ∣
            h.map (Int.castRingHom (ZMod p))) := by
  have hs := _root_.span_gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p)))
  refine ⟨?_, fun h => by
    rw [← Ideal.mem_comap, comap_primeAt', Ideal.mem_comap, ← hs, Ideal.mem_span_singleton]; rfl⟩
  rw [maxl_iff_comap _ AdjoinRoot.mk_surjective, comap_primeAt', ← hs,
    ← maxl_iff_comap _ (map_surjective _ ZMod.intCast_surjective)]
  refine ⟨fun hm => ?_, PrincipalIdealRing.isMaximal_of_irreducible⟩
  have h0 := Ring.ne_bot_of_isMaximal_of_not_isField hm (not_isField (ZMod p))
  rw [Ne, Ideal.span_singleton_eq_bot] at h0
  exact ((Ideal.span_singleton_prime h0).mp hm.isPrime).irreducible

lemma red (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (k : ℕ) (x : Order f) :
    ∃ v : Fin f.natDegree → Fin (p ^ k),
      x - residue f hf (p ^ k) v ∈ Ideal.span {(p : Order f) ^ k} := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp k).ne'⟩
  let B : Module.Basis (Fin f.natDegree) ℤ (Order f) := (AdjoinRoot.powerBasis' hf).basis
  refine ⟨fun i => ⟨(B.repr x i : ZMod (p ^ k)).val, ZMod.val_lt _⟩, ?_⟩
  nth_rw 1 [← B.sum_repr x]
  unfold residue
  rw [← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i _ => ?_
  show B.repr x i • B i - ((B.repr x i : ZMod (p ^ k)).val : ℤ) • B i ∈ _
  rw [← sub_smul, ZMod.val_intCast, Int.emod_def, sub_sub_cancel, mul_smul, zsmul_eq_mul]
  push_cast
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

lemma core (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (g : ℤ[X]) (e : ℕ) (Q : Ideal (Order f))
    (h1 : (p : Order f) ^ e ∈ Q) (h2 : (AdjoinRoot.mk f g) ^ e ∈ Q) :
    ∃ S : Finset (Fin f.natDegree → Fin (p ^ e)),
      (∀ v, v ∈ S ↔ residue f hf (p ^ e) v ∈ Q) ∧ Q = generated f hf p g e S := by
  classical
  refine ⟨Finset.univ.filter (fun v => residue f hf (p ^ e) v ∈ Q), fun v => by simp,
    le_antisymm (fun x hx => ?_) ?_⟩
  · obtain ⟨v, hv⟩ := red f hf p hp e x
    have hr : residue f hf (p ^ e) v ∈ Q :=
      (Q.sub_mem_iff_right hx).mp ((Ideal.span_singleton_le_iff_mem _).mpr h1 hv)
    rw [← sub_add_cancel x (residue f hf (p ^ e) v)]
    exact add_mem (Ideal.span_mono (by simp) hv) (Ideal.subset_span (Or.inr ⟨v, by simpa, rfl⟩))
  · rw [generated, Ideal.span_le]
    rintro x ((rfl | rfl) | ⟨v, hv, rfl⟩)
    exacts [h1, h2, by simpa using hv]

lemma nilp {R : Type*} [CommRing R] [Finite R] (x : R) (m : ℕ) (hm : x ^ m = 0) :
    x ^ (Nat.card R) = 0 := by
  have key : ∀ a b : ℕ, a < b → x ^ a = x ^ b → a ≤ Nat.card R → x ^ Nat.card R = 0 := by
    intro a b hab heq ha
    have h1 : IsUnit (1 - x ^ (b - a)) :=
      (IsNilpotent.pow_of_pos ⟨m, hm⟩ (by omega)).isUnit_one_sub
    refine pow_eq_zero_of_le ha (h1.mul_left_eq_zero.mp ?_)
    rw [mul_one_sub, ← pow_add, Nat.add_sub_cancel' hab.le, heq, sub_self]
  have := Fintype.ofFinite R
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Nat.card R + 1) => x ^ (i : ℕ)) (by simp [Nat.card_eq_fintype_card])
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key _ _ h he (by omega)
  · exact key _ _ h he.symm (by omega)

lemma part2 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) (g : ℤ[X])
    (hM : (primeAt f p g).IsMaximal) (Q : Ideal (Order f)) :
    (Q.IsPrimary ∧ Q.radical = primeAt f p g) ↔
        ∃ e : ℕ, 0 < e ∧ ∃ S : Finset (Fin f.natDegree → Fin (p^e)),
          (∀ v ∈ S, residue f hf (p^e) v ∈ primeAt f p g) ∧ Q = generated f hf p g e S := by
  have hpM : (p : Order f) ∈ primeAt f p g := Ideal.subset_span (Or.inl rfl)
  have hgM : AdjoinRoot.mk f g ∈ primeAt f p g := Ideal.subset_span (Or.inr rfl)
  constructor
  · rintro ⟨hQ, hrad⟩
    rw [← hrad] at hpM hgM
    obtain ⟨n1, hn1⟩ := hpM
    obtain ⟨n2, hn2⟩ := hgM
    obtain ⟨S, hS, h⟩ := core f hf p hp.pos g (n1 + n2 + 1) Q
      (Q.pow_mem_of_pow_mem hn1 (by omega)) (Q.pow_mem_of_pow_mem hn2 (by omega))
    exact ⟨_, Nat.succ_pos _, S, fun v hv => hrad ▸ Ideal.le_radical ((hS v).mp hv), h⟩
  · rintro ⟨e, he, S, hS, rfl⟩
    have hrad : (generated f hf p g e S).radical = primeAt f p g := by
      refine le_antisymm (hM.isPrime.radical_le_iff.mpr ?_) (Ideal.span_le.mpr ?_)
      · rw [generated, Ideal.span_le]
        rintro x ((rfl | rfl) | ⟨v, hv, rfl⟩)
        exacts [Ideal.pow_mem_of_mem _ hpM _ he, Ideal.pow_mem_of_mem _ hgM _ he, hS v hv]
      · rintro x (rfl | rfl) <;> exact ⟨e, Ideal.subset_span (Or.inl (by simp))⟩
    exact ⟨Ideal.isPrimary_of_isMaximal_radical (hrad ▸ hM), hrad⟩

lemma finQ (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (n : ℕ) (Q : Ideal (Order f))
    (h : (p : Order f) ^ n ∈ Q) : Finite (Order f ⧸ Q) := by
  refine Finite.of_surjective (fun v : Fin f.natDegree → Fin (p ^ n) =>
    Ideal.Quotient.mk Q (residue f hf (p ^ n) v)) fun y => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨v, hv⟩ := red f hf p hp n x
  exact ⟨v, (Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h hv)).symm⟩

lemma part5 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) (g : ℤ[X])
    (Q : Ideal (Order f)) (hQ : Q.IsPrimary) (hrad : Q.radical = primeAt f p g) :
          0 < Nat.card (Order f ⧸ Q) ∧ ∃ S : Finset (Fin f.natDegree → Fin (p^(Nat.card (Order f ⧸ Q)))),
            (∀ v, v ∈ S ↔ residue f hf (p^(Nat.card (Order f ⧸ Q))) v ∈ Q) ∧
              Q = generated f hf p g (Nat.card (Order f ⧸ Q)) S := by
  have hpM : (p : Order f) ∈ Q.radical := hrad ▸ Ideal.subset_span (Or.inl rfl)
  have hgM : AdjoinRoot.mk f g ∈ Q.radical := hrad ▸ Ideal.subset_span (Or.inr rfl)
  obtain ⟨n1, hn1⟩ := id hpM
  have := finQ f hf p hp.pos n1 Q hn1
  have : Nontrivial (Order f ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  have key : ∀ x ∈ Q.radical, x ^ Nat.card (Order f ⧸ Q) ∈ Q := by
    rintro x ⟨n, hn⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    apply nilp _ n
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn
  exact ⟨Nat.card_pos, core f hf p hp.pos g _ Q (key _ hpM) (key _ hgM)⟩

lemma part3 {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (Q : Ideal R) (a : R) (hQ : Q.IsPrimary) (hrad : Q.radical = Ideal.span {a}) :
    ∃ n : ℕ, 0 < n ∧ Q = (Ideal.span {a}) ^ n := by
  classical
  by_cases h0 : Q = ⊥
  · exact ⟨1, one_pos, by rw [pow_one, ← hrad, h0, Ideal.radical_bot_of_isReduced]⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Set.singleton_zero, Ideal.span_zero] at hrad
    exact h0 (eq_bot_iff.mpr (hrad ▸ Ideal.le_radical))
  have ha : Prime a := (Ideal.span_singleton_prime ha0).mp (hrad ▸ Ideal.isPrime_radical hQ)
  obtain ⟨x, hxQ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hex : ∃ n, ∃ j, a ^ n * j ∈ Q ∧ ¬ a ∣ j := by
    obtain ⟨n, j, hj, rfl⟩ := WfDvdMonoid.max_power_factor hx0 ha.irreducible
    exact ⟨n, j, hxQ, hj⟩
  obtain ⟨j, hjQ, hj⟩ := Nat.find_spec hex
  have hj' : j ∉ Q.radical := by rwa [hrad, Ideal.mem_span_singleton]
  refine ⟨Nat.find hex, Nat.pos_of_ne_zero fun h => hj' (Ideal.le_radical (by simpa [h] using hjQ)), ?_⟩
  rw [Ideal.span_singleton_pow]
  refine le_antisymm (fun y hy => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr
    (((Ideal.isPrimary_iff.mp hQ).2 hjQ).resolve_right hj'))
  rw [Ideal.mem_span_singleton]
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨m, k, hk, rfl⟩ := WfDvdMonoid.max_power_factor hy0 ha.irreducible
  exact (pow_dvd_pow a (Nat.find_min' hex ⟨k, hy, hk⟩)).mul_right k

lemma classify (f : ℤ[X]) (hf : f.Monic) [IsDomain (Order f)] (P : Ideal (Order f))
    [P.IsPrime] (h0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], (primeAt f p g).IsMaximal ∧ P = primeAt f p g := by
  have : Module.Finite ℤ (Order f) := hf.finite_adjoinRoot
  have : Algebra.IsIntegral ℤ (Order f) := .of_finite ℤ _
  have hP0 : P.comap (algebraMap ℤ (Order f)) ≠ ⊥ := fun h => h0 (Ideal.eq_bot_of_comap_eq_bot h)
  obtain h | ⟨p, hp, h⟩ := Ideal.isPrime_int_iff.mp
    (inferInstance : (P.comap (algebraMap ℤ (Order f))).IsPrime)
  · exact absurd h hP0
  have : Fact p.Prime := ⟨hp⟩
  have hPm : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) P
    (IsPrime.to_maximal_ideal hP0)
  have hpP : (p : Order f) ∈ P := by
    have : (p : ℤ) ∈ P.comap (algebraMap ℤ (Order f)) := h ▸ Ideal.mem_span_singleton_self _
    simpa using this
  obtain ⟨g, hg⟩ := map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
    (Submodule.IsPrincipal.generator
      ((P.comap (AdjoinRoot.mk f)).map (mapRingHom (Int.castRingHom (ZMod p)))))
  have h1 : P.comap (AdjoinRoot.mk f) = Ideal.span {C (p : ℤ), g} := by
    rw [Ideal.span_insert, sup_comm, ← comap_mod, Ideal.map_span, Set.image_singleton,
      coe_mapRingHom, hg, Ideal.span_singleton_generator, comap_mod, eq_comm, sup_eq_left,
      Ideal.span_singleton_le_iff_mem]
    simpa using hpP
  have h2 : P = primeAt f p g := by
    rw [pa, ← h1, Ideal.map_comap_of_surjective _ AdjoinRoot.mk_surjective]
  exact ⟨p, hp, g, h2 ▸ hPm, h2⟩

end X121w5

theorem OMA.solution : type_of% @OMA.S_mo_344747.main := by
  intro f hf hirr
  have : IsDomain (OMA.S_mo_344747.Order f) := AdjoinRoot.isDomain_of_prime hirr.prime
  refine ⟨fun Q => ⟨fun hQ => or_iff_not_imp_left.mpr fun h0 => ?_, ?_⟩, X121w5.part2 f hf,
    X121w5.part3, fun p _ => X121w5.part4 f p, fun p hp g _ => X121w5.part5 f hf p hp g⟩
  · have := Ideal.isPrime_radical hQ
    obtain ⟨p, hp, g, hM, hr⟩ := X121w5.classify f hf Q.radical
      fun h => h0 (eq_bot_iff.mpr (h ▸ Ideal.le_radical))
    exact ⟨p, hp, g, hM, (X121w5.part2 f hf p hp g hM Q).mp ⟨hQ, hr⟩⟩
  · rintro (rfl | ⟨p, hp, g, hM, h⟩)
    exacts [Ideal.isPrime_bot.isPrimary, ((X121w5.part2 f hf p hp g hM Q).mpr h).1]
