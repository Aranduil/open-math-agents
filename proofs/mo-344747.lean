import OMAStatements.S_mo_344747
import Mathlib

-- Credit: @pankajarm

open Polynomial

namespace X121w5
open OMA.S_mo_344747

lemma maxl_iff_comap {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : Function.Surjective φ) (K : Ideal S) : K.IsMaximal ↔ (K.comap φ).IsMaximal := by
  constructor
  · intro h; exact Ideal.comap_isMaximal_of_surjective φ hφ
  · intro h
    have := Ideal.IsMaximal.map_of_surjective_of_ker_le hφ (m := K.comap φ)
      (fun x hx => by simp [RingHom.mem_ker.mp hx])
    rwa [Ideal.map_comap_of_surjective φ hφ] at this

lemma comap_primeAt (f : ℤ[X]) (p : ℕ) (g : ℤ[X]) :
    (primeAt f p g).comap (AdjoinRoot.mk f) = Ideal.span {C (p : ℤ), g} ⊔ Ideal.span {f} := by
  have h1 : primeAt f p g = (Ideal.span {C (p : ℤ), g}).map (AdjoinRoot.mk f) := by
    rw [Ideal.map_span]; unfold primeAt
    congr 1
    simp [Set.image_insert_eq]
  rw [h1, Ideal.comap_map_of_surjective _ AdjoinRoot.mk_surjective]
  congr 1
  ext x; simp [Ideal.mem_span_singleton, AdjoinRoot.mk_eq_zero]

lemma comap_mod (p : ℕ) (I : Ideal ℤ[X]) :
    ((I.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))).comap
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) = I ⊔ Ideal.span {C (p : ℤ)} := by
  rw [Ideal.comap_map_of_surjective _ (Polynomial.map_surjective _ (ZMod.intCast_surjective))]
  congr 1
  have := Polynomial.ker_mapRingHom (Int.castRingHom (ZMod p))
  rw [← RingHom.ker_eq_comap_bot, this, ZMod.ker_intCastRingHom, Ideal.map_span]
  simp

lemma comap_primeAt' (f : ℤ[X]) (p : ℕ) (g : ℤ[X]) :
    (primeAt f p g).comap (AdjoinRoot.mk f) =
      (Ideal.span {f.map (Int.castRingHom (ZMod p)), g.map (Int.castRingHom (ZMod p))}).comap
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
  have : Ideal.span {f.map (Int.castRingHom (ZMod p)), g.map (Int.castRingHom (ZMod p))} =
      (Ideal.span {f, g}).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := by
    rw [Ideal.map_span]; simp [Set.image_insert_eq]
  rw [this, comap_mod, comap_primeAt]
  apply le_antisymm
  · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro x hx
      rcases hx with rfl | rfl
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · intro x hx; rcases hx with rfl
      exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
  · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · intro x hx
      rcases hx with rfl | rfl
      · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
      · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
    · intro x hx; rcases hx with rfl
      exact Ideal.mem_sup_left (Ideal.subset_span (by simp))

lemma part4 (f : ℤ[X]) (p : ℕ) [Fact p.Prime] (g : ℤ[X]) :
    ((primeAt f p g).IsMaximal ↔ Irreducible (GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
          (g.map (Int.castRingHom (ZMod p))))) ∧
        (∀ h : ℤ[X], AdjoinRoot.mk f h ∈ primeAt f p g ↔
          GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p))) ∣
            h.map (Int.castRingHom (ZMod p))) := by
  have hs := _root_.span_gcd (f.map (Int.castRingHom (ZMod p))) (g.map (Int.castRingHom (ZMod p)))
  constructor
  · rw [maxl_iff_comap _ AdjoinRoot.mk_surjective, comap_primeAt', ← hs,
      ← maxl_iff_comap _ (Polynomial.map_surjective _ (ZMod.intCast_surjective))]
    by_cases h0 : GCDMonoid.gcd (f.map (Int.castRingHom (ZMod p)))
        (g.map (Int.castRingHom (ZMod p))) = 0
    · rw [h0]
      simp only [not_irreducible_zero, iff_false, Set.singleton_zero, Ideal.span_zero]
      intro hm; exact (Ideal.bot_lt_of_maximal _ (Polynomial.not_isField (ZMod p))).ne rfl
    · exact (Ideal.irreducible_iff_isMaximal_span_singleton h0).symm
  · intro h
    rw [← Ideal.mem_comap, comap_primeAt', Ideal.mem_comap, ← hs, Ideal.mem_span_singleton]
    rfl


lemma red (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (k : ℕ) (x : Order f) :
    ∃ v : Fin f.natDegree → Fin (p ^ k),
      x - residue f hf (p ^ k) v ∈ Ideal.span {(p : Order f) ^ k} := by
  let B : Module.Basis (Fin f.natDegree) ℤ (Order f) := (AdjoinRoot.powerBasis' hf).basis
  have hB : ∀ v : Fin f.natDegree → Fin (p ^ k), residue f hf (p ^ k) v = ∑ i, (((v i).val : ℕ) : ℤ) • B i :=
    fun v => rfl
  have hm : (0 : ℤ) < (p : ℤ) ^ k := by positivity
  let v : Fin f.natDegree → Fin (p ^ k) := fun i =>
    ⟨(B.repr x i % ((p : ℤ) ^ k)).toNat, by
      have h1 := Int.emod_lt_of_pos (B.repr x i) hm
      have h2 := Int.emod_nonneg (B.repr x i) hm.ne'
      have h3 : ((p ^ k : ℕ) : ℤ) = (p : ℤ) ^ k := by push_cast; ring
      omega⟩
  refine ⟨v, ?_⟩
  have hv : ∀ i, (((v i).val : ℕ) : ℤ) = B.repr x i % ((p : ℤ) ^ k) := by
    intro i
    simp only [v]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  rw [Ideal.mem_span_singleton]
  refine ⟨∑ i, (B.repr x i / ((p : ℤ) ^ k)) • B i, ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [hB, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hv, ← sub_smul]
  have : B.repr x i - B.repr x i % (p : ℤ) ^ k = (p : ℤ) ^ k * (B.repr x i / (p : ℤ) ^ k) := by
    have := Int.mul_ediv_add_emod (B.repr x i) ((p : ℤ) ^ k); linarith
  rw [this, mul_smul, zsmul_eq_mul]
  push_cast; ring


open Classical in
lemma core (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (g : ℤ[X]) (e : ℕ) (Q : Ideal (Order f))
    (h1 : (p : Order f) ^ e ∈ Q) (h2 : (AdjoinRoot.mk f g) ^ e ∈ Q) :
    Q = generated f hf p g e (Finset.univ.filter (fun v => residue f hf (p ^ e) v ∈ Q)) := by
  have hpe : (p : Order f) ^ e ∈ generated f hf p g e
      (Finset.univ.filter (fun v => residue f hf (p ^ e) v ∈ Q)) :=
    Ideal.subset_span (Or.inl (by simp))
  apply le_antisymm
  · intro x hx
    obtain ⟨v, hv⟩ := red f hf p hp e x
    have hsub : Ideal.span {(p : Order f) ^ e} ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr h1
    have hr : residue f hf (p ^ e) v ∈ Q := by
      have := Q.sub_mem hx (hsub hv); simpa using this
    have hsub2 : Ideal.span {(p : Order f) ^ e} ≤ generated f hf p g e
        (Finset.univ.filter (fun v => residue f hf (p ^ e) v ∈ Q)) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hpe
    have hr2 : residue f hf (p ^ e) v ∈ generated f hf p g e
        (Finset.univ.filter (fun v => residue f hf (p ^ e) v ∈ Q)) :=
      Ideal.subset_span (Or.inr ⟨v, by simp [hr], rfl⟩)
    have := Ideal.add_mem _ (hsub2 hv) hr2
    simpa using this
  · unfold generated
    rw [Ideal.span_le]
    rintro x (hx | ⟨v, hv, rfl⟩)
    · rcases hx with rfl | rfl
      · exact h1
      · exact h2
    · simpa using hv


lemma nilp {R : Type*} [CommRing R] [Finite R] (x : R) (m : ℕ) (hm : x ^ m = 0) :
    x ^ (Nat.card R) = 0 := by
  classical
  have := Fintype.ofFinite R
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Nat.card R + 1) => x ^ (i : ℕ)) (by simp [Nat.card_eq_fintype_card])
  have key : ∀ a b : ℕ, a < b → x ^ a = x ^ b → a ≤ Nat.card R → x ^ Nat.card R = 0 := by
    intro a b hab heq ha
    have h1 : ∀ t : ℕ, x ^ a = x ^ a * (x ^ (b - a)) ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ, ← mul_assoc, ← ih, ← pow_add, Nat.add_sub_cancel' hab.le, heq]
    have h2 : (x ^ (b - a)) ^ m = 0 := by
      rw [← pow_mul]
      exact pow_eq_zero_of_le (by nlinarith [Nat.sub_pos_of_lt hab]) hm
    have h3 : x ^ a = 0 := by rw [h1 m, h2, mul_zero]
    exact pow_eq_zero_of_le ha h3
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
    classical
    refine ⟨n1 + n2 + 1, by omega, _, ?_, core f hf p hp.pos g _ Q
      (Q.pow_mem_of_pow_mem hn1 (by omega)) (Q.pow_mem_of_pow_mem hn2 (by omega))⟩
    intro v hv
    rw [← hrad]
    exact Ideal.le_radical (Finset.mem_filter.mp hv).2
  · rintro ⟨e, he, S, hS, rfl⟩
    have hle : generated f hf p g e S ≤ primeAt f p g := by
      unfold generated
      rw [Ideal.span_le]
      rintro x (hx | ⟨v, hv, rfl⟩)
      · rcases hx with rfl | rfl
        · exact Ideal.pow_mem_of_mem _ hpM _ he
        · exact Ideal.pow_mem_of_mem _ hgM _ he
      · exact hS v hv
    have hrad : (generated f hf p g e S).radical = primeAt f p g := by
      apply le_antisymm
      · calc _ ≤ (primeAt f p g).radical := Ideal.radical_mono hle
          _ = _ := hM.isPrime.radical
      · unfold primeAt
        rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · exact ⟨e, Ideal.subset_span (Or.inl (by simp))⟩
        · exact ⟨e, Ideal.subset_span (Or.inl (by simp))⟩
    exact ⟨Ideal.isPrimary_of_isMaximal_radical (hrad ▸ hM), hrad⟩

lemma finQ (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : 0 < p) (n : ℕ) (Q : Ideal (Order f))
    (h : (p : Order f) ^ n ∈ Q) : Finite (Order f ⧸ Q) := by
  refine Finite.of_surjective (fun v : Fin f.natDegree → Fin (p ^ n) =>
    Ideal.Quotient.mk Q (residue f hf (p ^ n) v)) ?_
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨v, hv⟩ := red f hf p hp n x
  refine ⟨v, ?_⟩
  simp only
  rw [Ideal.Quotient.eq]
  have hsub : Ideal.span {(p : Order f) ^ n} ≤ Q := (Ideal.span_singleton_le_iff_mem _).mpr h
  have := Q.neg_mem (hsub hv)
  simpa using this

lemma part5 (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) (g : ℤ[X])
    (Q : Ideal (Order f)) (hQ : Q.IsPrimary) (hrad : Q.radical = primeAt f p g) :
          0 < Nat.card (Order f ⧸ Q) ∧ ∃ S : Finset (Fin f.natDegree → Fin (p^(Nat.card (Order f ⧸ Q)))),
            (∀ v, v ∈ S ↔ residue f hf (p^(Nat.card (Order f ⧸ Q))) v ∈ Q) ∧
              Q = generated f hf p g (Nat.card (Order f ⧸ Q)) S := by
  have hpM : (p : Order f) ∈ Q.radical := hrad ▸ Ideal.subset_span (Or.inl rfl)
  have hgM : AdjoinRoot.mk f g ∈ Q.radical := hrad ▸ Ideal.subset_span (Or.inr rfl)
  obtain ⟨n1, hn1⟩ := hpM
  obtain ⟨n2, hn2⟩ := hgM
  have := finQ f hf p hp.pos n1 Q hn1
  have : Nontrivial (Order f ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  have hN : 0 < Nat.card (Order f ⧸ Q) := Nat.card_pos
  have e1 : (p : Order f) ^ Nat.card (Order f ⧸ Q) ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    apply nilp _ n1
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn1
  have e2 : (AdjoinRoot.mk f g) ^ Nat.card (Order f ⧸ Q) ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    apply nilp _ n2
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn2
  classical
  exact ⟨hN, _, fun v => by simp, core f hf p hp.pos g _ Q e1 e2⟩


lemma part3 {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (Q : Ideal R) (a : R) (hQ : Q.IsPrimary) (hrad : Q.radical = Ideal.span {a}) :
    ∃ n : ℕ, 0 < n ∧ Q = (Ideal.span {a}) ^ n := by
  classical
  by_cases h0 : Q = ⊥
  · subst h0
    refine ⟨1, one_pos, ?_⟩
    rw [pow_one, ← hrad, Ideal.radical_bot_of_isReduced]
  have hI : Ideal.span {a} ≠ ⊤ := by
    rw [← hrad]; exact fun h => hQ.ne_top (Ideal.radical_eq_top.mp h)
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {a}) hI
  have hex : ∃ m, ¬ Q ≤ Ideal.span {a} ^ m := by
    by_contra hc
    push Not at hc
    apply h0
    rw [eq_bot_iff, ← hK]
    exact le_iInf hc
  set m := Nat.find hex with hm
  have hm1 : ¬ Q ≤ Ideal.span {a} ^ m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h; rw [h, pow_zero, Ideal.one_eq_top] at hm1; exact hm1 le_top
  have hm2 : m ≠ 1 := by
    intro h; rw [h, pow_one, ← hrad] at hm1; exact hm1 Ideal.le_radical
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hle : Q ≤ Ideal.span {a} ^ n := by
    by_contra hc
    have := Nat.find_min' hex hc
    omega
  refine ⟨n, by omega, le_antisymm hle ?_⟩
  rw [hn] at hm1
  obtain ⟨q, hq, hq'⟩ := Set.not_subset.mp hm1
  have hq2 := hle hq
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hq2
  obtain ⟨j, rfl⟩ := hq2
  have hj : j ∉ Q.radical := by
    rw [hrad, Ideal.mem_span_singleton']
    rintro ⟨c, rfl⟩
    apply hq'
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton'.mpr ⟨c, by ring⟩
  rcases (Ideal.isPrimary_iff.mp hQ).2 (by rwa [mul_comm] at hq) with h | h
  · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]; exact h
  · exact absurd h hj


lemma classify (f : ℤ[X]) (hf : f.Monic) (hirr : Irreducible f) (P : Ideal (Order f))
    [hP : P.IsPrime] (h0 : P ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ ∃ g : ℤ[X], (primeAt f p g).IsMaximal ∧ P = primeAt f p g := by
  have : IsDomain (Order f) := AdjoinRoot.isDomain_of_prime hirr.prime
  have : Module.Finite ℤ (Order f) := hf.finite_adjoinRoot
  have : Algebra.IsIntegral ℤ (Order f) := Algebra.IsIntegral.of_finite ℤ _
  set P0 := P.comap (algebraMap ℤ (Order f))
  have hP0 : P0 ≠ ⊥ := fun h => h0 (Ideal.eq_bot_of_comap_eq_bot h)
  have hP0m : P0.IsMaximal := IsPrime.to_maximal_ideal hP0
  have hPm : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hP0m
  set q := Submodule.IsPrincipal.generator P0
  have hq : P0 = Ideal.span {q} := (Ideal.span_singleton_generator P0).symm
  have hq0 : q ≠ 0 := by
    intro h; apply hP0; rw [hq, h, Set.singleton_zero, Ideal.span_zero]
  have hqp : Prime q := (Ideal.span_singleton_prime hq0).mp (hq ▸ hP0m.isPrime)
  refine ⟨q.natAbs, Int.prime_iff_natAbs_prime.mp hqp, ?_⟩
  have hpP : ((q.natAbs : ℕ) : Order f) ∈ P := by
    have : ((q.natAbs : ℕ) : ℤ) ∈ P0 := by
      rw [hq, Ideal.mem_span_singleton]; exact Int.dvd_natAbs.mpr dvd_rfl
    have h2 : algebraMap ℤ (Order f) ((q.natAbs : ℕ) : ℤ) ∈ P := this
    rwa [map_natCast] at h2
  set p := q.natAbs
  have : Fact p.Prime := ⟨Int.prime_iff_natAbs_prime.mp hqp⟩
  set φ := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hφ : Function.Surjective φ := Polynomial.map_surjective _ ZMod.intCast_surjective
  set P' := P.comap (AdjoinRoot.mk f)
  set J := P'.map φ
  set d := Submodule.IsPrincipal.generator J
  obtain ⟨g, hg⟩ := hφ d
  have hJ : J = Ideal.span {d} := (Ideal.span_singleton_generator J).symm
  have hfP' : f ∈ P' := by simp [P', AdjoinRoot.mk_self]
  have hCp : C (p : ℤ) ∈ P' := by
    simp only [P', Ideal.mem_comap]; simpa using hpP
  have hJ2 : Ideal.span {f.map (Int.castRingHom (ZMod p)), g.map (Int.castRingHom (ZMod p))} = J := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_map_of_mem φ hfP'
      · change φ g ∈ J; rw [hg, hJ]; exact Ideal.mem_span_singleton_self d
    · rw [hJ, Ideal.span_le, Set.singleton_subset_iff, ← hg]
      exact Ideal.subset_span (Or.inr rfl)
  have hc : (primeAt f p g).comap (AdjoinRoot.mk f) = P' := by
    rw [comap_primeAt', hJ2, comap_mod]
    exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hCp)
  have heq : primeAt f p g = P :=
    Ideal.comap_injective_of_surjective _ AdjoinRoot.mk_surjective hc
  exact ⟨g, heq ▸ hPm, heq.symm⟩

end X121w5

theorem OMA.solution : type_of% @OMA.S_mo_344747.main := by
  intro f hf hirr
  have : IsDomain (OMA.S_mo_344747.Order f) := AdjoinRoot.isDomain_of_prime hirr.prime
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    constructor
    · intro hQ
      by_cases h0 : Q = ⊥
      · exact Or.inl h0
      right
      have : Q.radical.IsPrime := Ideal.isPrime_radical hQ
      obtain ⟨p, hp, g, hM, hr⟩ := X121w5.classify f hf hirr Q.radical
        (fun h => h0 (eq_bot_iff.mpr (h ▸ Ideal.le_radical)))
      exact ⟨p, hp, g, hM, (X121w5.part2 f hf p hp g hM Q).mp ⟨hQ, hr⟩⟩
    · rintro (rfl | ⟨p, hp, g, hM, h⟩)
      · exact Ideal.isPrime_bot.isPrimary
      · exact ((X121w5.part2 f hf p hp g hM Q).mpr h).1
  · intro p hp g hM Q
    exact X121w5.part2 f hf p hp g hM Q
  · intro Q a hQ hr
    exact X121w5.part3 Q a hQ hr
  · intro p _ g
    exact X121w5.part4 f p g
  · intro p hp g _ Q hQ hr
    exact X121w5.part5 f hf p hp g Q hQ hr
