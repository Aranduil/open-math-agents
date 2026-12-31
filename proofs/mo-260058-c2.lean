import OMAStatements.S_mo_260058_c2

open OMA.S_mo_260058_c2

theorem dim_int {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  have sm : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
    intro a b h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (show a.asIdeal < b.asIdeal from h)
  refine le_antisymm (Order.krullDim_le_of_strictMono _ sm) ?_
  obtain ⟨Q, -, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) (⊥ : Ideal R) ⊥
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 inj])
  have h := Order.coheight_eq_of_strictMono _ sm (fun a b hab => by
    obtain ⟨T, hT, hTp, hT'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) b.asIdeal
      a.asIdeal (le_of_lt hab)
    refine ⟨⟨T, hTp⟩, lt_of_le_of_ne hT ?_, PrimeSpectrum.ext hT'⟩
    intro e
    have e' : a.asIdeal = T := congrArg PrimeSpectrum.asIdeal e
    rw [← e'] at hT'
    exact hab.ne (PrimeSpectrum.ext hT')) ⟨Q, hQ⟩
  have e : PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQ⟩ = ⊥ := PrimeSpectrum.ext hQ'
  rw [e] at h
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  rw [← Order.coheight_bot_eq_krullDim, ← h]
  exact Order.coheight_le_krullDim _

theorem noeth (K A : Type) [Field K] [CommRing A] [Nontrivial A] [Algebra K A]
    [Algebra.FiniteType K A] : ∃ (s : ℕ) (g : MvPolynomial (Fin s) K →ₐ[K] A),
      Function.Injective g ∧ g.IsIntegral ∧ ringKrullDim A = (s : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg K A
  refine ⟨s, g, hg, hi, ?_⟩
  let : Algebra (MvPolynomial (Fin s) K) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) A := ⟨hi⟩
  rw [dim_int (R := MvPolynomial (Fin s) K) (S := A) hg,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem prime_over {R S : Type} [CommRing R] [IsDomain R] [CommRing S] (g : R →+* S)
    (hg : Function.Injective g) : ∃ P : Ideal S, P.IsPrime ∧
      Function.Injective ((Ideal.Quotient.mk P).comp g) := by
  obtain ⟨P, hP, h⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hg ⊥
    (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  refine ⟨P, hP, ?_⟩
  rw [RingHom.injective_iff_ker_eq_bot, ← h, RingHom.ker_eq_comap_bot, ← Ideal.comap_comap,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

theorem dim_upper (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (N : ℕ) (h : ∀ P : Ideal A, P.IsPrime → Algebra.trdeg K (A ⧸ P) ≤ N) :
    ringKrullDim A ≤ (N : WithBot ℕ∞) := by
  cases subsingleton_or_nontrivial A
  · rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  obtain ⟨s, g, hg, -, hd⟩ := noeth K A
  obtain ⟨P, hP, hi⟩ := prime_over g.toRingHom hg
  have h1 := trdeg_le_of_injective ((Ideal.Quotient.mkₐ K P).comp g) hi
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  have h2 := h1.trans (h P hP)
  rw [hd]
  have h3 : s ≤ N := by simpa using h2
  exact_mod_cast h3

theorem dim_lower (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {ι : Type} [Fintype ι] (g : MvPolynomial ι K →ₐ[K] A) (hg : Function.Injective g) :
    ((Fintype.card ι : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨P, hP, hi⟩ := prime_over g.toRingHom hg
  have h1 := trdeg_le_of_injective ((Ideal.Quotient.mkₐ K P).comp g) hi
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  obtain ⟨s, f, hf, hfi, hd⟩ := noeth K (A ⧸ P)
  refine le_trans ?_ (ringKrullDim_quotient_le P)
  rw [hd]
  let : Algebra (MvPolynomial (Fin s) K) (A ⧸ P) := f.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin s) K) (A ⧸ P) :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.IsIntegral (MvPolynomial (Fin s) K) (A ⧸ P) := ⟨hfi⟩
  have : FaithfulSMul (MvPolynomial (Fin s) K) (A ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hf
  have h2 := trdeg_add_eq K (MvPolynomial (Fin s) K) (A := A ⧸ P)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin s) K) (A := A ⧸ P), add_zero, MvPolynomial.trdeg_of_isDomain] at h2
  rw [← h2] at h1
  have h3 : Fintype.card ι ≤ s := by simpa using h1
  exact_mod_cast h3

theorem graph {L : Type} [Field L] {n : ℕ} (W : Submodule L (Fin n → L)) :
    ∃ (J : Finset (Fin n)) (M : Fin n → Fin n → L),
      (∀ j ∈ J, (fun i => if i ∈ J then (if i = j then 1 else 0) else M i j) ∈ W) ∧
      ∀ w ∈ W, ∀ i, i ∉ J → w i = ∑ j ∈ J, M i j * w j := by
  classical
  let q : Fin n → (Fin n → L) ⧸ W := fun i => W.mkQ (Pi.single i 1)
  obtain ⟨b, -, -, hb, hli⟩ := exists_linearIndepOn_extension (K := L) (v := q)
    (s := ∅) (t := Set.univ) (by simp) (Set.empty_subset _)
  let b' : Finset (Fin n) := b.toFinset
  have hbb : (b' : Set (Fin n)) = b := by simp [b']
  have hc : ∀ j, ∃ c : Fin n → L, ∑ i ∈ b', c i • q i = q j := by
    intro j
    have := hb ⟨j, Set.mem_univ _, rfl⟩
    rw [← hbb] at this
    obtain ⟨f, hf⟩ := (Submodule.mem_span_image_finset_iff_exists_fun L).1 this
    refine ⟨fun i => if h : i ∈ b' then f ⟨i, h⟩ else 0, ?_⟩
    rw [← hf, ← Finset.sum_coe_sort b']
    exact Finset.sum_congr rfl fun i _ => by simp
  choose c hc using hc
  have mk : ∀ w : Fin n → L, W.mkQ w = ∑ i, w i • q i := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]; congr 1
    ext k; simp [Pi.single_apply]
  have hm : ∀ j ∈ b'ᶜ, (fun i => if i ∈ b'ᶜ then (if i = j then (1 : L) else 0) else -c j i) ∈ W := by
    intro j hj
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, mk,
      ← Finset.sum_add_sum_compl b']
    have e1 : ∑ i ∈ b', (if i ∈ b'ᶜ then (if i = j then (1 : L) else 0) else -c j i) • q i = - q j := by
      rw [← hc j, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (by simpa using hi), neg_smul]
    have e2 : ∑ i ∈ b'ᶜ, (if i ∈ b'ᶜ then (if i = j then (1 : L) else 0) else -c j i) • q i = q j := by
      rw [Finset.sum_eq_single j]
      · simp only [if_pos hj, if_true, one_smul]
      · intro i hi hij; rw [if_pos hi, if_neg hij, zero_smul]
      · intro h; exact absurd hj h
    rw [e1, e2, neg_add_cancel]
  refine ⟨b'ᶜ, fun i j => -c j i, hm, ?_⟩
  intro w hw i hi
  let w' : Fin n → L := w - ∑ j ∈ b'ᶜ, w j • (fun i => if i ∈ b'ᶜ then (if i = j then (1 : L) else 0) else -c j i)
  have hw' : w' ∈ W := W.sub_mem hw (W.sum_mem fun j hj => W.smul_mem _ (hm j hj))
  have h0 : ∀ i ∈ b'ᶜ, w' i = 0 := by
    intro i hi
    simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, if_pos hi, smul_eq_mul]
    simp [Finset.sum_ite_eq, Finset.mem_compl.1 hi]
  have h1 : ∑ i ∈ b', w' i • q i = 0 := by
    have h2 := mk w'
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hw',
      ← Finset.sum_add_sum_compl b', Finset.sum_eq_zero (s := b'ᶜ), add_zero] at h2
    · exact h2.symm
    · intro i hi; rw [h0 i hi, zero_smul]
  have h3 : w' i = 0 := by
    rw [← hbb] at hli
    exact linearIndepOn_finset_iff.1 hli _ h1 i (by simpa using hi)
  simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, if_neg hi, smul_eq_mul] at h3
  rw [sub_eq_zero.1 h3]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem allpow {L : Type} [Field L] {n : ℕ} (B : Matrix (Fin n) (Fin n) L) (u v : Fin n → L)
    (h : ∀ k < n, u ⬝ᵥ (B ^ k).mulVec v = 0) (k : ℕ) : u ⬝ᵥ (B ^ k).mulVec v = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [dotProduct]
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range' (n := n)]
  · rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, h i (Finset.mem_range.1 hi), smul_zero]
  · have := Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ k) (Matrix.charpoly_monic B) (by
      intro e
      have := Matrix.charpoly_natDegree_eq_dim B
      rw [e] at this
      simp at this; omega)
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this

/-- All coordinates are polynomials in `n² + n` elements. -/
theorem gens {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) L) (u v : Fin n → L)
    (h : ∀ k < n, u ⬝ᵥ (B ^ k).mulVec v = 0) :
    ∃ c : (Fin n × Fin n) ⊕ Fin n → L,
      (∀ i j, B i j ∈ Algebra.adjoin K (Set.range c)) ∧
      (∀ i, u i ∈ Algebra.adjoin K (Set.range c)) ∧
      (∀ i, v i ∈ Algebra.adjoin K (Set.range c)) := by
  classical
  let W : Submodule L (Fin n → L) :=
    { carrier := {w | ∀ k : ℕ, u ⬝ᵥ (B ^ k).mulVec w = 0}
      add_mem' := fun {a b} ha hb k => by rw [Matrix.mulVec_add, dotProduct_add, ha k, hb k, add_zero]
      zero_mem' := fun k => by simp
      smul_mem' := fun a w hw k => by rw [Matrix.mulVec_smul, dotProduct_smul, hw k, smul_zero] }
  have hv : v ∈ W := allpow B u v h
  have hB : ∀ w ∈ W, B.mulVec w ∈ W := fun w hw k => by
    rw [Matrix.mulVec_mulVec, ← pow_succ]; exact hw (k + 1)
  have hu : ∀ w ∈ W, u ⬝ᵥ w = 0 := fun w hw => by simpa using hw 0
  obtain ⟨J, M, hM, hW⟩ := graph W
  let c : (Fin n × Fin n) ⊕ Fin n → L := Sum.elim
    (fun x => if x.1 ∉ J ∧ x.2 ∈ J then M x.1 x.2 else B x.1 x.2)
    (fun i => if i ∈ J then v i else u i)
  set S := Algebra.adjoin K (Set.range c) with hS
  have mc : ∀ x, c x ∈ S := fun x => Algebra.subset_adjoin ⟨x, rfl⟩
  have mM : ∀ i ∉ J, ∀ j ∈ J, M i j ∈ S := fun i hi j hj => by
    have := mc (Sum.inl (i, j)); simpa [c, hi, hj] using this
  have mB : ∀ i j, ¬ (i ∉ J ∧ j ∈ J) → B i j ∈ S := fun i j hij => by
    have := mc (Sum.inl (i, j)); simpa only [c, Sum.elim_inl, if_neg hij] using this
  have mv : ∀ i ∈ J, v i ∈ S := fun i hi => by
    have := mc (Sum.inr i); simpa [c, hi] using this
  have mu : ∀ i ∉ J, u i ∈ S := fun i hi => by
    have := mc (Sum.inr i); simpa [c, hi] using this
  have split : ∀ (f : Fin n → L), ∀ j ∈ J,
      ∑ i, f i * (if i ∈ J then (if i = j then 1 else 0) else M i j) =
        f j + ∑ i ∈ Jᶜ, f i * M i j := by
    intro f j hj
    rw [← Finset.sum_add_sum_compl J]
    congr 1
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i hi hij; simp [hi, hij]
      · intro h; exact absurd hj h
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_neg (Finset.mem_compl.1 hi)]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i ∉ J ∧ j ∈ J
    · obtain ⟨hi, hj⟩ := hij
      have h1 := hW _ (hB _ (hM j hj)) i hi
      simp only [Matrix.mulVec, dotProduct] at h1
      rw [split _ j hj] at h1
      rw [eq_sub_of_add_eq h1]
      refine S.sub_mem (S.sum_mem fun k hk => S.mul_mem (mM i hi k hk) ?_)
        (S.sum_mem fun k hk => S.mul_mem (mB _ _ ?_) (mM k (Finset.mem_compl.1 hk) j hj))
      · rw [split _ j hj]
        exact S.add_mem (mB _ _ (by simp [hk])) (S.sum_mem fun l hl =>
          S.mul_mem (mB _ _ (by simp [hk])) (mM l (Finset.mem_compl.1 hl) j hj))
      · simp [Finset.mem_compl.1 hk]
    · exact mB i j hij
  · intro j
    by_cases hj : j ∈ J
    · have h1 := hu _ (hM j hj)
      simp only [dotProduct] at h1
      rw [split _ j hj] at h1
      rw [eq_neg_of_add_eq_zero_left h1]
      exact S.neg_mem (S.sum_mem fun k hk => S.mul_mem (mu k (Finset.mem_compl.1 hk))
        (mM k (Finset.mem_compl.1 hk) j hj))
    · exact mu j hj
  · intro i
    by_cases hi : i ∈ J
    · exact mv i hi
    · rw [hW v hv i hi]
      exact S.sum_mem fun k hk => S.mul_mem (mM i hi k hk) (mv k hk)

noncomputable def fk (n : ℕ) (K : Type) [Field K] (k : ℕ) : MvPolynomial (Var n) K :=
  ∑ i : Fin n, MvPolynomial.X (Sum.inr (Sum.inl i)) * ∑ j : Fin n,
    ((Matrix.of fun a b => MvPolynomial.X (Sum.inl (a, b)) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Var n) K)) ^ k) i j * MvPolynomial.X (Sum.inr (Sum.inr j))

theorem map_fk {n : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (φ : MvPolynomial (Var n) K →ₐ[K] A) (k : ℕ) :
    φ (fk n K k) = ∑ i : Fin n, φ (MvPolynomial.X (Sum.inr (Sum.inl i))) * ∑ j : Fin n,
      ((Matrix.of fun a b => φ (MvPolynomial.X (Sum.inl (a, b))) : Matrix (Fin n) (Fin n) A) ^ k) i j
        * φ (MvPolynomial.X (Sum.inr (Sum.inr j))) := by
  have h : (Matrix.of fun a b => φ (MvPolynomial.X (Sum.inl (a, b))) : Matrix (Fin n) (Fin n) A) =
    φ.mapMatrix (Matrix.of fun a b => MvPolynomial.X (Sum.inl (a, b))) := by ext; simp
  rw [h, ← map_pow]
  simp [fk, map_sum, map_mul]

theorem key (K D : Type) [Field K] [CommRing D] [IsDomain D] [Algebra K D] (n : ℕ)
    (φ : MvPolynomial (Var n) K →ₐ[K] D) (hφ : Function.Surjective φ)
    (h : ∀ k < n, φ (fk n K k) = 0) : Algebra.trdeg K D ≤ (n ^ 2 + n : ℕ) := by
  let L := FractionRing D
  let ψ : MvPolynomial (Var n) K →ₐ[K] L := (IsScalarTower.toAlgHom K D L).comp φ
  obtain ⟨c, h1, h2, h3⟩ := gens (K := K) (L := L)
    (Matrix.of fun a b => ψ (MvPolynomial.X (Sum.inl (a, b))))
    (fun i => ψ (MvPolynomial.X (Sum.inr (Sum.inl i))))
    (fun i => ψ (MvPolynomial.X (Sum.inr (Sum.inr i)))) (by
      intro k hk
      have := map_fk ψ k
      rw [show ψ (fk n K k) = 0 by simp [ψ, h k hk]] at this
      rw [this]; rfl)
  have hr : ∀ p, ψ p ∈ Algebra.adjoin K (Set.range c) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : ψ (MvPolynomial.C a) = algebraMap K L a := ψ.commutes a
      rw [this]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p x hp =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ hp ?_
      rcases x with ⟨a, b⟩ | i | i
      · exact h1 a b
      · exact h2 i
      · exact h3 i
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range c)) L := by
    refine ⟨fun z => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    obtain ⟨p, rfl⟩ := hφ a
    obtain ⟨q, rfl⟩ := hφ b
    have ha := isAlgebraic_algebraMap (A := L) (⟨_, hr p⟩ : Algebra.adjoin K (Set.range c))
    have hb := isAlgebraic_algebraMap (A := L) (⟨_, hr q⟩ : Algebra.adjoin K (Set.range c))
    rw [div_eq_mul_inv]
    exact ha.mul hb.inv
  have t1 := trdeg_le_of_injective (IsScalarTower.toAlgHom K D L) (IsFractionRing.injective D L)
  have t2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range c) (A := L)
  refine t1.trans (t2.trans (Cardinal.mk_range_le.trans ?_))
  simp [sq]

/-- The path-shaped matrix used for part 3. -/
theorem surj (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    Function.Surjective
      (fun B : Matrix (Fin n) (Fin n) K => fun k : Fin (n - 1) => (B ^ (k.val + 1)) i j) := by
  intro t
  obtain ⟨σ, hi, hj⟩ : ∃ σ : Fin n ≃ Fin n, (σ i).val = 0 ∧ (σ j).val = 1 := by
    let z : Fin n := ⟨0, by omega⟩
    let o : Fin n := ⟨1, by omega⟩
    have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
    let s1 := Equiv.swap i z
    have h1 : s1 i = z := Equiv.swap_apply_left _ _
    have h2 : s1 j ≠ z := fun h => hij (s1.injective (h1.trans h.symm))
    refine ⟨s1.trans (Equiv.swap (s1 j) o), ?_, ?_⟩
    · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne h2.symm hzo]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  let c : ℕ → K := fun m => if h : 1 ≤ m ∧ m < n then t ⟨m - 1, by omega⟩ else 0
  have c0 : c 0 = 0 := by simp [c]
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun a b =>
    if (σ a).val = 0 then c (σ b).val
    else if (σ a).val = (σ b).val + 1 ∧ 1 ≤ (σ b).val then 1 else 0
  have key : ∀ k : ℕ, ∀ a, (B ^ k) a j =
      if (σ a).val = 0 then c k else if (σ a).val = k + 1 then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro a
      rw [pow_zero, Matrix.one_apply]
      by_cases h : a = j
      · subst h; simp [hj]
      · have : (σ a).val ≠ 1 := fun h' => h (σ.injective (Fin.ext (h'.trans hj.symm)))
        simp [h, this, c0]
    | succ k ih =>
      intro a
      rw [pow_succ', Matrix.mul_apply]
      have e : ∀ b, B a b * (B ^ k) b j = if (σ b).val = k + 1 then B a b else 0 := by
        intro b
        rw [ih b]
        by_cases hb : (σ b).val = 0
        · have : B a b = 0 := by simp [B, hb, c0]
          simp [this]
        · simp [hb]
      simp_rw [e]
      by_cases hk : k + 1 < n
      · rw [Finset.sum_eq_single (σ.symm ⟨k + 1, hk⟩)]
        · simp [B]
        · intro b _ hb
          rw [if_neg]
          intro h
          exact hb (by rw [Equiv.eq_symm_apply]; exact Fin.ext h)
        · simp
      · rw [Finset.sum_eq_zero]
        · have h1 : c (k + 1) = 0 := by simp [c]; omega
          have h2 : (σ a).val ≠ k + 1 + 1 := by have := (σ a).isLt; omega
          simp [h1, h2]
        · intro b _
          rw [if_neg]
          have := (σ b).isLt; omega
  refine ⟨B, funext fun k => ?_⟩
  have := k.isLt
  change (B ^ (k.val + 1)) i j = t k
  rw [key, if_pos hi]
  simp only [c]
  rw [dif_pos (by omega)]
  congr 1

theorem algInd (K : Type) [Field K] [Infinite K] (n : ℕ) (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    AlgebraicIndependent K
        (fun k : Fin (n - 1) => (genericMat n K ^ (k.val + 1)) i j) := by
  rw [algebraicIndependent_iff]
  intro p hp
  refine MvPolynomial.funext fun t => ?_
  obtain ⟨B, hB⟩ := surj K n hn i j hij t
  let ev : MvPolynomial (Fin n × Fin n) K →ₐ[K] K := MvPolynomial.aeval fun x => B x.1 x.2
  have hm : ev.mapMatrix (genericMat n K) = B := by
    ext a b; simp [ev, genericMat]
  have h2 : ∀ k : Fin (n - 1), ev ((genericMat n K ^ (k.val + 1)) i j) = t k := by
    intro k
    rw [← hB]
    change (ev.mapMatrix (genericMat n K ^ (k.val + 1))) i j = _
    rw [map_pow, hm]
  have h3 := congrArg ev hp
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h3
  rw [map_zero, ← h3, MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval]
  congr 2
  · funext k; exact (h2 k).symm

theorem traceId (n k : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (u v : Fin n → ℚ) :
      Matrix.trace (B ^ k * Matrix.vecMulVec v u) =
        ∑ i : Fin n, u i * ∑ j : Fin n, (B ^ k) i j * v j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mem_vI {n : ℕ} {K : Type} [Field K] (S : Set (Space n K)) (q : MvPolynomial (Var n) K) :
    q ∈ vanishingIdeal S ↔ ∀ p ∈ S, evalAt p q = 0 := by
  simp only [vanishingIdeal, Submodule.mem_iInf]
  rfl

theorem evalAt_X {n : ℕ} {K : Type} [Field K] (p : Space n K) :
    (∀ a b, evalAt p (MvPolynomial.X (Sum.inl (a, b))) = p.1 a b) ∧
    (∀ a, evalAt p (MvPolynomial.X (Sum.inr (Sum.inl a))) = p.2.1 a) ∧
    (∀ a, evalAt p (MvPolynomial.X (Sum.inr (Sum.inr a))) = p.2.2 a) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [evalAt]

theorem inj_of {n : ℕ} {K : Type} [Field K] [Infinite K] (S : Set (Space n K)) {ι : Type}
    (c : ι → Var n) (d : MvPolynomial ι K) (hd : d ≠ 0)
    (h : ∀ y : ι → K, MvPolynomial.eval y d ≠ 0 →
      ∃ p ∈ S, ∀ i, evalAt p (MvPolynomial.X (c i)) = y i) :
    Function.Injective ((Ideal.Quotient.mkₐ K (vanishingIdeal S)).comp (MvPolynomial.rename c)) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hq' : MvPolynomial.rename c q ∈ vanishingIdeal S := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hq
  rw [mem_vI] at hq'
  have : q * d = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, map_zero]
    by_cases hy : MvPolynomial.eval y d = 0
    · rw [hy, mul_zero]
    · obtain ⟨p, hp, hc⟩ := h y hy
      have h2 := hq' p hp
      rw [← AlgHom.comp_apply] at h2
      have h3 : (evalAt p).comp (MvPolynomial.rename c) = MvPolynomial.aeval y := by
        ext i; simp [hc]
      rw [h3] at h2
      have h4 : MvPolynomial.eval y q = 0 := by simpa using h2
      rw [h4, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right hd

theorem injF {n : ℕ} {K : Type} [Field K] [Infinite K] :
    ∃ g : MvPolynomial ((Fin n × Fin n) ⊕ Fin n) K →ₐ[K]
      (MvPolynomial (Var n) K ⧸ vanishingIdeal (krylovSet n K)), Function.Injective g := by
  refine ⟨_, inj_of (krylovSet n K) (Sum.elim Sum.inl fun i => Sum.inr (Sum.inl i)) 1 one_ne_zero ?_⟩
  intro y _
  refine ⟨(Matrix.of fun a b => y (Sum.inl (a, b)), fun i => y (Sum.inr i), 0), ?_, ?_⟩
  · intro k; simp
  · rintro (⟨a, b⟩ | i)
    · simp [(evalAt_X _).1]
    · simp [(evalAt_X _).2.1]

theorem injN {n : ℕ} (hn : 2 ≤ n) {K : Type} [Field K] [Infinite K] :
    ∃ g : MvPolynomial ((Fin n × Fin n) ⊕ Fin n) K →ₐ[K]
      (MvPolynomial (Var n) K ⧸ vanishingIdeal (krylovNontriv n K)), Function.Injective g := by
  let o : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨1, by omega⟩
  have heo : e ≠ o := by simp [e, o, Fin.ext_iff]
  refine ⟨_, inj_of (krylovNontriv n K) (Sum.elim
    (fun x => if x.2 = o ∧ x.1 ≠ o then Sum.inr (Sum.inl x.1) else Sum.inl x)
    fun i => Sum.inr (Sum.inr i))
    (MvPolynomial.X (Sum.inr o) * MvPolynomial.X (Sum.inl (e, o)))
    (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) ?_⟩
  intro y hy
  rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X] at hy
  have hv := left_ne_zero_of_mul hy
  have hu := right_ne_zero_of_mul hy
  let v : Fin n → K := fun i => y (Sum.inr i)
  have hvo : v o ≠ 0 := hv
  let u : Fin n → K := fun i => if i = o then
    -(∑ j ∈ Finset.univ.erase o, y (Sum.inl (j, o)) * v j) / v o else y (Sum.inl (i, o))
  let l : K := (∑ j, y (Sum.inl (o, j)) * v j) / v o
  let B : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if j = o ∧ i ≠ o then
    (l * v i - ∑ j ∈ Finset.univ.erase o, y (Sum.inl (i, j)) * v j) / v o else y (Sum.inl (i, j))
  have huv : ∑ i, u i * v i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
    have : ∑ i ∈ Finset.univ.erase o, u i * v i = ∑ j ∈ Finset.univ.erase o, y (Sum.inl (j, o)) * v j :=
      Finset.sum_congr rfl fun i hi => by simp only [u, if_neg (Finset.ne_of_mem_erase hi)]
    rw [this]
    simp only [u, if_true]
    rw [div_mul_cancel₀ _ hvo, neg_add_cancel]
  have hBv : B.mulVec v = l • v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = o
    · subst hi
      have : ∀ j, B o j = y (Sum.inl (o, j)) := fun j => by simp [B]
      simp only [this, l]
      rw [div_mul_cancel₀ _ hvo]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]
      have : ∑ j ∈ Finset.univ.erase o, B i j * v j =
          ∑ j ∈ Finset.univ.erase o, y (Sum.inl (i, j)) * v j :=
        Finset.sum_congr rfl fun j hj => by simp [B, Finset.ne_of_mem_erase hj]
      rw [this]
      have h2 : B i o = (l * v i - ∑ j ∈ Finset.univ.erase o, y (Sum.inl (i, j)) * v j) / v o := by
        simp [B, hi]
      rw [h2, div_mul_cancel₀ _ hvo, sub_add_cancel]
  have hBk : ∀ k : ℕ, (B ^ k).mulVec v = l ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  refine ⟨(B, u, v), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    have h1 : ∀ i, ∑ j, (B ^ k.val) i j * v j = l ^ k.val * v i := fun i => congrFun (hBk k.val) i
    change ∑ i, u i * ∑ j, (B ^ k.val) i j * v j = 0
    simp_rw [h1]
    have : ∀ i, u i * (l ^ k.val * v i) = l ^ k.val * (u i * v i) := fun i => by ring
    simp_rw [this]
    rw [← Finset.mul_sum, huv, mul_zero]
  · intro h
    have := congrFun h e
    simp only [u, if_neg heo, Pi.zero_apply] at this
    exact hu this
  · intro h; exact hvo (congrFun h o)
  · rintro (⟨a, b⟩ | i)
    · by_cases h : b = o ∧ a ≠ o
      · simp only [Sum.elim_inl, if_pos h, (evalAt_X _).2.1]
        simp [u, h.2, h.1]
      · simp only [Sum.elim_inl, if_neg h, (evalAt_X _).1]
        simp only [B, Matrix.of_apply, if_neg h]
    · simp only [Sum.elim_inr, (evalAt_X _).2.2]; rfl

theorem fk_mem (K : Type) [Field K] (n k : ℕ) (hk : k < n) :
    fk n K k ∈ vanishingIdeal (krylovSet n K) := by
  rw [mem_vI]
  intro p hp
  rw [map_fk]
  simp only [(evalAt_X p).1, (evalAt_X p).2.1, (evalAt_X p).2.2]
  exact hp ⟨k, hk⟩

theorem up (K : Type) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Var n) K))
    (h : ∀ k < n, fk n K k ∈ I) :
    ringKrullDim (MvPolynomial (Var n) K ⧸ I) ≤ ((n ^ 2 + n : ℕ) : WithBot ℕ∞) := by
  refine dim_upper K _ _ fun P hP => ?_
  refine key K _ n ((Ideal.Quotient.mkₐ K P).comp (Ideal.Quotient.mkₐ K I))
    ((Ideal.Quotient.mkₐ_surjective K P).comp (Ideal.Quotient.mkₐ_surjective K I)) fun k hk => ?_
  have : Ideal.Quotient.mkₐ K I (fk n K k) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (h k hk)
  rw [AlgHom.comp_apply, this, map_zero]

theorem low (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (n : ℕ)
    (h : ∃ g : MvPolynomial ((Fin n × Fin n) ⊕ Fin n) K →ₐ[K] A, Function.Injective g) :
    ((n ^ 2 + n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨g, hg⟩ := h
  have := dim_lower K A g hg
  rwa [show Fintype.card ((Fin n × Fin n) ⊕ Fin n) = n ^ 2 + n by simp [sq]] at this

theorem OMA.solution : type_of% @OMA.S_mo_260058_c2.main := by
  refine ⟨fun K _ _ n hn => ⟨?_, ?_⟩, fun K _ _ n hn => ?_, fun K _ _ n hn i j hij =>
    ⟨surj K n hn i j hij, algInd K n hn i j hij⟩, traceId⟩
  · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      show Nat.card (Var n) = n ^ 2 + 2 * n by simp [Var]; ring]
  · exact le_antisymm (up K n _ (fk_mem K n)) (low K _ n injF)
  · refine le_antisymm (up K n _ fun k hk => ?_) (low K _ n (injN hn))
    rw [mem_vI]
    intro p hp
    exact (mem_vI _ _).1 (fk_mem K n k hk) p hp.1
