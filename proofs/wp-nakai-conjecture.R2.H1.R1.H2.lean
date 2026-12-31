import OMAReductions.R_wp_nakai_conjecture_R2_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.NakaiH2Step

open TensorProduct IsLocalRing KaehlerDifferential

/-- A derivation drops the power of an ideal by at most one. -/
private lemma deriv_mem_ideal_pow {T : Type*} [CommRing T] [Algebra ℂ T]
    (D : Derivation ℂ T T) (m : Ideal T) :
    ∀ k : ℕ, ∀ f ∈ m ^ (k + 1), D f ∈ m ^ k := by
  intro k
  induction k with
  | zero => intro f _; simp
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right (D b) (m ^ (k + 1)) ha
      · rw [pow_succ, mul_comm b (D a)]
        exact Ideal.mul_mem_mul (ih a ha) hb
    · rw [map_add]
      exact Ideal.add_mem _ hx hy

/-- Iterated application of a single derivation `D` on a product where the second factor is constant. -/
private lemma deriv_iter_mul_const {T : Type*} [CommRing T] [Algebra ℂ T]
    (D : Derivation ℂ T T) {c : T} (hc : D c = 0) :
    ∀ (k : ℕ) (a : T), (D.toLinearMap ^ k) (a * c) = (D.toLinearMap ^ k) a * c := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [pow_succ', Module.End.mul_apply, ih]
    change D ((D.toLinearMap ^ k) a * c) = D ((D.toLinearMap ^ k) a) * c
    rw [D.leibniz, hc, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- Iterated application of `D` with `D x = 1` on `x ^ a`. -/
private lemma deriv_iter_pow_eq {T : Type*} [CommRing T] [Algebra ℂ T]
    (D : Derivation ℂ T T) {x : T} (hx : D x = 1) :
    ∀ (k a : ℕ), (D.toLinearMap ^ k) (x ^ a) =
      (Nat.descFactorial a k : T) * x ^ (a - k) := by
  intro k
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [pow_succ', Module.End.mul_apply, ih]
    change D ((Nat.descFactorial a k : T) * x ^ (a - k)) = _
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    have hnat : D (Nat.descFactorial a k : T) = 0 := by
      have : (Nat.descFactorial a k : T) = algebraMap ℂ T (Nat.descFactorial a k : ℂ) := by simp
      rw [this, D.map_algebraMap]
    rw [hnat, mul_zero, add_zero]
    cases h : a - k with
    | zero =>
      have hak : a ≤ k := Nat.sub_eq_zero_iff_le.mp h
      have hdesc : Nat.descFactorial a (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h1 : D (1 : T) = 0 := D.map_one_eq_zero
      rw [pow_zero, h1, mul_zero, hdesc, Nat.cast_zero, zero_mul]
    | succ d =>
      have hd : a - (k + 1) = d := by omega
      rw [hd, D.leibniz_pow, hx, smul_eq_mul, mul_one, nsmul_eq_mul, Nat.add_sub_cancel,
        Nat.descFactorial_succ]
      have : (a - k : ℕ) = d + 1 := h
      rw [this]; push_cast; ring

/-- Sequential iterated partial derivative operator for `der : Fin r → Derivation ℂ T T`. -/
private noncomputable def iterDeriv {T : Type*} [CommRing T] [Algebra ℂ T] :
    ∀ {r : ℕ}, (Fin r → Derivation ℂ T T) → (Fin r → ℕ) → (T →ₗ[ℂ] T)
  | 0, _, _ => LinearMap.id
  | _ + 1, der, β =>
      (iterDeriv (der ∘ Fin.succ) (β ∘ Fin.succ)).comp ((der 0).toLinearMap ^ (β 0))

/-- `iterDeriv der β` preserves any ideal closed under all `der i`. -/
private lemma iterDeriv_mem_ideal {T : Type*} [CommRing T] [Algebra ℂ T]
    {r : ℕ} (der : Fin r → Derivation ℂ T T) (K : Ideal T)
    (hK : ∀ i f, f ∈ K → der i f ∈ K) (β : Fin r → ℕ) :
    ∀ f ∈ K, iterDeriv der β f ∈ K := by
  induction r with
  | zero => intro f hf; exact hf
  | succ r ih =>
    intro f hf
    dsimp only [iterDeriv, LinearMap.comp_apply]
    apply ih (der ∘ Fin.succ) (fun i => hK i.succ) (β ∘ Fin.succ)
    clear ih
    induction β 0 generalizing f with
    | zero => simpa using hf
    | succ n ihn =>
      rw [pow_succ', Module.End.mul_apply]
      exact hK 0 _ (ihn f hf)

/-- `iterDeriv der β` drops the power of `m` by at most `∑ i, β i`. -/
private lemma iterDeriv_mem_pow {T : Type*} [CommRing T] [Algebra ℂ T]
    {r : ℕ} (der : Fin r → Derivation ℂ T T) (m : Ideal T) (β : Fin r → ℕ) :
    ∀ (n : ℕ) (f : T), f ∈ m ^ (n + ∑ i, β i) → iterDeriv der β f ∈ m ^ n := by
  induction r with
  | zero => intro n f hf; simpa [iterDeriv] using hf
  | succ r ih =>
    intro n f hf
    dsimp only [iterDeriv, LinearMap.comp_apply]
    rw [Fin.sum_univ_succ] at hf
    apply ih (der ∘ Fin.succ) (β ∘ Fin.succ) n
    have hpow : ∀ (k : ℕ) (a : ℕ) (g : T), g ∈ m ^ (a + k) → ((der 0).toLinearMap ^ k) g ∈ m ^ a := by
      intro k
      induction k with
      | zero => intro a g hg; simpa using hg
      | succ k ihk =>
        intro a g hg
        rw [pow_succ', Module.End.mul_apply]
        have hg' : g ∈ m ^ ((a + 1) + k) := by convert hg using 2; omega
        exact deriv_mem_ideal_pow (der 0) m a _ (ihk (a + 1) g hg')
    apply hpow (β 0) (n + ∑ i : Fin r, β i.succ) f
    convert hf using 2; omega

/-- Action of `iterDeriv` on a monomial `∏ i, x i ^ α i` when `der i (x j) = δ_{ij}`. -/
private lemma iterDeriv_monomial {T : Type*} [CommRing T] [Algebra ℂ T]
    {r : ℕ} (der : Fin r → Derivation ℂ T T) (x : Fin r → T)
    (hdx : ∀ i j, der i (x j) = if i = j then 1 else 0) (α β : Fin r → ℕ) :
    iterDeriv der β (∏ i, x i ^ α i) =
      ∏ i, (Nat.descFactorial (α i) (β i) : T) * x i ^ (α i - β i) := by
  induction r with
  | zero => simp [iterDeriv]
  | succ r ih =>
    dsimp only [iterDeriv, LinearMap.comp_apply]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hconst0 : der 0 (∏ i : Fin r, x i.succ ^ α i.succ) = 0 := by
      have : ∀ (s : Finset (Fin r)), der 0 (∏ i ∈ s, x i.succ ^ α i.succ) = 0 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ihs =>
          rw [Finset.prod_cons, (der 0).leibniz, ihs, smul_zero, zero_add,
            (der 0).leibniz_pow, hdx 0 a.succ, if_neg (Fin.succ_ne_zero a).symm,
            smul_zero, smul_zero, smul_zero]
      exact this Finset.univ
    rw [deriv_iter_mul_const (der 0) hconst0, deriv_iter_pow_eq (der 0) (by simpa using hdx 0 0)]
    have hpull : ∀ (m : ℕ) (der' : Fin m → Derivation ℂ T T) (β' : Fin m → ℕ)
        {c : T} (hc : ∀ i, der' i c = 0) (g : T),
        iterDeriv der' β' (c * g) = c * iterDeriv der' β' g := by
      intro m
      induction m with
      | zero => intro _ _ _ _ g; rfl
      | succ m ihm =>
        intro der' β' c hc g
        dsimp only [iterDeriv, LinearMap.comp_apply]
        rw [mul_comm c g, deriv_iter_mul_const (der' 0) (hc 0), mul_comm _ c]
        exact ihm (der' ∘ Fin.succ) (β' ∘ Fin.succ) (fun i => hc i.succ) _
    have hconst_rest : ∀ i : Fin r,
        der i.succ ((Nat.descFactorial (α 0) (β 0) : T) * x 0 ^ (α 0 - β 0)) = 0 := by
      intro i
      rw [(der i.succ).leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : der i.succ (Nat.descFactorial (α 0) (β 0) : T) = 0 := by
        have : (Nat.descFactorial (α 0) (β 0) : T) =
            algebraMap ℂ T (Nat.descFactorial (α 0) (β 0) : ℂ) := by simp
        rw [this, (der i.succ).map_algebraMap]
      have h2 : der i.succ (x 0 ^ (α 0 - β 0)) = 0 := by
        rw [(der i.succ).leibniz_pow, hdx i.succ 0, if_neg (Fin.succ_ne_zero i), smul_zero, smul_zero]
      rw [h1, h2, mul_zero, mul_zero, add_zero]
    rw [hpull r (der ∘ Fin.succ) (β ∘ Fin.succ) hconst_rest]
    exact congrArg (_ * ·) (ih (der ∘ Fin.succ) (x ∘ Fin.succ) (fun i j => by
      simp [hdx i.succ j.succ]) (α ∘ Fin.succ) (β ∘ Fin.succ))

/-- Equal-degree specialization of `iterDeriv_monomial`. -/
private lemma iterDeriv_monomial_same_deg {T : Type*} [CommRing T] [Algebra ℂ T]
    {r : ℕ} (der : Fin r → Derivation ℂ T T) (x : Fin r → T)
    (hdx : ∀ i j, der i (x j) = if i = j then 1 else 0) {α β : Fin r → ℕ}
    (hdeg : ∑ i, α i = ∑ i, β i) :
    iterDeriv der β (∏ i, x i ^ α i) =
      if α = β then ((∏ i, (α i).factorial : ℕ) : T) else 0 := by
  rw [iterDeriv_monomial der x hdx α β]
  split_ifs with h
  · subst h
    simp [Nat.descFactorial_self, Nat.cast_prod]
  · have hex : ∃ i, α i < β i := by
      by_contra hall
      push Not at hall
      have heq : ∀ i ∈ Finset.univ, α i = β i := by
        have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp hdeg.symm
        exact fun i hi => (this i hi).symm
      exact h (funext fun i => heq i (Finset.mem_univ i))
    obtain ⟨i, hi⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero, zero_mul]

/-- Any element of `(Ideal.span (Set.range x)) ^ k` is a finite `T`-linear combination of degree-`k` monomials. -/
private lemma mem_span_pow_exists_sum {T : Type*} [CommRing T] {r : ℕ} (x : Fin r → T) :
    ∀ k : ℕ, ∀ f ∈ (Ideal.span (Set.range x)) ^ k,
      ∃ (S : Finset (Fin r → ℕ)) (c : (Fin r → ℕ) → T),
        (∀ α ∈ S, ∑ i, α i = k) ∧ f = ∑ α ∈ S, c α * ∏ i, x i ^ α i := by
  classical
  intro k
  induction k with
  | zero =>
    intro f _
    refine ⟨{fun _ => 0}, fun _ => f, by simp, by simp⟩
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun u v hu hv => ?_)
    · obtain ⟨S, c, hSdeg, rfl⟩ := ih a ha
      -- Express `b ∈ Ideal.span (Set.range x)` as `∑ j, d j * x j`
      have hb' : ∃ d : Fin r → T, b = ∑ j, d j * x j := by
        rw [Ideal.mem_span_range_iff_exists_fun] at hb
        obtain ⟨d, rfl⟩ := hb
        exact ⟨d, by simp⟩
      obtain ⟨d, rfl⟩ := hb'
      let bump : (Fin r → ℕ) → Fin r → (Fin r → ℕ) := fun α j => Function.update α j (α j + 1)
      let S' : Finset (Fin r → ℕ) := S.biUnion fun α => Finset.univ.image (bump α)
      let c' : (Fin r → ℕ) → T := fun γ =>
        ∑ p ∈ (S ×ˢ (Finset.univ : Finset (Fin r))).filter (fun p => bump p.1 p.2 = γ),
          c p.1 * d p.2
      refine ⟨S', c', ?_, ?_⟩
      · intro γ hγ
        rcases Finset.mem_biUnion.mp hγ with ⟨α, hα, hγ'⟩
        rcases Finset.mem_image.mp hγ' with ⟨j, _, rfl⟩
        have := hSdeg α hα
        simp only [bump]
        rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
        have hsub : ∑ i ∈ Finset.univ.erase j, α i + α j = k := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]; exact this
        omega
      · have hprod : ∀ (α : Fin r → ℕ) (j : Fin r),
            (∏ i, x i ^ α i) * x j = ∏ i, x i ^ (bump α j i) := by
          intro α j
          simp only [bump]
          rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
              ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
          have hrest : ∏ i ∈ Finset.univ.erase j, x i ^ Function.update α j (α j + 1) i =
              ∏ i ∈ Finset.univ.erase j, x i ^ α i := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hrest, Function.update_self, pow_succ, mul_assoc]
        calc (∑ α ∈ S, c α * ∏ i, x i ^ α i) * (∑ j, d j * x j)
            = ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin r)), (c p.1 * d p.2) * ∏ i, x i ^ (bump p.1 p.2 i) := by
              rw [Finset.sum_mul_sum, ← Finset.sum_product']
              apply Finset.sum_congr rfl
              intro p _
              rw [← hprod p.1 p.2]; ring
          _ = ∑ γ ∈ S', c' γ * ∏ i, x i ^ γ i := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => bump p.1 p.2) (t := S')]
              · apply Finset.sum_congr rfl
                intro γ _
                dsimp only [c']
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro p hp
                rw [(Finset.mem_filter.mp hp).2]
              · intro p hp
                exact Finset.mem_biUnion.mpr ⟨p.1, (Finset.mem_product.mp hp).1,
                  Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩⟩
    · obtain ⟨S₁, c₁, h1, rfl⟩ := hu
      obtain ⟨S₂, c₂, h2, rfl⟩ := hv
      refine ⟨S₁ ∪ S₂, fun α => (if α ∈ S₁ then c₁ α else 0) + (if α ∈ S₂ then c₂ α else 0), ?_, ?_⟩
      · intro α hα
        rcases Finset.mem_union.mp hα with h | h
        · exact h1 α h
        · exact h2 α h
      · simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr Finset.subset_union_left,
            Finset.inter_eq_right.mpr Finset.subset_union_right]

/-- In a Noetherian local `ℂ`-algebra `T` with residue field `ℂ`, if `x₁,...,x_r ∈ m_T` generate `m_T`
and have dual `ℂ`-derivations `der₁,...,der_r`, then any proper ideal closed under all `der_i` is `⊥`. -/
private lemma ideal_eq_bot_of_deriv_closed {T : Type*} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] [Algebra ℂ T]
    (hres : Function.Surjective (algebraMap ℂ (ResidueField T)))
    {r : ℕ} (x : Fin r → T) (hx_gen : maximalIdeal T = Ideal.span (Set.range x))
    (der : Fin r → Derivation ℂ T T) (hdx : ∀ i j, der i (x j) = if i = j then 1 else 0)
    (K : Ideal T) (hKne : K ≠ ⊤) (hK : ∀ i f, f ∈ K → der i f ∈ K) : K = ⊥ := by
  classical
  have hKm : K ≤ maximalIdeal T := IsLocalRing.le_maximalIdeal hKne
  have hpow : ∀ k : ℕ, K ≤ maximalIdeal T ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro f hf
      have hfk : f ∈ (Ideal.span (Set.range x)) ^ k := hx_gen ▸ ih hf
      obtain ⟨S, c, hSdeg, hfeq⟩ := mem_span_pow_exists_sum x k f hfk
      -- Decompose each coefficient `c α = algebraMap ℂ T (z α) + u α` with `u α ∈ maximalIdeal T`
      have hdecomp : ∀ α, ∃ z : ℂ, c α - algebraMap ℂ T z ∈ maximalIdeal T := by
        intro α
        obtain ⟨z, hz⟩ := hres (IsLocalRing.residue T (c α))
        refine ⟨z, ?_⟩
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
        have hz' : IsLocalRing.residue T (algebraMap ℂ T z) = IsLocalRing.residue T (c α) := by
          simpa [IsScalarTower.algebraMap_apply ℂ T (ResidueField T)] using hz
        rw [hz', sub_self]
      choose z hz using hdecomp
      let g : T := ∑ α ∈ S, (c α - algebraMap ℂ T (z α)) * ∏ i, x i ^ α i
      have hg_mem : g ∈ maximalIdeal T ^ (k + 1) := by
        apply Ideal.sum_mem
        intro α hα
        rw [pow_succ']
        have hmon : (∏ i, x i ^ α i) ∈ maximalIdeal T ^ k := by
          rw [← hSdeg α hα, hx_gen]
          have : ∀ (s : Finset (Fin r)), (∏ i ∈ s, x i ^ α i) ∈
              (Ideal.span (Set.range x)) ^ (∑ i ∈ s, α i) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ihs =>
              rw [Finset.prod_cons, Finset.sum_cons, pow_add]
              exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (s := Set.range x) ⟨a, rfl⟩) (α a)) ihs
          exact this Finset.univ
        exact Ideal.mul_mem_mul (hz α) hmon
      have hf_split : f = (∑ α ∈ S, algebraMap ℂ T (z α) * ∏ i, x i ^ α i) + g := by
        dsimp only [g]
        rw [← Finset.sum_add_distrib, hfeq]
        apply Finset.sum_congr rfl
        intro α _
        ring
      have hz_zero : ∀ β ∈ S, z β = 0 := by
        intro β hβ
        have hDf : iterDeriv der β f ∈ maximalIdeal T := hKm (iterDeriv_mem_ideal der K hK β f hf)
        have hDg : iterDeriv der β g ∈ maximalIdeal T := by
          have := iterDeriv_mem_pow der (maximalIdeal T) β 1 g (by
            rw [hSdeg β hβ, add_comm]; exact hg_mem)
          simpa using this
        have hDsum : iterDeriv der β (∑ α ∈ S, algebraMap ℂ T (z α) * ∏ i, x i ^ α i) =
            algebraMap ℂ T (z β * (∏ i, (β i).factorial : ℕ)) := by
          rw [map_sum]
          have hterm : ∀ α ∈ S, iterDeriv der β (algebraMap ℂ T (z α) * ∏ i, x i ^ α i) =
              if α = β then algebraMap ℂ T (z β * (∏ i, (β i).factorial : ℕ)) else 0 := by
            intro α hα
            rw [← Algebra.smul_def, map_smul,
              iterDeriv_monomial_same_deg der x hdx ((hSdeg α hα).trans (hSdeg β hβ).symm)]
            split_ifs with h
            · subst h
              rw [Algebra.smul_def, map_mul, map_natCast]
            · simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S β, if_pos hβ]
        have hmem_m : algebraMap ℂ T (z β * (∏ i, (β i).factorial : ℕ)) ∈ maximalIdeal T := by
          have h1 : iterDeriv der β f - iterDeriv der β g ∈ maximalIdeal T := Ideal.sub_mem _ hDf hDg
          rw [hf_split, map_add, add_sub_cancel_right, hDsum] at h1
          exact h1
        have hprod_ne : ((∏ i, (β i).factorial : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast (Finset.prod_pos fun i _ => Nat.factorial_pos (β i)).ne'
        by_contra hz0
        have hne : z β * ((∏ i, (β i).factorial : ℕ) : ℂ) ≠ 0 := mul_ne_zero hz0 hprod_ne
        have hunit : IsUnit (algebraMap ℂ T (z β * ((∏ i, (β i).factorial : ℕ) : ℂ))) :=
          (IsUnit.mk0 _ hne).map (algebraMap ℂ T)
        exact IsLocalRing.maximalIdeal.isMaximal T |>.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem_m hunit)
      have hsum0 : ∑ α ∈ S, algebraMap ℂ T (z α) * ∏ i, x i ^ α i = 0 :=
        Finset.sum_eq_zero fun α hα => by rw [hz_zero α hα, map_zero, zero_mul]
      rw [hf_split, hsum0, zero_add]
      exact hg_mem
  have hle : K ≤ ⨅ k : ℕ, maximalIdeal T ^ k := le_iInf hpow
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal T) (IsLocalRing.maximalIdeal.isMaximal T).ne_top] at hle
  exact le_antisymm hle bot_le

/-- If `x₁,...,x_r ∈ m_T` have differentials spanning `Ω[T⁄ℂ]` and `ResidueField T ≅ ℂ`,
then `x₁,...,x_r` generate `maximalIdeal T`. -/
private lemma maximalIdeal_eq_span_of_kaehler_span {T : Type*} [CommRing T] [IsNoetherianRing T]
    [IsLocalRing T] [Algebra ℂ T]
    (hres : Function.Surjective (algebraMap ℂ (ResidueField T)))
    {r : ℕ} (x : Fin r → T) (hx : ∀ i, x i ∈ maximalIdeal T)
    (hspan : Submodule.span T (Set.range fun i => D ℂ T (x i)) = ⊤) :
    maximalIdeal T = Ideal.span (Set.range x) := by
  classical
  -- Construct the `ℂ`-derivation `T → m_T / m_T²` sending `t ↦ (t - res t) mod m_T²`
  let m := maximalIdeal T
  let Q := m ⧸ (m • ⊤ : Submodule T m)
  let mkQ : m →ₗ[T] Q := Submodule.mkQ (m • ⊤)
  -- For every `t : T`, pick the unique `c : ℂ` with `t - algebraMap ℂ T c ∈ m`
  have hscalar : ∀ t : T, ∃ c : ℂ, t - algebraMap ℂ T c ∈ m := by
    intro t
    obtain ⟨c, hc⟩ := hres (IsLocalRing.residue T t)
    refine ⟨c, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
    have hc' : IsLocalRing.residue T (algebraMap ℂ T c) = IsLocalRing.residue T t := by
      simpa [IsScalarTower.algebraMap_apply ℂ T (ResidueField T)] using hc
    rw [hc', sub_self]
  choose c hc using hscalar
  have hc_unique : ∀ (t : T) (z : ℂ), t - algebraMap ℂ T z ∈ m → z = c t := by
    intro t z hz
    have hdiff : algebraMap ℂ T (z - c t) ∈ m := by
      rw [map_sub]
      have := Ideal.sub_mem m (hc t) hz
      convert this using 1; ring
    by_contra hne
    have hunit : IsUnit (algebraMap ℂ T (z - c t)) :=
      (IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map (algebraMap ℂ T)
    exact (IsLocalRing.maximalIdeal.isMaximal T).ne_top (Ideal.eq_top_of_isUnit_mem m hdiff hunit)
  have hc_alg : ∀ z : ℂ, c (algebraMap ℂ T z) = z := fun z =>
    (hc_unique (algebraMap ℂ T z) z (by simp)).symm
  have hc_add : ∀ a b : T, c (a + b) = c a + c b := fun a b =>
    (hc_unique (a + b) (c a + c b) (by
      rw [map_add]
      convert Ideal.add_mem m (hc a) (hc b) using 1; ring)).symm
  have hc_mul : ∀ a b : T, c (a * b) = c a * c b := fun a b =>
    (hc_unique (a * b) (c a * c b) (by
      rw [map_mul]
      have h1 : (a - algebraMap ℂ T (c a)) * b + algebraMap ℂ T (c a) * (b - algebraMap ℂ T (c b)) ∈ m :=
        Ideal.add_mem m (Ideal.mul_mem_right b m (hc a)) (Ideal.mul_mem_left m _ (hc b))
      convert h1 using 1; ring)).symm
  have hmkQ_mul_mem : ∀ (u v : m), mkQ ⟨u.1 * v.1, Ideal.mul_mem_left m u.1 v.2⟩ = 0 := by
    intro u v
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : (⟨u.1 * v.1, Ideal.mul_mem_left m u.1 v.2⟩ : m) = u.1 • v := Subtype.ext rfl
    rw [this]
    exact Submodule.smul_mem_smul u.2 trivial
  let d₀ : Derivation ℂ T Q :=
    { toFun := fun t => mkQ ⟨t - algebraMap ℂ T (c t), hc t⟩
      map_add' := fun a b => by
        rw [← map_add]
        congr 1; ext
        change (a + b) - algebraMap ℂ T (c (a + b)) =
          (a - algebraMap ℂ T (c a)) + (b - algebraMap ℂ T (c b))
        rw [hc_add, map_add]; ring
      map_smul' := fun z a => by
        change mkQ ⟨z • a - algebraMap ℂ T (c (z • a)), hc (z • a)⟩ =
          z • mkQ ⟨a - algebraMap ℂ T (c a), hc a⟩
        have h1 : (⟨z • a - algebraMap ℂ T (c (z • a)), hc (z • a)⟩ : m) =
            (algebraMap ℂ T z) • (⟨a - algebraMap ℂ T (c a), hc a⟩ : m) := by
          ext
          simp only [Algebra.smul_def, SetLike.val_smul, Algebra.algebraMap_self, RingHom.id_apply,
            hc_mul, hc_alg, map_mul]
          ring
        rw [h1, map_smul, algebraMap_smul]
      map_one_eq_zero' := by
        change mkQ ⟨1 - algebraMap ℂ T (c 1), hc 1⟩ = 0
        have h1 : c 1 = 1 := by simpa using hc_alg 1
        have h0 : (⟨1 - algebraMap ℂ T (c 1), hc 1⟩ : m) = 0 := by ext; simp [h1]
        rw [h0, map_zero]
      leibniz' := fun a b => by
        let ua : m := ⟨a - algebraMap ℂ T (c a), hc a⟩
        let ub : m := ⟨b - algebraMap ℂ T (c b), hc b⟩
        change mkQ ⟨a * b - algebraMap ℂ T (c (a * b)), hc (a * b)⟩ = a • mkQ ub + b • mkQ ua
        have hid : (⟨a * b - algebraMap ℂ T (c (a * b)), hc (a * b)⟩ : m) =
            a • ub + b • ua - ⟨ua.1 * ub.1, Ideal.mul_mem_left m ua.1 ub.2⟩ := by
          ext
          simp only [Submodule.coe_sub, Submodule.coe_add, SetLike.val_smul, smul_eq_mul,
            ua, ub, hc_mul, map_mul]
          ring
        rw [hid, map_sub, map_add, map_smul, map_smul, hmkQ_mul_mem ua ub, sub_zero] }
  let ψ : Ω[T⁄ℂ] →ₗ[T] Q := d₀.liftKaehlerDifferential
  have hψ_D : ∀ t : T, ψ (D ℂ T t) = mkQ ⟨t - algebraMap ℂ T (c t), hc t⟩ := fun t =>
    d₀.liftKaehlerDifferential_comp_D t
  -- Show `Ideal.span (Set.range x)` maps onto `m / m²`
  let N₁ : Submodule T m := Submodule.comap m.subtype (Ideal.span (Set.range x))
  have hN₁_top : N₁.map mkQ = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ q
    have hu_mem : D ℂ T u.1 ∈ Submodule.span T (Set.range fun i => D ℂ T (x i)) := by
      rw [hspan]; trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu_mem
    obtain ⟨a, ha⟩ := hu_mem
    have hc_u : c u.1 = 0 := (hc_unique u.1 0 (by simp [u.2])).symm
    have hcu : mkQ u = ψ (D ℂ T u.1) := by
      rw [hψ_D]; congr 1; ext; simp [hc_u]
    rw [hcu, ← ha, map_finsuppSum]
    apply Submodule.sum_mem
    intro i _
    dsimp only
    rw [map_smul, hψ_D]
    have hcx : c (x i) = 0 := (hc_unique (x i) 0 (by simp; exact hx i)).symm
    have hxi_mem : (⟨x i - algebraMap ℂ T (c (x i)), hc (x i)⟩ : m) ∈ N₁ := by
      change x i - algebraMap ℂ T (c (x i)) ∈ Ideal.span (Set.range x)
      rw [hcx, map_zero, sub_zero]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hxi_mem)
  have hN₁_eq : N₁ = ⊤ := by
    have := (IsLocalRing.map_mkQ_eq_top (R := T) (M := m) (N := N₁)).mp hN₁_top
    exact this
  apply le_antisymm
  · intro u hu
    have : (⟨u, hu⟩ : m) ∈ N₁ := by rw [hN₁_eq]; trivial
    exact this
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hx i

/-- Linear algebra helper: a linear map sending a finite spanning family to a linearly independent
family is injective. -/
private lemma injective_of_span_of_linearIndependent {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {k : ℕ} (f : V →ₗ[K] W) (v : Fin k → V)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hind : LinearIndependent K (f ∘ v)) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx' : x ∈ Submodule.span K (Set.range v) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hx'
  obtain ⟨c, rfl⟩ := hx'
  have h0 : ∑ i, c i • (f ∘ v) i = 0 := by
    simpa [map_sum, map_smul] using LinearMap.mem_ker.mp hx
  have hc0 := Fintype.linearIndependent_iff.mp hind c h0
  exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]

/-- Surjective endomorphism / basis lift over a Noetherian local ring: if `M` is finite free of rank `r`
and `v : Fin r → M` reduces to a spanning family of `κ ⊗ M`, then `v` is a basis of `M`. -/
private lemma basis_of_free_of_residue_span {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {r : ℕ} (hr : Module.finrank (ResidueField R) (ResidueField R ⊗[R] M) = r)
    (v : Fin r → M)
    (hspan : Submodule.span (ResidueField R) (Set.range fun i => (1 : ResidueField R) ⊗ₜ[R] v i) = ⊤) :
    ∃ b : Module.Basis (Fin r) R M, ∀ i, b i = v i := by
  classical
  -- Step 1: `v` spans `M` over `R` by Nakayama (`map_tensorProduct_mk_eq_top`)
  have hv_span : Submodule.span R (Set.range v) = ⊤ := by
    rw [← IsLocalRing.map_tensorProduct_mk_eq_top]
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span (ResidueField R)
        (Set.range fun i => (1 : ResidueField R) ⊗ₜ[R] v i) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    apply Submodule.sum_mem
    intro i _
    obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective (c i)
    rw [← ht]
    have hsm : (IsLocalRing.residue R t) • ((1 : ResidueField R) ⊗ₜ[R] v i) =
        (1 : ResidueField R) ⊗ₜ[R] (t • v i) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hsm]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ t (Submodule.subset_span ⟨i, rfl⟩))
  -- Step 2: `M ≃ₗ[R] (Fin r → R)` from `Module.Free R M` and `finrank (κ ⊗ M) = r`
  let ι := Module.Free.ChooseBasisIndex R M
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype R M
  let b0 : Module.Basis ι R M := Module.Free.chooseBasis R M
  let b0κ : Module.Basis ι (ResidueField R) (ResidueField R ⊗[R] M) := b0.baseChange (ResidueField R)
  have hcard : Fintype.card ι = r := by
    rw [← hr, Module.finrank_eq_card_basis b0κ]
  let eι : Fin r ≃ ι := Fintype.equivOfCardEq (by simp [hcard])
  let b1 : Module.Basis (Fin r) R M := b0.reindex eι.symm
  -- Step 3: `f : M →ₗ[R] M` sending `b1 i ↦ v i` is surjective, hence bijective by Orzech
  let f : M →ₗ[R] M := b1.constr R v
  have hf_surj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hv_span, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨b1 i, by simp [f]⟩
  have hf_bij : Function.Bijective f := IsNoetherian.bijective_of_surjective_endomorphism f hf_surj
  let e : M ≃ₗ[R] M := LinearEquiv.ofBijective f hf_bij
  refine ⟨b1.map e, fun i => ?_⟩
  simp [e, f]

/-- Step 9-10 abstract core: if `T → S` is a surjective local `ℂ`-algebra map between Noetherian
local `ℂ`-algebras with `T` formally smooth, `Ω[T⁄ℂ]` and `Ω[S⁄ℂ]` finite free of equal rank over
`κ = ResidueField S ≅ ℂ`, then `S` is formally smooth over `ℂ`. -/
private lemma formallySmooth_of_surj_same_kaehler_finrank
    (T S : Type*) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra ℂ T]
    [Algebra.FormallySmooth ℂ T] [Module.Finite T Ω[T⁄ℂ]] [Module.Free T Ω[T⁄ℂ]]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra ℂ S]
    [Module.Finite S Ω[S⁄ℂ]] [Module.Free S Ω[S⁄ℂ]]
    [Algebra T S] [IsScalarTower ℂ T S]
    (hTS_surj : Function.Surjective (algebraMap T S))
    (hresS : Function.Surjective (algebraMap ℂ (ResidueField S)))
    (hresT_ker : maximalIdeal T ≤ RingHom.ker (algebraMap T (ResidueField S)))
    (hfinrank_T : Module.finrank (ResidueField S) (ResidueField S ⊗[T] Ω[T⁄ℂ]) =
      Module.finrank (ResidueField S) (ResidueField S ⊗[S] Ω[S⁄ℂ])) :
    Algebra.FormallySmooth ℂ S := by
  classical
  let κ := ResidueField S
  let r := Module.finrank κ (κ ⊗[S] Ω[S⁄ℂ])
  let π' : T →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ T S
  have hπ'_surj : Function.Surjective π' := hTS_surj
  -- Pick `r` elements `x : Fin r → T` in `maximalIdeal T` giving simultaneous bases of `Ω[T⁄ℂ]` and `Ω[S⁄ℂ]`
  have hD_span_S : Submodule.span κ (Set.range fun s : S => (1 : κ) ⊗ₜ[S] D ℂ S s) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c w =>
      have hw : w ∈ Submodule.span S (Set.range (D ℂ S)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨s, rfl⟩
        have h1 : c ⊗ₜ[S] D ℂ S s = c • ((1 : κ) ⊗ₜ[S] D ℂ S s) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨s, rfl⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul κ a]
        exact Submodule.smul_mem _ (algebraMap S κ a) hx
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  obtain ⟨u_set, hu_sub, hu_span, hu_ind⟩ :=
    exists_linearIndependent κ (Set.range fun s : S => (1 : κ) ⊗ₜ[S] D ℂ S s)
  have hu_fin : u_set.Finite := hu_ind.setFinite
  let u_fin := hu_fin.toFinset
  have hu_card : u_fin.card = r := by
    let : Fintype u_set := hu_fin.fintype
    let b_u : Module.Basis u_set κ (κ ⊗[S] Ω[S⁄ℂ]) := Module.Basis.mk hu_ind (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hu_span, hD_span_S])
    have h1 : r = Fintype.card u_set := Module.finrank_eq_card_basis b_u
    rw [h1]
    exact (Fintype.card_coe u_fin).symm.trans
      (Fintype.card_congr (Equiv.setCongr (Set.Finite.coe_toFinset hu_fin)))
  let eu : Fin r ≃ u_fin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hu_card])).symm
  have hchoose_y : ∀ i : Fin r, ∃ y : S, (1 : κ) ⊗ₜ[S] D ℂ S y = (eu i).1 := fun i =>
    hu_sub (hu_fin.mem_toFinset.mp (eu i).2)
  choose y hy using hchoose_y
  -- Lift each `y i : S` to `x i ∈ maximalIdeal T` (shifting by its scalar residue in `ℂ`)
  have hchoose_x : ∀ i : Fin r, ∃ x : T, x ∈ maximalIdeal T ∧ D ℂ S (π' x) = D ℂ S (y i) := by
    intro i
    obtain ⟨x₀, hx₀⟩ := hπ'_surj (y i)
    obtain ⟨c₀, hc₀⟩ := hresS (algebraMap T κ x₀)
    refine ⟨x₀ - algebraMap ℂ T c₀, ?_, ?_⟩
    · by_contra hnm
      have hunit : IsUnit (x₀ - algebraMap ℂ T c₀) := IsLocalRing.notMem_maximalIdeal.mp hnm
      have hunitκ : IsUnit (algebraMap T κ (x₀ - algebraMap ℂ T c₀)) := hunit.map (algebraMap T κ)
      have hzero : algebraMap T κ (x₀ - algebraMap ℂ T c₀) = 0 := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ T κ, hc₀, sub_self]
      rw [hzero] at hunitκ
      exact not_isUnit_zero hunitκ
    · rw [map_sub, AlgHom.commutes, map_sub, Derivation.map_algebraMap, sub_zero, hx₀]
  choose x hx_mem hx_D using hchoose_x
  have hspan_Sκ : Submodule.span κ (Set.range fun i : Fin r => (1 : κ) ⊗ₜ[S] D ℂ S (π' (x i))) = ⊤ := by
    rw [← hD_span_S, ← hu_span]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hx_D i, hy i]
      exact hu_fin.mem_toFinset.mp (eu i).2
    · intro hv
      let w : u_fin := ⟨v, hu_fin.mem_toFinset.mpr hv⟩
      exact ⟨eu.symm w, by rw [hx_D, hy, eu.apply_symm_apply]⟩
  -- Direct `κ`-linear map `κ ⊗[T] Ω[T⁄ℂ] →ₗ[κ] κ ⊗[S] Ω[S⁄ℂ]`
  let mapTS' : κ ⊗[T] Ω[T⁄ℂ] →ₗ[κ] κ ⊗[S] Ω[S⁄ℂ] :=
    AlgebraTensorModule.lift
      { toFun := fun c =>
          { toFun := fun ω => c ⊗ₜ[S] KaehlerDifferential.map ℂ ℂ T S ω
            map_add' := fun ω₁ ω₂ => by rw [map_add, TensorProduct.tmul_add]
            map_smul' := fun t ω => by
              change c ⊗ₜ[S] KaehlerDifferential.map ℂ ℂ T S (t • ω) =
                t • (c ⊗ₜ[S] KaehlerDifferential.map ℂ ℂ T S ω)
              rw [map_smul, TensorProduct.tmul_smul] }
        map_add' := fun c₁ c₂ => by ext ω; simp [TensorProduct.add_tmul]
        map_smul' := fun z c => by ext ω; simp [TensorProduct.smul_tmul'] }
  have hmapTS'_D : ∀ i : Fin r, mapTS' ((1 : κ) ⊗ₜ[T] D ℂ T (x i)) = (1 : κ) ⊗ₜ[S] D ℂ S (π' (x i)) := by
    intro i
    change (1 : κ) ⊗ₜ[S] KaehlerDifferential.map ℂ ℂ T S (D ℂ T (x i)) = _
    rw [KaehlerDifferential.map_D]
    rfl
  have hind_Sκ : LinearIndependent κ (fun i : Fin r => (1 : κ) ⊗ₜ[S] D ℂ S (π' (x i))) := by
    have hcomp : (fun i : Fin r => (1 : κ) ⊗ₜ[S] D ℂ S (π' (x i))) =
        (Subtype.val : u_set → _) ∘ (fun i => ⟨(eu i).1, hu_fin.mem_toFinset.mp (eu i).2⟩) := by
      funext i; rw [hx_D i, hy i]; rfl
    rw [hcomp]
    refine hu_ind.comp _ ?_
    intro i j hij
    apply eu.injective
    exact Subtype.ext (congrArg (Subtype.val : u_set → _) hij)
  have hind_Tκ : LinearIndependent κ (fun i : Fin r => (1 : κ) ⊗ₜ[T] D ℂ T (x i)) :=
    LinearIndependent.of_comp mapTS' (by convert hind_Sκ using 1; funext i; exact hmapTS'_D i)
  have hspan_Tκ : Submodule.span κ (Set.range fun i : Fin r => (1 : κ) ⊗ₜ[T] D ℂ T (x i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hind_Tκ, Fintype.card_fin, hfinrank_T]
  -- Transport `κ ⊗[T] Ω[T⁄ℂ]` to `ResidueField T ⊗[T] Ω[T⁄ℂ]` via `ResidueField T ≃ₐ[T] κ`
  have hresT : Function.Surjective (algebraMap ℂ (ResidueField T)) := by
    intro z
    obtain ⟨t, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨c₀, hc₀⟩ := hresS (algebraMap T κ t)
    refine ⟨c₀, ?_⟩
    have hdiff_zero : algebraMap T κ (t - algebraMap ℂ T c₀) = 0 := by
      rw [map_sub, ← IsScalarTower.algebraMap_apply ℂ T κ, hc₀, sub_self]
    have hmem_mT : t - algebraMap ℂ T c₀ ∈ maximalIdeal T := by
      by_contra hnm
      have hu := (IsLocalRing.notMem_maximalIdeal.mp hnm).map (algebraMap T κ)
      rw [hdiff_zero] at hu
      exact not_isUnit_zero hu
    have heq := (IsLocalRing.residue_eq_zero_iff (t - algebraMap ℂ T c₀)).mpr hmem_mT
    rw [map_sub, sub_eq_zero] at heq
    rw [IsScalarTower.algebraMap_apply ℂ T (ResidueField T)]
    exact heq.symm
  let fκ : ResidueField T →ₐ[T] κ :=
    Ideal.Quotient.liftₐ (maximalIdeal T) (Algebra.ofId T κ)
      (fun a ha => RingHom.mem_ker.mp (hresT_ker ha))
  let eκT : ResidueField T ≃ₐ[T] κ :=
    AlgEquiv.ofBijective fκ
      ⟨fκ.toRingHom.injective, by
        intro z
        obtain ⟨c₀, rfl⟩ := hresS z
        refine ⟨algebraMap ℂ (ResidueField T) c₀, ?_⟩
        rw [IsScalarTower.algebraMap_apply ℂ T (ResidueField T), AlgHom.commutes,
            ← IsScalarTower.algebraMap_apply ℂ T κ]⟩
  let e_ten : (ResidueField T ⊗[T] Ω[T⁄ℂ]) ≃ₗ[T] (κ ⊗[T] Ω[T⁄ℂ]) :=
    TensorProduct.congr eκT.toLinearEquiv (LinearEquiv.refl T Ω[T⁄ℂ])
  have he_ten_smul : ∀ (a : ResidueField T) (z : ResidueField T ⊗[T] Ω[T⁄ℂ]),
      e_ten (a • z) = eκT a • e_ten z := by
    intro a z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b ω =>
      change eκT (a * b) ⊗ₜ[T] ω = (eκT a * eκT b) ⊗ₜ[T] ω
      rw [map_mul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have he_ten_tmul : ∀ (i : Fin r),
      e_ten ((1 : ResidueField T) ⊗ₜ[T] D ℂ T (x i)) = (1 : κ) ⊗ₜ[T] D ℂ T (x i) := by
    intro i
    change eκT 1 ⊗ₜ[T] D ℂ T (x i) = (1 : κ) ⊗ₜ[T] D ℂ T (x i)
    rw [map_one]
  have hspan_T_res : Submodule.span (ResidueField T)
      (Set.range fun i : Fin r => (1 : ResidueField T) ⊗ₜ[T] D ℂ T (x i)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : e_ten z ∈ Submodule.span κ (Set.range fun i : Fin r => (1 : κ) ⊗ₜ[T] D ℂ T (x i)) := by
      rw [hspan_Tκ]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, hc⟩ := hz
    have hz_eq : z = ∑ i : Fin r, eκT.symm (c i) • ((1 : ResidueField T) ⊗ₜ[T] D ℂ T (x i)) := by
      apply e_ten.injective
      rw [map_sum, ← hc]
      apply Finset.sum_congr rfl
      intro i _
      rw [he_ten_smul, eκT.apply_symm_apply, he_ten_tmul]
    rw [hz_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hind_T_res : LinearIndependent (ResidueField T)
      (fun i : Fin r => (1 : ResidueField T) ⊗ₜ[T] D ℂ T (x i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j : Fin r, eκT (c j) • ((1 : κ) ⊗ₜ[T] D ℂ T (x j)) = 0 := by
      have := congrArg e_ten hc
      rw [map_sum, map_zero] at this
      simpa only [he_ten_smul, he_ten_tmul] using this
    have hci := Fintype.linearIndependent_iff.mp hind_Tκ (fun j => eκT (c j)) h0 i
    exact eκT.injective (by simpa using hci)
  have hfinrank_T' : Module.finrank (ResidueField T) (ResidueField T ⊗[T] Ω[T⁄ℂ]) = r := by
    let b_Tres : Module.Basis (Fin r) (ResidueField T) (ResidueField T ⊗[T] Ω[T⁄ℂ]) :=
      Module.Basis.mk hind_T_res hspan_T_res.ge
    rw [Module.finrank_eq_card_basis b_Tres, Fintype.card_fin]
  obtain ⟨bS, hbS⟩ := basis_of_free_of_residue_span (R := S) (M := Ω[S⁄ℂ]) rfl
    (fun i => D ℂ S (π' (x i))) hspan_Sκ
  obtain ⟨bT, hbT⟩ := basis_of_free_of_residue_span (R := T) (M := Ω[T⁄ℂ]) hfinrank_T'
    (fun i => D ℂ T (x i)) hspan_T_res
  -- Dual derivations `der_i : Derivation ℂ T T` preserve `ker π'`
  let der : Fin r → Derivation ℂ T T := fun i => (bT.coord i).compDer (D ℂ T)
  have hdx : ∀ i j : Fin r, der i (x j) = if i = j then 1 else 0 := by
    intro i j
    change bT.coord i (D ℂ T (x j)) = _
    rw [← hbT j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have hker_deriv : ∀ (i : Fin r) (f : T), f ∈ RingHom.ker π'.toRingHom →
      der i f ∈ RingHom.ker π'.toRingHom := by
    intro i f hf
    rw [RingHom.mem_ker] at hf ⊢
    have hπf : π' f = 0 := hf
    have hD0 : KaehlerDifferential.map ℂ ℂ T S (D ℂ T f) = 0 := by
      rw [KaehlerDifferential.map_D]
      change D ℂ S (π' f) = 0
      rw [hπf, map_zero]
    have hrepr : D ℂ T f = ∑ j : Fin r, der j f • bT j := by
      conv_lhs => rw [← bT.sum_repr (D ℂ T f)]
      rfl
    rw [hrepr, map_sum] at hD0
    have hsum_eq : ∑ j : Fin r, π' (der j f) • bS j = 0 := by
      convert hD0 using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hbT j, KaehlerDifferential.map_D, hbS j, ← algebraMap_smul S (der j f)]
      rfl
    exact Fintype.linearIndependent_iff.mp bS.linearIndependent (fun j => π' (der j f)) hsum_eq i
  have hD_span_T : Submodule.span T (Set.range fun i => D ℂ T (x i)) = ⊤ := by
    have : (Set.range fun i => D ℂ T (x i)) = Set.range bT := by
      ext v; simp [hbT]
    rw [this, bT.span_eq]
  have hmT_gen : maximalIdeal T = Ideal.span (Set.range x) :=
    maximalIdeal_eq_span_of_kaehler_span hresT x hx_mem hD_span_T
  have hker_ne_top : RingHom.ker π'.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ RingHom.ker π'.toRingHom := htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact zero_ne_one h1.symm
  have hker_bot : RingHom.ker π'.toRingHom = ⊥ :=
    ideal_eq_bot_of_deriv_closed hresT x hmT_gen der hdx (RingHom.ker π'.toRingHom) hker_ne_top hker_deriv
  have hπ'_inj : Function.Injective π' := (RingHom.injective_iff_ker_eq_bot π'.toRingHom).mpr hker_bot
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective π' ⟨hπ'_inj, hπ'_surj⟩)

/-- Step 4-8 abstract core: given a surjective local map `P ↠ S` from a formally smooth Noetherian
local `ℂ`-algebra `P` onto a Noetherian local `ℂ`-algebra `S` with finite free `Ω[S⁄ℂ]` and residue
field `ℂ`, cut out a smooth quotient `T = P ⧸ J` with the same Kaehler rank and deduce `FormallySmooth ℂ S`. -/
private lemma formallySmooth_of_surj_from_smooth_local
    (P S : Type*) [CommRing P] [IsNoetherianRing P] [IsLocalRing P] [Algebra ℂ P]
    [Algebra.FormallySmooth ℂ P] [Module.Finite P Ω[P⁄ℂ]] [Module.Free P Ω[P⁄ℂ]]
    [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra ℂ S]
    [Module.Finite S Ω[S⁄ℂ]] [Module.Free S Ω[S⁄ℂ]]
    [Algebra P S] [IsScalarTower ℂ P S] [IsLocalHom (algebraMap P S)]
    (hPS_surj : Function.Surjective (algebraMap P S))
    (hresS : Function.Surjective (algebraMap ℂ (ResidueField S))) :
    Algebra.FormallySmooth ℂ S := by
  classical
  let κ := ResidueField S
  -- Step 4: Set up the extension `E : Algebra.Extension ℂ S` with `E.Ring = P`
  let E : Algebra.Extension ℂ S :=
    { Ring := P
      σ := Function.surjInv hPS_surj
      algebraMap_σ := Function.surjInv_eq hPS_surj }
  have hex_E : Function.Exact (E.cotangentComplex.baseChange κ) (E.toKaehler.baseChange κ) :=
    lTensor_exact κ E.exact_cotangentComplex_toKaehler E.toKaehler_surjective
  have hsurj_E : Function.Surjective (E.toKaehler.baseChange κ) :=
    LinearMap.lTensor_surjective κ E.toKaehler_surjective
  let K_sub := LinearMap.ker (E.toKaehler.baseChange κ)
  have hK_eq_range : K_sub = LinearMap.range (E.cotangentComplex.baseChange κ) :=
    LinearMap.exact_iff.mp hex_E
  -- Step 5: Pick `k` elements `g : Fin k → E.ker` whose images form a `κ`-basis of `K_sub`
  let Φ : E.ker → (κ ⊗[S] E.CotangentSpace) :=
    fun a => (E.cotangentComplex.baseChange κ) (1 ⊗ₜ[S] Algebra.Extension.Cotangent.mk a)
  have hΦ_span : Submodule.span κ (Set.range Φ) = K_sub := by
    rw [hK_eq_range]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c w =>
        obtain ⟨a, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective w
        have h1 : (E.cotangentComplex.baseChange κ) (c ⊗ₜ[S] Algebra.Extension.Cotangent.mk a) =
            c • Φ a := by
          dsimp only [Φ]
          rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
      | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have : Module.Finite κ (κ ⊗[S] E.CotangentSpace) := by
    have : Module.Finite S E.CotangentSpace := inferInstance
    exact inferInstance
  have : Module.Finite κ K_sub := inferInstance
  obtain ⟨s_set, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent κ (Set.range Φ)
  have hs_fin : s_set.Finite := hs_ind.setFinite
  let s_fin := hs_fin.toFinset
  let k := s_fin.card
  let e_s : Fin k ≃ s_fin := (Fintype.equivFinOfCardEq (Fintype.card_coe s_fin)).symm
  have hchoose_g : ∀ i : Fin k, ∃ a : E.ker, Φ a = (e_s i).1 := fun i =>
    hs_sub (hs_fin.mem_toFinset.mp (e_s i).2)
  choose g hg using hchoose_g
  have hg_ind : LinearIndependent κ (fun i : Fin k => Φ (g i)) := by
    have hcomp : (fun i : Fin k => Φ (g i)) =
        (Subtype.val : s_set → _) ∘ (fun i => ⟨(e_s i).1, hs_fin.mem_toFinset.mp (e_s i).2⟩) := by
      funext i; exact hg i
    rw [hcomp]
    refine hs_ind.comp _ ?_
    intro i j hij
    apply e_s.injective
    exact Subtype.ext (congrArg (Subtype.val : s_set → _) hij)
  have hg_span : Submodule.span κ (Set.range fun i : Fin k => Φ (g i)) = K_sub := by
    rw [← hΦ_span, ← hs_span]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hg i]
      exact hs_fin.mem_toFinset.mp (e_s i).2
    · intro hv
      let w : s_fin := ⟨v, hs_fin.mem_toFinset.mpr hv⟩
      exact ⟨e_s.symm w, by rw [hg, e_s.apply_symm_apply]⟩
  -- Step 6: Form `J = Ideal.span {g i} ≤ ker(P → S)` and `T = P ⧸ J`
  let J : Ideal P := Ideal.span (Set.range fun i : Fin k => (g i : P))
  have hJ_le : J ≤ RingHom.ker (algebraMap P S) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (g i).2
  let T := P ⧸ J
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : P) ∈ RingHom.ker (algebraMap P S) := hJ_le (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact zero_ne_one h1.symm
  have : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  have : IsLocalRing T := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing T := Ideal.Quotient.isNoetherianRing J
  let π' : T →ₐ[ℂ] S := Ideal.Quotient.liftₐ J (IsScalarTower.toAlgHom ℂ P S) (fun a ha => hJ_le ha)
  have hπ'_surj : Function.Surjective π' := by
    intro z
    obtain ⟨p, rfl⟩ := hPS_surj z
    exact ⟨Ideal.Quotient.mk J p, rfl⟩
  let : Algebra T S := π'.toAlgebra
  have : IsScalarTower ℂ T S := ⟨fun c t s => by
    change π' (c • t) * s = c • (π' t * s)
    rw [map_smul, smul_mul_assoc]⟩
  have : IsScalarTower P T S := ⟨fun p t s => by
    simp only [Algebra.smul_def]
    change π' (Ideal.Quotient.mk J p * t) * s = algebraMap P S p * (π' t * s)
    rw [map_mul, mul_assoc]
    rfl⟩
  have hresT_ker : maximalIdeal T ≤ RingHom.ker (algebraMap T κ) := by
    intro t ht
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    have hp_not_unit : ¬ IsUnit p := fun hp =>
      (IsLocalRing.mem_maximalIdeal _).mp ht (hp.map (Ideal.Quotient.mk J))
    have hs_not_unit : ¬ IsUnit (algebraMap P S p) := fun hu =>
      hp_not_unit (IsLocalHom.map_nonunit p hu)
    have hs_mem : algebraMap P S p ∈ maximalIdeal S :=
      (IsLocalRing.mem_maximalIdeal _).mpr hs_not_unit
    change IsLocalRing.residue S (algebraMap P S p) = 0
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hs_mem
  -- Step 7: Prove `Algebra.FormallySmooth ℂ T` via Jacobian criterion
  have hT_smooth : Algebra.FormallySmooth ℂ T := by
    rw [Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange (R := ℂ) (S := T) P κ
      Ideal.Quotient.mk_surjective (IsNoetherian.noetherian _) hresT_ker]
    let vJ : Fin k → κ ⊗[P] RingHom.ker (algebraMap P T) := fun i =>
      (1 : κ) ⊗ₜ[P] ⟨(g i : P), by
        rw [RingHom.mem_ker]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)⟩
    have hvJ_span : Submodule.span κ (Set.range vJ) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c u =>
        have huJ : u.1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp u.2)
        rw [Ideal.mem_span_range_iff_exists_fun] at huJ
        obtain ⟨a, ha⟩ := huJ
        have hu_eq : u = ∑ i : Fin k, a i • (⟨(g i : P), by
            rw [RingHom.mem_ker]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (s := Set.range fun j : Fin k => (g j : P)) ⟨i, rfl⟩)⟩ :
            RingHom.ker (algebraMap P T)) := by
          ext; simpa [smul_eq_mul] using ha.symm
        rw [hu_eq, TensorProduct.tmul_sum]
        apply Submodule.sum_mem
        intro i _
        rw [TensorProduct.tmul_smul, ← algebraMap_smul κ (a i)]
        have hsm : c ⊗ₜ[P] (⟨(g i : P), by
            rw [RingHom.mem_ker]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (s := Set.range fun j : Fin k => (g j : P)) ⟨i, rfl⟩)⟩ :
            RingHom.ker (algebraMap P T)) = c • vJ i := by
          simp [vJ, TensorProduct.smul_tmul']
        rw [hsm]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      | add x y hx hy => exact Submodule.add_mem _ hx hy
    let e_cancel : κ ⊗[S] E.CotangentSpace ≃ₗ[κ] κ ⊗[P] Ω[P⁄ℂ] :=
      AlgebraTensorModule.cancelBaseChange P S κ κ Ω[P⁄ℂ]
    have hcomp_eq : ∀ i : Fin k,
        cotangentComplexBaseChange ℂ T P κ (vJ i) = e_cancel (Φ (g i)) := by
      intro i
      dsimp only [vJ, Φ, e_cancel]
      rw [cotangentComplexBaseChange_tmul, one_smul]
      change (1 : κ) ⊗ₜ[P] D ℂ P (g i : P) =
        AlgebraTensorModule.cancelBaseChange P S κ κ Ω[P⁄ℂ]
          ((E.cotangentComplex.baseChange κ) (1 ⊗ₜ[S] Algebra.Extension.Cotangent.mk (g i)))
      simp only [LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk]
      change (1 : κ) ⊗ₜ[P] D ℂ P (g i : P) =
        AlgebraTensorModule.cancelBaseChange P S κ κ Ω[P⁄ℂ]
          ((1 : κ) ⊗ₜ[S] ((1 : S) ⊗ₜ[P] D ℂ P (g i : P)))
      rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    have hvJ_ind : LinearIndependent κ (cotangentComplexBaseChange ℂ T P κ ∘ vJ) := by
      have : cotangentComplexBaseChange ℂ T P κ ∘ vJ = e_cancel ∘ (fun i => Φ (g i)) :=
        funext hcomp_eq
      rw [this]
      exact (e_cancel.linearIndependent_iff e_cancel.ker).mpr hg_ind
    exact injective_of_span_of_linearIndependent _ vJ hvJ_span hvJ_ind
  -- Step 8: Compare ranks of `Ω[T⁄ℂ]` and `Ω[S⁄ℂ]` via `κ`
  have : Module.Finite T Ω[T⁄ℂ] := by
    have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange ℂ P T) :=
      KaehlerDifferential.mapBaseChange_surjective ℂ P T Ideal.Quotient.mk_surjective
    have : Module.Finite T (T ⊗[P] Ω[P⁄ℂ]) := inferInstance
    exact Module.Finite.of_surjective _ hsurj
  have : Module.Projective T Ω[T⁄ℂ] := ((Algebra.formallySmooth_iff ℂ T).mp hT_smooth).1
  have : Module.Flat T Ω[T⁄ℂ] := inferInstance
  have : Module.Free T Ω[T⁄ℂ] := Module.free_of_flat_of_isLocalRing
  have hfinrank_T : Module.finrank κ (κ ⊗[T] Ω[T⁄ℂ]) = Module.finrank κ (κ ⊗[S] Ω[S⁄ℂ]) := by
    let ET : Algebra.Extension ℂ T :=
      { Ring := P
        σ := Function.surjInv Ideal.Quotient.mk_surjective
        algebraMap_σ := Function.surjInv_eq Ideal.Quotient.mk_surjective }
    have hex_ET : Function.Exact (ET.cotangentComplex.baseChange κ) (ET.toKaehler.baseChange κ) :=
      lTensor_exact κ ET.exact_cotangentComplex_toKaehler ET.toKaehler_surjective
    have hsurj_ET : Function.Surjective (ET.toKaehler.baseChange κ) :=
      LinearMap.lTensor_surjective κ ET.toKaehler_surjective
    let eT : κ ⊗[T] ET.CotangentSpace ≃ₗ[κ] κ ⊗[P] Ω[P⁄ℂ] :=
      AlgebraTensorModule.cancelBaseChange P T κ κ Ω[P⁄ℂ]
    let eS : κ ⊗[S] E.CotangentSpace ≃ₗ[κ] κ ⊗[P] Ω[P⁄ℂ] :=
      AlgebraTensorModule.cancelBaseChange P S κ κ Ω[P⁄ℂ]
    have hdim_tot : Module.finrank κ (κ ⊗[T] ET.CotangentSpace) =
        Module.finrank κ (κ ⊗[S] E.CotangentSpace) :=
      (eT.trans eS.symm).finrank_eq
    have hdim_S : Module.finrank κ (κ ⊗[S] Ω[S⁄ℂ]) + Module.finrank κ K_sub =
        Module.finrank κ (κ ⊗[S] E.CotangentSpace) := by
      have h := LinearMap.finrank_range_add_finrank_ker (E.toKaehler.baseChange κ)
      rw [LinearMap.range_eq_top.mpr hsurj_E, finrank_top] at h
      exact h
    have hdim_T : Module.finrank κ (κ ⊗[T] Ω[T⁄ℂ]) +
        Module.finrank κ (LinearMap.ker (ET.toKaehler.baseChange κ)) =
        Module.finrank κ (κ ⊗[T] ET.CotangentSpace) := by
      have h := LinearMap.finrank_range_add_finrank_ker (ET.toKaehler.baseChange κ)
      rw [LinearMap.range_eq_top.mpr hsurj_ET, finrank_top] at h
      exact h
    have hker_eq : (LinearMap.ker (ET.toKaehler.baseChange κ)).map eT.toLinearMap =
        K_sub.map eS.toLinearMap := by
      rw [LinearMap.exact_iff.mp hex_ET, ← hg_span]
      apply le_antisymm
      · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
        have hmem : eT ((ET.cotangentComplex.baseChange κ) z) ∈
            Submodule.span κ (Set.range fun i => eS (Φ (g i))) := by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul c w =>
            obtain ⟨u, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective w
            have huJ : u.1 ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (RingHom.mem_ker.mp u.2)
            rw [Ideal.mem_span_range_iff_exists_fun] at huJ
            obtain ⟨a, ha⟩ := huJ
            have hu_eq : u.1 = ∑ i : Fin k, a i * (g i : P) := by simpa [smul_eq_mul] using ha.symm
            have hval : eT ((ET.cotangentComplex.baseChange κ) (c ⊗ₜ[T] Algebra.Extension.Cotangent.mk u)) =
                c ⊗ₜ[P] D ℂ P u.1 := by
              simp only [LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk]
              change AlgebraTensorModule.cancelBaseChange P T κ κ Ω[P⁄ℂ]
                  (c ⊗ₜ[T] ((1 : T) ⊗ₜ[P] D ℂ P u.1)) = c ⊗ₜ[P] D ℂ P u.1
              rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
            rw [hval, hu_eq, map_sum, TensorProduct.tmul_sum]
            apply Submodule.sum_mem
            intro i _
            rw [Derivation.leibniz, TensorProduct.tmul_add,
              TensorProduct.tmul_smul, TensorProduct.tmul_smul]
            have hg0 : (g i : P) • c = 0 := by
              rw [Algebra.smul_def]
              have : algebraMap P κ (g i : P) = 0 := by
                rw [IsScalarTower.algebraMap_apply P S κ, RingHom.mem_ker.mp (g i).2, map_zero]
              rw [this, zero_mul]
            have hterm2 : (g i : P) • (c ⊗ₜ[P] D ℂ P (a i)) = 0 := by
              rw [TensorProduct.smul_tmul', hg0, TensorProduct.zero_tmul]
            rw [hterm2, add_zero, ← algebraMap_smul κ (a i)]
            have heS : (1 : κ) ⊗ₜ[P] D ℂ P (g i : P) = eS (Φ (g i)) := by
              dsimp only [Φ, eS]
              simp only [LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk]
              change (1 : κ) ⊗ₜ[P] D ℂ P (g i : P) =
                AlgebraTensorModule.cancelBaseChange P S κ κ Ω[P⁄ℂ]
                  ((1 : κ) ⊗ₜ[S] ((1 : S) ⊗ₜ[P] D ℂ P (g i : P)))
              rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
            have hsm : c ⊗ₜ[P] D ℂ P (g i : P) = c • eS (Φ (g i)) := by
              rw [← heS, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            rw [hsm]
            exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        rw [Submodule.map_span]
        have himg : (eS.toLinearMap '' Set.range fun i => Φ (g i)) = Set.range fun i => eS (Φ (g i)) := by
          ext v; simp [Set.mem_image, Set.mem_range]
        rw [himg]
        exact hmem
      · rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨(ET.cotangentComplex.baseChange κ) (1 ⊗ₜ[T] Algebra.Extension.Cotangent.mk
          ⟨(g i : P), RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (s := Set.range fun j : Fin k => (g j : P)) ⟨i, rfl⟩))⟩),
          ⟨_, rfl⟩, ?_⟩
        dsimp only [Φ, eT, eS]
        simp only [LinearMap.baseChange_tmul, Algebra.Extension.cotangentComplex_mk]
        change AlgebraTensorModule.cancelBaseChange P T κ κ Ω[P⁄ℂ]
            ((1 : κ) ⊗ₜ[T] ((1 : T) ⊗ₜ[P] D ℂ P (g i : P))) =
          AlgebraTensorModule.cancelBaseChange P S κ κ Ω[P⁄ℂ]
            ((1 : κ) ⊗ₜ[S] ((1 : S) ⊗ₜ[P] D ℂ P (g i : P)))
        rw [AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
          one_smul, one_smul]
    have hker_dim : Module.finrank κ (LinearMap.ker (ET.toKaehler.baseChange κ)) = Module.finrank κ K_sub := by
      have h1 := (eT.submoduleMap (LinearMap.ker (ET.toKaehler.baseChange κ))).finrank_eq
      have h2 := (eS.submoduleMap K_sub).finrank_eq
      rw [h1, hker_eq, ← h2]
    omega
  exact formallySmooth_of_surj_same_kaehler_finrank T S hπ'_surj hresS hresT_ker hfinrank_T

/-- Main local theorem: for a finite-type `ℂ`-algebra `A` with projective `Ω[A⁄ℂ]`,
the localization at every maximal ideal `m` is formally smooth over `ℂ`. -/
private lemma formallySmooth_at_maximal (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [Module.Projective A Ω[A⁄ℂ]]
    (m : Ideal A) [m.IsMaximal] :
    Algebra.FormallySmooth ℂ (Localization.AtPrime m) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let S := Localization.AtPrime m
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing m.primeCompl S inferInstance
  -- Step 1: Residue field `κ = ResidueField S` has `algebraMap ℂ κ` surjective (Nullstellensatz)
  let κ := ResidueField S
  have hresS : Function.Surjective (algebraMap ℂ κ) := by
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Algebra.FiniteType ℂ (A ⧸ m) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ m) Ideal.Quotient.mk_surjective
    have : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ m)
    have : Algebra.IsIntegral ℂ (A ⧸ m) := Algebra.IsIntegral.of_finite ℂ (A ⧸ m)
    have hsurj1 : Function.Surjective (algebraMap ℂ (A ⧸ m)) :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ m)).2
    have hsurj2 : Function.Surjective (algebraMap (A ⧸ m) κ) := by
      intro z
      obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl w
      have hs0 : Ideal.Quotient.mk m (s : A) ≠ 0 := by
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem]; exact s.2
      let q : A ⧸ m := Ideal.Quotient.mk m a * (Ideal.Quotient.mk m (s : A))⁻¹
      refine ⟨q, ?_⟩
      have hne : algebraMap (A ⧸ m) κ (Ideal.Quotient.mk m (s : A)) ≠ 0 :=
        (map_ne_zero (algebraMap (A ⧸ m) κ)).mpr hs0
      apply mul_right_cancel₀ hne
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
      have hs_eq : algebraMap (A ⧸ m) κ (Ideal.Quotient.mk m (s : A)) =
          IsLocalRing.residue S (algebraMap A S (s : A)) := rfl
      have ha_eq : algebraMap (A ⧸ m) κ (Ideal.Quotient.mk m a) =
          IsLocalRing.residue S (algebraMap A S a) := rfl
      dsimp only
      rw [hs_eq, ha_eq, ← map_mul, IsLocalization.mk'_spec]
    have hcomp : algebraMap ℂ κ = (algebraMap (A ⧸ m) κ).comp (algebraMap ℂ (A ⧸ m)) :=
      RingHom.ext fun c => by rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    rw [hcomp]
    exact hsurj2.comp hsurj1
  -- Step 2: `Ω[S⁄ℂ]` is finite and free over `S`
  have : Module.Finite S Ω[S⁄ℂ] := by
    have : Module.Finite A Ω[A⁄ℂ] := inferInstance
    have iso := (IsLocalizedModule.iso m.primeCompl (KaehlerDifferential.map ℂ ℂ A S)).extendScalarsOfIsLocalization m.primeCompl S
    exact Module.Finite.equiv iso
  have : Module.Flat S Ω[S⁄ℂ] := by
    have : Module.Flat A Ω[A⁄ℂ] := inferInstance
    have iso := (IsLocalizedModule.iso m.primeCompl (KaehlerDifferential.map ℂ ℂ A S)).extendScalarsOfIsLocalization m.primeCompl S
    exact Module.Flat.of_linearEquiv iso.symm
  have : Module.Free S Ω[S⁄ℂ] := Module.free_of_flat_of_isLocalRing
  -- Step 3: Present `A` as a quotient of `MvPolynomial (Fin N) ℂ`, localize at `q = m.comap π₀`
  obtain ⟨N, π₀, hπ₀⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ A)
  let R₀ := MvPolynomial (Fin N) ℂ
  let q : Ideal R₀ := m.comap π₀
  have : q.IsMaximal := Ideal.comap_isMaximal_of_surjective π₀ hπ₀
  let P := Localization.AtPrime q
  have : IsNoetherianRing P := IsLocalization.isNoetherianRing q.primeCompl P inferInstance
  have : Algebra.FormallySmooth ℂ P := Algebra.FormallySmooth.comp ℂ R₀ P
  have : Module.Projective P Ω[P⁄ℂ] := ((Algebra.formallySmooth_iff ℂ P).mp inferInstance).1
  have : Module.Free P Ω[P⁄ℂ] := Module.free_of_flat_of_isLocalRing
  have : Module.Finite P Ω[P⁄ℂ] := by
    have iso := (IsLocalizedModule.iso q.primeCompl (KaehlerDifferential.map ℂ ℂ R₀ P)).extendScalarsOfIsLocalization q.primeCompl P
    exact Module.Finite.equiv iso
  have hmaps : ∀ y : q.primeCompl, IsUnit (((IsScalarTower.toAlgHom ℂ A S).comp π₀) y) := fun y =>
    IsLocalization.map_units S (⟨π₀ y.1, y.2⟩ : m.primeCompl)
  let π : P →ₐ[ℂ] S := IsLocalization.liftAlgHom (M := q.primeCompl) (f := (IsScalarTower.toAlgHom ℂ A S).comp π₀) hmaps
  have hπ_surj : Function.Surjective π := by
    intro z
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective m.primeCompl z
    obtain ⟨a₀, rfl⟩ := hπ₀ a
    obtain ⟨s₀, hs₀⟩ := hπ₀ (s : A)
    have hs₀_mem : s₀ ∈ q.primeCompl := by
      change π₀ s₀ ∉ m
      rw [hs₀]; exact s.2
    refine ⟨IsLocalization.mk' P a₀ ⟨s₀, hs₀_mem⟩, ?_⟩
    have h1 : π (IsLocalization.mk' P a₀ ⟨s₀, hs₀_mem⟩) * algebraMap A S (s : A) =
        algebraMap A S (π₀ a₀) := by
      have hmul : π (IsLocalization.mk' P a₀ ⟨s₀, hs₀_mem⟩) * π (algebraMap R₀ P s₀) =
          π (algebraMap R₀ P a₀) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      simpa [π, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, hs₀] using hmul
    have hunit : IsUnit (algebraMap A S (s : A)) := IsLocalization.map_units S s
    apply hunit.mul_right_cancel
    rw [IsLocalization.mk'_spec, h1]
  let : Algebra P S := π.toAlgebra
  have : IsScalarTower ℂ P S := IsScalarTower.of_algebraMap_eq' π.comp_algebraMap.symm
  have : IsLocalHom (algebraMap P S) := by
    constructor
    intro u hu
    by_contra hnu
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl u
    have hrq : r ∈ q := by
      by_contra hrnq
      exact hnu ((IsLocalization.AtPrime.isUnit_mk'_iff P q r s).mpr hrnq)
    have hπr : π₀ r ∈ m := hrq
    have hπu_mem : algebraMap P S (IsLocalization.mk' P r s) ∈ maximalIdeal S := by
      have h1 : π (IsLocalization.mk' P r s) * algebraMap A S (π₀ s.1) =
          algebraMap A S (π₀ r) := by
        have hmul : π (IsLocalization.mk' P r s) * π (algebraMap R₀ P s.1) =
            π (algebraMap R₀ P r) := by
          rw [← map_mul, IsLocalization.mk'_spec]
        simpa [π, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq] using hmul
      have hmem1 : algebraMap A S (π₀ r) ∈ maximalIdeal S :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff S m (π₀ r)).mpr hπr
      obtain ⟨v, hv⟩ := IsLocalization.map_units S (⟨π₀ s.1, s.2⟩ : m.primeCompl)
      have h2 : algebraMap P S (IsLocalization.mk' P r s) =
          algebraMap A S (π₀ r) * (v⁻¹ : Sˣ) := by
        apply v.isUnit.mul_right_cancel
        rw [mul_assoc, Units.inv_mul, mul_one, hv]
        exact h1
      rw [h2]
      exact Ideal.mul_mem_right _ _ hmem1
    exact ((IsLocalRing.mem_maximalIdeal _).mp hπu_mem) hu
  exact formallySmooth_of_surj_from_smooth_local P S hπ_surj hresS

end OMA.NakaiH2Step

theorem OMA.solution : OMA.R_wp_nakai_conjecture_R2_H1_R1.H2 := by
  intro A _ _ _ _ _
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  refine Module.subsingleton_of_localization_maximal
    (fun (m : Ideal A) (_ : m.IsMaximal) => Algebra.H1Cotangent ℂ (Localization.AtPrime m))
    (fun (m : Ideal A) (_ : m.IsMaximal) => Algebra.H1Cotangent.map ℂ ℂ A (Localization.AtPrime m))
    (fun m _ => ?_)
  have : Algebra.FormallySmooth ℂ (Localization.AtPrime m) :=
    OMA.NakaiH2Step.formallySmooth_at_maximal A m
  exact Algebra.FormallySmooth.subsingleton_h1Cotangent
