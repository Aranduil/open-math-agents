import OMAReductions.R_wp_skolem_problem_R2_H1_R1
import Mathlib

/-!
用超越基延拓数域嵌入，从共轭模长估计推出相对射影高度上界。
按项数下降的论证改编自 Luke Sernau 对 Alpöge 等人证明的形式化，
其中高度统一使用 Mathlib 的相对高度。
https://github.com/lsernau/abc-lean/blob/main/src/New/Corollaries/PowerSum/LowerBound.lean
Copyright 2026 Anthropic, PBC. Apache-2.0.
-/
noncomputable section
open Cardinal IsAlgClosed Module NumberField IntermediateField Height Real
open scoped Cardinal
namespace SkolemHeight
theorem iso {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (R : Type) [Field R] [Countable R] [Algebra R K] [Algebra R L]
    (hK : ℵ₀ < #K) (h : #K = #L) :
    ∃ φ : K →+* L, ∀ r, φ (algebraMap R K r) = algebraMap R L r := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have eq : #s = #t := (cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    mk_le_aleph0 hK).symm.trans (h.trans
      (cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 (hK.trans_eq h)))
  obtain ⟨e⟩ := Cardinal.eq.mp eq
  have := isAlgClosure_of_transcendence_basis _ hs
  have := isAlgClosure_of_transcendence_basis _ ht
  let u : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R]
      Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨(IsAlgClosure.equivOfEquiv K L u.toRingEquiv).toRingHom, fun r => ?_⟩
  have aux := IsAlgClosure.equivOfEquiv_algebraMap K L u.toRingEquiv (algebraMap R _ r)
  have he : u.toRingEquiv (algebraMap R _ r) = algebraMap R _ r := u.commutes r
  rw [he] at aux
  exact aux

theorem extend {K : IntermediateField ℚ ℂ} [NumberField K] (f : K →+* ℂ) :
    ∃ φ : ℂ →+* ℂ, ∀ x : K, φ x = f x := by
  have : Countable K := ((Module.finBasis ℚ K).equivFun.toEquiv.toEmbedding).countable
  exact @iso ℂ ℂ _ _ _ _ K _ _ (inferInstance : Algebra K ℂ) f.toAlgebra
    (by rw [mk_complex]; exact aleph0_lt_continuum) rfl

theorem heightBound {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {x : ι → K} (nz : x ≠ 0) (hx : ∀ i, IsIntegral ℤ (x i)) {B : ℝ}
    (le : ∀ φ : K →+* ℂ, ∀ i, ‖φ (x i)‖ ≤ B) :
    logHeight x ≤ finrank ℚ K * log B := by
  classical
  obtain ⟨i, ne⟩ := Function.ne_iff.mp nz
  have : Nonempty ι := ⟨i⟩
  let y : ι → 𝓞 K := fun i => ⟨x i, hx i⟩
  have ny : y ≠ 0 := fun h => ne (congrArg (fun w : ι → 𝓞 K => (w i : K)) h)
  have fi : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ 1 := by
    let d := (Ideal.span (Set.range y)).absNorm
    have h : (d : ℝ) * (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) = 1 :=
      NumberField.absNorm_mul_finprod_finitePlace_eq_one ny
    have dpos : 0 < d := Nat.pos_of_ne_zero (fun hd => by simp [hd] at h)
    exact le_of_mul_le_mul_left (h.trans_le (by rw [mul_one]; exact_mod_cast dpos)) (by positivity)
  have arch (v : InfinitePlace K) : (⨆ i, v (x i)) ≤ B := by
    simp only [← InfinitePlace.norm_embedding_eq]
    exact ciSup_le (le v.embedding)
  rw [logHeight_eq_log_mulHeight, ← Real.log_pow]
  apply log_le_log (mulHeight_pos _)
  rw [NumberField.mulHeight_eq nz, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have bound : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ≤ ∏ v : InfinitePlace K, B ^ v.mult :=
    Finset.prod_le_prod (fun v _ => pow_nonneg (le_ciSup_of_le (Set.finite_range _).bddAbove i (show 0 ≤ v (x i) by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)) _)
      (fun v _ => pow_le_pow_left₀ (le_ciSup_of_le (Set.finite_range _).bddAbove i (show 0 ≤ v (x i) by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)) (arch v) _)
  apply le_trans _ bound
  refine mul_le_of_le_one_right ?_ fi
  exact Finset.prod_nonneg fun v _ => pow_nonneg (le_ciSup_of_le (Set.finite_range _).bddAbove i
    (show 0 ≤ v (x i) by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)) _


theorem compositumBound {ι : Type} [Fintype ι] {F : ι → IntermediateField ℚ ℂ} {n : ℕ}
    (degree : ∀ i, finrank ℚ (F i) ≤ n) : finrank ℚ ↥(⨆ i, F i) ≤ n ^ Fintype.card ι := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact IntermediateField.finrank_bot.le
  | cons i s hi ih => grw [Finset.sup_cons, Finset.card_cons, pow_succ', finrank_sup_le, ih, degree]

theorem fieldBounds {s N : ℕ} (b : Fin s → ℂ) (hn : 1 ≤ N) (hs : s ≤ N)
    (hb : ∀ i, IsIntegral ℤ (b i) ∧ finrank ℚ ℚ⟮b i⟯ ≤ N) :
    FiniteDimensional ℚ (adjoin ℚ (Set.range b)) ∧ finrank ℚ (adjoin ℚ (Set.range b)) ≤ N ^ N := by
  refine ⟨finiteDimensional_adjoin (Set.forall_mem_range.2 fun i => (hb i).1.tower_top), ?_⟩
  rw [← Set.iUnion_singleton_eq_range, adjoin_iUnion]
  exact (compositumBound (F := fun i => ℚ⟮b i⟯) fun i => (hb i).2).trans
    (Nat.pow_le_pow_right hn ((Fintype.card_fin s).trans_le hs))

theorem integralMem {s : ℕ} {b : Fin s → ℂ} (hb : ∀ i, IsIntegral ℤ (b i))
    {z : ℂ} (h : z ∈ Algebra.adjoin ℤ (Set.range b)) :
    z ∈ adjoin ℚ (Set.range b) ∧ IsIntegral ℤ z := by
  let K := adjoin ℚ (Set.range b)
  have sub : Algebra.adjoin ℤ (Set.range b) ≤ K.toSubalgebra.restrictScalars ℤ :=
    Algebra.adjoin_le (subset_adjoin ℚ _)
  have sub' : Algebra.adjoin ℤ (Set.range b) ≤ integralClosure ℤ ℂ :=
    Algebra.adjoin_le (Set.forall_mem_range.2 hb)
  exact ⟨sub h, sub' h⟩

theorem pull {K : IntermediateField ℚ ℂ} (x : K) (h : IsIntegral ℤ (x : ℂ)) :
    IsIntegral ℤ x := (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h

theorem top_iff {K : IntermediateField ℚ ℂ} {T : Set K} :
    adjoin ℚ T = ⊤ ↔ adjoin ℚ (Subtype.val '' T) = K := by
  have h := IntermediateField.lift_inj (F := K) (adjoin ℚ T) ⊤
  rw [lift_adjoin ℚ K T, lift_top ℚ K] at h
  exact h.symm

theorem generate {s : ℕ} (b : Fin s → ℂ) :
    adjoin ℚ (Set.range fun i =>
      (⟨b i, subset_adjoin ℚ _ (Set.mem_range_self i)⟩ : adjoin ℚ (Set.range b))) = ⊤ := by
  rw [top_iff, ← Set.range_comp]
  rfl

end SkolemHeight

noncomputable section
open NumberField Module Height Finset IntermediateField
namespace SkolemHeight

theorem descent {K : Type} [Field K] [NumberField K] {N m : ℕ} {C A : ℝ}
    (one : 1 ≤ C)
    (short : ∀ (ι : Type) [Fintype ι], Fintype.card ι < N → ∀ (b c : ι → K),
      (∀ i, b i ≠ 0) → (∀ i, ¬IsOfFinOrder (b i)) → (∀ i, c i ≠ 0) →
      let h := Height.logHeight (fun o : Option ι => o.elim 1 c)
      1 + h ≤ A → ∑ i, c i * b i ^ m = -1 →
      ∃ z : ι → K, z ≠ 0 ∧ ∑ i, z i * b i ^ m = 0 ∧ 1 + Height.logHeight z ≤ C * (1 + h))
    {ι : Type} [Fintype ι] (a b : ι → K) (card : Fintype.card ι ≤ N)
    (hb : ∀ i, b i ≠ 0) (nd : ∀ i j, IsOfFinOrder (b i / b j) → i = j)
    (ha : a ≠ 0) (a_le : C ^ Fintype.card ι * (1 + logHeight a) ≤ A) :
    ∑ i, a i * b i ^ m ≠ 0 := by
  classical
  induction size : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ r ih =>
    intro relation
    obtain ⟨j, hj : a j ≠ 0⟩ := Function.ne_iff.mp ha
    let t := {i ∈ univ.erase j | a i ≠ 0}
    let c (i : t) := a i / a j
    let d (i : t) := b i / b j
    have fewer : Fintype.card t < r :=
      size ▸ Fintype.card_subtype_lt (x := j) (by simp [t])
    have rest : ∑ i ∈ t, a i * b i ^ m = -(a j * b j ^ m) := by
      rw [sum_filter_of_ne fun _ _ => left_ne_zero_of_mul, sum_erase_eq_sub (mem_univ j)]
      rw [relation, zero_sub]
    have eq : ∑ i, c i * d i ^ m = -1 := by
      rw [← sum_coe_sort] at rest
      simp only [c, d, div_pow, div_mul_div_comm, ← sum_div, rest]
      simp [hj, hb]
    have ne (i : t) : d i ≠ 0 := div_ne_zero (hb i) (hb j)
    have inf (i : t) : ¬IsOfFinOrder (d i) := fun h =>
      (mem_erase.mp (mem_filter.mp i.2).1).1 (nd i j h)
    have cn (i : t) : c i ≠ 0 := div_ne_zero (mem_filter.mp i.2).2 hj
    let f : Option t → ι := fun o => o.elim j Subtype.val
    have cnorm : (fun o : Option t => o.elim (1 : K) c) = (a j)⁻¹ • (a ∘ f) := by
      funext o
      cases o <;> simp [c, f, hj, div_eq_mul_inv, mul_comm]
    have cheight : logHeight (fun o : Option t => o.elim (1 : K) c) ≤ logHeight a := by
      rw [cnorm, logHeight_smul_eq_logHeight _ (inv_ne_zero hj)]
      exact logHeight_comp_le f a
    have lim : 1 + logHeight (fun o : Option t => o.elim (1 : K) c) ≤ A :=
      (add_le_add_right cheight 1).trans ((le_mul_of_one_le_left
        (add_nonneg zero_le_one (logHeight_nonneg _)) (one_le_pow₀ one)).trans a_le)
    obtain ⟨z,hz,rel,small⟩ := short t (fewer.trans_le (size ▸ card : r ≤ N)) d c ne inf cn lim eq
    have nd' (i k : t) (h : IsOfFinOrder (d i / d k)) : i = k := by
      apply Subtype.ext
      exact nd i k (by simpa only [d, div_div_div_cancel_right₀ (hb j)] using h)
    have room : C ^ Fintype.card t * (1 + logHeight z) ≤ A := by
      have hnn := logHeight_nonneg a
      grw [small, cheight, ← mul_assoc, ← pow_succ, pow_le_pow_right₀ one fewer]
      exact size ▸ a_le
    exact ih _ fewer z d (fewer.le.trans (size ▸ card : r ≤ N)) ne nd' hz room rfl rel
end SkolemHeight

open SkolemHeight
theorem OMA.solution : OMA.R_wp_skolem_problem_R2_H1_R1.H3 := by
  intro shorten N m s b a card large nz nd alg mem bound rel i
  have hn : 1 ≤ N := (Nat.zero_lt_of_lt i.isLt).trans_le card
  let K := adjoin ℚ (Set.range b)
  obtain ⟨finite, deg⟩ := fieldBounds b hn card alg
  have : NumberField K := { to_finiteDimensional := finite }
  let v (j) : K := ⟨b j, subset_adjoin ℚ _ (Set.mem_range_self j)⟩
  have am (j) := integralMem (b := b) (fun k => (alg k).1) (mem j)
  let u (j) : K := ⟨a j, (am j).1⟩
  have sources : ∃ T : Set K, adjoin ℚ T = ⊤ ∧ ∀ t ∈ T, IsIntegral ℤ t ∧
      ∀ φ : K →+* ℂ, ‖φ t‖ ≤ m := by
    refine ⟨Set.range v, generate b, Set.forall_mem_range.mpr fun j => ⟨pull _ (alg j).1, ?_⟩⟩
    intro φ
    obtain ⟨ψ,eq⟩ := SkolemHeight.extend φ
    rw [← eq]
    exact (bound ψ j).1
  have vn (j) : v j ≠ 0 := fun h => nz j (congrArg K.val h)
  have vd (j k) (h : IsOfFinOrder (v j / v k)) : j = k := by
    apply nd
    have hh : IsOfFinOrder (K.val (v j / v k)) := K.val.toMonoidHom.isOfFinOrder h
    rw [map_div₀] at hh
    exact hh
  have rel' : ∑ j, u j * v j ^ m = 0 := by
    apply K.val.injective
    simp only [map_sum, map_mul, map_pow, map_zero]
    exact rel
  by_contra ne
  have un : u ≠ 0 := fun h => ne (congrArg K.val (congrFun h i))
  let C : ℝ := ↑(2 ^ (2 ^ (2 ^ (N + 20))) : ℕ)
  let B : ℝ := N * (N.factorial * ((m : ℝ) ^ N * m ^ N) ^ N * m ^ N)
  have powpos (k : ℕ) : (1 : ℝ) ≤ ↑(2 ^ k : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have one : 1 ≤ C := powpos _
  have hh : logHeight u ≤ finrank ℚ K * Real.log B := by
    apply heightBound un (fun j => pull _ (am j).2)
    intro φ j
    obtain ⟨ψ,eq⟩ := SkolemHeight.extend φ
    rw [← eq]
    exact (bound ψ j).2
  have lim : C ^ Fintype.card (Fin s) * (1 + logHeight u) ≤
      C ^ N * (1 + finrank ℚ K * Real.log B) := by
    have pos := logHeight_nonneg u
    exact mul_le_mul (pow_le_pow_right₀ one ((Fintype.card_fin s).trans_le card))
      (add_le_add_right hh _) (by positivity) (by positivity)
  exact descent one (shorten N m hn large K deg sources) u v ((Fintype.card_fin s).trans_le card)
    vn vd un lim rel'
