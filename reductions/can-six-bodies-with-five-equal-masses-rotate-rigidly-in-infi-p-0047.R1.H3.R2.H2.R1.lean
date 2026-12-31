import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2
import Mathlib.Tactic.LinearCombination

-- Credit: @jobiweiss
-- Uses my inertia calculation from #403523 and the planar Gram identity from #401638.
namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2_H2_R1
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter
private theorem rowIdentity (q : Fin 6 → Vec2) (c : Fin 6 → ℝ)
    (hc : ∑ j, c j • q j = 0) (i : Fin 6) :
    ∑ j, c j * ‖q j - q i‖ ^ 2 =
      (∑ j, c j * ‖q j‖ ^ 2) + (∑ j, c j) * ‖q i‖ ^ 2 := by
  have h := congrArg (fun z => inner ℝ z (q i)) hc
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  have z : ∑ j, c j * (2 * inner ℝ (q j) (q i)) = 0 := by
    simp_rw [mul_left_comm (c _) 2, ← Finset.mul_sum, h, mul_zero]
  linarith

-- Gram determinant for three planar vectors.
private theorem gram (a b c : Vec2) :
    (‖c‖^2 * inner ℝ a b - inner ℝ a c * inner ℝ b c)^2 =
    (‖c‖^2 * ‖a‖^2 - (inner ℝ a c)^2) * (‖c‖^2 * ‖b‖^2 - (inner ℝ b c)^2) := by
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two,
    Real.norm_eq_abs]
  ring


-- Recenter at the mass centre of the five retained labels.
private theorem frame (m : Fin 6 → ℝ) (hm : ∀ i, 0 < m i) (k : Fin 6)
    (Q : ℕ → Fin 6 → Vec2)
    (hc : ∀ n, ∑ i, m i • Q n i = 0)
    (hi : ∀ n, ∑ i, m i * ‖Q n i‖ ^ 2 = 1)
    (fix : ∀ i j, i ≠ k → j ≠ k → ∀ n, ‖Q n i - Q n j‖^2 = ‖Q 0 i - Q 0 j‖^2) :
    ∃ W : ℕ → Fin 6 → Vec2, (∀ n i j, W n i - W n j = Q n i - Q n j) ∧
      ∀ i n, ‖W n i‖^2 = ‖W 0 i‖^2 := by
  let c (i : Fin 6) := if i = k then (0 : ℝ) else m i
  let S := ∑ i, c i
  have sp : 0 < S := by
    obtain ⟨j,hj⟩ := exists_ne k
    exact Finset.sum_pos' (fun i _ => by unfold c; split <;> simp [le_of_lt (hm i)])
      ⟨j,Finset.mem_univ _,by simpa [c,hj] using hm j⟩
  have splitm (i) : m i = c i + (if i = k then m k else 0) := by
    by_cases h : i = k <;> simp [c,h]
  have total : ∑ i, m i = S + m k := by
    conv_lhs => arg 2; ext i; rw [splitm i]
    simp [Finset.sum_add_distrib,S]
  let W (n : ℕ) (i : Fin 6) := Q n i + (m k / S) • Q n k
  have diff (n i j) : W n i - W n j = Q n i - Q n j := by simp [W]
  refine ⟨W,diff,?_⟩
  have cw (n) : ∑ i, c i • W n i = 0 := by
    have eq := hc n
    conv_lhs at eq => arg 2; ext i; rw [splitm i]
    simp only [add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at eq
    simp only [W,smul_add,Finset.sum_add_distrib,← Finset.sum_smul]
    change _ + S • ((m k / S) • Q n k) = _
    rw [smul_smul,mul_div_cancel₀ _ sp.ne']
    exact eq
  let I (n : ℕ) := ∑ i, c i * ‖W n i‖^2
  have row (n i) (h : i ≠ k) : I n + S * ‖W n i‖^2 = I 0 + S * ‖W 0 i‖^2 := by
    unfold I S
    rw [← rowIdentity _ _ (cw n),← rowIdentity _ _ (cw 0)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = k
    · simp [c,hj]
    rw [diff,diff,fix j i hj h]
  have constI (n) : I n = I 0 := by
    have e : ∑ i, c i * (I n + S * ‖W n i‖^2) = ∑ i, c i * (I 0 + S * ‖W 0 i‖^2) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = k
      · simp [c,h]
      rw [row n i h]
    simp_rw [mul_add,mul_left_comm (c _) S,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at e
    change S * I n + S * I n = S * I 0 + S * I 0 at e
    exact mul_left_cancel₀ sp.ne' (by linarith : S * I n = S * I 0)
  intro i n
  by_cases h : i = k
  · subst i
    have key (u : ℕ) : I 0 + S * ‖W u k‖^2 = 1 + (S + m k) * ‖Q u k‖^2 := by
      rw [← constI u]
      unfold I S
      rw [← rowIdentity _ _ (cw u)]
      change _ = 1 + (S + m k) * _
      rw [← total,← hi u,← rowIdentity _ _ (hc u)]
      apply Finset.sum_congr rfl
      intro j _
      rw [diff]
      by_cases hj : j = k <;> simp [hj,c]
    have norm (u) : ‖W u k‖^2 = (1 + m k / S)^2 * ‖Q u k‖^2 := by
      rw [show W u k = (1 + m k / S) • Q u k by rw [add_smul,one_smul],
        norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have e := key n
    have f := key 0
    rw [norm] at e f
    have ne : S * (1 + m k / S)^2 - (S + m k) ≠ 0 := by
      have := hm k
      field_simp
      rw [add_sub_cancel_left]
      positivity
    rw [norm,norm]
    congr 1
    apply mul_left_cancel₀ ne
    linarith
  have e := row n i h
  rw [constI n] at e
  exact mul_left_cancel₀ sp.ne' (add_left_cancel e)

-- An edge to a nonzero anchor controls every distance in the translated frame.
private theorem propagate {K : Type} [Field K] (V : ValuationSubring K)
    (L : (ℕ → ℝ) →+* K) (hc : ∀ r : ℝ, L (fun _ => r) ∈ V)
    (W : ℕ → Fin 6 → Vec2) (hn : ∀ i n, ‖W n i‖^2 = ‖W 0 i‖^2)
    (i j b : Fin 6) (hb : ‖W 0 b‖^2 ≠ 0)
    (hi : L (fun n => ‖W n i - W n b‖^2) ∈ V)
    (hj : L (fun n => ‖W n j - W n b‖^2) ∈ V) :
    L (fun n => ‖W n i - W n j‖^2) ∈ V := by
  let R := V.toSubring
  let u (r : ℝ) : ℕ → ℝ := fun _ => r
  let N (l : Fin 6) := u (‖W 0 l‖^2)
  let A (l k : Fin 6) (n : ℕ) := inner ℝ (W n l) (W n k)
  have link (l k) : (fun n => ‖W n l - W n k‖^2) = N l + N k - u 2 * A l k := by
    funext n
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,A,N,u,norm_sub_sq_real,hn l n,hn k n]
    ring
  have proj (l) (h : L (fun n => ‖W n l - W n b‖^2) ∈ V) : L (A l b) ∈ R := by
    have e : A l b = u (1/2) * (N l + N b - (fun n => ‖W n l - W n b‖^2)) := by
      rw [link]
      funext n
      simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,u]
      ring
    rw [e,map_mul,map_sub,map_add]
    exact R.mul_mem (hc _) (R.sub_mem (R.add_mem (hc _) (hc _)) h)
  have pi := proj i hi
  have pj := proj j hj
  let z := N b * A i j - A i b * A j b
  have sq : z^2 = (N b * N i - A i b ^ 2) * (N b * N j - A j b ^ 2) := by
    funext n
    simpa only [z,N,u,A,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,hn b n,hn i n,hn j n]
      using gram (W n i) (W n j) (W n b)
  have zs : (L z)^2 ∈ R := by
    rw [← map_pow,sq]
    simp only [map_mul,map_sub,map_pow]
    exact R.mul_mem (R.sub_mem (R.mul_mem (hc _) (hc _)) (R.pow_mem pi 2))
      (R.sub_mem (R.mul_mem (hc _) (hc _)) (R.pow_mem pj 2))
  have zm : L z ∈ R := by
    apply V.mem_of_valuation_le_one
    apply (pow_le_one_iff_of_nonneg (zero_le) (by decide : 2 ≠ 0)).mp
    rw [← map_pow]
    exact (V.valuation_le_one_iff _).mpr zs
  have am : L (A i j) ∈ R := by
    have e : A i j = u ((‖W 0 b‖^2)⁻¹) * (z + A i b * A j b) := by
      unfold z
      rw [sub_add_cancel]
      funext n
      simp only [Pi.mul_apply,N,u,inv_mul_cancel_left₀ hb]
    rw [e,map_mul,map_add,map_mul]
    exact R.mul_mem (hc _) (R.add_mem zm (R.mul_mem pi pj))
  rw [link,map_sub,map_mul,map_add]
  exact R.sub_mem (R.add_mem (hc _) (hc _)) (R.mul_mem (hc _) am)

-- If a pole existed, every spoke would have integral reciprocal.
-- This includes the exceptional spoke to a point at the five-body centre.
theorem fixedFive {K : Type} [Field K] (V : ValuationSubring K)
    (L : (ℕ → ℝ) →+* K) (hc : ∀ r : ℝ, L (fun _ => r) ∈ V)
    (μ : ℝ) (hm : 0 < μ) (k : Fin 6)
    (Q : ℕ → Fin 6 → Vec2) (hq : ∀ n, IsCentralConfig μ (Q n))
    (fix : ∀ i j, i ≠ k → j ≠ k → ∀ n, ‖Q n i - Q n j‖^2 = ‖Q 0 i - Q 0 j‖^2)
    (t : ℝ) (ht : 0 < t) (prod : ∀ n, ∏ e, squaredDistanceVector (Q n) e = t)
    (p : PairIdx) : L (fun n => squaredDistanceVector (Q n) p) ∈ V := by
  classical
  have pos (i) : 0 < mass μ i := by unfold mass; split <;> positivity
  obtain ⟨W,diff,hn⟩ := frame _ pos k Q (fun n => (hq n).2.1) (fun n => (hq n).2.2.1) fix
  let D (i j : Fin 6) (n : ℕ) := ‖W n i - W n j‖^2
  have eq (i j n) : D i j n = ‖Q n i - Q n j‖^2 := by unfold D; rw [diff]
  have sym (i j) : D i j = D j i := funext fun _ => by unfold D; rw [norm_sub_rev]
  have fixed (i j) (hi : i ≠ k) (hj : j ≠ k) : D i j = fun _ => D i j 0 := by
    funext n
    rw [eq,eq,fix i j hi hj]
  let x (e : PairIdx) := L (D e.val.1 e.val.2)
  have ex (e : PairIdx) : L (fun n => squaredDistanceVector (Q n) e) = x e := by
    unfold x
    congr 1
    exact funext fun n => (eq _ _ n).symm
  rw [ex]
  by_contra pole
  have invconst (i j) (e : D i j = fun _ => D i j 0) : (L (D i j))⁻¹ ∈ V := by
    rw [e]
    let C := L.comp (Pi.constRingHom ℕ ℝ)
    change (C (D i j 0))⁻¹ ∈ V
    rw [← map_inv₀]
    exact hc _
  have spoke (b) (hb : b ≠ k) : (L (D k b))⁻¹ ∈ V := by
    rcases V.mem_or_inv_mem (L (D k b)) with bound|ok
    · by_cases zero : ‖W 0 b‖^2 = 0
      · apply invconst
        funext n
        have z (u) : W u b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((hn b u).trans zero))
        unfold D
        rw [z n,z 0,sub_zero,sub_zero,hn k n]
      have leg (i) : L (D i b) ∈ V := by
        by_cases h : i = k
        · exact h.symm ▸ bound
        rw [fixed i b h hb]
        exact hc _
      exact (pole (propagate V L hc W hn p.val.1 p.val.2 b zero (leg _) (leg _))).elim
    exact ok
  have inv (e : PairIdx) : (x e)⁻¹ ∈ V := by
    obtain ⟨⟨i,j⟩,h⟩ := e
    change i < j at h
    change (L (D i j))⁻¹ ∈ V
    by_cases hi : i = k
    · subst i; exact spoke j h.ne'
    by_cases hj : j = k
    · subst j; rw [sym]; exact spoke i hi
    exact invconst i j (fixed i j hi hj)
  have prodx : ∏ e, x e = L (fun _ => t) := by
    simp_rw [← ex,← map_prod]
    congr 1
    funext n
    simpa only [Finset.prod_apply] using prod n
  let C := L.comp (Pi.constRingHom ℕ ℝ)
  have ne : ∏ e, x e ≠ 0 := prodx.trans_ne ((map_ne_zero_iff C C.injective).mpr ht.ne')
  have all := (Finset.prod_erase_mul _ x (Finset.mem_univ p))
  have rest : (∏ e ∈ Finset.univ.erase p, x e) ≠ 0 :=
    left_ne_zero_of_mul (all.trans_ne ne)
  apply pole
  rw [show x p = (∏ e ∈ Finset.univ.erase p, x e)⁻¹ * (∏ e, x e) by
    rw [← all,inv_mul_cancel_left₀ rest],prodx,← Finset.prod_inv_distrib]
  exact V.toSubring.mul_mem (V.toSubring.prod_mem fun e _ => inv e) (hc t)
-- Separation lemma of @Magicalliuning from the imported parent R1.H3.R2.
private lemma separate {f : ℕ → ℂ} (hf : Function.Injective f) :
    ∃ V : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) ℂ),
      (∀ z : ℂ, Germ.const z ∈ V) ∧
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) f) ∉ V := by
  let U := (hyperfilter ℕ : Filter ℕ)
  let K := Germ U ℂ
  let x : K := Germ.coeRingHom U f
  have hx (z : ℂ) : x ≠ Germ.const z := by
    intro h
    have eq : ∀ᶠ n in U, f n = z := (Germ.coe_eq (f := f) (g := fun _ => z)).mp h
    have ne : ∀ᶠ n in U, f n ≠ z := by
      apply Eventually.filter_mono hyperfilter_le_cofinite
      rw [eventually_cofinite]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton z).preimage hf.injOn
    obtain ⟨_, he, hn⟩ := (eq.and ne).exists
    exact hn he
  let : Algebra ℂ K := ((Germ.coeRingHom U).comp (Pi.constRingHom ℕ ℂ)).toAlgebra
  let A := integralClosure ℂ K
  have out : x ∉ A.toSubring := by
    intro h
    obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := A)).2 ⟨x,h⟩
    exact hx z (congrArg (fun a : A => (a : K)) hz.symm)
  have : IsIntegrallyClosedIn A.toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn A K)
  obtain ⟨V,hv,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  exact ⟨V, fun z => hv (A.algebraMap_mem z), hn⟩

private theorem selectOne (f : ℕ → ℝ) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧
      (Function.Injective (f ∘ e) ∨ ∀ n, f (e n) = f (e 0)) := by
  classical
  by_cases h : (Set.range f).Finite
  · have aux : ∀ᶠ n in hyperfilter ℕ, ∃ a ∈ Set.range f, f n = a :=
      Eventually.of_forall fun n => ⟨f n,⟨n,rfl⟩,rfl⟩
    obtain ⟨a,_,ha⟩ := (Ultrafilter.eventually_exists_mem_iff h).mp aux
    have inf : {n | f n = a}.Infinite := by
      intro fin
      have ne : ∀ᶠ n in hyperfilter ℕ, f n ≠ a := by
        apply Eventually.filter_mono hyperfilter_le_cofinite
        simpa [eventually_cofinite] using fin
      obtain ⟨_,e,g⟩ := (ha.and ne).exists
      exact g e
    let e := inf.natEmbedding _
    exact ⟨fun n => (e n).val,fun _ _ h => e.injective (Subtype.ext h),
      Or.inr fun n => (show f (e n).val = a from (e n).property).trans
        (show f (e 0).val = a from (e 0).property).symm⟩
  let g := Set.Infinite.natEmbedding _ h
  choose e he using fun n => (g n).property
  have inj : Function.Injective (f ∘ e) := by
    intro i j hij
    exact g.injective (Subtype.ext ((he i).symm.trans (hij.trans (he j))))
  exact ⟨e,fun _ _ h => inj (congrArg f h),Or.inl inj⟩

private theorem thin {ι : Type} (f : ι → ℕ → ℝ) (s : Finset ι) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ ∀ i ∈ s,
      (Function.Injective (f i ∘ e) ∨ ∀ n, f i (e n) = f i (e 0)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,Function.injective_id,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨e,he,ht⟩ := ih
    obtain ⟨g,hg,h⟩ := selectOne (f i ∘ e)
    refine ⟨e ∘ g,he.comp hg,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact h
    rcases ht j mem with inj|fix
    · exact Or.inl (inj.comp hg)
    exact Or.inr fun n => (fix _).trans (fix _).symm

-- A varying distance vector must still vary after any one label is deleted.
theorem deletion (μ : ℝ) (hm : 0 < μ) (Q : ℕ → Fin 6 → Vec2)
    (hq : ∀ n, IsCentralConfig μ (Q n)) (t : ℝ) (ht : 0 < t)
    (prod : ∀ n, ∏ e, squaredDistanceVector (Q n) e = t)
    (p : PairIdx) (hp : Function.Injective (fun n => squaredDistanceVector (Q n) p))
    (k : Fin 6) :
    ¬ ∀ i j, i ≠ k → j ≠ k → ∀ n, ‖Q n i - Q n j‖^2 = ‖Q 0 i - Q 0 j‖^2 := by
  intro fix
  let U := (hyperfilter ℕ : Filter ℕ)
  let f (n : ℕ) : ℂ := ↑(squaredDistanceVector (Q n) p)
  have fi : Function.Injective f := Complex.ofReal_injective.comp hp
  obtain ⟨V,hv,out⟩ := separate fi
  let L : (ℕ → ℝ) →+* Germ U ℂ := (Germ.coeRingHom U).comp {
    toFun := fun g n => (g n : ℂ)
    map_zero' := by ext; simp
    map_one' := by ext; simp
    map_add' := by intros; ext; simp
    map_mul' := by intros; ext; simp }
  exact out (fixedFive V L (fun r => hv (r : ℂ)) μ hm k Q hq fix t ht prod p)

-- Every fibre of the projection which forgets one body is finite.
theorem finiteFibre (μ : ℝ) (hm : 0 < μ) (k : Fin 6)
    (v : Fin 6 → Fin 6 → ℝ) (t : ℝ) (ht : 0 < t) :
    {d | ∃ q, IsCentralConfig μ q ∧ (∏ e, squaredDistanceVector q e) = t ∧
      (∀ i j, i ≠ k → j ≠ k → ‖q i - q j‖^2 = v i j) ∧ d = squaredDistanceVector q}.Finite := by
  classical
  let S := {d | ∃ q, IsCentralConfig μ q ∧ (∏ e, squaredDistanceVector q e) = t ∧
      (∀ i j, i ≠ k → j ≠ k → ‖q i - q j‖^2 = v i j) ∧ d = squaredDistanceVector q}
  have fp (p : PairIdx) : ((fun d : PairIdx → ℝ => d p) '' S).Finite := by
    by_contra hinf
    let g := Set.Infinite.natEmbedding _ hinf
    have pick (n : ℕ) : ∃ q, IsCentralConfig μ q ∧ (∏ e, squaredDistanceVector q e) = t ∧
        (∀ i j, i ≠ k → j ≠ k → ‖q i - q j‖^2 = v i j) ∧ squaredDistanceVector q p = (g n).val := by
      obtain ⟨d,⟨q,hq,hp,hf,rfl⟩,eq⟩ := (g n).property
      exact ⟨q,hq,hp,hf,eq⟩
    choose Q hq hp hf eq using pick
    apply deletion μ hm Q hq t ht hp p _ k
    · exact fun i j a b n => (hf n i j a b).trans (hf 0 i j a b).symm
    · exact fun i j h => g.injective (Subtype.ext ((eq i).symm.trans (h.trans (eq j))))
  apply (Set.Finite.pi' fp).subset
  exact fun d hd p => ⟨d,hd,rfl⟩

-- Mixed case. Each deletion retains an injective edge.
def H1 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ t : ℝ, 0 < t →
    ∀ Q : ℕ → Fin 6 → Vec2, (∀ n, IsCentralConfig μ (Q n)) →
    (∀ n, ∏ e, squaredDistanceVector (Q n) e = t) →
    let D := fun i j (n : ℕ) => ‖Q n i - Q n j‖^2
    (∀ i j, Function.Injective (D i j) ∨ ∀ n, D i j n = D i j 0) →
    (∀ k, ∃ i j, i ≠ k ∧ j ≠ k ∧ Function.Injective (D i j)) →
    (∃ i j, i ≠ j ∧ ∀ n, D i j n = D i j 0) → False

-- No constant edge.
def H2 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ t : ℝ, 0 < t →
    ∀ Q : ℕ → Fin 6 → Vec2, (∀ n, IsCentralConfig μ (Q n)) →
    (∀ n, ∏ e, squaredDistanceVector (Q n) e = t) →
    (∀ i j, i ≠ j → Function.Injective (fun n => ‖Q n i - Q n j‖^2)) → False

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2.H2 := by
  classical
  intro h1 h2 μ hm t ht d hd prod V hv B e
  have pick (n : ℕ) : ∃ q, IsCentralConfig μ q ∧ d n = squaredDistanceVector q := hd n
  choose Q hq eq using pick
  have fin (p : PairIdx) : (Set.range (fun n => d n p)).Finite := by
    by_contra hinf
    let g := Set.Infinite.natEmbedding _ hinf
    choose u hu using fun n => (g n).property
    let f (ij : Fin 6 × Fin 6) (n : ℕ) := ‖Q (u n) ij.1 - Q (u n) ij.2‖^2
    obtain ⟨a,ha,reg⟩ := thin f Finset.univ
    let R (n : ℕ) := Q (u (a n))
    let D (i j : Fin 6) (n : ℕ) := ‖R n i - R n j‖^2
    have splitD (i j) : Function.Injective (D i j) ∨ ∀ n, D i j n = D i j 0 :=
      reg (i,j) (Finset.mem_univ _)
    have hr (n) : IsCentralConfig μ (R n) := hq _
    have pr (n) : ∏ l, squaredDistanceVector (R n) l = t := by
      unfold R; rw [← eq,prod]
    have inj : Function.Injective (fun n => squaredDistanceVector (R n) p) := by
      intro i j h
      dsimp only [R] at h
      rw [← eq,← eq] at h
      exact ha (g.injective (Subtype.ext ((hu (a i)).symm.trans (h.trans (hu (a j))))))
    have retain (k : Fin 6) : ∃ i j, i ≠ k ∧ j ≠ k ∧ Function.Injective (D i j) := by
      by_contra h
      apply deletion μ (by linarith) R hr t ht pr p inj k
      intro i j ik jk
      exact (splitD i j).resolve_left (fun h' => h ⟨i,j,ik,jk,h'⟩)
    by_cases h : ∃ i j, i ≠ j ∧ ∀ n, D i j n = D i j 0
    · exact h1 μ hm t ht R hr pr splitD retain h
    exact h2 μ hm t ht R hr pr fun i j hij =>
      (splitD i j).resolve_right (fun h' => h ⟨i,j,hij,h'⟩)
  let U := (hyperfilter ℕ : Filter ℕ)
  let L := Germ.coeRingHom U (R := ℂ)
  have each (p : PairIdx) : L (fun n => (d n p : ℂ)) ∈ V := by
    have aux : ∀ᶠ n in hyperfilter ℕ, ∃ r ∈ Set.range (fun i => d i p), d n p = r :=
      Eventually.of_forall fun n => ⟨d n p,⟨n,rfl⟩,rfl⟩
    obtain ⟨r,_,h⟩ := (Ultrafilter.eventually_exists_mem_iff (fin p)).mp aux
    have same : L (fun n => (d n p : ℂ)) = Germ.const (r : ℂ) :=
      (Germ.coe_eq (l := U) (f := fun n => (d n p : ℂ)) (g := fun _ => (r : ℂ))).mpr
        (h.mono fun _ hr => congrArg Complex.ofReal hr)
    rw [same]
    exact hv _
  have aux : (fun n => ((∏ f ∈ B e, d n f : ℝ) : ℂ)) =
      ∏ f ∈ B e, (fun n => (d n f : ℂ)) := by
    funext n
    simp [Finset.prod_apply]
  rw [aux,map_prod]
  exact V.toSubring.prod_mem fun p _ => each p

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2_H2_R1
