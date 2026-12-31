import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H2
-- Credit: @William7743

/-!
# The diagonal linear system on ordered Segre coordinates

This is a conditional reduction of #403372 H2. The three geometric
existence statements below remain open. No assumption about Hodge
classes is used.

For each ordered tuple restrict its Segre tensor to the diagonal.
The resulting polynomial is the product of the corresponding linear
forms. Its line determines exactly one permutation orbit, including
multiplicities. We prove this by finite hyperplane avoidance, division
away from a hyperplane and continuity. A linear splitting puts the
result back in the original coordinates without adding base points.
Partial traces recover the ordered factors and identify the quotient
relation on the encoded set.

H1 provides a resolution of this linear image with finite fundamental
group. H2 resolves a generically single-valued projective relation.
H3 supplies a projective universal cover with a bound on one graph.
We construct both incidences as linear inverse images on the product
and pull back the actual linear forms witnessing the dimension bound.
The local inverse and both ambient extensions come from compactness
on a closed ball and Tietze extension.

The statement is by @Hennyrick and earlier reductions by @zxcipo753,
@Falcury and @William7743. The elementary projector formulas, Segre
trace and rank-one arguments, polynomial substitutions, and extension
technique adapt @William7743's merged proofs of
R3.H2.R1.H3.R3.H4.R1.H3.R1.H2, R1.H3.R1.H1.R1.H1.R1.H1 and
R2.H1.R2.H2.R1.H1, including the earlier sources credited there.
The code is released under Apache 2.0.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Filter
open scoped Classical BigOperators Topology
namespace R03Orbit

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

lemma rep_of_mem {n : ℕ} {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨w,nw,ex,_⟩ := (eq x).mp hx
  exact ⟨w,nw,ex⟩

lemma trace_point {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : ∑ j, projPt z (j,j) = 1 := by
  unfold projPt
  rw [← Finset.sum_div, div_self (normSum_ne_zero' hz)]

namespace Segre
/-- Homogeneous evaluation, from @William7743's projective compactness
proof in PR #327251, H2, lines 72–81. -/
lemma eval_scale {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support he]
  ring

end Segre

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 3200 in
/-- The diagonal restriction of the Segre tensor is a linear orbit
separator. We retain the original coordinates by splitting its image. -/
theorem finite_map {n m N : ℕ} {X : Set (HSpace n)} (algX : ProjAlg n X)
    (S : Set (Fin (m+1) → HSpace n)) (belongs : ∀ x ∈ S, ∀ i, x i ∈ X)
    (stable : ∀ x ∈ S, ∀ σ : Equiv.Perm (Fin (m+1)), x ∘ σ ∈ S)
    (e : Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))
    {Q : Type} [TopologicalSpace Q] (p : ↥S → Q) (hp : Topology.IsQuotientMap p)
    (horb : ∀ x y : ↥S, p x=p y ↔ ∃ σ : Equiv.Perm (Fin (m+1)), y.val=x.val ∘ σ) :
    ∃ (enc : C(Fin (m+1) → HSpace n,HSpace N)) (back : C(HSpace N, Fin (m+1) → HSpace n)),
    (∀ x a, enc x a = ∏ i, x i (e a.1 i,e a.2 i)) ∧ (∀ x ∈ S, back (enc x) = x) ∧
    ∃ (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) (F : HSpace N → HSpace N),
    (∀ z, z ≠ 0 → projPt z ∈ enc '' S → A z ≠ 0 ∧ F (projPt z) = projPt (A z)) ∧
    (∃ G : Finset (Equiv.Perm (Fin (N+1))), ∀ x ∈ enc '' S, ∀ y,
      (y ∈ enc '' S ∧ F x = F y) ↔ ∃ σ ∈ G, y = fun a => x (σ a.1,σ a.2)) ∧
    (∃ q : ↥(enc '' S) → Q, Topology.IsQuotientMap q ∧
      ∀ x y, q x = q y ↔ F x.val = F y.val) ∧
    ∀ x ∈ S, ∀ y ∈ S, F (enc x) = F (enc y) ↔
      ∃ σ : Equiv.Perm (Fin (m+1)), y = x ∘ σ := by

  let dot (x : (Fin (n+1) → ℂ)) : (Fin (n+1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun w := ∑ i, x i * w i
      map_add' w u := by simp [mul_add,Finset.sum_add_distrib]
      map_smul' s w := by
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }

  have dot_unit (x : (Fin (n+1) → ℂ)) (i : Fin (n+1)) : dot x (Pi.single i 1) = x i := by
    simp [dot,Pi.single_apply]

  have nonvanish (x : (Fin (n+1) → ℂ)) (h : x ≠ 0) : ∃ w, dot x w ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨Pi.single i 1, by rw [dot_unit]; exact hi⟩

  have dot_scalar (x w : (Fin (n+1) → ℂ)) (c : ℂ) : dot (c • x) w = c * dot x w := by
    simp [dot,Finset.mul_sum,mul_assoc]

  /- Simultaneous avoidance of finitely many proper hyperplane sections,
  including after restriction to a subspace. -/
  have avoid {I : Type} (K : Submodule ℂ ((Fin (n+1) → ℂ))) (a : I → (Fin (n+1) → ℂ)) (s : Finset I)
      (ok : ∀ i ∈ s, ∃ w ∈ K, dot (a i) w ≠ 0) :
      ∃ w ∈ K, ∀ i ∈ s, dot (a i) w ≠ 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0,K.zero_mem,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨u,ku,hu⟩ := ih (fun j hj => ok j (Finset.mem_insert_of_mem hj))
      obtain ⟨v,kv,hv⟩ := ok i (Finset.mem_insert_self _ _)
      let h := fun j => -dot (a j) u / dot (a j) v
      obtain ⟨t,ht⟩ := ((insert i s).finite_toSet.image h).exists_notMem
      refine ⟨u+t • v,K.add_mem ku (K.smul_mem t kv),?_⟩
      intro j hj bad
      rw [map_add,map_smul,smul_eq_mul] at bad
      by_cases hn : dot (a j) v = 0
      · have js : j ∈ s := (Finset.mem_insert.mp hj).resolve_left (fun q => hv (q ▸ hn))
        rw [hn,mul_zero,add_zero] at bad
        exact hu j js bad
      · apply ht
        exact ⟨j,hj,(div_eq_iff hn).mpr (by linear_combination -bad)⟩

  have proportional (x y : (Fin (n+1) → ℂ)) (hx : x ≠ 0) (hy : y ≠ 0)
      (h : ∀ w, dot x w = 0 → dot y w = 0) :
      ∃ c : ℂ, c ≠ 0 ∧ y = c • x := by
    obtain ⟨v,hv⟩ := nonvanish x hx
    have e : y = (dot y v / dot x v) • x := by
      funext i
      let u : (Fin (n+1) → ℂ) := Pi.single i (1:ℂ)
      have b := h (u - (x i / dot x v) • v) (by
        dsimp only [u]
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,dot_unit,sub_self])
      dsimp only [u] at b
      rw [map_sub,map_smul,smul_eq_mul,dot_unit,sub_eq_zero] at b
      rw [Pi.smul_apply,smul_eq_mul,b]
      ring
    refine ⟨_,?_,e⟩
    intro hn
    rw [hn,zero_smul] at e
    exact hy e

  have match_factor {r : ℕ} (x y : Fin (r+1) → (Fin (n+1) → ℂ))
      (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) {c : ℂ} (nc : c ≠ 0)
      (h : ∀ w, ∏ i, dot (x i) w = c * ∏ i, dot (y i) w) :
      ∃ j, ∃ a : ℂ, a ≠ 0 ∧ y j = a • x 0 := by
    by_contra no
    have ok (i : Fin (r+1)) (_ : i ∈ (Finset.univ : Finset (Fin (r+1)))) :
        ∃ w ∈ LinearMap.ker (dot (x 0)), dot (y i) w ≠ 0 := by
      by_contra! bad
      exact no ⟨i,proportional _ _ (hx 0) (hy i) (fun w hw => bad w (LinearMap.mem_ker.mpr hw))⟩
    obtain ⟨w,hw,nn⟩ := avoid _ _ Finset.univ ok
    apply mul_ne_zero nc (Finset.prod_ne_zero_iff.mpr nn)
    rw [← h,Fin.prod_univ_succ,LinearMap.mem_ker.mp hw,zero_mul]

  have product_cont {r : ℕ} (v : Fin r → (Fin (n+1) → ℂ)) (x u : (Fin (n+1) → ℂ)) :
      Continuous (fun t : ℂ => ∏ i, dot (v i) (x + t • u)) := by
    apply continuous_finsetProd
    intro i _
    change Continuous (fun t : ℂ => ∑ l, v i l * ((x + t • u) l))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

  have cancel_factor {r : ℕ} (x : (Fin (n+1) → ℂ)) (hx : x ≠ 0) (z v : Fin r → (Fin (n+1) → ℂ)) (c : ℂ)
      (h : ∀ w, dot x w * (∏ i, dot (z i) w) = dot x w * (c * ∏ i, dot (v i) w)) :
      ∀ w, ∏ i, dot (z i) w = c * ∏ i, dot (v i) w := by
    intro w
    by_cases hw : dot x w = 0
    · obtain ⟨u,hu⟩ := nonvanish x hx
      let S := {t : ℂ | (∏ i, dot (z i) (w+t • u)) = c * ∏ i, dot (v i) (w+t • u)}
      have cs : IsClosed S :=
        isClosed_eq (product_cont z w u) (continuous_const.mul (product_cont v w u))
      have zS : (0:ℂ) ∈ S := by
        apply cs.mem_of_tendsto (show Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) from nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ne : dot x (w+t • u) ≠ 0 := by
          rw [map_add,map_smul,hw,zero_add,smul_eq_mul]
          exact mul_ne_zero ht hu
        exact mul_left_cancel₀ ne (h (w+t • u))
      simpa only [S,Set.mem_setOf_eq,zero_smul,add_zero] using zS
    · exact mul_left_cancel₀ hw (h w)

  /- Equality of products, up to an overall nonzero scalar, recovers the
  whole multiset. The argument removes one factor at a time, so it covers
  points on every partial diagonal. -/
  have recover {r : ℕ} (x y : Fin r → (Fin (n+1) → ℂ)) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      {c : ℂ} (nc : c ≠ 0)
      (h : ∀ w, ∏ i, dot (x i) w = c * ∏ i, dot (y i) w) :
      ∃ σ : Equiv.Perm (Fin r), ∀ i, projPt (x i) = projPt (y (σ i)) := by
    induction r generalizing c with
    | zero => exact ⟨Equiv.refl _,fun i => i.elim0⟩
    | succ r ih =>
      obtain ⟨j,a,na,ha⟩ := match_factor x y hx hy nc h
      let e := Equiv.swap 0 j
      let x' := fun i : Fin r => x i.succ
      let y' := fun i : Fin r => y (e i.succ)
      have ht : ∀ w, ∏ i, dot (x' i) w = (c*a) * ∏ i, dot (y' i) w := by
        apply cancel_factor (x 0) (hx 0)
        intro w
        have b : ∏ i, dot (y i) w = ∏ i, dot (y (e i)) w :=
          (Fintype.prod_equiv e _ _ (fun i => rfl)).symm
        have hh := h w
        rw [b,Fin.prod_univ_succ,Fin.prod_univ_succ (fun i => dot (y (e i)) w),
          show e 0 = j from Equiv.swap_apply_left _ _,ha,dot_scalar] at hh
        change dot (x 0) w * (∏ i, dot (x' i) w) =
          c * (a * dot (x 0) w * ∏ i, dot (y' i) w) at hh
        rw [hh]
        ring
      obtain ⟨σ,hσ⟩ := ih x' y' (fun i => hx _) (fun i => hy _) (mul_ne_zero nc na) ht
      refine ⟨Equiv.Perm.decomposeFin.symm (j,σ),?_⟩
      intro i
      cases i using Fin.cases with
      | zero => rw [Equiv.Perm.decomposeFin_symm_apply_zero,ha,projPt_smul _ na]
      | succ i =>
        rw [Equiv.Perm.decomposeFin_symm_apply_succ]
        exact hσ i

  let slice (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) (a : Fin m → Fin (n+1)) (j : Fin (n+1)) :
      Fin (N+1) :=
    e.symm (i.insertNth (α := fun _ => Fin (n+1)) j a)

  let rowProd (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (z : Fin (m+1) → (Fin (n+1) → ℂ)) : (Fin (N+1) → ℂ) :=
    fun a => ∏ i, z i (e a i)

  let matProd (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (x : Fin (m+1) → (Fin (n+1) × Fin (n+1) → ℂ)) : (Fin (N+1) × Fin (N+1) → ℂ) :=
    fun a => ∏ i, x i (e a.1 i, e a.2 i)

  let traceSlot (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) (x : (Fin (N+1) × Fin (N+1) → ℂ)) : (Fin (n+1) × Fin (n+1) → ℂ) :=
    fun a => ∑ b : Fin m → Fin (n+1), x (slice e i b a.1, slice e i b a.2)

  have trace_product (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) (x : Fin (m+1) → (Fin (n+1) × Fin (n+1) → ℂ))
      (hx : ∀ b, ∑ j, x b (j,j) = 1) :
      traceSlot e i (matProd e x) = x i := by
    funext a
    unfold traceSlot matProd slice
    have h (b : Fin m → Fin (n+1)) :
        (∏ u, x u (e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.1 b)) u,
          e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.2 b)) u)) =
          x i a * ∏ t : Fin m, x (i.succAbove t) (b t, b t) := by
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp_rw [h]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t : Fin m => fun j : Fin (n+1) =>
      x (i.succAbove t) (j,j))]
    simp [hx]

  have nz_row (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (z : Fin (m+1) → (Fin (n+1) → ℂ))
      (hz : ∀ i, z i ≠ 0) : rowProd e z ≠ 0 := by
    choose b hb using fun i => Function.ne_iff.mp (hz i)
    intro eq
    have bad := congrFun eq (e.symm b)
    simp only [rowProd, Equiv.apply_symm_apply, Pi.zero_apply] at bad
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hb i) bad

  have product_star {I : Type} [Fintype I] (f : I → ℂ) :
      star (∏ i, f i) = ∏ i, star (f i) := map_prod (starMulAut : ℂ ≃* ℂ) _ _

  let lineMatrix {n : ℕ} (z : (Fin (n+1) → ℂ)) : (Fin (n+1) × Fin (n+1) → ℂ) :=
    fun a => z a.1 * star (z a.2) / ∑ j, z j * star (z j)

  have line_product (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (z : Fin (m+1) → (Fin (n+1) → ℂ)) :
      lineMatrix (rowProd e z) = matProd e (fun i => lineMatrix (z i)) := by
    have norm :
        (∑ a, rowProd e z a * star (rowProd e z a)) =
        ∏ i, ∑ j, z i j * star (z i j) := by
      rw [Fintype.prod_sum (fun i => fun j => z i j * star (z i j))]
      apply Fintype.sum_equiv e
      intro a
      simp only [rowProd, product_star, Finset.prod_mul_distrib]
    funext a
    unfold lineMatrix matProd
    rw [norm]
    simp only [rowProd, product_star, Finset.prod_div_distrib, Finset.prod_mul_distrib]

  let project (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) : C(HSpace N, HSpace n) :=
    ⟨traceSlot e i, continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_apply _⟩

  let pack (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) : C(Fin (m+1) → HSpace n,HSpace N) :=
    ⟨matProd e,by unfold matProd; fun_prop⟩

  let unpack (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) : C(HSpace N,Fin (m+1) → HSpace n) :=
    ⟨fun z i => project e i z,continuous_pi fun i => (project e i).continuous⟩

  have unpack_pack (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) {X : Set (HSpace n)} (ax : ProjAlg n X)
      {x : Fin (m+1) → HSpace n} (hx : ∀ i, x i ∈ X) : unpack e (pack e x) = x := by
    funext i
    apply trace_product e i x
    intro j
    obtain ⟨w,nw,ew⟩ := rep_of_mem ax (hx j)
    rw [← ew]
    exact trace_point nw

  have pack_proj (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (z : Fin (m+1) → (Fin (n+1) → ℂ)) :
      pack e (fun i => projPt (z i)) = projPt (rowProd e z) := (line_product e z).symm

  /- Restrict a multilinear tensor to the diagonal. -/
  let diagonal (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) : (Fin (N+1) → ℂ) →ₗ[ℂ] ((Fin (n+1) → ℂ) → ℂ) :=
    { toFun z w := ∑ a, z a * ∏ i, w (e a i)
      map_add' x y := by funext w; simp [add_mul,Finset.sum_add_distrib]
      map_smul' c x := by funext w; simp [mul_assoc,Finset.mul_sum] }

  have diagonal_prod (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (z : Fin (m+1) → (Fin (n+1) → ℂ)) (w : (Fin (n+1) → ℂ)) :
      diagonal e (rowProd e z) w = ∏ i, dot (z i) w := by
    change (∑ a, (∏ i, z i (e a i)) * ∏ i, w (e a i)) = ∏ i, ∑ j, z i j * w j
    rw [Fintype.prod_sum (fun i j => z i j * w j)]
    apply Fintype.sum_equiv e
    intro a
    rw [Finset.prod_mul_distrib]

  /- Keep the same ambient dimension by splitting the restriction onto
  its image. No choice of monomial or orbit basis is needed. -/
  have linearize (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) :
      ∃ A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ), ∀ u v, A u = A v ↔ diagonal e u = diagonal e v := by
    let L := diagonal e
    obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective L.rangeRestrict L.range_rangeRestrict
    have right (x : L.range) : L.rangeRestrict (s x) = x := DFunLike.congr_fun hs x
    refine ⟨s.comp L.rangeRestrict,fun u v => ⟨?_,?_⟩⟩
    · intro h
      have b := congrArg L.rangeRestrict h
      rw [LinearMap.comp_apply,LinearMap.comp_apply,right,right] at b
      exact congrArg Subtype.val b
    · intro h
      exact congrArg s (show L.rangeRestrict u = L.rangeRestrict v from Subtype.ext h)

  let collapse (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) (x : HSpace N) : HSpace N :=
    if h : ∃ z : (Fin (N+1) → ℂ), z ≠ 0 ∧ projPt z = x then projPt (A h.choose) else 0

  have collapse_point (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) {z : (Fin (N+1) → ℂ)} (nz : z ≠ 0) :
      collapse A (projPt z) = projPt (A z) := by
    have h : ∃ u : (Fin (N+1) → ℂ), u ≠ 0 ∧ projPt u = projPt z := ⟨z,nz,rfl⟩
    unfold collapse
    rw [dif_pos h]
    obtain ⟨c,nc,hc⟩ := (projPt_eq_iff h.choose_spec.1 nz).mp h.choose_spec.2
    rw [show h.choose = c • z from funext hc,map_smul,projPt_smul _ nc]
  obtain ⟨A,linA⟩ := linearize e
  have orbit_nz (lin : ∀ u v, A u = A v ↔ diagonal e u = diagonal e v)
      {z : Fin (m+1) → (Fin (n+1) → ℂ)} (nz : ∀ i, z i ≠ 0) : A (rowProd e z) ≠ 0 := by
    have ok (i : Fin (m+1)) (_ : i ∈ (Finset.univ : Finset (Fin (m+1)))) :
        ∃ w ∈ (⊤ : Submodule ℂ ((Fin (n+1) → ℂ))), dot (z i) w ≠ 0 := by
      obtain ⟨w,hw⟩ := nonvanish _ (nz i)
      exact ⟨w,Submodule.mem_top,hw⟩
    obtain ⟨w,_,hw⟩ := avoid _ _ _ ok
    intro h
    have a := congrFun ((lin _ 0).mp (h.trans (map_zero A).symm)) w
    rw [diagonal_prod,map_zero] at a
    exact (Finset.prod_ne_zero_iff.mpr hw) a

  have orbit_avoid (lin : ∀ u v, A u = A v ↔ diagonal e u = diagonal e v)
      {X : Set (HSpace n)} (ax : ProjAlg n X) {x : Fin (m+1) → HSpace n}
      (hx : ∀ i, x i ∈ X) {v : (Fin (N+1) → ℂ)} (nv : v ≠ 0) (hv : projPt v = pack e x) :
      A v ≠ 0 := by
    choose z nz hz using fun i => rep_of_mem ax (hx i)
    rw [← show (fun i => projPt (z i)) = x from funext hz,pack_proj] at hv
    obtain ⟨c,nc,hc⟩ := (projPt_eq_iff nv (nz_row e z nz)).mp hv
    rw [show v = c • rowProd e z from funext hc,map_smul]
    exact smul_ne_zero nc (orbit_nz lin nz)

  have orbit (lin : ∀ u v, A u = A v ↔ diagonal e u = diagonal e v)
      {X : Set (HSpace n)} (ax : ProjAlg n X) {x y : Fin (m+1) → HSpace n}
      (hx : ∀ i, x i ∈ X) (hy : ∀ i, y i ∈ X) :
      collapse A (pack e x) = collapse A (pack e y) ↔
        ∃ σ : Equiv.Perm (Fin (m+1)), y = x ∘ σ := by
    choose z nz hz using fun i => rep_of_mem ax (hx i)
    have ez : (fun i => projPt (z i)) = x := funext hz
    constructor
    · intro h
      choose v nv hv using fun i => rep_of_mem ax (hy i)
      rw [← ez,← show (fun i => projPt (v i)) = y from funext hv,
        pack_proj,pack_proj,collapse_point _ (nz_row e z nz),collapse_point _ (nz_row e v nv)] at h
      obtain ⟨c,nc,hc⟩ := (projPt_eq_iff (orbit_nz lin nz) (orbit_nz lin nv)).mp h
      have hh : A (rowProd e z) = A (c • rowProd e v) := by
        rw [map_smul]
        exact funext hc
      have he := (lin _ _).mp hh
      rw [map_smul] at he
      have prod (w : (Fin (n+1) → ℂ)) : ∏ i, dot (z i) w = c * ∏ i, dot (v i) w := by
        rw [← diagonal_prod e,← diagonal_prod e,he]
        rfl
      obtain ⟨σ,hσ⟩ := recover z v nz nv nc prod
      refine ⟨σ.symm,?_⟩
      funext i
      have hh' := hσ (σ.symm i)
      rw [Equiv.apply_symm_apply,hz,hv] at hh'
      exact hh'.symm
    · rintro ⟨σ,rfl⟩
      have perm : A (rowProd e (z ∘ σ)) = A (rowProd e z) := by
        apply (lin _ _).mpr
        funext w
        rw [diagonal_prod,diagonal_prod]
        apply Fintype.prod_equiv σ
        intro i
        rfl
      have e' : (fun i => projPt ((z ∘ σ) i)) = x ∘ σ := funext fun i => hz (σ i)
      rw [← e',← ez,pack_proj,pack_proj,collapse_point _ (nz_row e z nz),
        collapse_point _ (nz_row e (z ∘ σ) (fun i => nz (σ i))),perm]

  let reorder (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (σ : Equiv.Perm (Fin (m+1))) : Equiv.Perm (Fin (N+1)) :=
    e.trans ((Equiv.arrowCongr σ (Equiv.refl (Fin (n+1)))).trans e.symm)

  have pack_reorder (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (σ : Equiv.Perm (Fin (m+1))) (x : Fin (m+1) → HSpace n) :
      pack e (x ∘ σ) = fun a => pack e x (reorder e σ a.1,reorder e σ a.2) := by
    funext a
    change (∏ i, x (σ i) (e a.1 i,e a.2 i)) =
      ∏ i, x i (e (reorder e σ a.1) i,e (reorder e σ a.2) i)
    apply Fintype.prod_equiv σ
    intro i
    simp [reorder]

  let home (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) {X : Set (HSpace n)} (ax : ProjAlg n X)
      (S : Set (Fin (m+1) → HSpace n)) (inside : ∀ x ∈ S, ∀ i, x i ∈ X) :
      ↥S ≃ₜ ↥(pack e '' S) := by
    have h (y : ↥(pack e '' S)) : unpack e y.val ∈ S := by
      obtain ⟨x,hx,eq⟩ := y.property
      rw [← eq,unpack_pack e ax (inside x hx)]
      exact hx
    let a : ↥S → ↥(pack e '' S) := fun x => ⟨pack e x.val,x.val,x.property,rfl⟩
    let b : ↥(pack e '' S) → ↥S := fun y => ⟨unpack e y.val,h y⟩
    have ca : Continuous a := by
      exact ((pack e).continuous.comp (show Continuous (fun z : ↥S => z.val) from continuous_subtype_val)).subtype_mk
        (fun x => ⟨x.val,x.property,rfl⟩)
    have cb : Continuous b := by
      exact ((unpack e).continuous.comp continuous_subtype_val).subtype_mk h
    refine ⟨⟨a,b,fun x => Subtype.ext (unpack_pack e ax (inside x.val x.property)),?_⟩,ca,cb⟩
    intro y
    apply Subtype.ext
    change pack e (unpack e y.val) = y.val
    obtain ⟨x,hx,eq⟩ := y.property
    rw [← eq,unpack_pack e ax (inside x hx)]

  have orbit_finite (lin : ∀ u v, A u = A v ↔ diagonal e u = diagonal e v)
      {X : Set (HSpace n)} (ax : ProjAlg n X)
      {S : Set (Fin (m+1) → HSpace n)} (inside : ∀ x ∈ S, ∀ i, x i ∈ X)
      (sym : ∀ x ∈ S, ∀ σ : Equiv.Perm (Fin (m+1)), x ∘ σ ∈ S) :
      ∃ G : Finset (Equiv.Perm (Fin (N+1))), ∀ x ∈ pack e '' S, ∀ y,
        (y ∈ pack e '' S ∧ collapse A x = collapse A y) ↔
          ∃ σ ∈ G, y = fun a => x (σ a.1,σ a.2) := by
    refine ⟨Finset.univ.image (reorder e),?_⟩
    rintro _ ⟨x,hx,rfl⟩ y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,eq⟩
      obtain ⟨σ,rfl⟩ := (orbit lin ax (inside x hx) (inside z hz)).mp eq
      exact ⟨reorder e σ, Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,rfl⟩,pack_reorder e σ x⟩
    · rintro ⟨s,hs,eq⟩
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hs
      rw [← pack_reorder e σ x] at eq
      rw [eq]
      exact ⟨⟨_,sym x hx σ,rfl⟩,(orbit lin ax (inside x hx) (inside _ (sym x hx σ))).mpr ⟨σ,rfl⟩⟩

  have orbit_map (lin : ∀ u v, A u = A v ↔ diagonal e u = diagonal e v)
      {X : Set (HSpace n)} (ax : ProjAlg n X)
      {S : Set (Fin (m+1) → HSpace n)} (inside : ∀ x ∈ S, ∀ i, x i ∈ X)
      (q : ↥S → Q) (hq : Topology.IsQuotientMap q)
      (orbits : ∀ x y : ↥S, q x=q y ↔ ∃ σ : Equiv.Perm (Fin (m+1)), y.val=x.val ∘ σ) :
      ∃ p : ↥(pack e '' S) → Q, Topology.IsQuotientMap p ∧
        ∀ x y, p x = p y ↔ collapse A x.val = collapse A y.val := by
    let h := home e ax S inside
    refine ⟨q ∘ h.symm,hq.comp h.symm.isQuotientMap,?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := h.surjective x
    obtain ⟨b,rfl⟩ := h.surjective y
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply,orbits]
    exact (orbit lin ax (inside _ a.property) (inside _ b.property)).symm
  refine ⟨pack e,unpack e,fun _ _ => rfl,fun x hx => unpack_pack e algX (belongs _ hx),
    A,collapse A,?_,orbit_finite linA algX belongs stable,orbit_map linA algX belongs p hp horb,
    fun x hx y hy => orbit linA algX (belongs _ hx) (belongs _ hy)⟩
  rintro z nz ⟨x,hx,hz⟩
  exact ⟨orbit_avoid linA algX (belongs _ hx) nz hz.symm,collapse_point A nz⟩

open MvPolynomial
open Finset (sum_add_distrib mul_sum)

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 3200 in
/-- A projective linear map without base points pulls a graph back
to an algebraic incidence. Linear forms bounding the dimension pull
back without increasing their number, even over special fibres. -/
theorem pull_graph {k N M d : ℕ} {Y : Set (HSpace k)} {W : Set (HSpace N)}
    (ay : ProjAlg k Y) (aw : ProjAlg N W)
    (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) (F : HSpace N → HSpace N)
    (ha : ∀ z, z ≠ 0 → projPt z ∈ W → A z ≠ 0 ∧ F (projPt z) = projPt (A z))
    (v : HSpace k → HSpace N) (hv : ∀ y ∈ Y, v y ∈ F '' W)
    (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)) :
    let t := fun (x : HSpace k) (y : HSpace N) (a : Fin (M+1) × Fin (M+1)) =>
      x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)
    let G := (fun y => t y (v y)) '' Y
    let L := {a : HSpace k × HSpace N | a.1 ∈ Y ∧ a.2 ∈ W ∧ v a.1 = F a.2}
    let I := (fun a => t a.1 a.2) '' L
    (ProjAlg M G → ProjAlg M I) ∧ (SmallSupport M d G → SmallSupport M d I) := by
  intro t G L I
  let collapse {N : ℕ} (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) (x : HSpace N) : HSpace N :=
    if h : ∃ z : (Fin (N+1) → ℂ), z ≠ 0 ∧ projPt z = x then projPt (A h.choose) else 0

  have collapse_point {N : ℕ} (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) {z : (Fin (N+1) → ℂ)} (nz : z ≠ 0) :
      collapse A (projPt z) = projPt (A z) := by
    have h : ∃ u : (Fin (N+1) → ℂ), u ≠ 0 ∧ projPt u = projPt z := ⟨z,nz,rfl⟩
    unfold collapse
    rw [dif_pos h]
    obtain ⟨c,nc,hc⟩ := (projPt_eq_iff h.choose_spec.1 nz).mp h.choose_spec.2
    rw [show h.choose = c • z from funext hc,map_smul,projPt_smul _ nc]

  let norm2 {k : ℕ} (z : (Fin (k+1) → ℂ)) := ∑ i, z i * star (z i)

  let column (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (b : Fin (N+1)) (i : Fin (k+1)) := e.symm (i,b)
  let row (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (a : Fin (k+1)) (j : Fin (N+1)) := e.symm (a,j)

  let pureRow (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) : (Fin (M+1) → ℂ) :=
    fun a => u (e a).1 * v (e a).2

  let tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (x : HSpace k) (y : HSpace N) : HSpace M :=
    fun a => x ((e a.1).1,(e a.2).1) * y ((e a.1).2,(e a.2).2)

  let pair (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (X : Set (HSpace k)) (Y : Set (HSpace N)) : Set (HSpace M) :=
    {z | ∃ x ∈ X, ∃ y ∈ Y, tensor e x y = z}

  let base (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (z : HSpace M) : HSpace k :=
    fun a => ∑ j, z (column e j a.1,column e j a.2)

  let fibre (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (z : HSpace M) : HSpace N :=
    fun b => ∑ i, z (row e i b.1,row e i b.2)

  have pure_ne (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) {u : (Fin (k+1) → ℂ)} {v : (Fin (N+1) → ℂ)} (nu : u ≠ 0) (nv : v ≠ 0) :
      pureRow e u v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nv
    intro eq
    have h := congrFun eq (e.symm (i,j))
    simp only [pureRow,Equiv.apply_symm_apply,Pi.zero_apply] at h
    exact (mul_ne_zero hi hj) h

  have pure_norm (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) :
      norm2 (pureRow e u v) = norm2 u * norm2 v := by
    unfold norm2
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type' (fun i j => u i * star (u i) * (v j * star (v j)))]
    apply Fintype.sum_equiv e
    intro a
    simp only [pureRow,star_mul']
    ring

  have proj_tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) :
      projPt (pureRow e u v) = tensor e (projPt u) (projPt v) := by
    funext a
    change pureRow e u v a.1 * star (pureRow e u v a.2) / norm2 (pureRow e u v) = _
    rw [pure_norm]
    simp only [tensor,projPt,pureRow,star_mul',norm2,div_mul_div_comm]
    ring

  have trace_mem {X : Set (HSpace k)} (alg : ProjAlg k X) {x : HSpace k} (hx : x ∈ X) :
      ∑ j, x (j,j) = 1 := by
    obtain ⟨w,nw,rfl⟩ := rep_of_mem alg hx
    exact trace_point nw

  have base_tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (x : HSpace k) {y : HSpace N}
      (h : ∑ j, y (j,j) = 1) : base e (tensor e x y) = x := by
    funext a
    simp only [base,column,tensor,Equiv.apply_symm_apply,← Finset.mul_sum,h,mul_one]

  have fibre_tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) {x : HSpace k} (y : HSpace N)
      (h : ∑ j, x (j,j) = 1) : fibre e (tensor e x y) = y := by
    funext a
    simp only [fibre,row,tensor,Equiv.apply_symm_apply,← Finset.sum_mul,h,one_mul]

  let minor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (a b : Fin (M+1)) : MvPolynomial (Fin (M+1)) ℂ :=
    X a * X b - X (column e (e b).2 (e a).1) * X (row e (e b).1 (e a).2)

  have minor_zero (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (a b : Fin (M+1)) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) :
      eval (pureRow e u v) (minor e a b) = 0 := by
    simp only [minor,map_sub,map_mul,eval_X,pureRow,column,row,Equiv.apply_symm_apply]
    ring

  have homogeneous_minor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (a b : Fin (M+1)) :
      (minor e a b).IsHomogeneous 2 :=
    ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))

  have pull_column (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) (b : Fin (N+1))
      {f : MvPolynomial (Fin (k+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
      (zero : eval u f = 0) : eval (pureRow e u v) (rename (column e b) f) = 0 := by
    have eq : pureRow e u v ∘ column e b = v b • u := by
      funext i; simp [pureRow,column,mul_comm]
    rw [eval_rename,eq,Segre.eval_scale hom,zero,mul_zero]

  have pull_row (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) (a : Fin (k+1))
      {f : MvPolynomial (Fin (N+1)) ℂ} {d : ℕ} (hom : f.IsHomogeneous d)
      (zero : eval v f = 0) : eval (pureRow e u v) (rename (row e a) f) = 0 := by
    have eq : pureRow e u v ∘ row e a = u a • v := by
      funext j; simp [pureRow,row]
    rw [eval_rename,eq,Segre.eval_scale hom,zero,mul_zero]

  let equations (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (S : Set (MvPolynomial (Fin (k+1)) ℂ))
      (T : Set (MvPolynomial (Fin (N+1)) ℂ)) : Set (MvPolynomial (Fin (M+1)) ℂ) :=
    {p | (∃ a b, p = minor e a b) ∨ (∃ b, ∃ f ∈ S, p = rename (column e b) f) ∨
      (∃ a, ∃ f ∈ T, p = rename (row e a) f)}

  have alg_pair (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) {X : Set (HSpace k)} {Y : Set (HSpace N)}
      (ax : ProjAlg k X) (ay : ProjAlg N Y) : ProjAlg M (pair e X Y) := by
    obtain ⟨S,hs,descX⟩ := ax
    obtain ⟨T,ht,descY⟩ := ay
    refine ⟨equations e S T,?_,?_⟩
    · rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩|⟨a,f,hf,rfl⟩)
      · exact ⟨2,homogeneous_minor _ _ _⟩
      · obtain ⟨d,hd⟩ := hs f hf
        exact ⟨d,hd.rename_isHomogeneous⟩
      obtain ⟨d,hd⟩ := ht f hf
      exact ⟨d,hd.rename_isHomogeneous⟩
    intro z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      obtain ⟨u,nu,rfl,zu⟩ := (descX _).mp hx
      obtain ⟨v,nv,rfl,zv⟩ := (descY _).mp hy
      refine ⟨_,pure_ne e nu nv,proj_tensor e _ _,?_⟩
      rintro p (⟨a,b,rfl⟩|⟨b,f,hf,rfl⟩|⟨a,f,hf,rfl⟩)
      · exact minor_zero _ _ _ _ _
      · obtain ⟨d,hd⟩ := hs f hf
        exact pull_column _ _ _ _ hd (zu _ hf)
      obtain ⟨d,hd⟩ := ht f hf
      exact pull_row _ _ _ _ hd (zv _ hf)
    rintro ⟨w,nw,rfl,zero⟩
    obtain ⟨b,hb⟩ := Function.ne_iff.mp nw
    have nb : w b ≠ 0 := hb
    let u := w ∘ column e (e b).2
    let v := w ∘ row e (e b).1
    have nu : u ≠ 0 := by
      intro h
      exact nb (by simpa [u,column] using congrFun h (e b).1)
    have nv : v ≠ 0 := by
      intro h
      exact nb (by simpa [v,row] using congrFun h (e b).2)
    have fact : pureRow e u v = w b • w := by
      funext a
      have h := zero _ (Or.inl ⟨a,b,rfl⟩)
      simp only [minor,map_sub,map_mul,eval_X,sub_eq_zero] at h
      rw [Pi.smul_apply,smul_eq_mul,mul_comm (w b)]
      exact h.symm
    refine ⟨projPt u,(descX _).mpr ⟨u,nu,rfl,?_⟩,projPt v,(descY _).mpr ⟨v,nv,rfl,?_⟩,?_⟩
    · intro f hf
      have h := zero _ (Or.inr (Or.inl ⟨(e b).2,f,hf,rfl⟩))
      rwa [eval_rename] at h
    · intro f hf
      have h := zero _ (Or.inr (Or.inr ⟨(e b).1,f,hf,rfl⟩))
      rwa [eval_rename] at h
    rw [← proj_tensor,fact,projPt_smul _ nb]

  let value (L : (Fin (M+1) × Fin (M+1) → ℂ)) (z : (Fin (M+1) → ℂ)) (i : Fin (M+1)) := ∑ j, L (i,j) * z j

  let matrix (L : (Fin (M+1) × Fin (M+1) → ℂ)) : (Fin (M+1) → ℂ) →ₗ[ℂ] (Fin (M+1) → ℂ) :=
    { toFun := value L
      map_add' x y := by funext i; simp [value,mul_add,sum_add_distrib]
      map_smul' a x := by funext i; simp [value,mul_sum,mul_left_comm] }

  let projectRow (L : (Fin (M+1) × Fin (M+1) → ℂ)) := collapse (matrix L)

  have project_point (L : (Fin (M+1) × Fin (M+1) → ℂ)) {z : (Fin (M+1) → ℂ)} (nz : z ≠ 0) :
      projectRow L (projPt z) = projPt (value L z) := collapse_point (matrix L) nz

  let NoBase (X : Set (HSpace M)) (L : (Fin (M+1) × Fin (M+1) → ℂ)) :=
    ∀ z, z ≠ 0 → projPt z ∈ X → value L z ≠ 0

  let form (L : (Fin (M+1) × Fin (M+1) → ℂ)) (i : Fin (M+1)) : MvPolynomial (Fin (M+1)) ℂ :=
    ∑ j, C (L (i,j)) * MvPolynomial.X j

  have form_hom (L : (Fin (M+1) × Fin (M+1) → ℂ)) (i) : (form L i).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X ℂ j).C_mul _)

  have eval_form (L : (Fin (M+1) × Fin (M+1) → ℂ)) (i) (z) : eval z (form L i) = value L z i := by
    simp only [form,map_sum,map_mul,eval_C,eval_X,value]

  let pullForm (L : (Fin (M+1) × Fin (M+1) → ℂ)) (f : MvPolynomial (Fin (M+1)) ℂ) :
      MvPolynomial (Fin (M+1)) ℂ :=
    ∑ e ∈ f.support, C (coeff e f) * ∏ i ∈ e.support, (form L i) ^ (e i)

  have pull_hom {d : ℕ} (L : (Fin (M+1) × Fin (M+1) → ℂ)) {f : MvPolynomial (Fin (M+1)) ℂ} (hom : f.IsHomogeneous d) :
      (pullForm L f).IsHomogeneous d := by
    apply IsHomogeneous.sum
    intro e he
    apply IsHomogeneous.C_mul
    rw [hom.degree_eq_sum_deg_support he]
    exact IsHomogeneous.prod _ _ (fun i => e i) (fun i _ => by
      simpa only [one_mul] using (form_hom L i).pow (e i))

  have eval_pull (L : (Fin (M+1) × Fin (M+1) → ℂ)) (z : (Fin (M+1) → ℂ)) (f) :
      eval z (pullForm L f) = eval (value L z) f := by
    rw [MvPolynomial.eval_eq (value L z)]
    simp only [pullForm,map_sum,map_mul,map_prod,map_pow,eval_C,eval_form]

  let inside (X : Set (HSpace M)) (L : (Fin (M+1) × Fin (M+1) → ℂ)) (Y : Set (HSpace M)) :=
    X ∩ projectRow L ⁻¹' Y

  have alg_inside {X Y : Set (HSpace M)} {L : (Fin (M+1) × Fin (M+1) → ℂ)}
      (ax : ProjAlg M X) (ok : NoBase X L) (ay : ProjAlg M Y) :
      ProjAlg M (inside X L Y) := by
    obtain ⟨F,hF,dF⟩ := ax
    obtain ⟨G,hG,dG⟩ := ay
    refine ⟨F ∪ pullForm L '' G,?_,?_⟩
    · rintro f (hf|⟨g,hg,rfl⟩)
      · exact hF f hf
      obtain ⟨e,he⟩ := hG g hg
      exact ⟨_,pull_hom L he⟩
    intro x
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨z,nz,rfl,zero⟩ := (dF _).mp hx
      have nv := ok _ nz hx
      rw [mem_preimage,project_point _ nz] at hy
      obtain ⟨v,hv,eq,zv⟩ := (dG _).mp hy
      obtain ⟨a,_,ha⟩ := (projPt_eq_iff nv hv).mp eq.symm
      have line : value L z = a • v := funext ha
      refine ⟨z,nz,rfl,?_⟩
      rintro f (hf|⟨g,hg,rfl⟩)
      · exact zero _ hf
      obtain ⟨e,he⟩ := hG g hg
      rw [eval_pull,line,Segre.eval_scale he,zv _ hg,mul_zero]
    rintro ⟨z,nz,rfl,zero⟩
    have hx := (dF _).mpr ⟨z,nz,rfl,fun f hf => zero f (Or.inl hf)⟩
    refine ⟨hx,?_⟩
    rw [mem_preimage,project_point _ nz]
    apply (dG _).mpr
    refine ⟨_,ok _ nz hx,rfl,?_⟩
    intro g hg
    rw [← eval_pull]
    exact zero _ (Or.inr ⟨g,hg,rfl⟩)

  have small_inside {X Y : Set (HSpace M)} {L : (Fin (M+1) × Fin (M+1) → ℂ)}
      (ax : ProjAlg M X) (ok : NoBase X L) (sy : SmallSupport M d Y) :
      SmallSupport M d (inside X L Y) := by
    obtain ⟨alg,B,hB⟩ := sy
    let D : Fin (d+1) → (Fin (M+1) → ℂ) := fun i j => ∑ l, B i l * L (l,j)
    refine ⟨alg_inside ax ok alg,D,?_⟩
    rintro z nz ⟨hx,hy⟩
    rw [mem_preimage,project_point _ nz] at hy
    obtain ⟨i,hi⟩ := hB _ (ok _ nz hx) hy
    refine ⟨i,?_⟩
    simp only [D,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simpa only [value,Finset.mul_sum] using hi

  /- A linear operator on the second Segre factor, expressed in ambient
  coordinates. Pulling back all homogeneous equations along its rows
  preserves their degree. -/
  let transform (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) : (Fin (M+1) → ℂ) →ₗ[ℂ] (Fin (M+1) → ℂ) :=
    { toFun z i := A (z ∘ row e (e i).1) (e i).2
      map_add' z w := by
        funext i
        change A ((z+w) ∘ row e (e i).1) (e i).2 = _
        rw [show (z+w) ∘ row e (e i).1 = (z ∘ row e (e i).1) + (w ∘ row e (e i).1) by rfl,
          map_add]
        rfl
      map_smul' c z := by
        funext i
        change A ((c • z) ∘ row e (e i).1) (e i).2 = _
        rw [show (c • z) ∘ row e (e i).1 = c • (z ∘ row e (e i).1) by rfl,map_smul]
        rfl }

  let coeffs (F : (Fin (M+1) → ℂ) →ₗ[ℂ] (Fin (M+1) → ℂ)) : (Fin (M+1) × Fin (M+1) → ℂ) :=
    fun a => F (Pi.single a.2 1) a.1

  have coeffs_apply (F : (Fin (M+1) → ℂ) →ₗ[ℂ] (Fin (M+1) → ℂ)) (z : (Fin (M+1) → ℂ)) :
      value (coeffs F) z = F z := by
    have ex : ∑ j, z j • (Pi.single j 1 : (Fin (M+1) → ℂ)) = z := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    funext i
    calc
      value (coeffs F) z i = F (∑ j, z j • (Pi.single j 1 : (Fin (M+1) → ℂ))) i := by
        rw [map_sum,Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact mul_comm _ _
      _ = _ := by rw [ex]

  have transform_tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) (u : (Fin (k+1) → ℂ)) (v : (Fin (N+1) → ℂ)) :
      transform e A (pureRow e u v) = pureRow e u (A v) := by
    funext i
    have eq : pureRow e u v ∘ row e (e i).1 = (u (e i).1) • v := by
      funext j
      simp [pureRow,row]
    change A (pureRow e u v ∘ row e (e i).1) (e i).2 = _
    rw [eq,map_smul]
    rfl

  have free_tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) {Y : Set (HSpace k)} {W : Set (HSpace N)}
      (ay : ProjAlg k Y) (aw : ProjAlg N W)
      (ha : ∀ v : (Fin (N+1) → ℂ), v ≠ 0 → projPt v ∈ W → A v ≠ 0) :
      NoBase (pair e Y W) (coeffs (transform e A)) := by
    rintro z nz ⟨x,hx,y,hy,eq⟩
    obtain ⟨u,nu,rfl⟩ := rep_of_mem ay hx
    obtain ⟨v,nv,rfl⟩ := rep_of_mem aw hy
    rw [← proj_tensor] at eq
    obtain ⟨c,nc,hc⟩ := (projPt_eq_iff nz (pure_ne e nu nv)).mp eq.symm
    rw [coeffs_apply, show z = c • pureRow e u v from funext hc, map_smul,transform_tensor]
    exact smul_ne_zero nc (pure_ne e nu (ha v nv hy))

  have project_tensor (e : (Fin (M+1) ≃ Fin (k+1) × Fin (N+1))) {Y : Set (HSpace k)} {W : Set (HSpace N)}
      (ay : ProjAlg k Y) (aw : ProjAlg N W) {x y} (hx : x ∈ Y) (hy : y ∈ W) :
      projectRow (coeffs (transform e A)) (tensor e x y) = tensor e x (collapse A y) := by
    obtain ⟨u,nu,rfl⟩ := rep_of_mem ay hx
    obtain ⟨v,nv,rfl⟩ := rep_of_mem aw hy
    rw [← proj_tensor,project_point _ (pure_ne e nu nv),coeffs_apply,
      transform_tensor,proj_tensor,collapse_point _ nv]
  have evalF (y) (hy : y ∈ W) : collapse A y = F y := by
    obtain ⟨u,nu,rfl⟩ := rep_of_mem aw hy
    rw [collapse_point _ nu,(ha u nu hy).2]
  have tr {x} (hx : x ∈ F '' W) : ∑ i, x (i,i) = 1 := by
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨u,nu,rfl⟩ := rep_of_mem aw hy
    rw [(ha u nu hy).2]
    exact trace_point (ha u nu hy).1
  have eq : I = inside (pair e Y W) (coeffs (transform e A)) G := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy,h⟩,rfl⟩
      refine ⟨⟨_,hx,_,hy,rfl⟩,?_⟩
      change projectRow (coeffs (transform e A)) (tensor e x y) ∈ G
      rw [project_tensor e ay aw hx hy,evalF _ hy]
      exact ⟨x,hx,congrArg (tensor e x) h⟩
    · rintro ⟨⟨x,hx,y,hy,rfl⟩,h⟩
      rw [Set.mem_preimage,project_tensor e ay aw hx hy,evalF _ hy] at h
      obtain ⟨a,ha',he⟩ := h
      change tensor e a (v a) = tensor e x (F y) at he
      have b := congrArg (base e) he
      rw [base_tensor e _ (tr (hv _ ha')),base_tensor e _ (tr ⟨_,hy,rfl⟩)] at b
      subst a
      have h' := congrArg (fibre e) he
      rw [fibre_tensor e _ (trace_mem ay hx),fibre_tensor e _ (trace_mem ay hx)] at h'
      exact ⟨(x,y),⟨hx,hy,h'⟩,rfl⟩
  have free := free_tensor e ay aw (fun z nz hz => (ha z nz hz).1)
  rw [eq]
  exact ⟨alg_inside (alg_pair e ay aw) free,small_inside (alg_pair e ay aw) free⟩

/- The compactness argument is adapted from the merged proof
wp-hodge-conjecture.R2.H1.R2.H2.R1.H1, lines 3216–3258. -/
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [Segre.eval_scale hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

open Metric in
/-- A relative nonempty open with singleton fibres suffices. Restriction
over a closed ball gives a homeomorphism, then Tietze supplies both
ambient maps. We keep the punctured conditions at the marked point. -/
theorem local_inverse {b N : ℕ} {B : Set (HSpace b)} {W : Set (HSpace N)}
    (ab : ProjAlg b B) (aw : ProjAlg N W) (l : C(↥B,HSpace N))
    (ml : ∀ a : ↥B, l a ∈ W)
    {P : Set (HSpace N)} (op : IsOpen P) (nw : (W ∩ P).Nonempty)
    (one : ∀ w ∈ W ∩ P, ∃! a : ↥B, l a = w) :
    ∃ (f : C(HSpace b,HSpace N)) (g : C(HSpace N,HSpace b))
      (U : Set (HSpace b)) (V : Set (HSpace N)) (x : HSpace b), x ∈ U ∧
    (∃ D, IsOpen D ∧ U = B ∩ D) ∧ (∃ D, IsOpen D ∧ V = W ∩ D) ∧
    MapsTo f B W ∧ MapsTo f U V ∧ MapsTo g V B ∧
    (∀ z ∈ U, g (f z) = z) ∧
    MapsTo f (B \ {x}) (W \ {f x}) ∧ MapsTo g (V \ {f x}) (B \ {x}) ∧
    ∀ a : ↥B, f a.val = l a := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  have cb := projective_compact ab
  obtain ⟨f,hf⟩ := l.exists_restrict_eq cb.isClosed
  have fe (a : ↥B) : f a.val = l a := DFunLike.congr_fun hf a
  have mf : MapsTo f B W := fun z hz => (fe ⟨z,hz⟩).symm ▸ ml ⟨z,hz⟩
  obtain ⟨w,hw,hp⟩ := nw
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hp)
  let Z := W ∩ closedBall w r
  let K := B ∩ f ⁻¹' closedBall w r
  have cz : IsClosed Z := (projective_compact aw).isClosed.inter isClosed_closedBall
  have ck : IsCompact K := cb.inter_right (isClosed_closedBall.preimage f.continuous)
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp ck
  let rel : ↥K → ↥Z := fun x => ⟨f x.val,mf x.property.1,x.property.2⟩
  have bij : Function.Bijective rel := by
    constructor
    · intro a b h
      have uniq := one (f a.val) ⟨mf a.property.1,hsub a.property.2⟩
      have he : f a.val = f b.val := congrArg Subtype.val h
      have s : (⟨a.val,a.property.1⟩ : ↥B) = ⟨b.val,b.property.1⟩ :=
        uniq.unique (fe ⟨a.val,a.property.1⟩).symm ((fe ⟨b.val,b.property.1⟩).symm.trans he.symm)
      exact Subtype.ext (congrArg (fun a : ↥B => a.val) s)
    · intro z
      obtain ⟨a,ha,_⟩ := one z.val ⟨z.property.1,hsub z.property.2⟩
      have ea := (fe a).trans ha
      exact ⟨⟨a.val,a.property,show f a.val ∈ closedBall w r from ea.symm ▸ z.property.2⟩,
        Subtype.ext ea⟩
  let j : ↥K ≃ ↥Z := Equiv.ofBijective rel bij
  have cj : Continuous j := (f.continuous.comp continuous_subtype_val).subtype_mk _
  let h := cj.homeoOfEquivCompactToT2
  let inv : C(↥Z,HSpace b) := ⟨fun z => (h.symm z).val,continuous_subtype_val.comp h.symm.continuous⟩
  obtain ⟨g,hg⟩ := inv.exists_restrict_eq cz
  have ge (z : ↥Z) : g z.val = (h.symm z).val := DFunLike.congr_fun hg z
  have back (z : ↥Z) : g z.val ∈ B ∧ f (g z.val) = z.val := by
    rw [ge]
    exact ⟨(h.symm z).property.1,congrArg Subtype.val (h.apply_symm_apply z)⟩
  obtain ⟨a,ha,uniq⟩ := one w ⟨hw,hp⟩
  have ea := (fe a).trans ha
  let U := B ∩ f ⁻¹' ball w r
  let V := W ∩ ball w r
  have vz : V ⊆ Z := fun z hz => ⟨hz.1,ball_subset_closedBall hz.2⟩
  refine ⟨f,g,U,V,a.val,⟨a.property,show f a.val ∈ ball w r from ea.symm ▸ mem_ball_self hr⟩,
    ⟨_,isOpen_ball.preimage f.continuous,rfl⟩,⟨_,isOpen_ball,rfl⟩,mf,
    fun z hz => ⟨mf hz.1,hz.2⟩,fun z hz => (back ⟨z,vz hz⟩).1,?_,?_,?_,fe⟩
  · intro z hz
    let u : ↥K := ⟨z,hz.1,ball_subset_closedBall hz.2⟩
    exact (ge (h u)).trans (congrArg Subtype.val (h.symm_apply_apply u))
  · intro z hz
    refine ⟨mf hz.1,fun bad => hz.2 ?_⟩
    have he : f z = f a.val := bad
    exact congrArg Subtype.val (uniq ⟨z,hz.1⟩ ((fe ⟨z,hz.1⟩).symm.trans (he.trans ea)))
  · intro z hz
    have q : g z ∈ B ∧ f (g z) = z := back ⟨z,vz hz.1⟩
    exact ⟨q.1,fun bad => hz.2 (q.2.symm.trans (congrArg f (show g z = a.val from bad)))⟩

end R03Orbit

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H2_R1

open R03Orbit

/-- Smooth resolution of a linear image identifying precisely the
orbits of a finite coordinate action. The resolution must have finite
fundamental group. Its graph and its generic degree are specified
independently of all ordered configurations. -/
def H1 : Prop :=
  ∀ N d W, SmoothProj N d W →
  ∀ (A : (Fin (N+1) → ℂ) →ₗ[ℂ] (Fin (N+1) → ℂ)) (F : HSpace N → HSpace N),
  (∀ z, z ≠ 0 → projPt z ∈ W → A z ≠ 0 ∧ F (projPt z) = projPt (A z)) →
  (∃ G : Finset (Equiv.Perm (Fin (N+1))), ∀ x ∈ W, ∀ y,
    (y ∈ W ∧ F x = F y) ↔ ∃ σ ∈ G, y = fun a => x (σ a.1,σ a.2)) →
  (∃ (Q : Type) (_ : TopologicalSpace Q) (q : ↥W → Q), Topology.IsQuotientMap q ∧
    (∀ x y, q x = q y ↔ F x.val = F y.val) ∧ ∀ b, Finite (FundamentalGroup Q b)) →
  ∃ k Y, SmoothProj k d Y ∧ (∀ b, Finite (FundamentalGroup (↥Y) b)) ∧
    ∃ v : HSpace k → HSpace N, v '' Y = F '' W ∧
    (∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)),
      ProjAlg M ((fun y : HSpace k => fun a =>
        y ((e a.1).1,(e a.2).1) * v y ((e a.1).2,(e a.2).2)) '' Y)) ∧
    ∃ P, IsOpen P ∧ (W ∩ P).Nonempty ∧
      ∀ w ∈ W ∩ P, ∃! y : ↥Y, v y.val = F w

/-- Smooth model of the dominating component of a projective
relation with generically one-point fibres. Only continuous maps on
the model itself are requested. -/
def H2 : Prop :=
  ∀ k N d Y W, SmoothProj k d Y → SmoothProj N d W →
  ∀ L : Set (HSpace k × HSpace N),
  (∀ z ∈ L, z.1 ∈ Y ∧ z.2 ∈ W) →
  (∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)),
    ProjAlg M ((fun z : HSpace k × HSpace N => fun a =>
      z.1 ((e a.1).1,(e a.2).1) * z.2 ((e a.1).2,(e a.2).2)) '' L)) →
  (∀ w ∈ W, ∃ y, (y,w) ∈ L) →
  (∃ P, IsOpen P ∧ (W ∩ P).Nonempty ∧ ∀ w ∈ W ∩ P, ∃! y : ↥Y, (y.val,w) ∈ L) →
  ∃ b B, SmoothProj b d B ∧
    ∃ (f : C(↥B,HSpace N)) (u : C(↥B,↥Y)), (∀ a : ↥B, ((u a).val,f a) ∈ L) ∧
    ∃ O, IsOpen O ∧ (W ∩ O).Nonempty ∧ ∀ w ∈ W ∩ O, ∃! a : ↥B, f a = w

/-- Algebraization of a finite universal cover, retaining a dimension
bound on the graph of a pulled back projective map. -/
def H3 : Prop :=
  ∀ k N d Y, SmoothProj k d Y → (∀ b, Finite (FundamentalGroup (↥Y) b)) →
  ∀ v : HSpace k → HSpace N, (∀ y ∈ Y, ∃ z, z ≠ 0 ∧ projPt z = v y) →
  (∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)),
    ProjAlg M ((fun y : HSpace k => fun a =>
      y ((e a.1).1,(e a.2).1) * v y ((e a.1).2,(e a.2).2)) '' Y)) →
  ∃ l D, SmoothProj l d D ∧ SimplyConnectedSpace (↥D) ∧
    ∃ (p : HSpace l → HSpace k) (hp : MapsTo p D Y) (δ : ℕ),
    let q : ↥D → ↥Y := fun y => ⟨p y.val,hp y.property⟩
    IsCoveringMap q ∧ Nonempty (∀ y, {z // q z = y} ≃ Fin δ) ∧ 0 < δ ∧
    ∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1)),
      SmallSupport M d ((fun z : HSpace l => fun a =>
        z ((e a.1).1,(e a.2).1) * v (p z) ((e a.1).2,(e a.2).2)) '' D)

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 3200 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1.H2 := by
  intro res model cover n d X hX site r hr
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl _ hr)
  | succ m =>
    intro E S hS
    obtain ⟨sub,stable,⟨N,e,hW⟩,Q,tQ,q,hq,hqo,finite⟩ := hS
    obtain ⟨enc,back,form,left,A,F,af,fg,⟨π,hπ,eπ⟩,orb⟩ :=
      finite_map hX.1 S sub stable e q hq hqo
    let W := enc '' S
    have sw : SmoothProj N d W := by
      have ee : (fun x : Fin (m+1) → HSpace n => fun a : Fin (N+1) × Fin (N+1) =>
          ∏ i, x i (e a.1 i,e a.2 i)) = ⇑enc := funext fun x => funext fun a => (form x a).symm
      rw [ee] at hW
      exact hW
    obtain ⟨k,Y,sy,fy,v,eqv,graph,P,oP,wP,one⟩ :=
      res N d W sw A F af fg ⟨Q,tQ,π,hπ,eπ,finite⟩
    have hv (y) (hy : y ∈ Y) : v y ∈ F '' W := eqv ▸ mem_image_of_mem v hy
    have pt (y) (hy : y ∈ Y) : ∃ z, z ≠ 0 ∧ projPt z = v y := by
      obtain ⟨w,hw,he⟩ := hv _ hy
      obtain ⟨z,nz,rfl⟩ := rep_of_mem sw.1 hw
      exact ⟨A z,(af _ nz hw).1,(af _ nz hw).2.symm.trans he⟩
    let L := {a : HSpace k × HSpace N | a.1 ∈ Y ∧ a.2 ∈ W ∧ v a.1 = F a.2}
    have allw (w) (hw : w ∈ W) : ∃ y, (y,w) ∈ L := by
      have h : F w ∈ v '' Y := eqv.symm ▸ mem_image_of_mem F hw
      obtain ⟨y,hy,he⟩ := h
      exact ⟨y,hy,hw,he⟩
    have generic (w) (hw : w ∈ W ∩ P) : ∃! y : ↥Y, (y.val,w) ∈ L := by
      obtain ⟨y,hy,u⟩ := one w hw
      exact ⟨y,⟨y.property,hw.1,hy⟩,fun z hz => u z hz.2.2⟩
    obtain ⟨M,j,alg⟩ := graph
    have al := (pull_graph (d := d) sy.1 sw.1 A F af v hv j).1 alg
    obtain ⟨b,B,sb,l,u,link,O,oO,wO,un⟩ :=
      model k N d Y W sy sw L (fun _ h => ⟨h.1,h.2.1⟩)
        ⟨M,j,al⟩ allw ⟨P,oP,wP,generic⟩
    obtain ⟨f,g,U,V,x,hx,ou,ov,mf,mu,mg,gu,mx,gx,ef⟩ :=
      local_inverse sb.1 sw.1 l (fun a => (link a).2.1) oO wO un
    obtain ⟨l',D,sd,sc,p,hp,δ,cp,fp,dp,M',j',small⟩ :=
      cover k N d Y sy fy v pt ⟨M,j,alg⟩
    let T := {z : HSpace l' × E | z.1 ∈ D ∧ z.2 ∈ S ∧ v (p z.1) = F (enc z.2)}
    refine ⟨l',D,sd,sc,T,fun _ h => ⟨h.1,h.2.1⟩,?_,?_,↥Y,inferInstance,b,N,δ,B,sb,enc,back,
      sw,left,f,g,U,V,x,hx,ou,ov,mf,mu,mg,gu,mx,gx,
      fun y => ⟨p y.val,hp y.property⟩,cp,fp,dp,u,?_⟩
    · intro y hy
      obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := hv _ (hp hy)
      refine ⟨z,fun a => ⟨?_,?_⟩⟩
      · intro ha
        exact (orb _ hz _ ha.2.1).mp (he.trans ha.2.2)
      · rintro ⟨σ,rfl⟩
        exact ⟨hy,stable z hz σ,he.symm.trans ((orb _ hz _ (stable z hz σ)).mpr ⟨σ,rfl⟩)⟩
    · let j'' := j'.trans (Equiv.prodCongr (Equiv.refl _) e)
      have si := (pull_graph (d := d) sd.1 sw.1 A F af (v ∘ p)
        (fun _ h => hv _ (hp h)) j').2 small
      refine ⟨M',j'',?_⟩
      let mapT := fun (z : HSpace l' × E) (ij : Fin (M'+1) × Fin (M'+1)) =>
        z.1 ((j'' ij.1).1,(j'' ij.2).1) * ∏ i, z.2 i ((j'' ij.1).2 i,(j'' ij.2).2 i)
      let mapL := fun (z : HSpace l' × HSpace N) (ij : Fin (M'+1) × Fin (M'+1)) =>
        z.1 ((j' ij.1).1,(j' ij.2).1) * z.2 ((j' ij.1).2,(j' ij.2).2)
      have maps (y : HSpace l') (a : E) : mapT (y,a) = mapL (y,enc a) := by
        funext ij
        simp only [mapT,mapL,form]
        rfl
      have same : mapT '' T = mapL '' {a | a.1 ∈ D ∧ a.2 ∈ W ∧ v (p a.1) = F a.2} := by
        ext w
        constructor
        · rintro ⟨⟨y,a⟩,⟨hy,ha,h⟩,rfl⟩
          exact ⟨(y,enc a),⟨hy,⟨_,ha,rfl⟩,h⟩,(maps y a).symm⟩
        · rintro ⟨⟨y,w⟩,⟨hy,⟨a,ha,rfl⟩,h⟩,rfl⟩
          exact ⟨(y,a),⟨hy,ha,h⟩,maps y a⟩
      change SmallSupport M' d (mapT '' T)
      rw [same]
      exact si
    · intro a y h
      have py : p y.val = (u a).val := congrArg Subtype.val h
      obtain ⟨z,hz,he⟩ := mf a.property
      change y.val ∈ D ∧ back (f a.val) ∈ S ∧ v (p y.val) = F (enc (back (f a.val)))
      rw [← he,left z hz,py,he,ef]
      exact ⟨y.property,hz,(link a).2.2⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H2_R1
end
