import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Topology.Algebra.MvPolynomial

/-
Grid and root labels are independent of both the number of terms and the coefficients.
The grid method and target come from @William7743 (desk note #3333917, renumbered #3334159).
The multiset estimate GridLift.avoid is imported from the ancestor reduction #400549.
-/

/- Exact finite quadratic models for simultaneous simple polynomial branches.
Each subexpression contributes the change in its value at the given center.
The product rule for finite changes has just one extra bilinear term.
-/
namespace QuadraticBranches
open MvPolynomial Filter
open scoped Topology
variable {k n m J : ℕ}

lemma coord (i : Option (Fin k)) :
    ∃ A : (Fin k → ℂ) →L[ℂ] ℂ, ∀ (d z : ℂ) (w t : Fin k → ℂ),
      i.elim (d+z) (w+t) - i.elim d w =
      eval (fun j : Option (Fin k) => j.elim d w)
        (pderiv none (X i)) * z + A t := by
  cases i with
  | none => exact ⟨0, by simp [pderiv_X]⟩
  | some j =>
    refine ⟨ContinuousLinearMap.proj j, ?_⟩
    simp [pderiv_X]

lemma rules (P : MvPolynomial (Option (Fin k)) ℂ) :
    ∃ S : Finset (MvPolynomial (Option (Fin k)) ℂ), P ∈ S ∧
    ∀ Q ∈ S, ∀ (d : ℂ) (w : Fin k → ℂ) (m : ℕ)
      (read : MvPolynomial (Option (Fin k)) ℂ → (Fin m → ℂ) →L[ℂ] ℂ),
    ∃ (A : (Fin k → ℂ) →L[ℂ] ℂ)
      (B : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) →L[ℂ] ℂ),
      ∀ (z : ℂ) (t : Fin k → ℂ) (y : Fin m → ℂ),
      let x := fun j : Option (Fin k) => j.elim d w
      let x' := fun j : Option (Fin k) => j.elim (d+z) (w+t)
      (∀ R ∈ S, read R y = eval x' R - eval x R) →
      (∀ i, read (X i) y = x' i - x i) →
      eval x' Q - eval x Q = eval x (pderiv none Q) * z + A t + B y y := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{C a}, by simp, ?_⟩
    intro Q hQ d w m read
    rw [Finset.mem_singleton] at hQ
    subst Q
    exact ⟨0,0,by simp⟩
  | add P T ih jh =>
    obtain ⟨S,hs,s⟩ := ih
    obtain ⟨U,hu,u⟩ := jh
    let V := insert (P+T) (S ∪ U)
    have sv : S ⊆ V := fun R h => Finset.mem_insert_of_mem (Finset.mem_union_left U h)
    have uv : U ⊆ V := fun R h => Finset.mem_insert_of_mem (Finset.mem_union_right S h)
    refine ⟨V,Finset.mem_insert_self _ _,?_⟩
    intro Q hQ d w m read
    rcases Finset.mem_insert.mp hQ with rfl|mem
    · obtain ⟨A,B,h⟩ := s P hs d w m read
      obtain ⟨C',D,e⟩ := u T hu d w m read
      refine ⟨A+C',B+D,?_⟩
      intro z t y x x' good var
      have q := h z t y (fun R hR => good R (sv hR)) var
      have r := e z t y (fun R hR => good R (uv hR)) var
      change eval x' P - eval x P = eval x (pderiv none P) * z + A t + B y y at q
      change eval x' T - eval x T = eval x (pderiv none T) * z + C' t + D y y at r
      simp only [map_add, add_apply]
      linear_combination q + r
    · rcases Finset.mem_union.mp mem with h|h
      · obtain ⟨A,B,e⟩ := s Q h d w m read
        exact ⟨A,B,fun z t y good var => e z t y (fun R hR => good R (sv hR)) var⟩
      · obtain ⟨A,B,e⟩ := u Q h d w m read
        exact ⟨A,B,fun z t y good var => e z t y (fun R hR => good R (uv hR)) var⟩
  | mul_X P i ih =>
    obtain ⟨S,hs,s⟩ := ih
    let V := insert (P*X i) S
    have sv : S ⊆ V := Finset.subset_insert _ _
    refine ⟨V,Finset.mem_insert_self _ _,?_⟩
    intro Q hQ d w m read
    rcases Finset.mem_insert.mp hQ with rfl|mem
    · obtain ⟨A,B,h⟩ := s P hs d w m read
      obtain ⟨C',e⟩ := coord i
      let x := fun j : Option (Fin k) => j.elim d w
      let D := (ContinuousLinearMap.mul ℂ ℂ).bilinearComp (read P) (read (X i))
      refine ⟨x i • A + eval x P • C', x i • B + D, ?_⟩
      intro z t y x₀ x' good var
      have q := h z t y (fun R hR => good R (sv hR)) var
      change eval x' P - eval x P = eval x (pderiv none P) * z + A t + B y y at q
      have r : x' i - x i = eval x (pderiv none (X i)) * z + C' t := e d z w t
      have b : D y y = (eval x' P - eval x P) * (x' i - x i) := by
        change read P y * read (X i) y = _
        rw [good P (sv hs),var]
      simp only [pderiv_mul,map_mul,map_add,eval_X,add_apply,
        smul_apply,smul_eq_mul,b]
      change eval x' P * x' i - eval x P * x i =
        (eval x (pderiv none P) * x i + eval x P * eval x (pderiv none (X i))) * z +
        (x i * A t + eval x P * C' t) +
        (x i * B y y + (eval x' P - eval x P) * (x' i - x i))
      linear_combination x i * q + eval x P * r
    · obtain ⟨A,B,e⟩ := s Q mem d w m read
      exact ⟨A,B,fun z t y good var => e z t y (fun R hR => good R (sv hR)) var⟩

lemma bundle (C : Fin m → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ B : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ),
      ∀ x y i, B x y i = C i x y := by
  let A : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    { toFun := fun x => ContinuousLinearMap.pi fun i => C i x
      map_add' := by
        intro x y
        ext1 v
        funext i
        simp
      map_smul' := by
        intro c x
        ext1 v
        funext i
        simp }
  exact ⟨LinearMap.toContinuousLinearMap A, fun x y i => rfl⟩

lemma eliminate {a b z t u v w f : ℂ} (ha : a ≠ 0)
    (hp : 0 = a * z + t + u) (hq : f = b * z + v + w) :
    f = (v - b / a * t) + (w - b / a * u) := by
  field_simp
  linear_combination a * hq - b * hp

set_option maxHeartbeats 800000 in
lemma exact_model
    (P : Fin J → Fin n → MvPolynomial (Option (Fin k)) ℂ)
    (d : Fin J → Fin n → ℂ) (w : Fin J → Fin k → ℂ)
    (zero : ∀ b l, eval (fun j => Option.elim j (d b l) (w b)) (P b l) = 0)
    (reg : ∀ b l, eval (fun j => Option.elim j (d b l) (w b))
      (pderiv none (P b l)) ≠ 0) :
    ∃ m : ℕ, let V := Fin m → ℂ
    ∃ (p : Fin n → Fin m) (Y : (Fin n → ℂ) × (Fin k → ℂ) → V)
      (L : Fin J → (Fin k → ℂ) →L[ℂ] V) (B : Fin J → V →L[ℂ] V →L[ℂ] V),
      Continuous Y ∧ (∀ z t l, Y (z,t) (p l) = z l) ∧
      ∀ (b : Fin J) (z : Fin n → ℂ) (t : Fin k → ℂ),
        (∀ l, eval (fun j => Option.elim j (d b l + z l) (w b + t)) (P b l) = 0) →
        let y := Y (d b + z,w b + t) - Y (d b,w b)
        y = L b t + B b y y := by
  classical
  choose T included rule using rules (k:=k)
  let D := Finset.univ.image (fun a : Fin J × Fin n => P a.1 a.2) ∪
    Finset.univ.image (fun i : Option (Fin k) => (X i : MvPolynomial _ ℂ))
  let S := D.biUnion T
  have inc (Q) (h : Q ∈ D) : T Q ⊆ S := fun R hR => Finset.mem_biUnion.mpr ⟨Q,h,hR⟩
  have hX (i : Option (Fin k)) : X i ∈ S :=
    inc _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)) (included _)
  have hP (b l) : P b l ∈ S :=
    inc _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b,l),Finset.mem_univ _,rfl⟩)) (included _)
  let m := Fintype.card (Fin n × ↥S)
  let V := Fin m → ℂ
  let e : Fin n × ↥S ≃ Fin m := Fintype.equivFin _
  let Y := fun (u : (Fin n → ℂ) × (Fin k → ℂ)) (a : Fin m) =>
    eval (fun j => Option.elim j (u.1 (e.symm a).1) u.2) (e.symm a).2.val
  let p := fun l => e (l,⟨X none,hX none⟩)
  have projects (z t l) : Y (z,t) (p l) = z l := by simp [Y,p]
  have cont : Continuous Y := by
    refine continuous_pi fun a => (MvPolynomial.continuous_eval (e.symm a).2.val).comp ?_
    refine continuous_pi fun j => ?_
    cases j with
    | none => exact (continuous_apply _).comp continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd
  let x := fun b l (j : Option (Fin k)) => j.elim (d b l) (w b)
  let x' := fun b l (z : Fin n → ℂ) (t : Fin k → ℂ) (j : Option (Fin k)) =>
    j.elim (d b l + z l) (w b + t)
  let incY := fun b (z : Fin n → ℂ) (t : Fin k → ℂ) => Y (d b+z,w b+t) - Y (d b,w b)
  let read := fun (l : Fin n) (R : MvPolynomial (Option (Fin k)) ℂ) =>
    if h : R ∈ S then (ContinuousLinearMap.proj (e (l,⟨R,h⟩)) : V →L[ℂ] ℂ) else 0
  have ev (b l z t R) (h : R ∈ S) :
      read l R (incY b z t) = eval (x' b l z t) R - eval (x b l) R := by
    simp [read,h,incY,Y,x',x]
  have represent (b l) (Q) (hQ : Q ∈ S) :
      ∃ (A : (Fin k → ℂ) →L[ℂ] ℂ) (C : V →L[ℂ] V →L[ℂ] ℂ),
      ∀ z t, eval (x' b l z t) Q - eval (x b l) Q =
        eval (x b l) (pderiv none Q) * z l + A t + C (incY b z t) (incY b z t) := by
    obtain ⟨R,r,q⟩ := Finset.mem_biUnion.mp hQ
    obtain ⟨A,C,h⟩ := rule R Q q (d b l) (w b) m (read l)
    refine ⟨A,C,fun z t => h (z l) t (incY b z t)
      (fun U u => ev b l z t U (inc R r u)) ?_⟩
    intro i
    simpa only [eval_X] using ev b l z t _ (hX i)
  have row (b : Fin J) (i : Fin m) :
      ∃ (A : (Fin k → ℂ) →L[ℂ] ℂ) (C : V →L[ℂ] V →L[ℂ] ℂ),
      ∀ z t, (∀ l, eval (x' b l z t) (P b l) = 0) →
        incY b z t i = A t + C (incY b z t) (incY b z t) := by
    let l := (e.symm i).1
    let Q := (e.symm i).2.val
    let a := eval (x b l) (pderiv none (P b l))
    let c := eval (x b l) (pderiv none Q)
    obtain ⟨A,B,r⟩ := represent b l (P b l) (hP b l)
    obtain ⟨U,W,s⟩ := represent b l Q (e.symm i).2.property
    refine ⟨U - (c/a) • A,W - (c/a) • B,?_⟩
    intro z t h
    have r' := r z t
    rw [h l,show eval (x b l) (P b l) = 0 from zero b l,sub_zero] at r'
    exact eliminate (reg b l) r' (s z t)
  choose A C rows using row
  choose B hB using fun b => bundle (C b)
  refine ⟨m,p,Y,fun b => ContinuousLinearMap.pi (A b),B,cont,projects,?_⟩
  intro b z t h y
  funext i
  rw [Pi.add_apply, hB]
  exact rows b i z t h

lemma small_estimate (L : (Fin k → ℂ) →L[ℂ] (Fin m → ℂ))
    (B : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
    (t : Fin k → ℂ) (y : Fin m → ℂ)
    (eq : y = L t + B y y) (small : ‖B‖ * ‖y‖ ≤ 1/2) :
    ‖y‖ ≤ 2 * ‖L‖ * ‖t‖ := by
  have est : ‖y‖ ≤ ‖L‖ * ‖t‖ + 1/2 * ‖y‖ := calc
    _ = ‖L t + B y y‖ := congrArg norm eq
    _ ≤ ‖L t‖ + ‖B y y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (L.le_opNorm t)
      ((B.le_opNorm₂ y y).trans (mul_le_mul_of_nonneg_right small (norm_nonneg _)))
  linarith

/-- Simultaneous local quadratic models for a finite family of polynomial equations.
Each scalar equation uses one output variable (none) and k parameters (some j).
The coefficient bounds, radius, auxiliary dimension, and coordinate projection
work for all branches at once. -/
lemma simultaneous
    (P : Fin J → Fin n → MvPolynomial (Option (Fin k)) ℂ)
    (d : Fin J → Fin n → ℂ) (w : Fin J → Fin k → ℂ)
    (zero : ∀ b l, eval (fun j => Option.elim j (d b l) (w b)) (P b l) = 0)
    (reg : ∀ b l, eval (fun j => Option.elim j (d b l) (w b))
      (pderiv none (P b l)) ≠ 0) :
    ∃ (M : ℝ) (m : ℕ), let V := Fin m → ℂ
    ∃ (L : Fin J → (Fin k → ℂ) →L[ℂ] V) (B : Fin J → V →L[ℂ] V →L[ℂ] V)
      (p : Fin n → Fin m), 1 ≤ M ∧
      (∀ b, ‖d b‖ ≤ M ∧ ‖L b‖ ≤ M ∧ ‖B b‖ ≤ M) ∧
      ∀ (b : Fin J) (z : Fin n → ℂ) (t : Fin k → ℂ),
        ‖t‖ ≤ M⁻¹ → ‖z - d b‖ ≤ M⁻¹ →
        (∀ l, eval (fun j => Option.elim j (z l) (w b + t)) (P b l) = 0) →
        ∃ y : V, ‖y‖ ≤ M * ‖t‖ ∧ y = L b t + B b y y ∧
          ∀ l, z l = d b l + y (p l) := by
  obtain ⟨m,p,Y,L,B,cont,proj,model⟩ := exact_model P d w zero reg
  have tiny :
      ∀ᶠ u : (Fin n → ℂ) × (Fin k → ℂ) in 𝓝 0,
      ∀ b, ‖B b‖ * ‖Y ((d b,w b) + u) - Y (d b,w b)‖ < 1/2 := by
    rw [eventually_all]
    intro b
    have h : Continuous fun u => ‖B b‖ * ‖Y ((d b,w b) + u) - Y (d b,w b)‖ :=
      continuous_const.mul ((cont.comp (continuous_const.add continuous_id)).sub
        continuous_const).norm
    exact h.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp tiny
  let M := δ⁻¹ + 1 + ‖d‖ + 2 * ‖L‖ + ‖B‖
  have idp : 0 < δ⁻¹ := by positivity
  have lb : 1 ≤ M := by unfold M; linarith [norm_nonneg d,norm_nonneg L,norm_nonneg B]
  have rad : M⁻¹ < δ := by
    apply (inv_lt_comm₀ (by linarith : 0 < M) hd).mpr
    unfold M
    linarith [norm_nonneg d,norm_nonneg L,norm_nonneg B]
  have budget (b) : ‖d b‖ ≤ M ∧ 2 * ‖L b‖ ≤ M ∧ ‖B b‖ ≤ M := by
    unfold M
    constructor
    · linarith [norm_le_pi_norm d b,norm_nonneg L,norm_nonneg B]
    constructor
    · linarith [norm_le_pi_norm L b,norm_nonneg d,norm_nonneg B]
    · linarith [norm_le_pi_norm B b,norm_nonneg L,norm_nonneg d]
  refine ⟨M,m,L,B,p,lb,fun b => ⟨(budget b).1,?_,(budget b).2.2⟩,?_⟩
  · linarith [(budget b).2.1,norm_nonneg (L b)]
  intro b z t ht hz root
  let y := Y (z,w b+t) - Y (d b,w b)
  have h : y = L b t + B b y y := by
    have h := model b (z-d b) t (by
      intro l
      simpa only [Pi.sub_apply,add_sub_cancel] using root l)
    rw [add_sub_cancel] at h
    exact h
  have near : dist (z-d b,t) 0 < δ := by
    rw [dist_zero_right,Prod.norm_def]
    exact lt_of_le_of_lt (max_le hz ht) rad
  have small : ‖B b‖ * ‖y‖ ≤ 1/2 := by
    have hv : (d b,w b) + (z-d b,t) = (z,w b+t) :=
      Prod.ext (add_sub_cancel _ _) rfl
    have h' := hδ near b
    rw [hv] at h'
    exact h'.le
  refine ⟨y,(small_estimate (L b) (B b) t y h small).trans
    (mul_le_mul_of_nonneg_right (budget b).2.1 (norm_nonneg _)),h,?_⟩
  intro l
  simp [y,proj]

end QuadraticBranches

namespace QuadraticBranches
open Filter
open scoped Topology
variable {D m n k : ℕ}

section
open Polynomial

lemma centers (q : Fin m → Fin (D+1)) (c : Fin m → ℂ) :
    ∃ a : Fin (D+1) → ℂ,
      (∀ i, a i^(D+1) = ∑ r, c r * a i ^ (q r).val) ∧
      ∀ z : ℂ, ∀ δ : ℝ, 0 < δ →
        ‖z^(D+1) - ∑ r, c r * z ^ (q r).val‖ < δ^(D+1) →
          ∃ i, ‖z - a i‖ ≤ δ := by
  let Q : ℂ[X] := ∑ r, C (c r) * X ^ (q r).val
  let P : ℂ[X] := X^(D+1) - Q
  have low : Q.natDegree ≤ D := by
    apply natDegree_sum_le_of_forall_le
    intro r _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (q r).isLt)
  have lt : Q.natDegree < (X^(D+1) : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]
    exact Nat.lt_succ_of_le low
  have mon : P.Monic := monic_X_pow_sub (by
    simpa only [degree_X_pow] using degree_lt_degree lt)
  have card : P.roots.card = D+1 := by
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots]
    exact (natDegree_sub_eq_left_of_natDegree_lt lt).trans (natDegree_X_pow _)
  have ev (z : ℂ) : P.eval z = z^(D+1) - ∑ r, c r * z ^ (q r).val := by
    simp [P,Q,eval_finsetSum]
  have len : D+1 = P.roots.toList.length := by rw [Multiset.length_toList,card]
  let a := fun i => P.roots.toList.get (Fin.cast len i)
  refine ⟨a,?_,?_⟩
  · intro i
    apply sub_eq_zero.mp
    rw [← ev]
    exact (mem_roots mon.ne_zero).mp (Multiset.mem_toList.mp (List.get_mem _ _))
  intro z δ pos small
  by_contra! h
  have gap (w) (hw : w ∈ P.roots) : δ ≤ ‖z - w‖ := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hw)
    exact (h (Fin.cast len.symm i)).le
  have big :=
    OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1.GridLift.avoid
      z δ pos.le P.roots gap
  rw [card,← (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic mon,ev] at big
  exact small.not_ge big
end

lemma upper_sum (q : Fin m → Fin (D+1)) (c : Fin m → ℂ) (z : ℂ)
    (R : ℝ) (r : 1 ≤ R) (bound : ‖z‖ ≤ R) :
    ‖∑ i, c i * z ^ (q i).val‖ ≤ (∑ i, ‖c i‖) * R^D := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) bound _).trans
      (pow_le_pow_right₀ r (Nat.le_of_lt_succ (q i).isLt))) (norm_nonneg _)

lemma root_bound (q : Fin m → Fin (D+1)) (c : Fin m → ℂ) (z : ℂ)
    (h : z^(D+1) = ∑ i, c i * z ^ (q i).val)
    (R : ℝ) (r : 1 ≤ R) (bound : (∑ i, ‖c i‖) ≤ R) : ‖z‖ ≤ R := by
  by_contra! high
  have pos : 0 < ‖z‖ := by linarith
  have e := upper_sum q c z ‖z‖ (r.trans high.le) le_rfl
  rw [← h,norm_pow,pow_succ'] at e
  exact (bound.trans_lt high).not_ge (le_of_mul_le_mul_right e (pow_pos pos _))

lemma nearby (q : Fin m → Fin (D+1)) (c : (Fin k → ℂ) → Fin m → ℂ)
    (cont : Continuous c) (u : Fin k → ℂ) :
    ∃ a : Fin (D+1) → ℂ,
      (∀ i, a i^(D+1) = ∑ r, c u r * a i ^ (q r).val) ∧
      ∀ δ : ℝ, 0 < δ →
        ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), ∀ z : ℂ,
          z^(D+1) = ∑ i, c (u+t) i * z ^ (q i).val →
          ∃ i, ‖z - a i‖ ≤ δ := by
  obtain ⟨a,ha,find⟩ := centers q (c u)
  refine ⟨a,ha,?_⟩
  intro δ pos
  let R := (∑ i, ‖c u i‖) + 1
  have r : 1 ≤ R := by
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have cc (i) : Continuous fun t => c (u+t) i :=
    (continuous_apply i).comp (cont.comp (continuous_const.add continuous_id))
  have upper : ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), (∑ i, ‖c (u+t) i‖) < R := by
    have h : Continuous fun t => ∑ i, ‖c (u+t) i‖ :=
      continuous_finsetSum _ fun i _ => (cc i).norm
    exact h.continuousAt.eventually (gt_mem_nhds (by simp [R]))
  have small : ∀ᶠ t in 𝓝 (0 : Fin k → ℂ),
      (∑ i, ‖c (u+t) i - c u i‖) * R^D < δ^(D+1) := by
    have h : Continuous fun t => (∑ i, ‖c (u+t) i - c u i‖) * R^D :=
      (continuous_finsetSum _ fun i _ => ((cc i).sub continuous_const).norm).mul continuous_const
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using pow_pos pos (D+1)))
  filter_upwards [upper,small] with t bound close
  intro z hz
  have rz := root_bound q _ z hz R r bound.le
  apply find z δ pos
  rw [hz, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact (upper_sum q (fun i => c (u+t) i - c u i) z R r rz).trans_lt close

section
open MvPolynomial

lemma parameters (p : Fin k → ℕ) (T : Finset (Fin k)) :
    pderiv none (∏ j ∈ T,
       (X (some j) : MvPolynomial (Option (Fin k)) ℂ) ^ p j) = 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [Finset.prod_insert hj, pderiv_mul, ih, pderiv_pow,
      pderiv_X_of_ne (by simp : some j ≠ none)]
    simp

lemma realize (q : Fin m → Fin (D+1)) (p : Fin m → Fin k → ℕ) (b : Fin m → ℂ) :
    ∃ P : MvPolynomial (Option (Fin k)) ℂ,
      (∀ z : ℂ, ∀ w : Fin k → ℂ,
        eval (fun j => Option.elim j z w) P =
          z^(D+1) - ∑ i, b i * (∏ t, w t ^ p i t) * z ^ (q i).val) ∧
      (∀ z : ℂ, ∀ w : Fin k → ℂ,
        eval (fun j => Option.elim j z w) (pderiv none P) =
          ((D:ℂ)+1)*z^D -
            ∑ i, b i * (∏ t, w t ^ p i t) * (q i).val * z ^ ((q i).val-1)) := by
  let Z : MvPolynomial (Option (Fin k)) ℂ := X none
  let A := fun i => C (b i) *
    ∏ j, (X (some j) : MvPolynomial (Option (Fin k)) ℂ) ^ p i j
  have dA i : pderiv none (A i) = 0 := by
    unfold A
    rw [pderiv_mul,pderiv_C,parameters]
    simp
  have dZ : pderiv none Z = 1 := pderiv_X_self _
  refine ⟨Z^(D+1) - ∑ i, A i * Z ^ (q i).val,?_,?_⟩
  · intro z w
    simp [A,Z,map_prod]
  · intro z w
    simp only [map_sub,map_sum,pderiv_pow,pderiv_mul,dA,dZ,zero_mul,zero_add,mul_one]
    simp [A,Z,map_prod,mul_assoc]

end

end QuadraticBranches

open QuadraticBranches MvPolynomial Filter
open scoped Topology

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro n k D
  let I := (Fin k → Fin 32) × (Fin (n+1) → Fin (D+1))
  let J := Fintype.card I
  let e : I ≃ Fin J := Fintype.equivFin _
  refine ⟨J,Fintype.card_pos,?_⟩
  intro m q p b simple
  let c := fun (l : Fin (n+1)) (w : Fin k → ℂ) i => b l i * ∏ t, w t ^ p i t
  let G := fun (g : Fin k → Fin 32) t => ((g t).val : ℂ)
  have cont (l) : Continuous (c l) := by
    exact continuous_pi fun i => continuous_const.mul
      (continuous_finsetProd _ fun t _ => (continuous_apply t).pow _)
  choose a root near using fun g l => nearby q (c l) (cont l) (G g)
  choose P val deriv using fun l => realize q p (b l)
  let d := fun j l => a (e.symm j).1 l ((e.symm j).2 l)
  let W := fun j => G (e.symm j).1
  have vanishes (j l) :
      eval (fun i => Option.elim i (d j l) (W j)) (P l) = 0 := by
    rw [val]
    exact sub_eq_zero.mpr (root _ _ _)
  have regular (j l) :
      eval (fun i => Option.elim i (d j l) (W j)) (pderiv none (P l)) ≠ 0 := by
    rw [deriv]
    exact sub_ne_zero.mpr (simple l (e.symm j).1 (d j l) (root _ _ _))
  obtain ⟨M,r,L,B,h,m1,budget,model⟩ :=
    simultaneous (fun _ => P) d W vanishes regular
  have mp : 0 < M := by linarith
  have localRoots :
      ∀ᶠ t in 𝓝 (0 : Fin k → ℂ), ∀ g l, ∀ z : ℂ,
        z^(D+1) = ∑ i, c l (G g+t) i * z ^ (q i).val →
          ∃ i, ‖z - a g l i‖ ≤ M⁻¹ :=
    eventually_all.mpr fun g => eventually_all.mpr fun l => near g l M⁻¹ (by positivity)
  obtain ⟨δ,δp,roots⟩ := Metric.eventually_nhds_iff.mp localRoots
  let U := M + δ⁻¹
  have mu : M ≤ U := le_add_of_nonneg_right (by positivity)
  have up : 0 < U := mp.trans_le mu
  have radius : U⁻¹ < δ :=
    (inv_lt_comm₀ up δp).mpr (lt_add_of_pos_left _ mp)
  refine ⟨U,r,m1.trans mu,d,L,B,h,?_,?_⟩
  · intro j
    obtain ⟨v,s,b'⟩ := budget j
    exact ⟨v.trans mu,s.trans mu,b'.trans mu⟩
  intro w z eq g t ht
  have shifted : G g + t = w := add_sub_cancel _ _
  have close : dist t 0 < δ := by rw [dist_zero_right]; exact ht.trans_lt radius
  have hit (l) : ∃ i, ‖z l - a g l i‖ ≤ M⁻¹ := by
    apply roots close g l
    rw [shifted]
    exact eq l
  choose i hi using hit
  let j := e (g,i)
  have dz : ‖z - d j‖ ≤ M⁻¹ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M⁻¹)).mpr
    intro l
    simpa only [Pi.sub_apply,d,j,Equiv.symm_apply_apply] using hi l
  have roots' (l) :
      eval (fun a => Option.elim a (z l) (W j + t)) (P l) = 0 := by
    rw [val,show W j = G g by simp [W,j],shifted]
    exact sub_eq_zero.mpr (eq l)
  obtain ⟨y,hy,fix,out⟩ := model j z t (ht.trans (inv_anti₀ mp mu)) dz roots'
  exact ⟨j,y,hy.trans (mul_le_mul_of_nonneg_right mu (norm_nonneg _)),fix,out⟩
