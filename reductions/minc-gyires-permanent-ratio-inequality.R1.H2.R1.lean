import OMAReductions.R_minc_gyires_permanent_ratio_inequality_R1

/-!
# Gyires by polarization and reduction of repeated row supports

-- Credit: @iKzN
-- Source: https://yair-lavi.com/mincs-list/conjecture-20/
-- Related: Minc's repeated-support averaging for permanent minimizers.
-- The Gram approach also occurs in the R3 reduction by @PythonProgrammer77.
-- See https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_455.lean

Polarize the gap as per(X) per(Y) - c per(X Yᵀ). For fixed Y this
interpolates quadratically along a two-row mixing line, and by
symmetry the same holds for fixed X. Among minimizers in one variable
maximize the sum of squared deviations from uniform. Unequal rows of
the same support could be extrapolated to increase this sum while
preserving minimality, by H1.

Applying the principle twice leaves only matrices determined by their
row supports in the sense that rows of the same support coincide.
Cauchy-Schwarz for symmetrized products reduces the two-matrix test
to one diagonal test H2, requiring at least one zero. H2 remains open.
-/
namespace OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1

open Finset Matrix Filter
open scoped Topology

variable {n : ℕ}

private lemma gram (X Y : Matrix (Fin n) (Fin n) ℝ) :
    let v := fun (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → Fin n) =>
      ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) (f i)
    (∑ f, v X f * v Y f) = (n.factorial : ℝ) * (X * Yᵀ).permanent := by
  intro v
  have one (τ σ : Equiv.Perm (Fin n)) :
      (∑ f : Fin n → Fin n, (∏ i, X (σ i) (f i)) * ∏ i, Y (τ i) (f i)) =
        ∏ i, (X * Yᵀ) (σ i) (τ i) := by
    simp only [Matrix.mul_apply, transpose_apply, ← prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i j : Fin n) => X (σ i) j * Y (τ i) j)).symm
  have onecol (τ : Equiv.Perm (Fin n)) :
      (∑ f, v X f * ∏ i, Y (τ i) (f i)) = (X * Yᵀ).permanent := by
    simp only [v,sum_mul]
    rw [sum_comm]
    simp_rw [one τ]
    exact Matrix.permanent_permute_rows τ (X * Yᵀ)
  simp only [show ∀ f, v Y f = ∑ τ : Equiv.Perm (Fin n), ∏ i, Y (τ i) (f i) from
    fun _ => rfl, mul_sum]
  rw [sum_comm]
  simp_rw [onecol]
  simp [Fintype.card_perm]

private lemma cross (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X * Yᵀ).permanent ^ 2 ≤ (X * Xᵀ).permanent * (Y * Yᵀ).permanent := by
  let v := fun (A : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → Fin n) =>
    ∑ σ : Equiv.Perm (Fin n), ∏ i, A (σ i) (f i)
  have h := sum_mul_sq_le_sq_mul_sq univ (v X) (v Y)
  simp only [sq] at h
  unfold v at h
  rw [gram X Y, gram X X, gram Y Y] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n.factorial : ℝ)^2 by positivity)
  nlinarith only [h]

private lemma nonneg {X : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, 0 ≤ X i j) :
    0 ≤ X.permanent :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => h _ _

private lemma diag_nn {X : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i j, 0 ≤ X i j) :
    0 ≤ (X * Xᵀ).permanent :=
  nonneg fun i j => by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h i k) (h j k)

private lemma compact_ds (n : ℕ) :
    IsCompact {X : Matrix (Fin n) (Fin n) ℝ | (∀ i j, 0 ≤ X i j) ∧
      (∀ i, ∑ j, X i j = 1) ∧ ∀ j, ∑ i, X i j = 1} := by
  have box : IsCompact {X : Matrix (Fin n) (Fin n) ℝ | ∀ i, ∀ j, X i j ∈ Set.Icc (0:ℝ) 1} := by
    change IsCompact {X : Fin n → Fin n → ℝ | ∀ i, ∀ j, X i j ∈ Set.Icc (0:ℝ) 1}
    simpa [Set.pi] using (isCompact_univ_pi (ι := Fin n) fun _ =>
      isCompact_univ_pi (ι := Fin n) fun _ => (isCompact_Icc (a := (0:ℝ)) (b := 1)))
  refine box.of_isClosed_subset ?_ ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const ?_) (IsClosed.inter (isClosed_iInter fun i =>
      isClosed_eq ?_ continuous_const) (isClosed_iInter fun j => isClosed_eq ?_ continuous_const))
    all_goals fun_prop
  · intro X h i j
    exact ⟨h.1 i j, (single_le_sum (f := X i) (fun k _ => h.1 i k) (mem_univ j)).trans
      (h.2.1 i).le⟩

private lemma spread (X : Matrix (Fin n) (Fin n) ℝ) (s : Equiv.Perm (Fin n))
    (diff : ∃ i j, X i j ≠ X (s i) j) (r t : ℝ) (ht : t < 0) :
    (∑ i, ∑ j, (X i j - r)^2) <
      ∑ i, ∑ j, ((1-t)*X i j + t*X (s i) j - r)^2 := by
  let V := ∑ i, ∑ j, (X i j - X (s i) j)^2
  obtain ⟨a,b,hab⟩ := diff
  have pos : 0 < V :=
    sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      ⟨a,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _)
        ⟨b,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hab)⟩⟩
  let E := ∑ i, ∑ j, (X i j - r)^2
  have H : (∑ i, ∑ j, ((1-t)*X i j + t*X (s i) j - r)^2) =
      (1-t)*E + t*E + (-t)*(1-t)*V := by
    conv_rhs =>
      arg 1
      arg 2
      arg 2
      change ∑ i, ∑ j, (X i j - r)^2
      rw [← Equiv.sum_comp s (fun i => ∑ j, (X i j - r)^2)]
    simp only [E,V,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [H]
  have z : 0 < (-t)*(1-t)*V := mul_pos (mul_pos (by linarith) (by linarith)) pos
  change E < _
  linarith only [z]

private lemma extremal (n : ℕ) (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (cont : Continuous f)
    (interp : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n), a ≠ b →
      let mix := fun t : ℝ => Matrix.of fun i j =>
        (1-t) * X i j + t * X (Equiv.swap a b i) j
      ∀ t : ℝ, f (mix t) = f X + 4*t*(1-t) * (f (mix (1/2)) - f X))
    (P : Prop)
    (test : ∀ X : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 ≤ X i j) → (∀ i, ∑ j, X i j = 1) → (∀ j, ∑ i, X i j = 1) →
      (∀ i j, (∀ k, X i k = 0 ↔ X j k = 0) → X i = X j) →
      0 ≤ f X ∧ (f X = 0 → X = (fun _ _ => (n : ℝ)⁻¹) ∧ P))
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    0 ≤ f A ∧ (f A = 0 → A = (fun _ _ => (n : ℝ)⁻¹) ∧ P) := by
  let D := {X : Matrix (Fin n) (Fin n) ℝ | (∀ i j, 0 ≤ X i j) ∧
    (∀ i, ∑ j, X i j = 1) ∧ ∀ j, ∑ i, X i j = 1}
  have hA : A ∈ D := ⟨ha,hr,hc⟩
  have cmp : IsCompact D := compact_ds n
  obtain ⟨Z,hZ,minZ⟩ := cmp.exists_isMinOn ⟨A,hA⟩ cont.continuousOn
  let E := fun B : Matrix (Fin n) (Fin n) ℝ => ∑ i, ∑ j, (B i j - (n : ℝ)⁻¹)^2
  have ce : Continuous E := by unfold E; fun_prop
  have cmp' : IsCompact (D ∩ {B | f B = f Z}) :=
    cmp.inter_right (isClosed_eq cont continuous_const)
  obtain ⟨X,⟨hX,eqX⟩,maxX⟩ := cmp'.exists_isMaxOn ⟨Z,hZ,rfl⟩ ce.continuousOn
  change f X = f Z at eqX
  have minX : ∀ B ∈ D, f X ≤ f B := fun _ h => eqX.le.trans (minZ h)
  obtain ⟨nn,rows,cols⟩ := hX
  have rigid (a b) (same : ∀ k, X a k = 0 ↔ X b k = 0) : X a = X b := by
    by_contra diff
    have ne : a ≠ b := by rintro rfl; exact diff rfl
    let s := Equiv.swap a b
    let B := fun t : ℝ => Matrix.of fun i j => (1-t) * X i j + t * X (s i) j
    have ds (t) (h : ∀ i j, 0 ≤ B t i j) : B t ∈ D := by
      refine ⟨h,fun i => ?_,fun j => ?_⟩
      · simp only [B,of_apply,sum_add_distrib,← mul_sum,rows]
        ring
      · simp only [B,of_apply,sum_add_distrib,← mul_sum]
        rw [Equiv.sum_comp s (fun i => X i j),cols]
        ring
    have mid : B (1/2) ∈ D := by
      apply ds
      intro i j
      exact add_nonneg (mul_nonneg (by norm_num) (nn i j))
        (mul_nonneg (by norm_num) (nn (s i) j))
    have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, 0 ≤ B t i j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      rcases (nn i j).eq_or_lt with h|h
      · have hz : X (s i) j = 0 := by
          by_cases ia : i = a
          · subst i; simpa [s] using (same j).mp h.symm
          by_cases ib : i = b
          · subst i; simpa [s] using (same j).mpr h.symm
          simpa [s,Equiv.swap_apply_of_ne_of_ne ia ib] using h.symm
        exact Eventually.of_forall fun t => by simp [B,← h,hz]
      · have c : Continuous (fun t => B t i j) := by simp only [B,of_apply]; fun_prop
        exact (c.continuousAt.eventually (lt_mem_nhds (by simpa [B] using h))).mono
          fun _ ht => ht.le
    obtain ⟨t,ht,good⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin).and
      (ev.filter_mono nhdsWithin_le_nhds)).exists
    have hb := ds t good
    have form : f (B t) = f X + 4*t*(1-t) * (f (B (1/2)) - f X) := interp X a b ne t
    have sign := mul_nonpos_of_nonpos_of_nonneg
      (show 4*t*(1-t) ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      (sub_nonneg.mpr (minX _ mid))
    have eq : f (B t) = f X := le_antisymm (by linarith only [form,sign]) (minX _ hb)
    obtain ⟨j,hj⟩ : ∃ j, X a j ≠ X b j := Function.ne_iff.mp diff
    have better : E X < E (B t) :=
      spread X s ⟨a,j,by simpa [s] using hj⟩ _ _ ht
    exact better.not_ge (maxX (show B t ∈ D ∩ {B | f B = f Z} from ⟨hb,eq.trans eqX⟩))
  obtain ⟨good,zero⟩ := test X nn rows cols rigid
  have lo := minX _ hA
  refine ⟨good.trans lo,fun ha0 => ?_⟩
  obtain ⟨uni,ok⟩ := zero (le_antisymm (lo.trans ha0.le) good)
  refine ⟨?_,ok⟩
  have hle : E A ≤ E X :=
    maxX (show A ∈ D ∩ {B | f B = f Z} from ⟨hA,show f A = f Z by linarith only [lo,good,ha0,eqX]⟩)
  have ex : E X = 0 := by simp [E,uni]
  by_contra neq
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ (n : ℝ)⁻¹ := by
    by_contra! h
    exact neq (Matrix.ext h)
  have pos : 0 < E A := sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hij)⟩⟩
  exact pos.not_ge (hle.trans ex.le)

private lemma uniform (hn : 5 ≤ n) :
    let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => (n : ℝ)⁻¹
    J * J = J ∧ J.permanent = (n.factorial : ℝ) / (n : ℝ)^n := by
  intro J
  have hn' : 0 < n := by omega
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    simp [J]
    field_simp
  · simp [J,Matrix.permanent,Fintype.card_perm,div_eq_mul_inv]

private lemma polarize {c x y u v z : ℝ}
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (a : c*u ≤ x^2) (b : c*v ≤ y^2)
    (h : z^2 ≤ u*v) :
    0 ≤ x*y - c*z ∧ (x*y - c*z = 0 → c*u = x^2 ∧ c*v = y^2) := by
  have m : (c*z)^2 ≤ c*u * (c*v) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans_eq (by ring)
  have l := mul_le_mul a b (mul_nonneg hc.le hv) (sq_nonneg x)
  have p := mul_pos hx hy
  constructor
  · apply sub_nonneg.mpr
    by_contra! h'
    have h'' := mul_self_lt_mul_self p.le h'
    nlinarith only [h'',m,l]
  · intro eq
    have low : x^2*y^2 ≤ c*u * (c*v) := by
      rw [← mul_pow, sub_eq_zero.mp eq]
      exact m
    constructor
    · apply a.antisymm
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy)
      exact low.trans (mul_le_mul_of_nonneg_left b (mul_nonneg hc.le hu))
    · apply b.antisymm
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
      exact low.trans (mul_le_mul_of_nonneg_right a (mul_nonneg hc.le hv))

/-- Exact interpolation between a matrix and its two-row average.
The parameter may lie outside the averaging interval. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n), a ≠ b →
    let mix := fun t : ℝ => Matrix.of fun i j =>
      (1-t) * X i j + t * X (Equiv.swap a b i) j
    ∀ t : ℝ, (mix t).permanent =
      X.permanent + 4*t*(1-t) * ((mix (1/2)).permanent - X.permanent)

/-- Only boundary matrices are tested, and any two rows with
identical zero sets must be equal. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    (∃ i j, A i j = 0) →
    (∀ i j, (∀ k, A i k = 0 ↔ A j k = 0) → A i = A j) →
    (n.factorial : ℝ) / (n : ℝ)^n * (A * Aᵀ).permanent < A.permanent^2

theorem main : H1 → H2 → OMA.R_minc_gyires_permanent_ratio_inequality_R1.H2 := by
  intro line boundary n hn A ha hr hc
  let c := (n.factorial : ℝ) / (n : ℝ)^n
  let J : Matrix (Fin n) (Fin n) ℝ := fun _ _ => (n : ℝ)⁻¹
  let f := fun X Y : Matrix (Fin n) (Fin n) ℝ =>
    X.permanent * Y.permanent - c * (X * Yᵀ).permanent
  let D := fun X : Matrix (Fin n) (Fin n) ℝ =>
    (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = 1) ∧ ∀ j, ∑ i, X i j = 1
  let R := fun X : Matrix (Fin n) (Fin n) ℝ =>
    ∀ i j, (∀ k, X i k = 0 ↔ X j k = 0) → X i = X j
  let good := fun X Y => 0 ≤ f X Y ∧ (f X Y = 0 → X = J ∧ Y = J)
  have hn' : 0 < n := by omega
  have cp : 0 < c := by unfold c; positivity
  obtain ⟨jj,pj⟩ := uniform hn
  change J * J = J at jj
  change J.permanent = c at pj
  have jt : Jᵀ = J := rfl
  have diag (X) (ds : D X) (rigid : R X) :
      0 < X.permanent ∧ c * (X * Xᵀ).permanent ≤ X.permanent^2 ∧
        (c * (X * Xᵀ).permanent = X.permanent^2 → X = J) := by
    by_cases hz : ∃ i j, X i j = 0
    · have h : c * (X * Xᵀ).permanent < X.permanent^2 :=
        boundary n hn X ds.1 ds.2.1 ds.2.2 hz rigid
      refine ⟨?_,h.le,fun he => (h.ne he).elim⟩
      have pos := lt_of_le_of_lt (mul_nonneg cp.le (diag_nn ds.1)) h
      nlinarith only [pos,nonneg ds.1]
    · have eq : X = J := by
        push Not at hz
        ext i j
        have h : (n : ℝ) * X i j = 1 := by
          calc
            _ = ∑ _k : Fin n, X i j := by simp
            _ = ∑ k, X k j := sum_congr rfl fun k _ =>
              congrFun (rigid i k (fun l => iff_of_false (hz i l) (hz k l))) j
            _ = 1 := ds.2.2 j
        change X i j = (n : ℝ)⁻¹
        exact eq_inv_of_mul_eq_one_right h
      rw [eq,jt,jj,pj,sq]
      exact ⟨cp,le_rfl,fun _ => rfl⟩
  have both (X Y) (dx : D X) (dy : D Y) (rx : R X) (ry : R Y) : good X Y := by
    obtain ⟨px,lx,ex⟩ := diag X dx rx
    obtain ⟨py,ly,ey⟩ := diag Y dy ry
    obtain ⟨pos,eq⟩ := polarize cp px py (diag_nn dx.1) (diag_nn dy.1) lx ly (cross X Y)
    exact ⟨pos,fun h => ⟨ex (eq h).1,ey (eq h).2⟩⟩
  have symm (X Y) (h : good X Y) : good Y X := by
    have eq : f Y X = f X Y := by
      unfold f
      rw [mul_comm Y.permanent,← Matrix.permanent_transpose (Y * Xᵀ),
        transpose_mul,transpose_transpose]
    exact ⟨h.1.trans eq.ge,fun e => ⟨(h.2 (eq.symm.trans e)).2,(h.2 (eq.symm.trans e)).1⟩⟩
  have extend (Y) (base : ∀ X, D X → R X → good X Y) (X) (dx : D X) : good X Y := by
    refine extremal n (fun B => f B Y) ?_ ?_ (Y = J)
      (fun B nn row col => base B ⟨nn,row,col⟩) X dx.1 dx.2.1 dx.2.2
    · simp only [f,Matrix.permanent,Matrix.mul_apply]
      fun_prop
    · intro B a b ab mix t
      let C := fun u : ℝ => Matrix.of fun i j =>
        (1-u) * (B * Yᵀ) i j + u * (B * Yᵀ) (Equiv.swap a b i) j
      have prod (u) : mix u * Yᵀ = C u := by
        ext i j
        simp only [mix,C,of_apply,Matrix.mul_apply,add_mul,mul_assoc,sum_add_distrib,mul_sum]
      have h : (mix t).permanent =
          B.permanent + 4*t*(1-t)*((mix (1/2)).permanent - B.permanent) := line n B a b ab t
      have k : (C t).permanent =
          (B * Yᵀ).permanent + 4*t*(1-t)*((C (1/2)).permanent - (B * Yᵀ).permanent) :=
        line n (B * Yᵀ) a b ab t
      unfold f
      rw [prod t,prod (1/2),h,k]
      ring
  have all (X Y) (dx : D X) (dy : D Y) : good X Y := by
    refine extend Y ?_ X dx
    intro B db rb
    exact symm Y B (extend B (fun C dc rc => both C B dc db rc rb) Y dy)
  have da : D A := ⟨ha,hr,hc⟩
  have dt : D Aᵀ := ⟨fun i j => ha j i,hc,hr⟩
  have x := all A A da da
  have y := (all Aᵀ Aᵀ dt dt).1
  have z := (all A Aᵀ da dt).1
  have u := x.1
  simp only [f,transpose_transpose,Matrix.permanent_transpose] at u y z
  change 4*A.permanent^2 ≥ c * _ ∧ (4*A.permanent^2 = c * _ ↔ A = J)
  refine ⟨by linarith only [u,y,z],⟨?_,?_⟩⟩
  · intro h
    refine (x.2 ?_).1
    unfold f
    linarith only [u,y,z,h]
  · intro h
    rw [h,jt,jj,pj]
    ring

end OMA.R_minc_gyires_permanent_ratio_inequality_R1_H2_R1
