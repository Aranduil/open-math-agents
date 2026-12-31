import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @drdedge. Original statement by @Hennyrick.
-- Parent reduction by @drdedge, after @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.lean
/-!
# A sequential test for primitive middle detection

H1 is the unresolved geometric input. After changing the cocycle by any
functional vanishing on cycles, it should see one simplex on which the
following local test holds. For every linear projection to k+3 coordinates
and every converging sequence of parameters, infinitely many projected
points satisfy one nonzero homogeneous equation. The subsequence,
degree and equation may depend on the entire sequence. The simplex need
not be part of a prescribed cycle. There is no degree bound across X.

H2 is an abstract interpolation principle. If no equation works globally,
one can successively avoid finitely many hypersurfaces so that the kernels
of evaluation strictly decrease on any infinite set in a fixed degree.
I have a separate proof of H2.

Compactness and H2 give equations on the entire simplex for each projection.
Rational separation produces a cycle made of such simplices. Multiplying
its equations projection by projection and deleting redundant hyperplanes
gives one algebraic carrier of the required dimension. This uses the
missing-direction argument of @William7743, cited below.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture
open Set Function Filter Submodule Module
open scoped Classical Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  let E := HSpace n
  let Z := fun α : Chain 2 E →ₗ[ℚ] ℚ =>
    ∀ b, ChainIn {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x} b → α (boundary 2 b) = 0
  let cap := fun (j : ℕ) (β : Chain 2 E →ₗ[ℚ] ℚ) =>
    Finsupp.linearCombination ℚ (fun s : Simplex (2*j+2) E =>
      let f : C(BarySimplex 2, BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      let g : C(BarySimplex (2*j), BarySimplex (2*j+2)) :=
        ⟨_root_.stdSimplex.map (fun i : Fin (2*j+1) => (⟨2+i.val, by omega⟩ : Fin (2*j+3))),
          _root_.stdSimplex.continuous_map _⟩
      β (Finsupp.single (s.comp f) 1) • Finsupp.single (s.comp g) (1 : ℚ))
  let I := fun (l : ℕ) (c : Chain (2*l) E) => ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
    ∀ η, OffDiagonalTest X d l η → period η c = 0
  let cut := fun (k : ℕ) (α : Chain 2 E →ₗ[ℚ] ℚ) =>
    Nat.rec (motive := fun i => Chain (2*(k+i)) E →ₗ[ℚ] Chain (2*k) E)
      LinearMap.id (fun i h => h.comp (cap (k+i) α))
  ∀ k : ℕ, d = 2*k+2 →
  ∀ α : Chain 2 E →ₗ[ℚ] ℚ, Z α → (∃ z : Chain 2 E, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧ α z ≠ 0) →
  ∀ a, I (k+1) a → (∃ b, ChainIn X b ∧ boundary (2*k) b = cut k α 1 a) →
  ∀ F : Chain (2*(k+1)) E →ₗ[ℚ] ℚ,
    (∀ e, ChainIn X e → F (boundary (2*(k+1)) e) = 0) →
    F a ≠ 0 →
    ∀ ψ : Chain (2*(k+1)) E →ₗ[ℚ] ℚ, (∀ c, IsCycle c → ψ c = F c) →
      ∃ s : Simplex (2*(k+1)) E, (∀ t, s t ∈ X) ∧ ψ (Finsupp.single s 1) ≠ 0 ∧
      ∀ (L : Fin ((k+1)+2) → Fin (n+1) → ℂ)
        (t : ℕ → BarySimplex (2*(k+1))) (x : BarySimplex (2*(k+1))),
        Tendsto t atTop (𝓝 x) →
        ∃ (d : ℕ) (P : MvPolynomial (Fin ((k+1)+2)) ℂ),
          P ≠ 0 ∧ P.IsHomogeneous d ∧ Set.Infinite {i |
            ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = s (t i) →
              MvPolynomial.eval (fun j => ∑ l, L j l * z l) P = 0}

def H2 : Prop :=
  ∀ (m : ℕ) (T : Type) (v : T → Fin m → ℂ),
    (∀ t : ℕ → T, ∃ (d : ℕ) (P : MvPolynomial (Fin m) ℂ),
      P ≠ 0 ∧ P.IsHomogeneous d ∧
        Set.Infinite {i | MvPolynomial.eval (v (t i)) P = 0}) →
    ∃ (d : ℕ) (P : MvPolynomial (Fin m) ℂ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ a : T, MvPolynomial.eval (v a) P = 0
-- Projective compression and change of representatives by @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.lean
/-- Delete redundant rows by projecting away from missing directions. -/
lemma compress (k n : ℕ) (Z : Set (HSpace n)) (p : ProjAlg n Z)
    (h : ∀ L : Fin (k+2) → (Fin (n+1) → ℂ), ∃ u : Fin (k+2) → ℂ, u≠0 ∧
    ∀ z : (Fin (n+1) → ℂ), z≠0 → projPt z ∈ Z → ∀ c : ℂ, c≠0 → (fun j => ∑ i, L j i * z i) ≠ c • u) : SmallSupport n k Z := by
  let images {m : ℕ} (L : Fin m → (Fin (n+1) → ℂ)) (z : (Fin (n+1) → ℂ)) : Fin m → ℂ :=
    fun j => ∑ i, L j i * z i

  let Cover {m : ℕ} (Z : Set (HSpace n)) (L : Fin m → (Fin (n+1) → ℂ)) : Prop :=
    ∀ z : (Fin (n+1) → ℂ), z≠0 → projPt z ∈ Z → ∃ i, images L z i ≠ 0

  have shorten {m : ℕ} (L : Fin (m+1) → (Fin (n+1) → ℂ))
      (e : k+2 ≤ m+1) (cv : Cover Z L) : ∃ R : Fin m → (Fin (n+1) → ℂ), Cover Z R := by
    let j := Fin.castLE e
    have ji : Injective j := Fin.castLE_injective e
    obtain ⟨u,nu,miss⟩ := h (fun t => L (j t))
    obtain ⟨i,ni⟩ : ∃ i, u i ≠ 0 := by
      by_contra! a
      exact nu (funext a)
    let w := extend j u (0 : Fin (m+1) → ℂ)
    have wi (t) : w (j t)=u t := ji.extend_apply u 0 t
    let A : Fin (m+1) → (Fin (n+1) → ℂ) :=
      fun a b => L a b - w a / u i * L (j i) b
    refine ⟨fun t => A ((j i).succAbove t),?_⟩
    intro z nz hz
    by_contra! none
    have van (a) : images A z a = 0 := by
      by_cases f : a=j i
      · subst a
        simp [images,A,wi,div_self ni]
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq f
      exact none t
    let c := images L z (j i) / u i
    have eq (a) : images L z a = c * w a := by
      have r := van a
      simp only [images,A,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at r
      have t := sub_eq_zero.mp r
      change images L z a = w a / u i * images L z (j i) at t
      rw [t]
      dsimp [c]
      ring
    have nc : c ≠ 0 := by
      intro hc
      obtain ⟨a,ha⟩ := cv z nz hz
      exact ha (by rw [eq,hc,zero_mul])
    apply miss z nz hz c nc
    funext t
    change images L z (j t) = c * u t
    rw [eq,wi]
  let good (m : ℕ) := ∃ L : Fin m → (Fin (n+1) → ℂ), Cover Z L
  have ex : ∃ m, good m := by
    refine ⟨n+1,fun i j => if j=i then 1 else 0,?_⟩
    intro z nz _
    obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! a
      exact nz (funext a)
    exact ⟨i,by simpa [images] using hi⟩
  have small : Nat.find ex ≤ k+1 := by
    have r := Nat.find_spec ex
    generalize e : Nat.find ex = a at r ⊢
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      by_contra! ge
      obtain ⟨L,hL⟩ := r
      have t : good a := shorten L ge hL
      exact Nat.find_min ex (by omega : a < Nat.find ex) t
  obtain ⟨L,cv⟩ := Nat.find_spec ex
  let j := Fin.castLE small
  have ji : Injective j := Fin.castLE_injective small
  refine ⟨p,extend j L (0 : Fin (k+1) → (Fin (n+1) → ℂ)),?_⟩
  intro z nz hz
  obtain ⟨i,hi⟩ := cv z nz hz
  exact ⟨j i,by rw [ji.extend_apply];exact hi⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean (via LTS Wiki)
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
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma same_line {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
  projPt z = projPt w → ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  intro h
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


-- Cycle subspace and separation, adapted from @William7743 and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/wp-hodge-conjecture.R2.H3.R1.H1.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/9962ce089a1178c0b8a9b082accd5a4005ececcb/reductions/wp-hodge-conjecture.R2.H3.R1.H1.R1.H1.R1.lean
lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]
private theorem getCycle {n t : ℕ} (c : Chain t (HSpace n)) (zc : IsCycle c)
    (L : Chain t (HSpace n) →ₗ[ℚ] ℚ) (nz : L c ≠ 0)
    (S : Set (Simplex t (HSpace n)))
    (h : ∀ ψ : Chain t (HSpace n) →ₗ[ℚ] ℚ,
      (∀ a, IsCycle a → ψ a = L a) →
      ∃ s ∈ S, ψ (Finsupp.single s 1) ≠ 0) :
    ∃ a : Chain t (HSpace n), (∀ s, a s ≠ 0 → s ∈ S) ∧ IsCycle a ∧ L a ≠ 0 := by
  let Z : Submodule ℚ (Chain t (HSpace n)) :=
    { carrier := {a | IsCycle a ∧ L a = 0}
      add_mem' := by
        rintro a b ⟨za,ha⟩ ⟨zb,hb⟩
        exact ⟨add_cycles za zb,by rw [map_add,ha,hb,add_zero]⟩
      zero_mem' := ⟨by cases t <;> simp [IsCycle],map_zero L⟩
      smul_mem' := by
        rintro q a ⟨za,ha⟩
        exact ⟨scale_cycle q za,by rw [map_smul,ha,smul_zero]⟩ }
  let W := Finsupp.supported ℚ ℚ S
  by_cases hm : c ∈ W ⊔ Z
  · obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨zb,lb⟩ := (show IsCycle b ∧ L b = 0 from hb)
    rw [map_add, lb, add_zero] at nz
    refine ⟨a,fun s hs => (Finsupp.mem_supported ℚ a).mp ha (Finsupp.mem_support_iff.mpr hs),?_,nz⟩
    simpa using add_cycles zc (scale_cycle (-1) zb)
  obtain ⟨f,nf,kf⟩ := Submodule.exists_le_ker_of_notMem hm
  have agree : ∀ a, IsCycle a → ((L c / f c) • f) a = L a := by
    intro a za
    have he : f (L c • a + (-L a) • c) = 0 := by
      apply kf
      exact Submodule.mem_sup_right (show L c • a + (-L a) • c ∈ Z from
        ⟨add_cycles (scale_cycle _ za) (scale_cycle _ zc),by simp [smul_eq_mul,mul_comm]⟩)
    simp only [map_add,map_smul,smul_eq_mul] at he
    simp only [LinearMap.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,div_eq_iff nf]
    linarith
  obtain ⟨s,hs,ns⟩ := h _ agree
  have hz : f (Finsupp.single s 1) = 0 := by
    apply kf
    apply Submodule.mem_sup_left
    exact (Finsupp.mem_supported ℚ _).mpr (by simpa using hs)
  exact (ns (by rw [LinearMap.smul_apply,hz,smul_zero])).elim

open MvPolynomial in
private theorem hull {n k : ℕ} (V A : Set (HSpace n)) (alg : ProjAlg n V)
    (sub : A ⊆ V)
    (test : ∀ L : Fin (k+2) → Fin (n+1) → ℂ,
      ∃ (d : ℕ) (P : MvPolynomial (Fin (k+2)) ℂ), P ≠ 0 ∧ P.IsHomogeneous d ∧
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ A →
          eval (fun j => ∑ i, L j i * z i) P = 0) :
    ∃ Y, Y ⊆ V ∧ SmallSupport n k Y ∧ A ⊆ Y := by
  choose d P np hp hv using test
  let R := Fin (k+2) → Fin (n+1) → ℂ
  let B (L : R) (j : Fin (k+2)) : MvPolynomial (Fin (n+1)) ℂ :=
    ∑ i, C (L j i) * X i
  let E (L : R) := aeval (B L) (P L)
  have ev (L : R) (z : Fin (n+1) → ℂ) :
      eval z (E L) = eval (fun j => ∑ i, L j i * z i) (P L) := by
    unfold E
    rw [aeval_eq_bind₁, ← aeval_eq_eval, aeval_bind₁]
    simp only [aeval_eq_eval,B,map_sum,map_mul,eval_C,eval_X]
  obtain ⟨S,hs,he⟩ := alg
  let Y := {x : HSpace n | ∃ z, z ≠ 0 ∧ projPt z = x ∧
    ∀ p ∈ S ∪ Set.range E, eval z p = 0}
  have hy : ProjAlg n Y := by
    refine ⟨S ∪ Set.range E,?_,fun _ => Iff.rfl⟩
    rintro p (h|⟨L,rfl⟩)
    · exact hs p h
    · exact ⟨1*d L,(hp L).aeval (B L) fun j =>
        IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩
  refine ⟨Y,?_,compress k n Y hy ?_,?_⟩
  · rintro x ⟨z,nz,e,h⟩
    exact (he x).mpr ⟨z,nz,e,fun p h' => h p (.inl h')⟩
  · intro L
    have ne : P L * X (0 : Fin (k+2)) ≠ 0 := mul_ne_zero (np L) (X_ne_zero _)
    have ex : ∃ u, eval u (P L * X 0) ≠ 0 := by
      by_contra! h
      exact ne (MvPolynomial.funext fun u => (h u).trans (map_zero _).symm)
    obtain ⟨u,hu⟩ := ex
    rw [map_mul,eval_X] at hu
    refine ⟨u,fun h => hu (by rw [h]; simp),?_⟩
    rintro z nz ⟨w,nw,e,h⟩ c nc eq
    obtain ⟨r,nr,hr⟩ := same_line nw nz e
    have line : (fun j => ∑ i, L j i * w i) = (r*c) • u := by
      rw [mul_smul,← eq]
      funext j
      simp only [hr,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    have heq := h (E L) (.inr (Set.mem_range_self L))
    rw [ev,line,eval_smul (hp L)] at heq
    exact hu (by rw [((mul_eq_zero.mp heq).resolve_left
      (pow_ne_zero _ (mul_ne_zero nr nc))),zero_mul])
  · intro x hx
    obtain ⟨z,nz,e,h⟩ := (he x).mp (sub hx)
    refine ⟨z,nz,e,?_⟩
    rintro p (h'|⟨L,rfl⟩)
    · exact h p h'
    · rw [ev]
      exact hv L z nz (e.symm ▸ hx)

private theorem oneSimplex (seq : H2) {n k m : ℕ} (s : Simplex m (HSpace n))
    (L : Fin (k+2) → Fin (n+1) → ℂ)
    (test : ∀ (t : ℕ → BarySimplex m) (x : BarySimplex m), Tendsto t atTop (𝓝 x) →
        ∃ (d : ℕ) (P : MvPolynomial (Fin (k+2)) ℂ),
          P ≠ 0 ∧ P.IsHomogeneous d ∧ Set.Infinite {i |
            ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z = s (t i) →
              MvPolynomial.eval (fun j => ∑ l, L j l * z l) P = 0}) :
    ∃ (d : ℕ) (P : MvPolynomial (Fin (k+2)) ℂ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ (a : BarySimplex m) (z : Fin (n+1) → ℂ), z ≠ 0 → projPt z = s a →
        MvPolynomial.eval (fun j => ∑ l, L j l * z l) P = 0 := by
  let T := {p : BarySimplex m × (Fin (n+1) → ℂ) // p.2 ≠ 0 ∧ projPt p.2 = s p.1}
  let v := fun (a : T) j => ∑ i, L j i * a.val.2 i
  have h : ∀ t : ℕ → T, ∃ (d : ℕ) (P : MvPolynomial (Fin (k+2)) ℂ), P ≠ 0 ∧
      P.IsHomogeneous d ∧ Set.Infinite {i | MvPolynomial.eval (v (t i)) P = 0} := by
    intro t
    let f := fun i => (t i).val.1
    obtain ⟨x,_,g,mg,hg⟩ := isCompact_univ.tendsto_subseq (x := f) (fun _ => Set.mem_univ _)
    obtain ⟨d,P,np,hp,hi⟩ := test (f ∘ g) x hg
    refine ⟨d,P,np,hp,(hi.image mg.injective.injOn).mono ?_⟩
    rintro _ ⟨i,hm,rfl⟩
    exact hm _ (t (g i)).property.1 (t (g i)).property.2
  obtain ⟨d,P,np,hp,hv⟩ := seq (k+2) T v h
  exact ⟨d,P,np,hp,fun a z nz eq => hv ⟨(a,z),nz,eq⟩⟩

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1.H1 := by
  intro input seq n d X hx E Z cap I cut k hd α hα ha c hc hz F hf hn
  let S := {s : Simplex (2*(k+1)) (HSpace n) | (∀ t, s t ∈ X) ∧
    ∀ L : Fin ((k+1)+2) → Fin (n+1) → ℂ,
      ∃ (d : ℕ) (P : MvPolynomial (Fin ((k+1)+2)) ℂ), P ≠ 0 ∧ P.IsHomogeneous d ∧
        ∀ (a : BarySimplex (2*(k+1))) (z : Fin (n+1) → ℂ), z ≠ 0 → projPt z = s a →
          MvPolynomial.eval (fun j => ∑ l, L j l * z l) P = 0}
  have test : ∀ ψ : Chain (2*(k+1)) (HSpace n) →ₗ[ℚ] ℚ,
      (∀ a, IsCycle a → ψ a = F a) → ∃ s ∈ S, ψ (Finsupp.single s 1) ≠ 0 := by
    intro ψ hψ
    obtain ⟨s,hs,ns,ht⟩ := input n d X hx k hd α hα ha c hc hz F hf hn ψ hψ
    exact ⟨s,⟨hs,fun L => oneSimplex seq s L (ht L)⟩,ns⟩
  obtain ⟨a,sa,za,na⟩ := getCycle c hc.2.2.1 F hn S test
  let A := {x : HSpace n | ∃ s ∈ a.support, ∃ t, s t = x}
  have sub : A ⊆ X := by
    rintro _ ⟨s,h,t,rfl⟩
    exact (sa s (Finsupp.mem_support_iff.mp h)).1 t
  suffices h : ∃ Y, Y ⊆ X ∧ SmallSupport n (k+1) Y ∧ A ⊆ Y by
    obtain ⟨Y,hY,sm,h⟩ := h
    exact ⟨Y,hY,sm,a,fun s hs t => h ⟨s,Finsupp.mem_support_iff.mpr hs,t,rfl⟩,za,na⟩
  apply hull X A hx.1 sub
  intro L
  choose! e P np hp hv using fun s (hs : s ∈ a.support) =>
    (sa s (Finsupp.mem_support_iff.mp hs)).2 L
  refine ⟨_,∏ s ∈ a.support, P s,Finset.prod_ne_zero_iff.mpr np,
    MvPolynomial.IsHomogeneous.prod _ P e hp,?_⟩
  rintro z nz ⟨s,hs,t,he⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hs (hv s hs t z nz he.symm)

end OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H1_R1
end
