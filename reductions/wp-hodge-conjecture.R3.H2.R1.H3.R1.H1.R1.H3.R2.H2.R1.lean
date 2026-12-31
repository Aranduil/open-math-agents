import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2
-- Credit: @Zihanbubu

/-!
H2 of #406692. Local detection and growth on a projective support.

H1 only asks for detection of dual frames, with no uniform rational
coefficients or sampling. H2 is a Hilbert function bound, as suggested
by graded Noether normalization. We use no hierarchy of degrees in H1
and no homology in H2. The uniform coefficients come from minimizing
the dimension of a kernel in a finite dimensional rational space.
A grid of monomials gives the test degree, and compactness off a
finite union of balls turns a projective neighborhood into a net for
all unit lifts. Original problem #36594.
-/
open OMA.S_wp_hodge_conjecture
open Set Filter Topology Metric Module Submodule MvPolynomial
noncomputable section
private lemma normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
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

private lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

private lemma cont_proj {n : ℕ} {z : Fin (n+1) → ℂ} (nz : z ≠ 0) : ContinuousAt projPt z := by
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

private lemma gridGrowth (k D : ℕ) :
    ∃ b : ℕ, 0 < b ∧ D*(b+1)^k < finrank ℂ (homogeneousSubmodule (Fin (k+2)) ℂ b) := by
  classical
  let L := D*(k+1)^k+1
  let b := (k+1)*L
  let I := Fin (k+1) → Fin (L+1)
  let e : I → Fin (k+2) →₀ ℕ := fun u =>
    Finsupp.equivFunOnFinite.symm (Fin.cons (b - ∑ j, (u j).val) fun j => (u j).val)
  have he : Function.Injective e := by
    intro u v h
    funext j
    apply Fin.ext
    have p := DFunLike.congr_fun h j.succ
    simpa [e] using p
  have hd (u : I) : (e u).degree = b := by
    have h : ∑ j, (u j).val ≤ b := by
      calc
        _ ≤ ∑ _ : Fin (k+1), L := Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (u j).isLt
        _ = _ := by simp [b]
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simpa [e] using Nat.sub_add_cancel h
  let f : I → homogeneousSubmodule (Fin (k+2)) ℂ b :=
    fun u => ⟨monomial (e u) 1, isHomogeneous_monomial 1 (hd u)⟩
  have hi : LinearIndependent ℂ f := by
    apply LinearIndependent.of_comp (homogeneousSubmodule (Fin (k+2)) ℂ b).subtype
    exact (MvPolynomial.basisMonomials (Fin (k+2)) ℂ).linearIndependent.comp e he
  have : Module.Finite ℂ (homogeneousSubmodule (Fin (k+2)) ℂ b) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have hI := hi.fintype_card_le_finrank
  rw [show Fintype.card I = (L+1)^(k+1) by simp [I]] at hI
  refine ⟨b, by unfold b L; positivity, lt_of_lt_of_le ?_ hI⟩
  have hb : b+1 ≤ (k+1)*(L+1) := by unfold b; nlinarith
  calc
    _ ≤ D*((k+1)*(L+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = D*(k+1)^k*(L+1)^k := by rw [mul_pow, mul_assoc]
    _ < (L+1)*(L+1)^k := Nat.mul_lt_mul_of_pos_right (by unfold L; omega) (by positivity)
    _ = _ := by rw [pow_succ, mul_comm]



section
variable {E : Type} [TopologicalSpace E] {m : ℕ}

private lemma addChain {T : Set E} {a b : Chain m E} (ha : ChainIn T a)
    (hb : ChainIn T b) : ChainIn T (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb s (by simpa [h] using hs)
  · exact ha s h

private lemma scaleChain {T : Set E} {a : Chain m E} (r : ℚ) (ha : ChainIn T a) :
    ChainIn T (r • a) := by
  intro s hs
  exact ha s (fun h => hs (by simp [h]))

private def relations (m : ℕ) (X U : Set E) : Submodule ℚ (Chain m E) where
  carrier := {x | ∃ a, ChainIn (X ∩ U) a ∧ IsCycle a ∧
    ∃ y, ChainIn X y ∧ boundary m y = x - a}
  zero_mem' := by
    refine ⟨0, by simp [ChainIn], ?_, 0, by simp [ChainIn], by simp⟩
    cases m <;> simp [IsCycle]
  add_mem' := by
    rintro x z ⟨a,ha,ca,b,hb,eb⟩ ⟨a',ha',ca',b',hb',eb'⟩
    refine ⟨a+a', addChain ha ha', ?_, b+b', addChain hb hb', ?_⟩
    · cases m <;> simp_all only [IsCycle, map_add, zero_add]
    · rw [map_add, eb, eb']; abel
  smul_mem' := by
    rintro r x ⟨a,ha,ca,b,hb,eb⟩
    refine ⟨r • a, scaleChain r ha, ?_, r • b, scaleChain r hb, ?_⟩
    · cases m <;> simp_all only [IsCycle, map_smul, smul_zero]
    · rw [map_smul, eb, smul_sub]

private lemma freezeFrame {d : ℕ} (X Z : Set E) (c : Fin (d+1) → Chain m E)
    (test : ∀ U : Set E, IsOpen U → Z ⊆ U →
      ∀ F : Fin (d+1) → Dual ℚ (Chain m E),
        (∀ i y, ChainIn X y → F i (boundary m y) = 0) →
        (∀ i j, F i (c j) = if i = j then 1 else 0) →
        ∃ i a, ChainIn (X ∩ U) a ∧ IsCycle a ∧ F i a ≠ 0) :
    ∃ q : Fin (d+1) → ℚ, q ≠ 0 ∧
      ∀ U : Set E, IsOpen U → Z ⊆ U → (∑ i, q i • c i) ∈ relations m X U := by
  classical
  let L : (Fin (d+1) → ℚ) →ₗ[ℚ] Chain m E := ∑ j, (LinearMap.proj j).smulRight (c j)
  have hL (q) : L q = ∑ i, q i • c i := by simp [L, LinearMap.sum_apply]
  let K (U : Set E) := (relations m X U).comap L
  let dim (U : Set E) := finrank ℚ (K U)
  have ex : ∃ r, ∃ U, IsOpen U ∧ Z ⊆ U ∧ dim U = r :=
    ⟨_, Set.univ, isOpen_univ, Set.subset_univ _, rfl⟩
  obtain ⟨U, hu, zu, eu⟩ := Nat.find_spec ex
  have ne : K U ≠ ⊥ := by
    intro h
    let V := relations m X U
    let P := V.mkQ.comp L
    have hp : LinearMap.ker P = ⊥ := by
      rw [← h]
      ext q
      simp [P, K, V]
    obtain ⟨J, hJ⟩ := P.exists_leftInverse_of_injective hp
    let F (i : Fin (d+1)) := (LinearMap.proj i).comp (J.comp V.mkQ)
    have van (i) (a) (ha : a ∈ V) : F i a = 0 := by
      simp [F, show V.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero V).mpr ha]
    have hF (i j) : F i (c j) = if i = j then 1 else 0 := by
      let e : Fin (d+1) → ℚ := Pi.single j 1
      have he : L e = c j := by simp [hL, e, Pi.single_apply]
      have v : J (P e) = e := DFunLike.congr_fun hJ e
      change J (V.mkQ (c j)) i = _
      rw [← he, show J (V.mkQ (L e)) = e from v]
      simp [e, Pi.single_apply]
    obtain ⟨i,a,ha,ca,na⟩ := test U hu zu F (fun i y hy =>
      van i _ ⟨0, by simp [ChainIn], by cases m <;> simp [IsCycle], y, hy, by simp⟩) hF
    exact na (van i a ⟨a, ha, ca, 0, by simp [ChainIn], by simp⟩)
  obtain ⟨q, hq, nq⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨q, nq, ?_⟩
  intro V hv zv
  have mono {A B : Set E} (hab : A ⊆ B) : K A ≤ K B := by
    rintro q ⟨a,ha,ca,hh⟩
    exact ⟨a,fun s hs t => ⟨(ha s hs t).1, hab (ha s hs t).2⟩,ca,hh⟩
  have eq : K (U ∩ V) = K U := by
    apply Submodule.eq_of_le_of_finrank_le (mono Set.inter_subset_left)
    change dim U ≤ dim (U ∩ V)
    rw [eu]
    exact Nat.find_min' ex ⟨_, hu.inter hv, Set.subset_inter zu zv, rfl⟩
  rw [← hL]
  exact mono (Set.inter_subset_right (s:=U) (t:=V)) (show q ∈ K (U ∩ V) by rwa [eq])

end


private lemma tubeNet {n : ℕ} (Z : Set (HSpace n)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set (HSpace n)) (K : Finset (Fin (n+1) → ℂ)),
    IsOpen U ∧ Z ⊆ U ∧ (∀ w ∈ K, ‖w‖=1 ∧ projPt w ∈ Z) ∧
    ∀ z : Fin (n+1) → ℂ, ‖z‖ = 1 → projPt z ∈ U → ∃ w ∈ K, dist z w ≤ ε := by
  classical
  let A := Fin (n+1) → ℂ
  let S := sphere (0 : A) 1
  have hs : IsCompact S := isCompact_sphere _ _
  let T := {z : A | ‖z‖=1 ∧ projPt z ∈ Z}
  have st : T ⊆ S := fun z hz => by simpa [S, mem_sphere] using hz.1
  obtain ⟨K, kt, fk, cov⟩ := Metric.finite_approx_of_totallyBounded
    (hs.totallyBounded.subset st) ε hε
  let O := ⋃ w ∈ K, ball w ε
  have ho : IsOpen O := isOpen_biUnion fun _ _ => isOpen_ball
  have comp : IsCompact (projPt '' (S \ O)) := by
    apply (hs.diff ho).image_of_continuousOn
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [S, mem_sphere] using hz.1
    exact (cont_proj (norm_pos_iff.mp (by rw [hn]; norm_num))).continuousWithinAt
  refine ⟨_, fk.toFinset, comp.isClosed.isOpen_compl, ?_, ?_, ?_⟩
  · rintro x hx ⟨z, ⟨hz, hno⟩, rfl⟩
    exact hno (cov ⟨by simpa [S, mem_sphere] using hz, hx⟩)
  · exact fun w hw => kt (fk.mem_toFinset.mp hw)
  · intro z hz hu
    have hoz : z ∈ O := by
      by_contra h
      exact hu ⟨z, ⟨by simpa [S, mem_sphere] using hz, h⟩, rfl⟩
    obtain ⟨w, hw, hh⟩ := mem_iUnion₂.mp hoz
    exact ⟨w, fk.mem_toFinset.mpr hw, (mem_ball.mp hh).le⟩



namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d,
  let V := HSpace n
  let W := Submodule.span ℚ {c : Chain (2*k) V |
    ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
    ⨅ ω : {ω // OffDiagonalTest X d k ω},
      LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
  ∀ c : Fin (d+1) → Chain (2*k) V, (∀ i, c i ∈ W) →
  ∃ Z ⊆ X, SmallSupport n k Z ∧
    ∀ U : Set V, IsOpen U → Z ⊆ U →
    ∀ F : Fin (d+1) → Dual ℚ (Chain (2*k) V),
      (∀ i y, ChainIn X y → F i (boundary (2*k) y) = 0) →
      (∀ i j, F i (c j) = if i = j then 1 else 0) →
      ∃ i a, ChainIn (X ∩ U) a ∧ IsCycle a ∧ F i a ≠ 0

def H2 : Prop :=
  ∀ (n k : ℕ) (Z : Set (HSpace n)), SmallSupport n k Z →
    ∃ D : ℕ, ∀ b : ℕ, ∀ K : Finset (Fin (n+1) → ℂ),
    (∀ z ∈ K, ‖z‖=1 ∧ projPt z ∈ Z) →
    finrank ℂ (span ℂ {f : ↥K → ℂ | ∃ Q : MvPolynomial (Fin (n+1)) ℂ,
      Q.IsHomogeneous b ∧ ∀ z : ↥K, MvPolynomial.eval z.val Q = f z}) ≤ D * (b+1)^k

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2.H2 := by
  intro localTest growth n d X hx k hk
  dsimp only
  intro c hc
  obtain ⟨Z, _, small, test⟩ := localTest n d X hx k hk c hc
  obtain ⟨q, nq, rel⟩ := freezeFrame X Z c test
  obtain ⟨D, hd⟩ := growth n k Z small
  obtain ⟨b, pb, hb⟩ := gridGrowth k D
  refine ⟨b, q, pb, nq, ?_⟩
  intro ε hε
  obtain ⟨U, K, hu, zu, hw, net⟩ := tubeNet Z ε hε
  obtain ⟨a, ha, ca, h⟩ := rel U hu zu
  refine ⟨a, ⟨fun s hs t => (ha s hs t).1, ca, h⟩, K,
    fun z hz => (hw z hz).1, ?_, _, lt_of_le_of_lt (hd b K hw) hb, ?_⟩
  · rintro z hz ⟨s, hs, t, hst⟩
    exact net z hz (hst ▸ (ha s hs t).2)
  · intro Q hQ
    exact Submodule.subset_span ⟨Q, hQ, fun _ => rfl⟩


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1
