import OMAStatements.S_arxiv_2403_17783
-- Credit: @Qwert-ly

open OMA.S_arxiv_2403_17783
open Subgroup

namespace OMA.R_arxiv_2403_17783_R3

/-! ## A centralizer estimate and the case of involutory differences -/

section Centralizers

variable {T : Type} [Group T]

lemma card_inf_mul_relIndex (A B : Subgroup T) :
    Nat.card (A ⊓ B : Subgroup T) * A.relIndex B = Nat.card B := by
  simpa only [bot_inf_eq, relIndex_bot_left] using
    relIndex_inf_mul_relIndex (⊥ : Subgroup T) A B

lemma card_inf_ker_mul_map {L : Type} [Group L] (A : Subgroup T) (f : T →* L) :
    Nat.card (A ⊓ f.ker : Subgroup T) * Nat.card (A.map f) = Nat.card A := by
  rw [inf_comm, ← relIndex_ker, card_inf_mul_relIndex]

variable [Finite T]

lemma card_meet_join (A B : Subgroup T) :
    Nat.card A * Nat.card B ≤
      Nat.card (A ⊓ B : Subgroup T) * Nat.card (A ⊔ B : Subgroup T) := by
  have hs := card_inf_mul_relIndex A (A ⊔ B)
  rw [inf_eq_left.mpr le_sup_left] at hs
  have hi : A.relIndex B ≤ A.relIndex (A ⊔ B) := by
    apply relIndex_le_of_le_right le_sup_right
    intro he
    rw [he, mul_zero] at hs
    exact Nat.card_pos.ne' hs.symm
  calc
    _ = Nat.card (A ⊓ B : Subgroup T) * (Nat.card A * A.relIndex B) := by
      rw [mul_left_comm, card_inf_mul_relIndex]
    _ ≤ Nat.card (A ⊓ B : Subgroup T) * (Nat.card A * A.relIndex (A ⊔ B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hi)
    _ = _ := by rw [hs]

lemma centralizer_meet_join (A B : Subgroup T) :
    (Nat.card A * Nat.card (centralizer (A : Set T))) *
      (Nat.card B * Nat.card (centralizer (B : Set T))) ≤
    (Nat.card (A ⊓ B : Subgroup T) * Nat.card (centralizer (↑(A ⊓ B) : Set T))) *
      (Nat.card (A ⊔ B : Subgroup T) * Nat.card (centralizer (↑(A ⊔ B) : Set T))) := by
  let X := centralizer (A : Set T)
  let Y := centralizer (B : Set T)
  have hl : X ⊔ Y ≤ centralizer (↑(A ⊓ B) : Set T) :=
    sup_le (centralizer_le (show (↑(A ⊓ B) : Set T) ⊆ A from inf_le_left))
      (centralizer_le (show (↑(A ⊓ B) : Set T) ⊆ B from inf_le_right))
  have hr : X ⊓ Y ≤ centralizer (↑(A ⊔ B) : Set T) :=
    le_centralizer_iff.mpr (sup_le (le_centralizer_iff.mp inf_le_left)
      (le_centralizer_iff.mp inf_le_right))
  have hxy := card_meet_join X Y
  rw [mul_comm (Nat.card (X ⊓ Y : Subgroup T))] at hxy
  rw [mul_mul_mul_comm, mul_mul_mul_comm (Nat.card (A ⊓ B : Subgroup T))]
  exact Nat.mul_le_mul (card_meet_join A B)
    (hxy.trans (Nat.mul_le_mul (card_le_of_le hl) (card_le_of_le hr)))

/-- A maximum of the Chermak--Delgado measure of largest order is normal. -/
lemma normal_max_measure (T : Type) [Group T] [Finite T] :
    ∃ A : Subgroup T, A.Normal ∧ ∀ B : Subgroup T,
      Nat.card B * Nat.card (centralizer (B : Set T)) ≤
        Nat.card A * Nat.card (centralizer (A : Set T)) := by
  classical
  let _ := Fintype.ofFinite (Subgroup T)
  let m := fun B : Subgroup T => Nat.card B * Nat.card (centralizer (B : Set T))
  obtain ⟨M, _, hM⟩ := Finset.univ.exists_max_image m Finset.univ_nonempty
  let F := Finset.univ.filter fun B => m B = m M
  have hF : ∀ B, B ∈ F ↔ m B = m M := fun B => by simp [F]
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image (fun B => Nat.card B)
    ⟨M, (hF M).mpr rfl⟩
  have hm : ∀ B, m B ≤ m A := fun B =>
    ((hM B (Finset.mem_univ B)).trans_eq ((hF A).mp hA).symm)
  have hle : ∀ B : Subgroup T, m A ≤ m B → B ≤ A := by
    intro B hB
    have hp : 0 < m A := Nat.mul_pos Nat.card_pos Nat.card_pos
    have hj : m A ≤ m (A ⊔ B) := by
      apply Nat.le_of_mul_le_mul_left _ hp
      exact (Nat.mul_le_mul_left _ hB).trans
        ((centralizer_meet_join A B).trans (Nat.mul_le_mul_right _ (hm (A ⊓ B))))
    have hmem := (hF (A ⊔ B)).mpr ((le_antisymm (hm _) hj).trans ((hF A).mp hA))
    have heq : A = A ⊔ B := eq_of_le_of_card_ge le_sup_left (hmax _ hmem)
    exact le_trans le_sup_right heq.ge
  refine ⟨A, ⟨?_⟩, hm⟩
  intro x hx g
  let f := (MulAut.conj g).toMonoidHom
  have hfi : Function.Injective f := (MulAut.conj g).injective
  have hc := card_le_of_le (map_centralizer_le_centralizer_image (A : Set T) f)
  rw [card_map_of_injective hfi, ← coe_map] at hc
  have hcomp : m A ≤ m (A.map f) := by
    dsimp only [m]
    rw [card_map_of_injective hfi]
    exact Nat.mul_le_mul_left _ hc
  exact hle _ hcomp ⟨x, hx, MulAut.conj_apply g x⟩

theorem simple_centralizer_bound [IsSimpleGroup T] (hna : ∃ x y : T, x * y ≠ y * x)
    (B : Subgroup T) :
    Nat.card B * Nat.card (centralizer (B : Set T)) ≤ Nat.card T := by
  obtain ⟨A, hN, hm⟩ := normal_max_measure T
  apply (hm B).trans
  rcases hN.eq_bot_or_eq_top with h | h
  · rw [h, card_bot, one_mul]
    exact card_le_card_group _
  · have hc : center T = ⊥ := by
      refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T) inferInstance).resolve_right ?_
      intro he
      obtain ⟨x, y, hxy⟩ := hna
      exact hxy (mem_center_iff.mp (show y ∈ center T by rw [he]; trivial) x)
    rw [h, card_top, coe_top, centralizer_univ, hc, card_bot, mul_one]

theorem commuting_set_bound [IsSimpleGroup T] (hna : ∃ x y : T, x * y ≠ y * x)
    (S : Finset T) (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    S.card ^ 2 ≤ Nat.card T := by
  let A := Subgroup.closure (S : Set T)
  have ha : A ≤ centralizer (A : Set T) := by
    rw [show A = Subgroup.closure (S : Set T) from rfl, centralizer_closure, closure_le]
    exact fun x hx => mem_centralizer_iff.mpr fun y hy => hc y hy x hx
  have hs : S.card ≤ Nat.card A := by
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective (fun x : S =>
      (⟨x, Subgroup.subset_closure x.2⟩ : A)) (fun x y h => Subtype.ext (congrArg (fun z : A => (z : T)) h))
  rw [sq]
  exact (Nat.mul_le_mul hs (hs.trans (card_le_of_le ha))).trans
    (simple_centralizer_bound hna A)

theorem involution_bound [IsSimpleGroup T] (hna : ∃ x y : T, x * y ≠ y * x)
    (S : Finset T) (hi : ∀ a ∈ S, ∀ b ∈ S, (a⁻¹ * b)⁻¹ = a⁻¹ * b) :
    S.card ^ 2 ≤ Nat.card T := by
  classical
  obtain h | ⟨a, ha⟩ := S.eq_empty_or_nonempty
  · simp [h]
  let U := S.image (a⁻¹ * ·)
  have hu : U.card = S.card := Finset.card_image_of_injective _ (mul_right_injective _)
  rw [← hu]
  apply commuting_set_bound hna
  intro x hx y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
  have he : ((a⁻¹ * b)⁻¹ * (a⁻¹ * c))⁻¹ = (a⁻¹ * b)⁻¹ * (a⁻¹ * c) := by
    rw [show (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c by group]
    exact hi b hb c hc
  rw [hi a ha b hb, mul_inv_rev, hi a ha c hc, hi a ha b hb] at he
  exact he.symm

end Centralizers

/-! ## Testing a convolution matrix on class functions

Translate an eigenfunction so that its value at the identity is nonzero.
Conjugacy averaging and inversion averaging then preserve both the eigenvalue
and nonvanishing. Thus only inversion-invariant class functions need testing.
-/

section Spectral
open Matrix (mulVec)

variable {T : Type} [Group T] [Fintype T]

lemma eigen_translate (k v : T → ℝ) (r : ℝ)
    (hv : ∀ x, (∑ y, k (x⁻¹ * y) * v y) = r * v x)
    (e : T ≃ T) (he : ∀ x y, k ((e x)⁻¹ * e y) = k (x⁻¹ * y)) (x : T) :
    (∑ y, k (x⁻¹ * y) * v (e y)) = r * v (e x) := by
  rw [← hv]
  exact Fintype.sum_equiv e _ _ fun y => by rw [he]

lemma class_eigen_nonneg (k : T → ℝ)
    (hc : ∀ x y, k (x * y) = k (y * x))
    (hi : ∀ x, k x⁻¹ = k x)
    (ht : ∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
      (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y)
    (v : T → ℝ) (hne : v ≠ 0) (r : ℝ)
    (hv : ∀ x, (∑ y, k (x⁻¹ * y) * v y) = r * v x) :
    0 ≤ r := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, v z ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let w := fun x : T => ∑ g : T, v (z * (g * x * g⁻¹))
  have hw : ∀ x, (∑ y, k (x⁻¹ * y) * w y) = r * w x := by
    intro x
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    let e := (MulAut.conj g).toEquiv.trans (Equiv.mulLeft z)
    have he : ∀ a b, k ((e a)⁻¹ * e b) = k (a⁻¹ * b) := by
      intro a b
      change k ((z * (g * a * g⁻¹))⁻¹ * (z * (g * b * g⁻¹))) = _
      rw [show (z * (g * a * g⁻¹))⁻¹ * (z * (g * b * g⁻¹)) =
        g * (a⁻¹ * b) * g⁻¹ by group, hc, inv_mul_cancel_left]
    exact eigen_translate k v r hv e he x
  have hwc : ∀ a b, w (a * b) = w (b * a) := by
    intro a b
    refine Fintype.sum_equiv (Equiv.mulRight a) _ _ fun g => ?_
    change v (z * (g * (a * b) * g⁻¹)) = v (z * (g * a * (b * a) * (g * a)⁻¹))
    rw [show g * a * (b * a) * (g * a)⁻¹ = g * (a * b) * g⁻¹ by group]
  let u := fun x => w x + w x⁻¹
  have hu : ∀ x, (∑ y, k (x⁻¹ * y) * u y) = r * u x := by
    intro x
    have hflip : ∀ a b, k (((Equiv.inv T) a)⁻¹ * (Equiv.inv T) b) = k (a⁻¹ * b) := by
      intro a b
      change k ((a⁻¹)⁻¹ * b⁻¹) = _
      rw [hc, ← mul_inv_rev, hi]
    simp only [u, mul_add, Finset.sum_add_distrib, hw]
    exact congrArg (r * w x + ·) (eigen_translate k w r hw (Equiv.inv T) hflip x)
  have huc : ∀ a b, u (a * b) = u (b * a) := by
    intro a b
    simp only [u, mul_inv_rev, hwc a b, hwc b⁻¹ a⁻¹]
  have hui : ∀ x, u x⁻¹ = u x := fun x => by simp only [u, inv_inv, add_comm]
  have hpos : 0 < ∑ x, u x ^ 2 := by
    apply Finset.sum_pos' (fun x _ => sq_nonneg (u x))
    refine ⟨1, Finset.mem_univ _, sq_pos_of_ne_zero ?_⟩
    have how : w 1 = (Fintype.card T : ℝ) * v z := by simp [w]
    have hcard : (Fintype.card T : ℝ) ≠ 0 := by positivity
    have hn := mul_ne_zero hcard hz
    simpa only [u, inv_one, how, ← two_mul] using mul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) hn
  have hq := ht u huc hui
  simp_rw [hu, mul_left_comm (u _) r, ← sq] at hq
  rw [← Finset.mul_sum] at hq
  exact nonneg_of_mul_nonneg_left hq hpos

theorem class_test_psd (k : T → ℝ)
    (hc : ∀ x y, k (x * y) = k (y * x))
    (hi : ∀ x, k x⁻¹ = k x)
    (ht : ∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
      (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) :
    (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef := by
  classical
  let M := Matrix.of fun x y : T => k (x⁻¹ * y)
  have hm : M.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    ext x y
    change k (y⁻¹ * x) = k (x⁻¹ * y)
    simpa only [mul_inv_rev, inv_inv] using hi (x⁻¹ * y)
  apply hm.posSemidef_iff_eigenvalues_nonneg.mpr
  intro j
  have hn : (hm.eigenvectorBasis j).ofLp ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (hm.eigenvectorBasis.orthonormal.ne_zero j)
  exact class_eigen_nonneg k hc hi ht _ hn (hm.eigenvalues j) fun x =>
    congrFun (hm.mulVec_eigenvectorBasis j) x

lemma psd_on_finset (k : T → ℝ)
    (hp : (Matrix.of fun x y : T => k (x⁻¹ * y)).PosSemidef) (S : Finset T) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, k (x⁻¹ * y) := by
  classical
  have h := hp.dotProduct_mulVec_nonneg (fun x => if x ∈ S then 1 else 0)
  simpa only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one, Fintype.sum_ite_mem] using h

/-- The diagonal entry alone bounds all cliques when every edge entry is at most minus one. -/
theorem class_test_bound (H : Subgroup T) (S : Finset T)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H)
    (k : T → ℝ)
    (hc : ∀ x y, k (x * y) = k (y * x))
    (hi : ∀ x, k x⁻¹ = k x)
    (ht : ∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
      (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y)
    (hoff : ∀ x ∈ H, x ≠ 1 → k x ≤ -1)
    (hdiag : (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  classical
  obtain h | h := S.eq_empty_or_nonempty
  · simp [h]
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr h
  have hrow : ∀ x ∈ S, (∑ y ∈ S, k (x⁻¹ * y)) ≤ (k 1 + 1) - S.card := by
    intro x hx
    calc
      _ ≤ ∑ y ∈ S, ((if y = x then k 1 + 1 else 0) - 1) := by
        apply Finset.sum_le_sum
        intro y hy
        by_cases he : y = x
        · simp [he]
        obtain ⟨g, hg⟩ := hS x hx y hy
        have hn : g * (x⁻¹ * y) * g⁻¹ ≠ 1 := by
          intro h1
          have hh : g * (x⁻¹ * y) = g * 1 :=
            (mul_inv_eq_one.mp h1).trans (mul_one g).symm
          exact he (inv_mul_eq_one.mp (mul_left_cancel hh)).symm
        have hb := hoff _ hg hn
        rw [hc, inv_mul_cancel_left] at hb
        simpa [he] using hb
      _ = _ := by simp [Finset.sum_sub_distrib, hx]
  have hl := (psd_on_finset k (class_test_psd k hc hi ht) S).trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const, nsmul_eq_mul] at hl
  have hs : (S.card : ℝ) ≤ k 1 + 1 := sub_nonneg.mp (nonneg_of_mul_nonneg_right hl hpos)
  have hb := (pow_le_pow_left₀ hpos.le hs 2).trans hdiag
  exact_mod_cast hb

end Spectral

/-! ## Rational characters and prime-order stabilizers

Use a rational irreducible with negative trace on the selected element.
The dimension of its commuting algebra divides the degree and the
dimension of the fixed space. This compensates for passing from complex
to rational representations. All trace and positivity computations
below take place over the rationals.
-/

section RationalCharacters

open Module Matrix
open scoped MonoidAlgebra

variable {T : Type} [Group T] [Fintype T]
variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

lemma rational_complement (ρ : Representation ℚ T V) (P : Subrepresentation ρ) :
    ∃ Q : Subrepresentation ρ, IsCompl P Q ∧
      ∀ a, ρ.character a = P.toRepresentation.character a + Q.toRepresentation.character a := by
  have : NeZero (Nat.card T : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨Q, hQ⟩ := exists_isCompl P
  have hc : IsCompl P.toSubmodule Q.toSubmodule := by
    constructor
    · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hQ.inf_eq_bot]
      rfl
    · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hQ.sup_eq_top]
      rfl
  refine ⟨Q, hQ, ?_⟩
  intro a
  let e := P.toSubmodule.prodEquivOfIsCompl Q.toSubmodule hc
  let A := P.toRepresentation a
  let B := Q.toRepresentation a
  have h : e.conj (A.prodMap B) = ρ a := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨y, z⟩, rfl⟩ := e.surjective x
    change e (A.prodMap B (e.symm (e (y, z)))) = _
    rw [e.symm_apply_apply]
    change ρ a (y : V) + ρ a (z : V) = ρ a ((y : V) + (z : V))
    rw [map_add]
  change LinearMap.trace ℚ V (ρ a) = LinearMap.trace ℚ _ A + LinearMap.trace ℚ _ B
  rw [← h, LinearMap.trace_conj', LinearMap.trace_prodMap']

lemma rational_split (ρ : Representation ℚ T V) (hv : Nontrivial V)
    (hs : ¬ ρ.IsIrreducible) :
    ∃ P Q : Subrepresentation ρ,
      finrank ℚ P.toSubmodule < finrank ℚ V ∧ finrank ℚ Q.toSubmodule < finrank ℚ V ∧
      ∀ a, ρ.character a = P.toRepresentation.character a + Q.toRepresentation.character a := by
  have hbad : ∃ P : Subrepresentation ρ, P ≠ ⊥ ∧ P ≠ ⊤ := by
    by_contra! h
    apply hs
    have hnt : Nontrivial (Subrepresentation ρ) :=
      ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule ℚ V)
        (congrArg Subrepresentation.toSubmodule e)⟩
    exact IsSimpleOrder.mk fun P => or_iff_not_imp_left.mpr (h P)
  obtain ⟨P, hp, hp'⟩ := hbad
  obtain ⟨Q, hQ, he⟩ := rational_complement ρ P
  refine ⟨P, Q, Submodule.finrank_lt fun h => hp' (Subrepresentation.toSubmodule_injective h),
    Submodule.finrank_lt ?_, he⟩
  intro h
  have hq : Q = ⊤ := Subrepresentation.toSubmodule_injective h
  exact hp (by simpa [hq] using hQ.inf_eq_bot)

lemma rational_negative_piece (a : T) (ρ : Representation ℚ T V)
    (hneg : ρ.character a < 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (_ : FiniteDimensional ℚ W) (σ : Representation ℚ T W),
      σ.IsIrreducible ∧ σ.character a < 0 := by
  induction hk : finrank ℚ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    have hv : Nontrivial V := by
      by_contra! hs
      have he : ρ a = 0 := Subsingleton.elim _ _
      simp [Representation.character, he] at hneg
    by_cases hs : ρ.IsIrreducible
    · exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hs, hneg⟩
    obtain ⟨P, Q, hp, hq, he⟩ := rational_split ρ hv hs
    rw [he] at hneg
    rcases lt_or_ge (P.toRepresentation.character a) 0 with h | h
    · exact ih _ hp P.toRepresentation h rfl
    · exact ih _ hq Q.toRepresentation (by linarith) rfl

lemma rational_negative (a : T) (ha : a ≠ 1) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ W)
      (_ : FiniteDimensional ℚ W) (σ : Representation ℚ T W),
      σ.IsIrreducible ∧ σ.character a < 0 := by
  classical
  let ρ : Representation ℚ T (T → ℚ) :=
    { toFun := fun g =>
        { toFun := fun v t => v (g⁻¹ * t)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        apply LinearMap.ext
        intro v
        funext t
        change v ((1 : T)⁻¹ * t) = v t
        simp
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro v
        funext t
        change v ((g * h)⁻¹ * t) = v (h⁻¹ * (g⁻¹ * t))
        simp [mul_assoc] }
  have hc : ρ.character a = 0 := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ T),
      Matrix.trace]
    apply Finset.sum_eq_zero
    intro t _
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (Pi.single t (1 : ℚ) : T → ℚ) (a⁻¹ * t) = 0
    exact Pi.single_eq_of_ne
      (fun h => ha (inv_eq_one.mp (mul_right_cancel (h.trans (one_mul t).symm)))) _
  let v : T → ℚ := fun _ => 1
  have hv : v ≠ 0 := fun h => one_ne_zero (α := ℚ) (congrFun h 1)
  have hfix : ∀ g, ρ g v = v := fun _ => rfl
  have hspan : ∀ g w, w ∈ Submodule.span ℚ {v} → ρ g w = w := by
    intro g w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hfix]
  let P : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℚ {v}
      apply_mem_toSubmodule := fun g w hw => by rwa [hspan g w hw] }
  obtain ⟨Q, _, hq⟩ := rational_complement ρ P
  have hone : P.toRepresentation a = 1 := by
    apply LinearMap.ext
    intro w
    exact Subtype.ext (hspan a w w.2)
  have hdim : finrank ℚ P.toSubmodule = 1 := finrank_span_singleton hv
  have hp : P.toRepresentation.character a = 1 := by
    rw [Representation.character, hone, LinearMap.trace_one, hdim, Nat.cast_one]
  apply rational_negative_piece a Q.toRepresentation
  rw [hq, hp] at hc
  linarith

omit [Fintype T] in
/-- The commutant acts on every space of fixed vectors. -/
lemma commutant_dvd (ρ : Representation ℚ T V) [ρ.IsIrreducible] (H : Subgroup T) :
    finrank ℚ (ρ.IntertwiningMap ρ) ∣ finrank ℚ V ∧
    finrank ℚ (ρ.IntertwiningMap ρ) ∣
      finrank ℚ (Representation.invariants (ρ.comp H.subtype : Representation ℚ H V)) := by
  classical
  let D := Module.End ℚ[T] ρ.asModule
  let U : Submodule D ρ.asModule :=
    { carrier := {x | ∀ g : H, MonoidAlgebra.of ℚ T g.val • x = x}
      zero_mem' := fun _ => smul_zero _
      add_mem' := fun {x y} hx hy g => by rw [smul_add, hx g, hy g]
      smul_mem' := by
        intro f x hx g
        change MonoidAlgebra.of ℚ T g.val • f x = f x
        rw [← map_smul, hx g] }
  rw [(Representation.IntertwiningMap.equivAlgEnd ρ).toLinearEquiv.finrank_eq]
  refine ⟨?_, ?_⟩
  · rw [← ρ.asModuleEquiv.finrank_eq]
    exact Module.finrank_dvd_finrank_right ℚ D ρ.asModule
  · let σ : Representation ℚ H V := ρ.comp H.subtype
    let e : U ≃ₗ[ℚ] σ.invariants :=
      { toFun := fun x => ⟨ρ.asModuleEquiv x.val, fun g => by
          apply ρ.asModuleEquiv.symm.injective
          change ρ.asModuleEquiv.symm (ρ g.val (ρ.asModuleEquiv x.val)) = _
          rw [ρ.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply]
          exact x.2 g⟩
        invFun := fun x => ⟨ρ.asModuleEquiv.symm x.val, fun g => by
          rw [← ρ.asModuleEquiv_symm_map_rho]
          exact congrArg ρ.asModuleEquiv.symm (x.2 g)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← e.finrank_eq]
    let _ : Module.Free D U := Module.Free.of_divisionRing D U
    exact Module.finrank_dvd_finrank_right ℚ D U

lemma rational_gram {ι : Type} [Fintype ι] [DecidableEq ι] (M : T →* Matrix ι ι ℚ) :
    ∃ B : Matrix ι ι ℚ, B.PosDef ∧ (∀ x, M x⁻¹ = B⁻¹ * (M x)ᴴ * B) ∧
      B = ∑ x, (M x)ᴴ * M x := by
  let B : Matrix ι ι ℚ := ∑ x, (M x)ᴴ * M x
  have hb : B.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro x _
    apply Matrix.PosDef.conjTranspose_mul_self
    rw [Matrix.mulVec_injective_iff_isUnit]
    exact (Group.isUnit x).map M
  refine ⟨B, hb, ?_, rfl⟩
  intro x
  have he : (M x)ᴴ * B = B * M x⁻¹ := by
    dsimp only [B]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y => ?_
    change (M x)ᴴ * ((M y)ᴴ * M y) = (M (y * x))ᴴ * M (y * x) * M x⁻¹
    rw [map_mul, Matrix.conjTranspose_mul, mul_assoc, mul_assoc, mul_assoc, ← map_mul M x,
      mul_inv_cancel, map_one, mul_one]
  let _ := hb.isUnit.invertible
  rw [mul_assoc, he, ← mul_assoc, Matrix.inv_mul_of_invertible, one_mul]

lemma rational_matrix_char {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : T →* Matrix ι ι ℚ) :
    (∀ x, (M x⁻¹).trace = (M x).trace) ∧
    ∀ S : Finset T, 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (M (x⁻¹ * y)).trace := by
  obtain ⟨B, hb, he, hs⟩ := rational_gram M
  let _ := hb.isUnit.invertible
  constructor
  · intro x
    rw [he, Matrix.trace_mul_cycle, Matrix.mul_inv_of_invertible, one_mul,
      Matrix.trace_conjTranspose, star_trivial]
  intro S
  let X := ∑ x ∈ S, M x
  have aux : (∑ x ∈ S, ∑ y ∈ S, (M (x⁻¹ * y)).trace) = (B⁻¹ * Xᴴ * B * X).trace := by
    dsimp only [X]
    simp only [Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum,
      map_mul, he]
    rw [Finset.sum_comm]
  rw [aux]
  have hsum : B⁻¹ * Xᴴ * B * X = ∑ g, B⁻¹ * (M g * X)ᴴ * (M g * X) := by
    conv => lhs; arg 1; arg 2; rw [hs]
    rw [Finset.mul_sum Finset.univ, Finset.sum_mul]
    simp only [Matrix.conjTranspose_mul, mul_assoc]
  rw [hsum, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro g _
  rw [Matrix.trace_mul_cycle]
  exact (hb.inv.posSemidef.mul_mul_conjTranspose_same _).trace_nonneg

lemma rational_character_properties (ρ : Representation ℚ T V) :
    (∀ x, ρ.character x⁻¹ = ρ.character x) ∧
      ∀ S : Finset T, 0 ≤ ∑ x ∈ S, ∑ y ∈ S, ρ.character (x⁻¹ * y) := by
  classical
  let b := Module.finBasis ℚ V
  let M := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  have hc : ∀ x, ρ.character x = (M x).trace := fun x =>
    LinearMap.trace_eq_matrix_trace ℚ b (ρ x)
  simp only [hc]
  exact rational_matrix_char M

omit [Fintype T] [FiniteDimensional ℚ V] in
lemma orbit_span (ρ : Representation ℚ T V) [ρ.IsIrreducible] (w : V) (hw : w ≠ 0) :
    Submodule.span ℚ (Set.range fun x => ρ x w) = ⊤ := by
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℚ (Set.range fun x => ρ x w)
      apply_mem_toSubmodule := by
        intro g v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨t, rfl⟩ := hx
          exact Submodule.subset_span ⟨g * t, by dsimp only; rw [map_mul]; rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx }
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · have hm : w ∈ W.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rw [h] at hm
    exact (hw hm).elim
  · exact congrArg Subrepresentation.toSubmodule h

omit [FiniteDimensional ℚ V] in
lemma moving_dimension (ρ : Representation ℚ T V) [ρ.IsIrreducible]
    (a : T) (ha : ρ a ≠ 1) :
    finrank ℚ V ≤ Nat.card T - 1 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, ρ a v ≠ v := by
    by_contra! h
    exact ha (LinearMap.ext h)
  let w := ρ a v - v
  let f : T → V := fun g => ρ g w
  have hsum : (∑ g, f g) = 0 := by
    have h : ∀ g, f g = ρ (g * a) v - ρ g v := by
      intro g
      dsimp only [f, w]
      rw [map_sub, map_mul]
      rfl
    simp only [h, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight a) (fun g => ρ g v))
  let F : {x : T // x ≠ 1} → V := fun x => f x
  let W := Submodule.span ℚ (Set.range F)
  have hm : ∀ g, g ≠ 1 → f g ∈ W := fun g hg => Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩
  have h1 : f 1 ∈ W := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : T))] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact W.neg_mem (W.sum_mem fun g hg => hm g (Finset.mem_erase.mp hg).1)
  have ht : W = ⊤ := by
    apply top_unique
    rw [← orbit_span ρ w (sub_ne_zero.mpr hv)]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    by_cases hg : g = 1
    · exact hg.symm ▸ h1
    · exact hm g hg
  simpa [Fintype.card_subtype_compl, Nat.card_eq_fintype_card] using
    (finrank_le_of_span_eq_top (v := F) ht)

lemma cyclotomic_trace (A : V →ₗ[ℚ] V) {p : ℕ} (hp : p.Prime)
    (he : A ^ p = 1) (hf : ∀ v, A v = v → v = 0)
    (hd : finrank ℚ V ≤ p - 1) [Nontrivial V] :
    LinearMap.trace ℚ V A = -1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hgeom : (∑ i ∈ Finset.range p, A ^ i) = 0 := by
    have h := mul_geom_sum A p
    rw [he, sub_self, sub_mul, one_mul, sub_eq_zero] at h
    apply LinearMap.ext
    intro v
    exact hf _ (congrArg (fun f : Module.End ℚ V => f v) h)
  have ha : Polynomial.aeval A (Polynomial.cyclotomic p ℚ) = 0 := by
    simp only [Polynomial.cyclotomic_prime, map_sum, map_pow, Polynomial.aeval_X, hgeom]
  have hm := Polynomial.cyclotomic.monic p ℚ
  have hmin := minpoly.eq_of_irreducible_of_monic
    (Polynomial.cyclotomic.irreducible_rat hp.pos) ha hm
  have hc : A.charpoly = Polynomial.cyclotomic p ℚ := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm (LinearMap.charpoly_monic _)
    · rw [hmin]
      exact LinearMap.minpoly_dvd_charpoly A
    · rwa [LinearMap.charpoly_natDegree, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  let b := Module.finBasis ℚ V
  rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix, hc, Polynomial.nextCoeff_of_natDegree_pos,
    Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  · rw [Polynomial.cyclotomic_prime, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_X_pow, show p - 1 - 1 < p by have := hp.two_le; omega]
  · rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
    exact Nat.sub_pos_of_lt hp.one_lt

lemma prime_character_irreducible (ρ : Representation ℚ T V) [ρ.IsIrreducible]
    (hp : (Nat.card T).Prime) :
    ∃ z : ℤ, ∀ a : T, a ≠ 1 → ρ.character a = z := by
  let _ : Fact (Nat.card T).Prime := ⟨hp⟩
  by_cases ht : ∀ a, ρ a = 1
  · refine ⟨finrank ℚ V, ?_⟩
    intro a _
    simp [Representation.character, ht, LinearMap.trace_one]
  have hv : Nontrivial V := by
    by_contra! h
    exact ht fun _ => Subsingleton.elim _ _
  refine ⟨-1, ?_⟩
  intro a ha
  have hg : ∀ x, x ∈ zpowers a := fun _ => mem_zpowers_of_prime_card rfl ha
  have hmove : ρ a ≠ 1 := by
    intro he
    apply ht
    intro b
    apply LinearMap.ext
    intro v
    have hv' := (ρ.mem_invariants_iff_of_forall_mem_zpowers a hg v).mpr
      (show ρ a v = v by rw [he]; rfl)
    exact hv' b
  rw [Int.cast_neg, Int.cast_one, Representation.character]
  apply cyclotomic_trace (ρ a) hp _ _ (moving_dimension ρ a hmove)
  · rw [← map_pow, pow_card_eq_one', map_one]
  · intro v hv
    by_contra hn
    have hf := (ρ.mem_invariants_iff_of_forall_mem_zpowers a hg v).mpr hv
    apply ht
    intro g
    apply LinearMap.ext
    intro u
    have hu : u ∈ Submodule.span ℚ (Set.range fun x => ρ x v) :=
      (orbit_span ρ v hn).symm ▸ Submodule.mem_top
    change ρ g u = u
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      change ρ g (ρ b v) = ρ b v
      rw [hf b, hf g]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, hx]

lemma prime_character (ρ : Representation ℚ T V) (hp : (Nat.card T).Prime) :
    ∃ z : ℤ, ∀ a : T, a ≠ 1 → ρ.character a = z := by
  induction hk : finrank ℚ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst n
    cases subsingleton_or_nontrivial V with
    | inl h =>
      refine ⟨0, fun a _ => ?_⟩
      have he : ρ a = 0 := Subsingleton.elim _ _
      simp [Representation.character, he]
    | inr hv =>
      by_cases hs : ρ.IsIrreducible
      · exact prime_character_irreducible ρ hp
      obtain ⟨P, Q, hP, hQ, he⟩ := rational_split ρ hv hs
      obtain ⟨u, hu⟩ := ih _ hP P.toRepresentation rfl
      obtain ⟨v, hv'⟩ := ih _ hQ Q.toRepresentation rfl
      exact ⟨u + v, fun a ha => by rw [he, hu a ha, hv' a ha, Int.cast_add]⟩

lemma rational_square_sum (ρ : Representation ℚ T V) :
    (∑ x, ρ.character x ^ 2) = (Nat.card T : ℚ) * finrank ℚ (ρ.IntertwiningMap ρ) := by
  have hn : (Nat.card T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero hn
  have h := (inv_mul_eq_iff_eq_mul₀ hn).mp (ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ)
  simpa only [(rational_character_properties ρ).1, ← sq] using h

omit [Fintype T] in
lemma restriction_constant (H : Subgroup T) [Fintype H] (f : T → ℚ) (z : ℚ)
    (hf : ∀ x ∈ H, x ≠ 1 → f x = z) :
    (∑ x : H, f x.val) = f 1 + ((Nat.card H : ℚ) - 1) * z := by
  classical
  have he : ∀ x : H, f x.val = (if x = 1 then f 1 - z else 0) + z := by
    intro x
    by_cases hx : x = 1
    · simp [hx]
    · simpa only [if_neg hx, zero_add] using hf x x.2 (fun h => hx (Subtype.ext h))
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

omit [Fintype T] in
lemma commutant_le (ρ : Representation ℚ T V) [ρ.IsIrreducible]
    (H : Subgroup T) [Fintype H] (hh : 1 < Nat.card H) (b : ℕ) (hb : 0 < b)
    (hf : ∀ x ∈ H, x ≠ 1 → ρ.character x = -(b : ℚ)) :
    finrank ℚ (ρ.IntertwiningMap ρ) ≤ (Nat.card H - 1) * b := by
  let σ : Representation ℚ H V := ρ.comp H.subtype
  have hn : (Nat.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero hn
  have he := (inv_mul_eq_iff_eq_mul₀ hn).mp σ.card_inv_mul_sum_char_eq_finrank
  change ∑ x : H, ρ.character x.val = _ at he
  rw [restriction_constant H _ _ hf, ρ.char_one] at he
  have he' : finrank ℚ V = Nat.card H * finrank ℚ σ.invariants + (Nat.card H - 1) * b := by
    suffices (finrank ℚ V : ℚ) = (Nat.card H : ℚ) * finrank ℚ σ.invariants +
        ((Nat.card H - 1 : ℕ) : ℚ) * b by exact_mod_cast this
    rw [Nat.cast_sub hh.le, Nat.cast_one]
    linarith
  obtain ⟨hd, hk⟩ := commutant_dvd ρ H
  change finrank ℚ (ρ.IntertwiningMap ρ) ∣ finrank ℚ σ.invariants at hk
  rw [he'] at hd
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hh) hb)
  simpa only [Nat.add_sub_cancel_left] using
    Nat.dvd_sub hd (dvd_mul_of_dvd_right hk (Nat.card H))

lemma square_sum_lower (ρ : Representation ℚ T V) (H : Subgroup T)
    [Fintype H] (b : ℕ) (hf : ∀ x ∈ H, x ≠ 1 → ρ.character x = -(b : ℚ)) :
    (finrank ℚ V : ℚ) ^ 2 + ((Nat.card H : ℚ) - 1) * (b : ℚ) ^ 2 ≤
      (Nat.card T : ℚ) * finrank ℚ (ρ.IntertwiningMap ρ) := by
  classical
  have hs : (∑ x : H, (ρ.character x.val) ^ 2) ≤ ∑ x, (ρ.character x) ^ 2 := by
    let e : H ↪ T := ⟨Subtype.val, Subtype.val_injective⟩
    have hu := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun x => (ρ.character x) ^ 2) (Finset.subset_univ (Finset.univ.map e))
      (fun x _ _ => sq_nonneg _)
    rw [Finset.sum_map] at hu
    exact hu
  have hu := restriction_constant H (fun x => ρ.character x ^ 2) ((b : ℚ) ^ 2)
    (fun x hx hx' => by rw [hf x hx hx', neg_sq])
  rw [ρ.char_one] at hu
  rw [hu, rational_square_sum] at hs
  exact hs

lemma constant_char_clique (ρ : Representation ℚ T V) (H : Subgroup T)
    (b : ℕ) (hf : ∀ x ∈ H, x ≠ 1 → ρ.character x = -(b : ℚ))
    (S : Finset T) (hne : S.Nonempty)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    ((S.card : ℚ) - 1) * b ≤ finrank ℚ V := by
  classical
  have he : ∀ x ∈ S, ∀ y ∈ S,
      ρ.character (x⁻¹ * y) = (if y = x then (finrank ℚ V : ℚ) + b else 0) - b := by
    intro x hx y hy
    by_cases h : y = x
    · simp [h]
    rw [if_neg h, zero_sub]
    obtain ⟨g, hg⟩ := hS x hx y hy
    rw [← ρ.char_conj (x⁻¹ * y) g]
    apply hf _ hg
    intro he
    have hi : x⁻¹ * y = 1 := (MulAut.conj g).injective
      (he.trans ((MulAut.conj g).map_one).symm)
    exact h (inv_mul_eq_one.mp hi).symm
  have hs : ∀ x ∈ S, (∑ y ∈ S, ρ.character (x⁻¹ * y)) =
      (finrank ℚ V : ℚ) + b - S.card * (b : ℚ) := by
    intro x hx
    rw [Finset.sum_congr rfl (he x hx)]
    simp [Finset.sum_sub_distrib, hx]
  have hp := (rational_character_properties ρ).2 S
  rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul] at hp
  have hn : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.mpr hne
  have ha := nonneg_of_mul_nonneg_right hp hn
  linarith

lemma constant_arithmetic {d b s t h r : ℚ}
    (hh : 1 ≤ h) (ht : 1 ≤ t) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hd : d ^ 2 + (h - 1) * b ^ 2 ≤ t * s)
    (hs : s ≤ (h - 1) * b) (hl : (r - 1) * b ≤ d) :
    r ^ 2 ≤ t * h := by
  have hb' : 0 < b := by linarith
  have hs' : s ≤ (h - 1) * b ^ 2 :=
    hs.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hl' : ((r - 1) * b) ^ 2 ≤ d ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hb'.le) hl 2
  have hx : (r - 1) ^ 2 ≤ (t - 1) * (h - 1) := by
    apply le_of_mul_le_mul_right _ (pow_pos hb' 2)
    nlinarith only [hl', hd, mul_le_mul_of_nonneg_left hs' (show 0 ≤ t by linarith)]
  have ha : 2 * r ≤ t + h := by
    by_contra! he
    nlinarith [sq_nonneg (t - h), mul_pos (sub_pos.mpr he) (show 0 < 2 * r + t + h - 4 by linarith)]
  nlinarith

theorem constant_character_bound (ρ : Representation ℚ T V) [ρ.IsIrreducible]
    (H : Subgroup T) (hh : 1 < Nat.card H) (b : ℕ) (hb : 0 < b)
    (hf : ∀ x ∈ H, x ≠ 1 → ρ.character x = -(b : ℚ))
    (S : Finset T) (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  classical
  obtain h | h := S.eq_empty_or_nonempty
  · simp [h]
  have hd := square_sum_lower ρ H b hf
  have hs := commutant_le ρ H hh b hb hf
  have hs' : (finrank ℚ (ρ.IntertwiningMap ρ) : ℚ) ≤ ((Nat.card H : ℚ) - 1) * b := by
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hh.le]
    exact_mod_cast hs
  have ht : 1 ≤ Nat.card T := Nat.card_pos
  have hcard := Finset.card_pos.mpr h
  have hle := constant_arithmetic (by exact_mod_cast hh.le) (by exact_mod_cast ht)
    (by exact_mod_cast hcard) (by exact_mod_cast hb) hd hs' (constant_char_clique ρ H b hf S h hS)
  exact_mod_cast hle

/-- A single conjugacy class of prime-order cyclic subgroups suffices.
No simplicity or normality assumption on the ambient group is needed. -/
theorem prime_fusion_bound (H : Subgroup T) (a : T) (ha : a ∈ H)
    (hp : (orderOf a).Prime) (hf : ∀ x ∈ H, ∃ g : T, g * x * g⁻¹ ∈ zpowers a)
    (S : Finset T) (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  classical
  have ha' : a ≠ 1 := by intro he; exact hp.ne_one (by rw [he, orderOf_one])
  have hh : 1 < Nat.card H := hp.one_lt.trans_le (by
    rw [← Nat.card_zpowers]
    exact Subgroup.card_le_of_le (zpowers_le.mpr ha))
  obtain ⟨W, _, _, _, ρ, _, hn⟩ := rational_negative a ha'
  let A := zpowers a
  let σ : Representation ℚ A W := ρ.comp A.subtype
  have hp' : (Nat.card A).Prime := by rwa [show Nat.card A = orderOf a from Nat.card_zpowers a]
  obtain ⟨z, hz⟩ := prime_character σ hp'
  have hchar : ∀ x ∈ H, x ≠ 1 → ρ.character x = (z : ℚ) := by
    intro x hx hx'
    obtain ⟨g, hg⟩ := hf x hx
    rw [← ρ.char_conj x g]
    refine hz ⟨_, hg⟩ fun he => hx' ?_
    apply (MulAut.conj g).injective
    exact (congrArg Subtype.val he).trans ((MulAut.conj g).map_one).symm
  rw [hchar a ha ha'] at hn
  have hz' : z < 0 := by exact_mod_cast hn
  refine constant_character_bound ρ H hh (-z).toNat (by omega) ?_ S hS
  intro x hx hx'
  rw [hchar x hx hx', ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -z),
    Int.cast_neg, neg_neg]

/-- In particular this includes every subgroup of prime order. -/
theorem prime_order_bound (H : Subgroup T) (hp : (Nat.card H).Prime)
    (S : Finset T) (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  let _ : Fact (Nat.card H).Prime := ⟨hp⟩
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  have hg : ∀ x, x ∈ zpowers a := fun _ => mem_zpowers_of_prime_card rfl ha
  have hp' : (orderOf a.val).Prime := by
    rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hg]
    exact hp
  refine prime_fusion_bound H a a.2 hp' ?_ S hS
  intro x hx
  obtain ⟨m, hm⟩ := hg ⟨x, hx⟩
  refine ⟨1, m, ?_⟩
  simpa using congrArg Subtype.val hm

end RationalCharacters

/-! ## Simple quotients separate a minimal normal subgroup

Work inside one ambient group M throughout the induction. A condition on
differences in a normal subgroup D restricts to the smaller normal subgroup
D ∩ ker f in each fiber. Conjugation is always by M, even inside a fiber.
-/

section Quotients

lemma minimal_normal_choice (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧
      ∀ K : Subgroup M, K.Characteristic → K ≠ ⊥ → K = ⊤ := by
  let s := {A : Subgroup G | A.Normal ∧ A ≠ ⊥}
  obtain ⟨M, ⟨hn, hb⟩, hm⟩ := Set.exists_min_image s (fun A => Nat.card A)
    (Set.toFinite _) ⟨⊤, inferInstance, top_ne_bot⟩
  refine ⟨M, hn, hb, ?_⟩
  intro K hK hne
  have hh : K.map M.subtype ∈ s :=
    ⟨inferInstance, fun h => hne ((K.map_eq_bot_iff_of_injective M.subtype_injective).mp h)⟩
  have hv := hm _ hh
  rw [card_subtype] at hv
  exact K.eq_top_of_le_card hv

lemma simple_quotient (M : Type) [Group M] [Finite M] [Nontrivial M] :
    ∃ K : Subgroup M, ∃ _ : K.Normal, IsSimpleGroup (M ⧸ K) := by
  let s := {A : Subgroup M | A.Normal ∧ A ≠ ⊤}
  obtain ⟨K, ⟨hn, ht⟩, hm⟩ := Set.exists_max_image s (fun A => Nat.card A)
    (Set.toFinite _) ⟨⊥, inferInstance, bot_ne_top⟩
  have hnt : Nontrivial (M ⧸ K) := QuotientGroup.nontrivial_iff.mpr ht
  refine ⟨K, hn, IsSimpleGroup.mk ?_⟩
  intro B hB
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  have hk : q.ker = K := QuotientGroup.ker_mk' K
  by_cases he : B.comap q = ⊤
  · right
    apply Subgroup.comap_injective hq
    rw [he, Subgroup.comap_top]
  left
  have hle : K ≤ B.comap q := by
    intro x hx
    rw [← hk] at hx
    exact show q x ∈ B by rw [MonoidHom.mem_ker.mp hx]; exact B.one_mem
  have hcard := hm (B.comap q) ⟨hB.comap q, he⟩
  apply Subgroup.comap_injective hq
  rw [MonoidHom.comap_bot, hk]
  exact (eq_of_le_of_card_ge hle hcard).symm

lemma simple_separation (M : Type) [Group M] [Finite M] [Nontrivial M]
    (hm : ∀ K : Subgroup M, K.Characteristic → K ≠ ⊥ → K = ⊤) :
    ∃ (T : Type) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
      ∀ x : M, x ≠ 1 → ∃ f : M →* T, Function.Surjective f ∧ f x ≠ 1 := by
  obtain ⟨K, hn, hs⟩ := simple_quotient M
  let q := QuotientGroup.mk' K
  let R := ⨅ e : MulAut M, K.comap e.toMonoidHom
  have hr : R.Characteristic := by
    apply characteristic_iff_le_comap.mpr
    intro a x hx
    exact Subgroup.mem_iInf.mpr fun b => Subgroup.mem_iInf.mp hx (a.trans b)
  have hbot : R = ⊥ := by
    by_contra h
    have htop : K = ⊤ := by
      apply top_unique
      intro x _
      have hx : x ∈ R := by rw [hm R hr h]; trivial
      exact Subgroup.mem_iInf.mp hx (MulEquiv.refl M)
    exact QuotientGroup.nontrivial_iff.mp hs.toNontrivial htop
  refine ⟨M ⧸ K, inferInstance, inferInstance, hs, ?_⟩
  intro x hx
  have he : ∃ e : MulAut M, e x ∉ K := by
    by_contra! h
    have hmem : x ∈ R := Subgroup.mem_iInf.mpr h
    exact hx (Subgroup.mem_bot.mp (hbot ▸ hmem))
  obtain ⟨e, he⟩ := he
  refine ⟨q.comp e.toMonoidHom, (QuotientGroup.mk'_surjective K).comp e.surjective, ?_⟩
  intro h
  apply he
  have hmem : e x ∈ q.ker := h
  rwa [show q.ker = K from QuotientGroup.ker_mk' K] at hmem

variable {M T : Type} [Group M] [Finite M] [Group T]

lemma select_quotient [IsSimpleGroup T] (sep : ∀ x : M, x ≠ 1 →
      ∃ f : M →* T, Function.Surjective f ∧ f x ≠ 1)
    (D : Subgroup M) (hn : D.Normal) (hb : D ≠ ⊥) :
    ∃ f : M →* T, D.map f = ⊤ ∧ Nat.card (D ⊓ f.ker : Subgroup M) < Nat.card D := by
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ D, x ≠ (1 : M) := by
    by_contra! h
    exact hb (D.eq_bot_iff_forall.mpr h)
  obtain ⟨f, hf, hne⟩ := sep x hx1
  refine ⟨f, (hn.map f hf).eq_bot_or_eq_top.resolve_left ?_, ?_⟩
  · intro he
    have hmem : f x ∈ D.map f := ⟨x, hx, rfl⟩
    rw [he, mem_bot] at hmem
    exact hne hmem
  · apply lt_of_not_ge
    intro h
    have he : D ⊓ f.ker = D := eq_of_le_of_card_ge inf_le_left h
    have hsub : D ≤ f.ker := inf_eq_left.mp he
    exact hne (hsub hx)

omit [Finite M] in
lemma quotient_fibers [DecidableEq T] (D H : Subgroup M) (f : M →* T)
    (hD : D.map f = ⊤) (S : Finset M)
    (him : (S.image f).card ^ 2 ≤ Nat.card T * Nat.card ((D ⊓ H).map f))
    (hfib : ∀ t : T, (S.filter fun x => f x = t).card ^ 2 ≤
      Nat.card (D ⊓ f.ker : Subgroup M) * Nat.card (D ⊓ f.ker ⊓ H : Subgroup M)) :
    S.card ^ 2 ≤ Nat.card D * Nat.card (D ⊓ H : Subgroup M) := by
  let b := Nat.card (D ⊓ f.ker : Subgroup M) * Nat.card (D ⊓ f.ker ⊓ H : Subgroup M)
  have hh := S.card_le_mul_card_image (f := f) (Nat.sqrt b) fun t _ =>
    Nat.le_sqrt'.mpr (hfib t)
  have hd := card_inf_ker_mul_map D f
  rw [hD, card_top] at hd
  have hh' := card_inf_ker_mul_map (D ⊓ H) f
  rw [inf_right_comm] at hh'
  apply (Nat.pow_le_pow_left hh 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul (Nat.sqrt_le' b) him).trans
  dsimp only [b]
  rw [mul_mul_mul_comm, hd, hh']

/-- No independent-factor hypothesis is needed. The maps may have overlapping kernels. -/
theorem subdirect_bound [IsSimpleGroup T] (sep : ∀ x : M, x ≠ 1 →
      ∃ f : M →* T, Function.Surjective f ∧ f x ≠ 1)
    (core : ∀ (A : Subgroup T) (F : Finset T),
      (∀ x ∈ F, ∀ y ∈ F, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ A) →
        F.card ^ 2 ≤ Nat.card T * Nat.card A)
    (H D : Subgroup M) (hn : D.Normal) (S : Finset M)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : M, g * (x⁻¹ * y) * g⁻¹ ∈ H)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x⁻¹ * y ∈ D) :
    S.card ^ 2 ≤ Nat.card D * Nat.card (D ⊓ H : Subgroup M) := by
  classical
  induction hk : Nat.card D using Nat.strong_induction_on generalizing D S with
  | h m ih =>
    subst m
    by_cases hb : D = ⊥
    · subst D
      have hone : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
        inv_mul_eq_one.mp (mem_bot.mp (hd x hx y hy))
      simpa [card_bot] using Nat.pow_le_pow_left hone 2
    obtain ⟨f, hf, hlt⟩ := select_quotient sep D hn hb
    apply quotient_fibers D H f hf S
    · apply core
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨g, hg⟩ := hS x hx y hy
      exact ⟨f g, _, ⟨hn.conj_mem _ (hd x hx y hy) g, hg⟩, by simp⟩
    · intro t
      apply ih _ hlt _ inferInstance _ _ _ rfl
      · intro x hx y hy
        exact hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      · intro x hx y hy
        obtain ⟨hx, hxt⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy, hyt⟩ := Finset.mem_filter.mp hy
        exact ⟨hd x hx y hy, MonoidHom.mem_ker.mpr (by simp [hxt, hyt])⟩

end Quotients

/-! ## Passage to the permutation action -/

section Actions

variable {n : ℕ} {G : Type} [Group G] [Finite G] [MulAction G (Fin n)]

lemma degree_card (ht : MulAction.IsPretransitive G (Fin n)) (x : Fin n) :
    Nat.card G = n * Nat.card (MulAction.stabilizer G x) := by
  classical
  let _ := Fintype.ofFinite G
  have ho : Nat.card (MulAction.orbit G x) = n := by
    rw [MulAction.orbit_eq_univ, Nat.card_eq_fintype_card]
    simp
  have he := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  simp only [← Nat.card_eq_fintype_card, ho] at he
  exact he.symm

lemma slice_intersection (M : Subgroup G) (ht : MulAction.IsPretransitive M (Fin n))
    (S : Finset G) (x : Fin n) (hS : ∀ a ∈ S, ∀ b ∈ S, ∃ y : Fin n, a • y = b • y)
    (hsmall : ∀ A : Finset M,
      (∀ a ∈ A, ∀ b ∈ A, ∃ g : M, g * (a⁻¹ * b) * g⁻¹ ∈ MulAction.stabilizer M x) →
        A.card ^ 2 ≤ Nat.card M * Nat.card (MulAction.stabilizer M x)) :
    S.card ≤ Nat.sqrt (Nat.card M * Nat.card (MulAction.stabilizer M x)) * M.index := by
  classical
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite (G ⧸ M)
  let q : G → G ⧸ M := QuotientGroup.mk
  rw [Subgroup.index, Nat.card_eq_fintype_card (α := G ⧸ M), ← Finset.card_univ]
  apply Finset.card_le_mul_card_image_of_maps_to
    (f := q) (s := S) (fun _ _ => Finset.mem_univ _) _
  intro t _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective t
  let A := Finset.univ.filter fun z : M => a * (z : G) ∈ S
  have hle : (S.filter fun z => q z = q a).card ≤ A.card := by
    let p : M → G := fun z => a * (z : G)
    apply le_trans _ (Finset.card_image_le (s := A) (f := p))
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hz, hq⟩ := Finset.mem_filter.mp hz
    let w : M := ⟨a⁻¹ * z, QuotientGroup.eq.mp hq.symm⟩
    have hp : a * (w : G) = z := mul_inv_cancel_left a z
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rwa [hp]⟩, hp⟩
  apply hle.trans
  apply Nat.le_sqrt'.mpr
  apply hsmall A
  intro u hu v hv
  obtain ⟨y, hy⟩ := hS _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2
  rw [mul_smul, mul_smul] at hy
  have hy' : u • y = v • y := MulAction.injective a hy
  obtain ⟨g, hg⟩ := ht.exists_smul_eq y x
  refine ⟨g, MulAction.mem_stabilizer_iff.mpr ?_⟩
  rw [← hg, mul_smul, inv_smul_smul, mul_smul, mul_smul, ← hy', inv_smul_smul]

lemma lift_bound (hn : 0 < n) (hg : MulAction.IsPretransitive G (Fin n))
    (M : Subgroup G) (ht : MulAction.IsPretransitive M (Fin n))
    (S : Finset G) (x : Fin n) (hS : ∀ a ∈ S, ∀ b ∈ S, ∃ y : Fin n, a • y = b • y)
    (hsmall : ∀ A : Finset M,
      (∀ a ∈ A, ∀ b ∈ A, ∃ g : M, g * (a⁻¹ * b) * g⁻¹ ∈ MulAction.stabilizer M x) →
        A.card ^ 2 ≤ Nat.card M * Nat.card (MulAction.stabilizer M x)) :
    S.card ^ 2 ≤ Nat.card G * Nat.card (MulAction.stabilizer G x) := by
  have hs := slice_intersection M ht S x hS hsmall
  have hi : Nat.card (MulAction.stabilizer M x) * M.index =
      Nat.card (MulAction.stabilizer G x) := by
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [← mul_assoc, ← degree_card ht x, M.card_mul_index, degree_card hg x]
  apply (Nat.pow_le_pow_left hs 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans
  rw [sq, mul_mul_mul_comm, M.card_mul_index, hi]

end Actions

theorem reduce_to_simple
    (core : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T]
      (A : Subgroup T) (F : Finset T),
      (∀ x ∈ F, ∀ y ∈ F, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ A) →
        F.card ^ 2 ≤ Nat.card T * Nat.card A)
    (n : ℕ) (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))) (hg : Quasiprimitive G)
    (S : Finset G) (x : Fin n) (hS : ∀ a ∈ S, ∀ b ∈ S, ∃ y : Fin n, a • y = b • y) :
    S.card ^ 2 ≤ Nat.card G * Nat.card (MulAction.stabilizer G x) := by
  cases subsingleton_or_nontrivial G with
  | inl h =>
    have h1 : S.card ≤ 1 := Finset.card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
    apply (Nat.pow_le_pow_left h1 2).trans
    rw [one_pow]
    exact Nat.mul_pos Nat.card_pos Nat.card_pos
  | inr h =>
    obtain ⟨M, hm, hb, hmin⟩ := minimal_normal_choice G
    have hnt := M.nontrivial_iff_ne_bot.mpr hb
    obtain ⟨T, _, _, _, sep⟩ := simple_separation M hmin
    apply lift_bound hn hg.1 M (hg.2 M hm hb) S x hS
    intro A hA
    simpa only [card_top, top_inf_eq] using
      subdirect_bound sep (core T) (MulAction.stabilizer M x) ⊤ inferInstance A hA
        (fun _ _ _ _ => Subgroup.mem_top _)

lemma pass_to_real {n : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    (hg : Quasiprimitive G) (S : Finset G) (x : Fin n)
    (h : S.card ^ 2 ≤ Nat.card G * Nat.card (MulAction.stabilizer G x)) :
    (S.card : ℝ) ≤ 1 * Nat.card (MulAction.stabilizer G x) * Real.sqrt n := by
  rw [degree_card hg.1 x] at h
  rw [one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq (Nat.card _ : ℝ), mul_comm _ (n : ℝ),
    ← mul_assoc]
  exact_mod_cast h

/-! ## Two class-function problems on nonabelian simple groups

The unknown k is an inversion-invariant real class function. Its convolution
matrix needs to be nonnegative only on functions constant on the same classes.
The split is by stabilizer order relative to the degree.
-/

/-- Stabilizers of order at most the degree. -/
def H1 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card H ^ 2 ≤ Nat.card T →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
        (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

/-- Stabilizers of order greater than the degree. -/
def H2 : Prop :=
  ∀ (T : Type) [Group T] [Fintype T] [IsSimpleGroup T],
    (∃ x y : T, x * y ≠ y * x) → ∀ H : Subgroup T, H ≠ ⊤ →
    (∃ h ∈ H, h⁻¹ ≠ h) →
    (∀ a ∈ H, (orderOf a).Prime → ∃ b ∈ H, ∀ g : T, g * b * g⁻¹ ∉ zpowers a) →
    Nat.card T < Nat.card H ^ 2 →
    ∃ k : T → ℝ, (∀ x y, k (x * y) = k (y * x)) ∧
      (∀ x, k x⁻¹ = k x) ∧
      (∀ a : T → ℝ, (∀ x y, a (x * y) = a (y * x)) →
        (∀ x, a x⁻¹ = a x) → 0 ≤ ∑ x, a x * ∑ y, k (x⁻¹ * y) * a y) ∧
      (∀ x ∈ H, x ≠ 1 → k x ≤ -1) ∧
      (k 1 + 1) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H

lemma normal_case {T : Type} [Group T] [Finite T] (H : Subgroup T) (hn : H.Normal)
    (S : Finset T) (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  classical
  let _ := Fintype.ofFinite T
  obtain h | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · simp [h]
  have hle : S.card ≤ Nat.card H := by
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    have hmem : ∀ y : S, x⁻¹ * y.val ∈ H := by
      intro y
      obtain ⟨g, hg⟩ := hS _ hx _ y.2
      simpa [mul_assoc] using hn.conj_mem _ hg g⁻¹
    exact Nat.card_le_card_of_injective (fun y : S => (⟨_, hmem y⟩ : H)) fun u v huv =>
      Subtype.ext (mul_left_cancel (congrArg (fun z : H => (z : T)) huv))
  rw [sq, Nat.card_eq_fintype_card (α := T)]
  exact Nat.mul_le_mul S.card_le_univ hle

theorem simple_bound (h1 : H1) (h2 : H2)
    (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (H : Subgroup T) (S : Finset T)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  classical
  by_cases hn : H.Normal
  · exact normal_case H hn S hS
  have hna : ∃ x y : T, x * y ≠ y * x := by
    by_contra! hc
    exact hn ⟨fun x hx g => by rwa [hc g x, mul_inv_cancel_right]⟩
  have ht : H ≠ ⊤ := fun e => hn (e.symm ▸ (inferInstance : (⊤ : Subgroup T).Normal))
  by_cases hi : ∃ h ∈ H, h⁻¹ ≠ h
  · let _ := Fintype.ofFinite T
    by_cases hp : ∃ a ∈ H, (orderOf a).Prime ∧ ∀ b ∈ H, ∃ g : T, g * b * g⁻¹ ∈ zpowers a
    · obtain ⟨a, ha, hp, hf⟩ := hp
      exact prime_fusion_bound H a ha hp hf S hS
    push Not at hp
    rcases le_or_gt (Nat.card H ^ 2) (Nat.card T) with h | h
    · obtain ⟨k, hc, hi, hp, ho, hd⟩ := h1 T hna H ht hi hp h
      exact class_test_bound H S hS k hc hi hp ho hd
    · obtain ⟨k, hc, hi, hp, ho, hd⟩ := h2 T hna H ht hi hp h
      exact class_test_bound H S hS k hc hi hp ho hd
  · push Not at hi
    apply le_trans _ (Nat.le_mul_of_pos_right (Nat.card T) Nat.card_pos)
    apply involution_bound hna
    intro x hx y hy
    obtain ⟨g, hg⟩ := hS _ hx _ hy
    apply (MulAut.conj g).injective
    rw [map_inv]
    exact hi _ hg

/-! ## Necessity of sharp bounds on simple groups

For the converse, take a regular wreath product and the subgroup with
all base coordinates in H. The cosets model the product action.
-/

section Wreath
open RegularWreathProduct

variable {T Q : Type} [Group T] [IsSimpleGroup T] [Group Q]

lemma central_trivial (hna : ∃ x y : T, x * y ≠ y * x)
    (x : T) (hx : ∀ y, x * y = y * x) : x = 1 := by
  have hc : center T = ⊥ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center T) inferInstance).resolve_right ?_
    intro he
    obtain ⟨a, b, hab⟩ := hna
    exact hab (mem_center_iff.mp (show b ∈ center T by rw [he]; trivial) a)
  have hm : x ∈ center T := mem_center_iff.mpr fun y => (hx y).symm
  rwa [hc, mem_bot] at hm

lemma wreath_centralizer (hna : ∃ x y : T, x * y ≠ y * x)
    (w : T ≀ᵣ Q) (hc : ∀ a : Q → T, w * ⟨a, 1⟩ = ⟨a, 1⟩ * w) : w = 1 := by
  classical
  have hl : ∀ i, w.left i = 1 := by
    intro i
    apply central_trivial hna
    intro y
    have he := congrArg (fun z : T ≀ᵣ Q => z.left i) (hc (fun _ => y))
    simpa using he
  have hr : w.right = 1 := by
    by_contra hh
    obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have he := congrArg (fun z : T ≀ᵣ Q => z.left 1)
      (hc (fun i => if i = 1 then a else 1))
    simp [hl, hh, Ne.symm ha] at he
  exact RegularWreathProduct.ext (funext hl) hr

lemma normal_meets_base (hna : ∃ x y : T, x * y ≠ y * x)
    (N : Subgroup (T ≀ᵣ Q)) (hn : N.Normal) (hne : N ≠ ⊥) :
    ∃ a : Q → T, (⟨a, 1⟩ : T ≀ᵣ Q) ∈ N ∧ a ≠ 1 := by
  by_contra! h
  apply hne
  apply N.eq_bot_iff_forall.mpr
  intro w hw
  apply wreath_centralizer hna w
  intro a
  let b : T ≀ᵣ Q := ⟨a, 1⟩
  let c := w * b * w⁻¹ * b⁻¹
  have hc : c ∈ N := by
    simpa [c, mul_assoc] using N.mul_mem hw (hn.conj_mem _ (N.inv_mem hw) b)
  have hr : c.right = 1 := by simp [c, b]
  have he : (⟨c.left, 1⟩ : T ≀ᵣ Q) = c := RegularWreathProduct.ext rfl hr.symm
  have hc' : c = 1 := RegularWreathProduct.ext (h c.left (he.symm ▸ hc)) hr
  exact mul_inv_eq_one.mp (show w * b * (b * w)⁻¹ = 1 by
    rw [mul_inv_rev, ← mul_assoc]; exact hc')

omit [Group Q] in
lemma axis_in_normal [DecidableEq Q] (hna : ∃ x y : T, x * y ≠ y * x)
    (K : Subgroup (Q → T)) (hn : K.Normal) (i : Q)
    (h : ∃ a ∈ K, a i ≠ 1) (x : T) :
    Pi.mulSingle i x ∈ K := by
  let j : T →* (Q → T) := MonoidHom.mulSingle (fun _ : Q => T) i
  have he : K.comap j = ⊤ := by
    apply (hn.comap j).eq_bot_or_eq_top.resolve_left
    intro hb
    obtain ⟨a, ha, hai⟩ := h
    apply hai
    apply central_trivial hna
    intro y
    let d := a i * y * (a i)⁻¹ * y⁻¹
    have hd : j d = a * j y * a⁻¹ * (j y)⁻¹ := by
      funext q
      by_cases hq : q = i
      · subst q
        simp [d, j]
      · simp [j, Pi.mulSingle_eq_of_ne hq]
    have hmem : d ∈ K.comap j := by
      change j d ∈ K
      rw [hd]
      simpa [mul_assoc] using K.mul_mem ha (hn.conj_mem _ (K.inv_mem ha) (j y))
    rw [hb, mem_bot] at hmem
    exact mul_inv_eq_one.mp (show a i * y * (y * a i)⁻¹ = 1 by
      rw [mul_inv_rev, ← mul_assoc]; exact hmem)
  exact show x ∈ K.comap j by rw [he]; trivial

theorem normal_contains_base [Finite Q] (hna : ∃ x y : T, x * y ≠ y * x)
    (N : Subgroup (T ≀ᵣ Q)) (hn : N.Normal) (hne : N ≠ ⊥) (a : Q → T) :
    (⟨a, 1⟩ : T ≀ᵣ Q) ∈ N := by
  classical
  let b : (Q → T) →* (T ≀ᵣ Q) :=
    { toFun := fun f => ⟨f, 1⟩
      map_one' := rfl
      map_mul' := by intro f g; ext <;> simp }
  obtain ⟨u, hu, hnu⟩ := normal_meets_base hna N hn hne
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 1 := by
    by_contra! hh
    exact hnu (funext hh)
  change a ∈ N.comap b
  apply Subgroup.pi_mem_of_mulSingle_mem a
  intro q
  apply axis_in_normal hna _ (hn.comap b)
  let t := q * i⁻¹
  let w : T ≀ᵣ Q := ⟨1, t⟩
  refine ⟨fun j => u (t⁻¹ * j), ?_, ?_⟩
  · have he : b (fun j => u (t⁻¹ * j)) = w * ⟨u, 1⟩ * w⁻¹ := by
      ext <;> simp [b, w]
    change b _ ∈ N
    rw [he]
    exact hn.conj_mem _ hu w
  · simpa [t, mul_assoc] using hi

end Wreath

section Cosets

variable {W : Type} [Group W] [Finite W]

lemma transitive_at {G X : Type} [Group G] [MulAction G X] (p : X)
    (h : ∀ y : X, ∃ a : G, a • p = y) : MulAction.IsPretransitive G X := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := h x
  obtain ⟨b, rfl⟩ := h y
  exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩

lemma coset_model (L : Subgroup W) (ht : L ≠ ⊤)
    (hn : ∀ N : Subgroup W, N.Normal → N ≠ ⊥ → ∀ w : W, ∃ a ∈ N, a⁻¹ * w ∈ L) :
    ∃ (G : Subgroup (Equiv.Perm (Fin L.index))) (f : W →* G) (p : Fin L.index),
      Quasiprimitive G ∧ Function.Bijective f ∧ (∀ w, f w • p = p ↔ w ∈ L) := by
  classical
  let e : (W ⧸ L) ≃ Fin L.index := Finite.equivFin (W ⧸ L)
  let φ := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom W (W ⧸ L))
  let G := φ.range
  let f : W →* G := φ.rangeRestrict
  let p := e (QuotientGroup.mk (1 : W))
  have hs : Function.Surjective f := φ.rangeRestrict_surjective
  have hgeom : ∀ w, f w • p = e (QuotientGroup.mk w) := by
    intro w
    change (e.permCongr (MulAction.toPerm w)) (e (QuotientGroup.mk (1 : W))) = _
    rw [Equiv.permCongr_apply, e.symm_apply_apply]
    change e (QuotientGroup.mk (w * 1)) = _
    rw [mul_one]
  have hfix : ∀ w, f w • p = p ↔ w ∈ L := by
    intro w
    rw [hgeom]
    change e (QuotientGroup.mk w) = e (QuotientGroup.mk (1 : W)) ↔ _
    rw [e.injective.eq_iff, QuotientGroup.eq]
    simp
  have reach : ∀ y : Fin L.index, ∃ w, f w • p = y := by
    intro y
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (e.symm y)
    exact ⟨w, by rw [hgeom, hw, e.apply_symm_apply]⟩
  have hi : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    by_contra hk
    apply ht
    apply top_unique
    intro w _
    obtain ⟨a, ha, h⟩ := hn f.ker inferInstance hk w
    apply (hfix w).mp
    have he := (hfix _).mpr h
    rwa [map_mul, map_inv, MonoidHom.mem_ker.mp ha, inv_one, one_mul] at he
  refine ⟨G, f, p, ⟨transitive_at p ?_, ?_⟩, ⟨hi, hs⟩, hfix⟩
  · intro y
    obtain ⟨w, hw⟩ := reach y
    exact ⟨f w, hw⟩
  intro N hN hb
  have hp : N.comap f ≠ ⊥ := by
    intro he
    apply hb
    apply N.eq_bot_iff_forall.mpr
    intro u hu
    obtain ⟨a, rfl⟩ := hs u
    have ha : a ∈ N.comap f := hu
    rw [he, mem_bot] at ha
    rw [ha, map_one]
  apply transitive_at p
  intro y
  obtain ⟨w, rfl⟩ := reach y
  obtain ⟨a, ha, h⟩ := hn (N.comap f) (hN.comap f) hp w
  have he := (hfix _).mpr h
  rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at he
  exact ⟨⟨f a, ha⟩, he.symm⟩

lemma realise_family (L : Subgroup W) (ht : L ≠ ⊤)
    (hn : ∀ N : Subgroup W, N.Normal → N ≠ ⊥ → ∀ w : W, ∃ a ∈ N, a⁻¹ * w ∈ L)
    (B : Finset W) (hb : ∀ x ∈ B, ∀ y ∈ B, ∃ g : W, g * (x⁻¹ * y) * g⁻¹ ∈ L) :
    ∃ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (A : Finset G) (p : Fin n),
      0 < n ∧ Quasiprimitive G ∧ A.card = B.card ∧ Nat.card G = Nat.card W ∧
      Nat.card (MulAction.stabilizer G p) = Nat.card L ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ z : Fin n, x • z = y • z := by
  classical
  obtain ⟨G, f, p, hq, hf, hfix⟩ := coset_model L ht hn
  have ho : Nat.card G = Nat.card W := (Nat.card_congr (Equiv.ofBijective f hf)).symm
  have hpos : 0 < L.index := Nat.card_pos (α := W ⧸ L)
  refine ⟨L.index, G, B.image f, p, hpos, hq, Finset.card_image_of_injective _ hf.1, ho, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hpos
    rw [← degree_card hq.1 p, ho, L.index_mul_card]
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨g, hg⟩ := hb a ha b hb'
  have he := (hfix _).mpr hg
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_smul, mul_smul, mul_smul,
    smul_eq_iff_eq_inv_smul, inv_smul_eq_iff] at he
  exact ⟨(f g)⁻¹ • p, he.symm⟩

end Cosets

section Amplification

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T]

lemma wreath_example (hna : ∃ x y : T, x * y ≠ y * x)
    (H : Subgroup T) (ht : H ≠ ⊤) (S : Finset T)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H)
    (Q : Type) [Group Q] [Finite Q] :
    ∃ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) (A : Finset G) (p : Fin n),
      0 < n ∧ Quasiprimitive G ∧ A.card = S.card ^ Nat.card Q ∧
      Nat.card G = Nat.card T ^ Nat.card Q * Nat.card Q ∧
      Nat.card (MulAction.stabilizer G p) = Nat.card H ^ Nat.card Q * Nat.card Q ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ z : Fin n, x • z = y • z := by
  classical
  let _ := Fintype.ofFinite Q
  let L : Subgroup (T ≀ᵣ Q) :=
    { carrier := {w | ∀ i, w.left i ∈ H}
      one_mem' := fun _ => H.one_mem
      mul_mem' := fun ha hb i => H.mul_mem (ha i) (hb _)
      inv_mem' := fun ha i => H.inv_mem (ha _) }
  have hp : L ≠ ⊤ := by
    intro he
    apply ht
    apply top_unique
    intro t _
    have hu : (⟨fun _ => t, 1⟩ : T ≀ᵣ Q) ∈ L := by rw [he]; trivial
    exact hu 1
  have hc : Nat.card L = Nat.card H ^ Nat.card Q * Nat.card Q := by
    let e : L ≃ ((Q → H) × Q) :=
      { toFun := fun w => (fun i => ⟨w.val.left i, w.property i⟩, w.val.right)
        invFun := fun a => ⟨⟨fun i => (a.1 i).val, a.2⟩, fun i => (a.1 i).property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun]
  have hn : ∀ N : Subgroup (T ≀ᵣ Q), N.Normal → N ≠ ⊥ →
      ∀ w : T ≀ᵣ Q, ∃ a ∈ N, a⁻¹ * w ∈ L := by
    intro N hN hne w
    refine ⟨⟨w.left, 1⟩, normal_contains_base hna N hN hne _, ?_⟩
    intro i
    simp
  let j : (Q → T) → T ≀ᵣ Q := fun a => ⟨a, 1⟩
  let P := Fintype.piFinset fun _ : Q => S
  let B := P.image j
  have hb : B.card = S.card ^ Nat.card Q := by
    have hj : Function.Injective j := fun _ _ h => congrArg RegularWreathProduct.left h
    rw [show B = P.image j from rfl, Finset.card_image_of_injective _ hj]
    simp [P, Fintype.card_piFinset, Nat.card_eq_fintype_card]
  have hi : ∀ x ∈ B, ∀ y ∈ B, ∃ g : T ≀ᵣ Q, g * (x⁻¹ * y) * g⁻¹ ∈ L := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    choose g hg using fun i : Q => hS (a i) (Fintype.mem_piFinset.mp ha i)
      (b i) (Fintype.mem_piFinset.mp hb i)
    refine ⟨j g, ?_⟩
    intro i
    simpa [j] using hg i
  simpa only [hb, hc, RegularWreathProduct.card] using realise_family L hp hn B hi

lemma absorb_quadratic (a b C : ℝ) (hb : 0 < b)
    (h : ∀ r : ℕ, 0 < r → a ^ r ≤ C ^ 2 * ((r : ℝ) ^ 2 * b ^ r)) :
    a ≤ b := by
  by_contra! he
  have ha := hb.trans he
  have hl := tendsto_pow_const_mul_const_pow_of_lt_one 2 (div_nonneg hb.le ha.le)
    ((div_lt_one ha).mpr he)
  have hs : Filter.Tendsto (fun r : ℕ => C ^ 2 * ((r : ℝ) ^ 2 * (b / a) ^ r))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hl.const_mul (C ^ 2)
  obtain ⟨r, hr, hlt⟩ := ((Filter.eventually_gt_atTop (0 : ℕ)).and
    (hs.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)))).exists
  change C ^ 2 * ((r : ℝ) ^ 2 * (b / a) ^ r) < 1 at hlt
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (pow_pos ha r)] at hlt
  exact (h r hr).not_gt hlt

/-- A uniform bound forces the sharp test on each individual nonabelian simple group. -/
theorem necessary_simple_bound (hroot : type_of% @OMA.S_arxiv_2403_17783.main)
    (hna : ∃ x y : T, x * y ≠ y * x) (H : Subgroup T) (ht : H ≠ ⊤) (S : Finset T)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) :
    S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  obtain ⟨C, hC⟩ := hroot
  suffices (S.card : ℝ) ^ 2 ≤ (Nat.card T : ℝ) * Nat.card H by exact_mod_cast this
  have hp0 : 0 < (Nat.card T : ℝ) * Nat.card H := by
    exact_mod_cast Nat.mul_pos (Nat.card_pos (α := T)) (Nat.card_pos (α := H))
  apply absorb_quadratic _ _ C hp0
  intro r hr
  have : NeZero r := ⟨hr.ne'⟩
  let Q := Multiplicative (ZMod r)
  have hq : Nat.card Q = r := Nat.card_zmod r
  obtain ⟨n, G, A, p, hn, hg, ha, ho, hp, hi⟩ := wreath_example hna H ht S hS Q
  have h := pow_le_pow_left₀ (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card) (hC n hn G hg A p hi) 2
  have hcard : (Nat.card G : ℝ) = n * (Nat.card (MulAction.stabilizer G p) : ℝ) := by
    exact_mod_cast degree_card hg.1 p
  have h' : (A.card : ℝ) ^ 2 ≤ C ^ 2 * ((Nat.card G : ℝ) * Nat.card (MulAction.stabilizer G p)) := by
    apply h.trans
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hcard]
    exact le_of_eq (by ring)
  rw [ha, ho, hp, hq] at h'
  push_cast at h'
  rw [← pow_mul, mul_comm r 2, pow_mul] at h'
  apply h'.trans
  rw [mul_pow (Nat.card T : ℝ)]
  exact le_of_eq (by ring)

end Amplification

/-- In particular, existence of any constant forces constant one. -/
theorem uniform_iff_sharp_simple :
    (type_of% @OMA.S_arxiv_2403_17783.main) ↔
    ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] (H : Subgroup T) (S : Finset T),
      (∀ x ∈ S, ∀ y ∈ S, ∃ g : T, g * (x⁻¹ * y) * g⁻¹ ∈ H) →
      S.card ^ 2 ≤ Nat.card T * Nat.card H := by
  constructor
  · intro hroot T _ _ _ H S hS
    by_cases hn : H.Normal
    · exact normal_case H hn S hS
    have hna : ∃ x y : T, x * y ≠ y * x := by
      by_contra! hc
      exact hn ⟨fun x hx g => by rwa [hc g x, mul_inv_cancel_right]⟩
    have ht : H ≠ ⊤ := fun e => hn (e.symm ▸ (inferInstance : (⊤ : Subgroup T).Normal))
    exact necessary_simple_bound hroot hna H ht S hS
  · intro core
    refine ⟨1, ?_⟩
    intro n hn G hg S x hS
    exact pass_to_real hg S x (reduce_to_simple core n hn G hg S x hS)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2403_17783.main := by
  intro h1 h2
  exact uniform_iff_sharp_simple.mpr (simple_bound h1 h2)

end OMA.R_arxiv_2403_17783_R3
