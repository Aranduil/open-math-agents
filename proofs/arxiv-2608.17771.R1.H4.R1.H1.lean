import OMAReductions.R_arxiv_2608_17771_R1_H4_R1
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.PiLex

namespace OMA.AffineHighRank

open MvPolynomial

/-- Separate one point from the other points by a product of linear factors. -/
theorem exists_interpolation_basis {K σ : Type*} [Field K] {t d : ℕ}
    (x : Fin t → σ → K) (hx : Function.Injective x) (ht : t ≤ d + 1) (i : Fin t) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ d ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  have sep (j : Fin t) (h : j ≠ i) : ∃ c : σ, x i c ≠ x j c := by
    by_contra! noSep
    exact h (hx (funext noSep)).symm
  choose coord hcoord using sep
  let F (j : Fin t) : MvPolynomial σ K := if h : j ≠ i
    then X (coord j h) - C (x j (coord j h)) else 1
  let s : Finset (Fin t) := Finset.univ.erase i
  let p := ∏ j ∈ s, F j
  have deg : p.totalDegree ≤ d := by
    calc
      p.totalDegree ≤ ∑ j ∈ s, (F j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j ∈ s, (1 : ℕ) := Finset.sum_le_sum fun j hj => by
        have hji := (Finset.mem_erase.mp hj).1
        dsimp only [F]
        rw [dif_pos hji]
        exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
      _ = t - 1 := by simp [s, Finset.card_erase_of_mem]
      _ ≤ d := by omega
  have notzero : eval (x i) p ≠ 0 := by
    change eval (x i) (∏ j ∈ s, F j) ≠ 0
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simpa [F, hji, eval_sub, eval_X, eval_C] using sub_ne_zero.mpr (hcoord j hji)
  refine ⟨C (eval (x i) p)⁻¹ * p, ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using deg)
  · intro j
    by_cases hji : j = i
    · subst j
      simp [eval_mul, eval_C, notzero]
    · have hzero : eval (x j) p = 0 := by
        change eval (x j) (∏ j ∈ s, F j) = 0
        rw [eval_prod]
        refine Finset.prod_eq_zero (i := j) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) ?_
        simp [F, hji, eval_sub, eval_X, eval_C]
      simp [eval_mul, eval_C, hji, hzero]

/-- Evaluation at a list of points, restricted to total degree at most `d`. -/
noncomputable def pointEvaluation {K σ : Type*} [Field K] {t : ℕ} (d : ℕ) (x : Fin t → σ → K) :
    MvPolynomial.restrictTotalDegree σ K d →ₗ[K] (Fin t → K) :=
  LinearMap.pi fun i => (MvPolynomial.aeval (x i)).toLinearMap.comp
    (MvPolynomial.restrictTotalDegree σ K d).subtype

/-- Evaluating at at most `d+1` distinct points is surjective in degree `d`. -/
theorem pointEvaluation_surjective {K σ : Type*} [Field K] {t d : ℕ}
    (x : Fin t → σ → K) (hx : Function.Injective x) (ht : t ≤ d + 1) :
    Function.Surjective (pointEvaluation d x) := by
  classical
  choose p hp hval using exists_interpolation_basis x hx ht
  intro y
  let f : MvPolynomial σ K := ∑ i, C (y i) * p i
  have hf : f.totalDegree ≤ d := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hp i)
  refine ⟨⟨f, (mem_restrictTotalDegree _ _ _).2 hf⟩, ?_⟩
  funext j
  change aeval (x j) f = y j
  rw [MvPolynomial.aeval_eq_eval]
  simp [f, eval_mul, eval_C, hval, mul_ite]

theorem finrank_ker_pointEvaluation {K σ : Type*} [Field K] [Finite σ] {t d : ℕ}
    (x : Fin t → σ → K) (hx : Function.Injective x) (ht : t ≤ d + 1) :
    t + Module.finrank K (pointEvaluation d x).ker =
      Module.finrank K (MvPolynomial.restrictTotalDegree σ K d) := by
  have h := (pointEvaluation d x).finrank_range_add_finrank_ker
  have hrange : (pointEvaluation d x).range = ⊤ :=
    LinearMap.range_eq_top.mpr (pointEvaluation_surjective x hx ht)
  rw [hrange, finrank_top] at h
  simpa [Module.finrank_pi] using h

/-- Independent polynomials vanishing at `t ≤ d+1` distinct points use at most
the dimension of the kernel of evaluation at those points. -/
theorem points_add_rank_le {K σ : Type*} [Field K] [Finite σ] {t d r : ℕ}
    (x : Fin t → σ → K) (hx : Function.Injective x) (ht : t ≤ d + 1)
    (f : Fin r → MvPolynomial σ K) (hf : LinearIndependent K f)
    (hdeg : ∀ i, (f i).totalDegree ≤ d) (hz : ∀ j i, eval (x j) (f i) = 0) :
    t + r ≤ Module.finrank K (MvPolynomial.restrictTotalDegree σ K d) := by
  let V := MvPolynomial.restrictTotalDegree σ K d
  let e := pointEvaluation d x
  let F (i : Fin r) : e.ker :=
    ⟨⟨f i, (mem_restrictTotalDegree _ _ _).2 (hdeg i)⟩, by
      apply LinearMap.mem_ker.mpr
      funext j
      exact hz j i⟩
  have hF : LinearIndependent K F :=
    LinearIndependent.of_comp (V.subtype.comp e.ker.subtype) hf
  have rank := hF.fintype_card_le_finrank
  rw [Fintype.card_fin] at rank
  rw [← finrank_ker_pointEvaluation x hx ht]
  exact Nat.add_le_add_left rank t

/-- High-rank families have no more common zeros than the dimension deficit. -/
theorem card_common_zeros_le_deficit {K σ : Type*} [Field K] [Finite σ] {d r : ℕ}
    (f : Fin r → MvPolynomial σ K) (hf : LinearIndependent K f)
    (hdeg : ∀ i, (f i).totalDegree ≤ d)
    (s : Finset (σ → K)) (hz : ∀ x ∈ s, ∀ i, eval x (f i) = 0)
    (hlo : r ≤ Module.finrank K (MvPolynomial.restrictTotalDegree σ K d))
    (hhi : Module.finrank K (MvPolynomial.restrictTotalDegree σ K d) ≤ r + d) :
    s.card ≤ Module.finrank K (MvPolynomial.restrictTotalDegree σ K d) - r := by
  classical
  let N := Module.finrank K (MvPolynomial.restrictTotalDegree σ K d)
  by_contra! hcard
  have hs : N - r + 1 ≤ s.card := by omega
  let x (j : Fin (N - r + 1)) : σ → K := (s.equivFin.symm (Fin.castLE hs j)).val
  have hx : Function.Injective x :=
    Subtype.val_injective.comp (s.equivFin.symm.injective.comp (Fin.castLE_injective hs))
  have hdim := points_add_rank_le x hx (by omega) f hf hdeg
    (fun j i => hz _ (s.equivFin.symm (Fin.castLE hs j)).property i)
  omega

end OMA.AffineHighRank

namespace OMA.AffineHighRank

open OMA.S_arxiv_2608_17771

private abbrev Full (m d : ℕ) := {u : Fin m → ℕ // (∑ i, u i) ≤ d}

private def fill (m d : ℕ) :
    Full m d ≃ {u : Option (Fin m) → ℕ // (∑ i, u i) = d} where
  toFun a := ⟨fun i => i.elim (d - ∑ j, a.val j) a.val, by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel a.property⟩
  invFun a := ⟨fun i => a.val (some i), by
    have h := a.property
    rw [Fintype.sum_option] at h
    change (∑ i, a.val (some i)) ≤ d
    omega⟩
  left_inv a := by rfl
  right_inv a := by
    apply Subtype.ext
    funext j
    cases j with
    | none =>
      have h := a.property
      rw [Fintype.sum_option] at h
      change d - (∑ i, a.val (some i)) = a.val none
      omega
    | some j => rfl

private theorem full_card (m d : ℕ) : Nat.card (Full m d) = Nat.choose (m+d) d := by
  classical
  rw [Nat.card_congr (fill m d),
    Nat.card_congr (Sym.equivNatSumOfFintype (Option (Fin m)) d).symm,
    Sym.natCard_sym_eq_choose]
  simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

theorem dimension (K : Type) [Field K] (m d : ℕ) :
    Module.finrank K (MvPolynomial.restrictTotalDegree (Fin m) K d) =
      Nat.choose (m+d) d := by
  classical
  let s : Set (Fin m →₀ ℕ) := {a | (a.sum fun _ x => x) ≤ d}
  let e : s ≃ Full m d :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by
      intro a
      simp [s, Finsupp.sum_fintype])
  letI : Fintype s := Fintype.ofEquiv (Sym (Option (Fin m)) d)
    (((Sym.equivNatSumOfFintype (Option (Fin m)) d).trans (fill m d).symm).trans e.symm)
  change Module.finrank K (MvPolynomial.restrictSupport K s) = _
  rw [Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport K s),
    ← Nat.card_eq_fintype_card, Nat.card_congr e, full_card]

private noncomputable def fullBox (m d : ℕ) : Finset (Exponents m d) := by
  classical
  exact Finset.univ.filter fun a => (∑ i : Fin m, (a i).val) ≤ d

private theorem fullBox_card (m d : ℕ) :
    (fullBox m d).card = Nat.choose (m+d) d := by
  classical
  have fits (a : Full m d) (i : Fin m) : a.val i < d+1 :=
    Nat.lt_succ_of_le ((Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j))
      (Finset.mem_univ i)).trans a.property)
  let e : Full m d ≃ (fullBox m d) := {
    toFun := fun a => ⟨fun i => ⟨a.val i, fits a i⟩, by simpa [fullBox] using a.property⟩
    invFun := fun a => ⟨fun i => (a.val i).val, by
      simpa only [fullBox, Finset.mem_filter, Finset.mem_univ, true_and] using a.property⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro a
      apply Subtype.ext
      funext i
      exact Fin.ext rfl }
  rw [← full_card, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private def pureExp {m : ℕ} (d : ℕ) (i : Fin m) : Exponents m d :=
  fun j => if i = j then ⟨d, Nat.lt_succ_self _⟩ else 0

private lemma pureExp_val {m d : ℕ} (i j : Fin m) :
    ((pureExp d i) j).val = if i = j then d else 0 := by
  by_cases h : i = j <;> simp [pureExp, h]

theorem exponentBox_card {m d k : ℕ} (hd : 0 < d) :
    (exponentBox m d k).card = Nat.choose (m+d) d - (m-k) := by
  classical
  let cutoff : Finset (Fin m) := Finset.univ.filter fun i => i.val < m-k
  let bad := cutoff.image (pureExp d)
  have hsum (i : Fin m) : (∑ j : Fin m, ((pureExp d i) j).val) = d := by
    simp [pureExp_val]
  have hpure : Function.Injective (pureExp (m := m) d) := by
    intro i j h
    have hi := congrArg (fun a : Exponents m d => (a i).val) h
    by_contra hij
    simp [pureExp_val, Ne.symm hij, hd.ne'] at hi
  have hsub : bad ⊆ fullBox m d := by
    rintro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    simp [fullBox, hsum]
  have hc : cutoff.card = m-k := by
    let e : Fin (m-k) ↪ Fin m :=
      ⟨fun i => ⟨i.val, i.isLt.trans_le (Nat.sub_le m k)⟩,
        fun _ _ h => Fin.ext (congrArg (fun j : Fin m => j.val) h)⟩
    have he : (Finset.univ : Finset (Fin (m-k))).map e = cutoff := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and, cutoff, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩
        exact j.isLt
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    rw [← he, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hx : exponentBox m d k = fullBox m d \ bad := by
    ext a
    simp only [exponentBox, fullBox, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨ha, he⟩
      refine ⟨ha, ?_⟩
      rintro hab
      rcases Finset.mem_image.mp hab with ⟨i, hi, rfl⟩
      have hi' : i.val < m-k := by simpa [cutoff] using hi
      simpa [pureExp_val] using he i hi'
    · rintro ⟨ha, he⟩
      refine ⟨ha, fun i hi => ?_⟩
      by_contra! hgi
      have hva : (a i).val = d := by have := (a i).isLt; omega
      have heq : pureExp d i = a := by
        funext j
        apply Fin.ext
        by_cases hij : i = j
        · subst j
          simpa [pureExp_val] using hva.symm
        · have hb := Finset.sum_le_sum_of_subset_of_nonneg
            (s := ({i,j} : Finset (Fin m))) (t := Finset.univ)
            (Finset.subset_univ _) (fun l _ _ => Nat.zero_le (a l).val)
          rw [Finset.sum_pair hij, hva] at hb
          simp only [pureExp_val, if_neg hij]
          omega
      exact he (Finset.mem_image.mpr ⟨i, by simpa [cutoff] using hi, heq⟩)
  rw [hx, Finset.card_sdiff_of_subset hsub, fullBox_card, Finset.card_image_of_injective _ hpure, hc]

end OMA.AffineHighRank

namespace OMA.AffineHighRank

open OMA.S_arxiv_2608_17771

private def place (m k d q j : ℕ) : ℕ :=
  d ^ (m - k - j) * q ^ (m - max (m - k) j)

private def radix (m k d q j : ℕ) : ℕ :=
  if j < m - k then d else q

private lemma place_succ (m k d q j : ℕ) (hj : j < m) :
    place m k d q j = radix m k d q j * place m k d q (j + 1) := by
  by_cases h : j < m - k
  · rw [radix, if_pos h, place, place,
      max_eq_left (by omega : j ≤ m - k),
      max_eq_left (by omega : j + 1 ≤ m - k),
      show m-k-j = (m-k-(j+1))+1 by omega, pow_succ']
    exact Nat.mul_assoc ..
  · rw [radix, if_neg h, place, place,
      max_eq_right (by omega : m-k ≤ j),
      max_eq_right (by omega : m-k ≤ j+1),
      show m-k-j=0 by omega, show m-k-(j+1)=0 by omega,
      show m-j = (m-(j+1))+1 by omega, pow_succ']
    simp

private def tail {m : ℕ} (a : Fin m → ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ.filter fun i : Fin m => j ≤ i.val), a i * w (i.val + 1)

private lemma tail_succ {m : ℕ} (a : Fin m → ℕ) (w : ℕ → ℕ) (j : ℕ) (hj : j < m) :
    tail a w j = a ⟨j, hj⟩ * w (j+1) + tail a w (j+1) := by
  unfold tail
  have hset : Finset.univ.filter (fun i : Fin m => j ≤ i.val) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin m => j+1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma tail_lt {m : ℕ} (a : Fin m → ℕ) (w r : ℕ → ℕ)
    (hm : 0 < w m) (hw : ∀ j < m, w j = r j * w (j+1))
    (ha : ∀ i : Fin m, a i < r i.val) (j : ℕ) (hj : j ≤ m) :
    tail a w j < w j := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have h : Finset.univ.filter (fun i : Fin m => m ≤ i.val) = ∅ := by
      ext i
      simp [show ¬m ≤ i.val from Nat.not_le_of_lt i.isLt]
    simpa [tail, h] using hm
  | of_succ j hj ih =>
    rw [tail_succ a w j hj, hw j hj]
    have h' : a ⟨j, hj⟩ + 1 ≤ r j := ha ⟨j, hj⟩
    have hi := Nat.mul_le_mul_right (w (j+1)) h'
    rw [Nat.add_mul, one_mul] at hi
    omega

private lemma tail_order_at_zero {m : ℕ} (a b : Fin m → ℕ) (w : ℕ → ℕ)
    (j : Fin m) (hs : ∀ i < j, a i = b i) (h : tail a w j < tail b w j) :
    tail a w 0 < tail b w 0 := by
  suffices hh : ∀ l ≤ j.val, tail a w l < tail b w l by exact hh 0 (Nat.zero_le _)
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self => exact h
  | of_succ i hi ih =>
    have him : i < m := hi.trans j.isLt
    rw [tail_succ a w i him, tail_succ b w i him, hs ⟨i, him⟩ hi]
    omega

private lemma digits_fit {m d k q : ℕ} (hq : d < q) {a : Exponents m d}
    (ha : a ∈ exponentBox m d k) (i : Fin m) :
    (a i).val < radix m k d q i := by
  have h : ∀ j : Fin m, j.val < m - k → (a j).val < d := by
    classical
    simp only [exponentBox, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha.2
  by_cases hi : i.val < m-k
  · simpa [radix, hi] using h i hi
  · simp only [radix, if_neg hi]
    exact lt_of_le_of_lt (by omega : (a i).val ≤ d) hq

private lemma mixed_as_tail {m d k q : ℕ} (hkm : k ≤ m) (a : Exponents m d) :
    mixedRadixValue k q a = tail (fun i => (a i).val) (place m k d q) 0 := by
  unfold mixedRadixValue tail
  simp only [Nat.zero_le, Finset.filter_true]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  by_cases hi : i.val + 1 < m-k
  · simp [if_pos hi, place, max_eq_left hi.le,
      show m - (m-k) = k by omega]
  · simp [if_neg hi, place, show m-k-(i.val+1)=0 by omega,
      max_eq_right (by omega : m-k ≤ i.val+1)]

theorem mixed_strict {m d k q : ℕ} (hkm : k ≤ m) (hq : d < q)
    {a b : Exponents m d} (ha : a ∈ exponentBox m d k) (h : lexGreater b a) :
    mixedRadixValue k q a < mixedRadixValue k q b := by
  obtain ⟨j, hp, hj⟩ := h
  rw [mixed_as_tail hkm a, mixed_as_tail hkm b]
  apply tail_order_at_zero _ _ _ j (fun i hi => congrArg Fin.val (hp i hi).symm)
  rw [tail_succ _ _ _ j.isLt, tail_succ (fun i => (b i).val) _ _ j.isLt]
  change (a j).val * place m k d q (j.val+1) + _ <
    (b j).val * place m k d q (j.val+1) + _
  have hw : 0 < place m k d q m := by simp [place]
  have hs := tail_lt (fun i => (a i).val) _ _ hw (place_succ m k d q) (digits_fit hq ha)
    (j.val+1) (by omega)
  have hj' : (a j).val + 1 ≤ (b j).val := hj
  have hmul := Nat.mul_le_mul_right (place m k d q (j.val+1)) hj'
  rw [Nat.add_mul, one_mul] at hmul
  omega

end OMA.AffineHighRank

namespace OMA.AffineHighRank

open OMA.S_arxiv_2608_17771

private theorem lexGreater_iff_toLex_lt {m d : ℕ} (a b : Exponents m d) :
    lexGreater b a ↔ @LT.lt _ (inferInstance : PartialOrder (Lex (Exponents m d))).toLT
      (toLex a) (toLex b) := by
  change (∃ j, (∀ i < j, b i = a i) ∧ a j < b j) ↔
    (∃ j, (∀ i < j, a i = b i) ∧ a j < b j)
  constructor <;> rintro ⟨j, h, hj⟩ <;> exact ⟨j, fun i hi => (h i hi).symm, hj⟩

/-- A nonnegative integer encoding strictly preserving lexicographic order is
at least the ascending rank of the encoded exponent vector. -/
theorem deficit_le_predictedMaximum_of_mixed {m d k r q : ℕ}
    (hkr : m - k < r) (hr : r ≤ Nat.choose (m + d) d)
    (hcard : (exponentBox m d k).card = Nat.choose (m + d) d - (m - k))
    (hmixed : ∀ {a b : Exponents m d}, a ∈ exponentBox m d k → lexGreater b a →
      mixedRadixValue k q a < mixedRadixValue k q b) :
    Nat.choose (m+d) d - r ≤ predictedMaximum d m k r q := by
  classical
  let A := exponentBox m d k
  let L : Finset (Lex (Exponents m d)) := A.map (toLex : Exponents m d ≃ _).toEmbedding
  let N := Nat.choose (m+d) d
  have hl : L.card = N - (m-k) := by simpa [L, A, N] using hcard
  let i : Fin (N - (m-k)) := ⟨N-r, by omega⟩
  let e := L.orderEmbOfFin hl
  let a := ofLex (e i)
  have memA (j) : ofLex (e j) ∈ A := by
    have h := L.orderEmbOfFin_mem hl j
    simpa [L, e] using h
  have onto (b : Exponents m d) (hb : b ∈ A) : ∃ j, e j = toLex b := by
    have h : toLex b ∈ (L : Set _) := by simpa [L] using hb
    have hrange := L.range_orderEmbOfFin hl
    rw [← hrange] at h
    exact h
  have hcount : (A.filter (fun b => lexGreater b a)).card = (Finset.Ioi i).card := by
    symm
    refine Finset.card_bij (fun j _ => ofLex (e j)) ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_filter.mpr ⟨memA j, (lexGreater_iff_toLex_lt a _).2 ?_⟩
      simpa only [a, toLex_ofLex] using e.strictMono (Finset.mem_Ioi.mp hj)
    · intro j₁ _ j₂ _ heq
      exact e.injective (ofLex.injective heq)
    · intro b hb
      obtain ⟨hbA, hgt⟩ := Finset.mem_filter.mp hb
      obtain ⟨j, hj⟩ := onto b hbA
      have hlt : i < j := by
        apply e.lt_iff_lt.mp
        rw [hj]
        simpa only [a, toLex_ofLex] using (lexGreater_iff_toLex_lt a b).1 hgt
      exact ⟨j, Finset.mem_Ioi.mpr hlt, by simp [hj]⟩
  have order : StrictMono (fun j => mixedRadixValue k q (ofLex (e j))) := by
    intro u v huv
    apply hmixed (memA u) ((lexGreater_iff_toLex_lt _ _).2 ?_)
    simpa only [toLex_ofLex] using e.strictMono huv
  let below (j : Fin i.val) : Fin (mixedRadixValue k q a) :=
    ⟨mixedRadixValue k q (ofLex (e (Fin.castLE i.isLt.le j))),
      order (show Fin.castLE i.isLt.le j < i from j.isLt)⟩
  have hbelow : Function.Injective below := by
    intro j l heq
    exact Fin.castLE_injective _ (order.injective (congrArg Fin.val heq))
  have hweight : N-r ≤ mixedRadixValue k q a := by
    simpa [i] using Fintype.card_le_of_injective below hbelow
  have hrank : (A.filter fun b => lexGreater b a).card + 1 = r - (m-k) := by
    rw [hcount, Fin.card_Ioi]
    change (N - (m-k)) - 1 - (N-r) + 1 = r - (m-k)
    omega
  have hmem : a ∈ A.filter (fun a => (A.filter fun b => lexGreater b a).card + 1 = r - (m-k)) :=
    Finset.mem_filter.mpr ⟨memA i, hrank⟩
  simp only [predictedMaximum, if_neg (ne_of_gt hkr)]
  exact hweight.trans (Finset.single_le_sum (fun b _ => Nat.zero_le (mixedRadixValue k q b)) hmem)

end OMA.AffineHighRank

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1_H4_R1.H1 := by
  classical
  intro K _ _ d m k r hd hkm hkr hr hq hr' f hf
  let zeros := (Finset.univ : Finset (Fin m → K)).filter
    (fun x => ∀ i, MvPolynomial.eval x (f i) = 0)
  have hz : ∀ x ∈ zeros, ∀ i, MvPolynomial.eval x (f i) = 0 := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hdim := OMA.AffineHighRank.dimension K m d
  have hlo : r ≤ Module.finrank K (MvPolynomial.restrictTotalDegree (Fin m) K d) := by
    simpa only [hdim] using hr
  have hhi : Module.finrank K (MvPolynomial.restrictTotalDegree (Fin m) K d) ≤ r+d := by
    simpa only [hdim] using hr'
  have hc := OMA.AffineHighRank.card_common_zeros_le_deficit f hf.1 hf.2.1 zeros hz hlo hhi
  rw [hdim] at hc
  have hp := OMA.AffineHighRank.deficit_le_predictedMaximum_of_mixed
    (q := Fintype.card K) hkr hr
    (OMA.AffineHighRank.exponentBox_card (by omega : 0 < d))
    (OMA.AffineHighRank.mixed_strict (by omega : k ≤ m) (by omega : d < Fintype.card K))
  exact hc.trans hp
