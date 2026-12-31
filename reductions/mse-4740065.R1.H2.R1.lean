import OMAReductions.R_mse_4740065_R1
import Mathlib

/-!
# Recovering a 99-graph from a small Gram determinant

The construction problem in H1 concerns 44 integer rows with prescribed sums.
There is no adjacency relation or set of two-step walk equations to fill in.
Only the first row changes between Y and X. Thus X has zero row sums and its
first row is one modulo nine. Write C = X Yᵀ and G = X Xᵀ.

* The signed count is a test on the rows modulo two. For an even lattice it
  is the Gauss sum of the binary quadratic form x ↦ xᵀGx/2 modulo two.
  H2 is the independent determinant rule for this test.
* The size k of the kernel of C modulo seven divides det C. Also det G is
  nine times det C. The sign rule and the strict upper bound force det C = k.
  Hence seven kills the entire cokernel of C.
* This supplies an integral multiple of the inverse needed to make a symmetric
  matrix P with zero row sums and P² = 63P. Its entries are all one modulo nine.
  Subtract the all-ones matrix and divide by nine to get Z.
* In each row i of Z the sum of z(z+1) over entries off the diagonal equals
  the negative of (Zᵢᵢ - 3)². Integrality forces the diagonal to be three and
  every other entry to be zero or minus one. Now 3I - Z is the adjacency matrix.

The dimensions come from the expected spectrum. In a solution, 3I - A + J/9
would be seven times a projection of rank 44. This motivates the frame size.
The reconstruction below uses no spectral or existence assumption.
-/

-- Reduction mse-4740065.R1.H2.R1 of step mse-4740065.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mse_4740065_R1_H2_R1

open Matrix SimpleGraph

private lemma consecutive_nonneg (a : ℤ) : 0 ≤ a * (a + 1) := by
  rcases le_or_gt 0 a with h | h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma row_rigidity {V : Type} [Fintype V] (z : V → ℤ) (i : V)
    (hs : ∑ j, z j = -11) (hq : ∑ j, z j * z j = 7 * z i + 2) :
    z i = 3 ∧ ∀ j, j ≠ i → z j = 0 ∨ z j = -1 := by
  classical
  let f := fun j => z j * (z j + 1)
  have hf (j) : 0 ≤ f j := consecutive_nonneg _
  have ht : ∑ j, f j = 7 * z i - 9 := by
    simp only [f, mul_add, mul_one, Finset.sum_add_distrib, hs, hq]
    ring
  have he := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have hp : 0 ≤ ∑ j ∈ Finset.univ.erase i, f j := Finset.sum_nonneg fun j _ => hf j
  rw [ht] at he
  have hi : f i = z i * (z i + 1) := rfl
  have hd : z i = 3 := by nlinarith [sq_nonneg (z i - 3)]
  refine ⟨hd, fun j hji => ?_⟩
  have hj := Finset.single_le_sum (f := f) (fun k _ => hf k)
    (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  rw [hi, hd] at he
  have hz : z j * (z j + 1) = 0 := show f j = 0 by linarith [hf j]
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

-- Two-step walk interpretation, cf. square_entry in
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/Erdos60.erdos_60.variants.two_copies.R4.H1.R1.H2.lean#L29
private lemma walk_entry {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) :
    (G.adjMatrix ℤ * G.adjMatrix ℤ) i j = (Fintype.card (G.commonNeighbors i j) : ℤ) := by
  classical
  have h : (G.commonNeighbors i j).toFinset =
      Finset.univ.filter (fun k => G.Adj i k ∧ G.Adj j k) := by
    ext k
    simp [mem_commonNeighbors]
  rw [Matrix.mul_apply, ← Set.toFinset_card, h, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [adjMatrix_apply, G.adj_comm k j]
  by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;> simp [hi, hj]

private lemma graph_from_integral (Z : Matrix (Fin 99) (Fin 99) ℤ)
    (hZ : ∀ i j, Z i j = Z j i)
    (hs : ∀ i, ∑ j, Z i j = -11)
    (hq : ∀ i j, (Z * Z) i j = 7 * Z i j + 2) :
    ∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), G.IsSRGWith 99 14 1 2 := by
  classical
  have rows (i) := row_rigidity (Z i) i (hs i) (by
    rw [← hq, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hZ j i])
  let G : SimpleGraph (Fin 99) := {
    Adj := fun i j => Z i j = -1
    symm := ⟨fun i j h => (hZ j i).trans h⟩
    loopless := ⟨fun i h => by change Z i i = -1 at h; linarith [(rows i).1]⟩ }
  let _ : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (Z i j = -1))
  have ha (i j) : G.Adj i j ↔ Z i j = -1 := Iff.rfl
  have hm : G.adjMatrix ℤ = (3 : ℤ) • (1 : Matrix (Fin 99) (Fin 99) ℤ) - Z := by
    ext i j
    rw [adjMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      simp [(rows i).1]
    · rcases (rows i).2 j (Ne.symm hij) with h | h <;> simp [ha, h, hij]
  have hw (i j) : (G.adjMatrix ℤ * G.adjMatrix ℤ) i j =
      9 * (if i = j then 1 else 0) + Z i j + 2 := by
    rw [hm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hq]
    ring
  refine ⟨G, inferInstance, Fintype.card_fin _, ?_, ?_, ?_⟩
  · intro i
    have h := hw i i
    rw [adjMatrix_mul_self_apply_self, if_pos rfl, (rows i).1] at h
    omega
  · intro i j hij
    have h := hw i j
    rw [walk_entry, if_neg hij.ne, (ha i j).mp hij] at h
    omega
  · intro i j hne hij
    have h := hw i j
    have hz := ((rows i).2 j (Ne.symm hne)).resolve_right (mt (ha i j).mpr hij)
    rw [walk_entry, if_neg hne, hz] at h
    omega

private lemma frame_projection {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
    (X : Matrix U V ℤ) (T : Matrix U U ℤ)
    (hX : ∀ i, ∑ j, X i j = 0) (hT : Tᵀ = T)
    (hinv : T * (X * Xᵀ) = (63 : ℤ) • (1 : Matrix U U ℤ)) :
    let P := Xᵀ * T * X
    Pᵀ = P ∧ (∀ i, ∑ j, P i j = 0) ∧ P * P = (63 : ℤ) • P := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hT, transpose_transpose, Matrix.mul_assoc]
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hX, mul_zero, Finset.sum_const_zero]
  · calc
      _ = Xᵀ * (T * (X * Xᵀ)) * T * X := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]

private lemma integral_from_frame (P : Matrix (Fin 99) (Fin 99) ℤ)
    (ht : Pᵀ = P) (hs : ∀ i, ∑ j, P i j = 0) (hq : P * P = (63 : ℤ) • P)
    (hm : ∀ i j, 9 ∣ P i j - 1) :
    ∃ (G : SimpleGraph (Fin 99)) (_ : DecidableRel G.Adj), G.IsSRGWith 99 14 1 2 := by
  let Z := Matrix.of fun i j => (P i j - 1) / 9
  have hZ (i j) : 9 * Z i j = P i j - 1 := Int.mul_ediv_cancel' (hm i j)
  apply graph_from_integral Z
  · intro i j
    have hij := congrArg (fun A : Matrix (Fin 99) (Fin 99) ℤ => A i j) ht
    change P j i = P i j at hij
    linarith [hZ i j, hZ j i]
  · intro i
    have ht' : 9 * ∑ j, Z i j = ∑ j, (P i j - 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hZ i j
    rw [Finset.sum_sub_distrib, hs] at ht'
    simp at ht'
    omega
  · intro i j
    have col : ∑ k, P k j = 0 := by
      change ∑ k, Pᵀ j k = 0
      rw [ht, hs]
    have he : 81 * (Z * Z) i j =
        ∑ k, (P i k * P k j - P i k - P k j + 1) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := congrArg₂ (· * ·) (hZ i k) (hZ k j)
      linarith
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Matrix.mul_apply, hq, hs, col] at he
    simp at he
    linarith [hZ i j]

private lemma scale_gram {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
    (s : U) (X Y : Matrix U V ℤ) (U' : Matrix U U ℤ)
    (hs : ∀ j, X s j = 9 * Y s j + 1)
    (ho : ∀ i, i ≠ s → ∀ j, X i j = Y i j)
    (hc : ∀ i, ∑ j, X i j = 0)
    (hu : U' * (Y * Xᵀ) = (7 : ℤ) • (1 : Matrix U U ℤ)) :
    ∃ T : Matrix U U ℤ, Tᵀ = T ∧ T * (X * Xᵀ) = (63 : ℤ) • (1 : Matrix U U ℤ) ∧
      ∀ i j, j ≠ s → 9 ∣ T i j := by
  let a := fun i => if i = s then (1 : ℤ) else 9
  let T := Matrix.of fun i j => U' i j * a j
  have hw (i j) : a i * (X * Xᵀ) i j = 9 * (Y * Xᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hi : i = s
    · subst i
      simp only [a, if_pos, hs, add_mul, one_mul, Finset.sum_add_distrib, hc,
        add_zero, mul_assoc, Finset.mul_sum]
    · simp only [a, if_neg hi, ho i hi]
  have ht : T * (X * Xᵀ) = (63 : ℤ) • (1 : Matrix U U ℤ) := by
    calc
      _ = (9 : ℤ) • (U' * (Y * Xᵀ)) := by
        ext i j
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change U' i k * a k * _ = _
        rw [mul_assoc, hw, mul_left_comm]
      _ = _ := by rw [hu, smul_smul]; norm_num
  refine ⟨T, ?_, ht, ?_⟩
  · have hr := congrArg Matrix.transpose ht
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      Matrix.transpose_smul, Matrix.transpose_one] at hr
    have he := congrArg (fun B => T * B) hr
    rw [← Matrix.mul_assoc, ht, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one] at he
    ext i j
    have h := congrArg (fun B : Matrix U U ℤ => B i j) he
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    omega
  · intro i j hj
    exact ⟨U' i j, by simp [T, a, hj, mul_comm]⟩

private lemma frame_residue {U : Type} [Fintype U] [DecidableEq U]
    (s : U) (X : Matrix U (Fin 99) ℤ) (T : Matrix U U ℤ)
    (y : Fin 99 → ℤ) (hs : ∀ j, X s j = 9 * y j + 1) (hy : ∑ j, y j = -11)
    (ht : T * (X * Xᵀ) = (63 : ℤ) • (1 : Matrix U U ℤ))
    (hd : ∀ i j, j ≠ s → 9 ∣ T i j)
    (hz : ∀ i, ∑ j, (Xᵀ * T * X) i j = 0) :
    ∀ i j, 9 ∣ (Xᵀ * T * X) i j - 1 := by
  let P := Xᵀ * T * X
  have hp : P * Xᵀ = (63 : ℤ) • Xᵀ := by
    dsimp only [P]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ht, Matrix.mul_smul, Matrix.mul_one]
  intro i j
  have hdiff (k) : 9 ∣ P i k - P i j := by
    dsimp only [P]
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro l _
    rw [← mul_sub]
    by_cases h : l = s
    · subst l
      exact dvd_mul_of_dvd_right (by rw [hs, hs]; omega) _
    · apply dvd_mul_of_dvd_left
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (hd m l h) _
  have hprod : ∑ k, P i k * y k = 7 * X s i := by
    have h := congrArg (fun M : Matrix (Fin 99) U ℤ => M i s) hp
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h
    have h' : ∑ k, P i k * X s k = 9 * ∑ k, P i k * y k := by
      have hi : ∑ k, P i k = 0 := hz i
      conv_lhs => arg 2; ext k; rw [hs, mul_add, mul_one, mul_left_comm]
      rw [Finset.sum_add_distrib, hi, add_zero, Finset.mul_sum]
    linarith
  have hlast : 9 ∣ ∑ k, (P i k - P i j) * y k :=
    Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (hdiff k) _
  simp only [sub_mul, Finset.sum_sub_distrib, hprod, ← Finset.mul_sum, hy, hs] at hlast
  change 9 ∣ P i j - 1
  omega

-- Credit: @Squee451
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7edee2b01a4cc8ce3a40c2f0c0e27c8e18295c39/proofs/oeis-a336688.lean#L85-L96 (via LTS Wiki)
private lemma card_cokernel {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ (Matrix.toLin' C).range) = C.det.natAbs := by
  let f := Matrix.toLin' C
  let e := LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero hC)
  have h := Submodule.natAbs_det_equiv f.range e
  have he : f.range.subtype ∘ₗ (e.toAddEquiv.toAddMonoidHom).toIntLinearMap = f := by
    ext x i
    rfl
  change (LinearMap.det (f.range.subtype ∘ₗ
    (e.toAddEquiv.toAddMonoidHom).toIntLinearMap)).natAbs = _ at h
  rw [he] at h
  simpa [f] using h.symm

private lemma seven_lift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    let K := LinearMap.ker (Matrix.toLin' (A.map (Int.castRingHom (ZMod 7))))
    let R := (Matrix.toLin' A).range
    ∃ f : K →+ ((Fin n → ℤ) ⧸ R), Function.Injective f ∧ ∀ x, (7 : ℤ) • f x = 0 := by
  classical
  intro K R
  let L := Matrix.toLin' A
  let v (x : K) : Fin n → ℤ := fun i => ((x.val i).val : ℤ)
  have hv (x : K) (i) : (v x i : ZMod 7) = x.val i := by simp [v]
  have div (x : K) : ∃ w, L (v x) = (7 : ℤ) • w := by
    have d (i) : (7 : ℤ) ∣ L (v x) i := by
      have h := congrFun (LinearMap.mem_ker.mp x.property) i
      rw [← show ((7 : ℕ) : ℤ) = 7 from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Int.cast_sum,
        Int.cast_mul, Matrix.map_apply, Int.coe_castRingHom, hv, Pi.zero_apply] using h
    choose w hw using d
    exact ⟨w, funext hw⟩
  choose w hw using div
  have hinj : Function.Injective L := Matrix.mulVec_injective_of_det_ne_zero hA
  have he (z : Fin n → ℤ) (a : Fin n → ℤ) (h : L z = (7 : ℤ) • a) :
      R.mkQ a = 0 ↔ ∀ i, (z i : ZMod 7) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨b,hb⟩
      change L b = a at hb
      have hz : z = (7 : ℤ) • b := hinj (by rw [h, map_smul, hb])
      intro i
      rw [hz, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      rw [show ((7 : ℤ) : ZMod 7) = 0 by decide, zero_mul]
    · intro hz
      have d (i) : (7 : ℤ) ∣ z i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (hz i)
      choose b hb using d
      have hz' : z = (7 : ℤ) • b := funext hb
      rw [hz', map_smul] at h
      refine ⟨b, ?_⟩
      change L b = a
      ext i
      have hh := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul] at hh
      omega
  let f : K →+ ((Fin n → ℤ) ⧸ R) := {
    toFun := fun x => R.mkQ (w x)
    map_zero' := by
      apply (he _ _ (hw 0)).mpr
      intro i
      rw [hv]; rfl
    map_add' := by
      intro x y
      rw [← sub_eq_zero, ← map_add, ← map_sub]
      apply (he (v (x+y) - (v x + v y)) _ (by
        rw [map_sub, map_add, hw, hw, hw, smul_sub, smul_add])).mpr
      intro i
      simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add, hv]
      exact sub_self _ }
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    change R.mkQ (w x) = R.mkQ (w y) at hxy
    rw [← sub_eq_zero, ← map_sub] at hxy
    have h := (he (v x - v y) _ (by rw [map_sub, hw, hw, smul_sub])).mp hxy
    apply Subtype.ext
    funext i
    simpa only [Pi.sub_apply, Int.cast_sub, hv, sub_eq_zero] using h i
  · intro x
    change (7 : ℤ) • R.mkQ (w x) = 0
    rw [← map_smul, ← hw, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v x, rfl⟩

private lemma seven_index {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    let K := LinearMap.ker (Matrix.toLin' (A.map (Int.castRingHom (ZMod 7))))
    Nat.card K ∣ A.det.natAbs ∧
    (Nat.card K = A.det.natAbs → ∃ B : Matrix (Fin n) (Fin n) ℤ,
      A * B = (7 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  classical
  intro K
  let R := (Matrix.toLin' A).range
  obtain ⟨f, hf, hk⟩ := seven_lift A hA
  have hc : Nat.card ((Fin n → ℤ) ⧸ R) = A.det.natAbs := card_cokernel A hA
  have hr : Nat.card f.range = Nat.card K :=
    (Nat.card_congr (Equiv.ofInjective f hf)).symm
  refine ⟨by rw [← hc, ← hr]; exact f.range.card_addSubgroup_dvd_card, ?_⟩
  intro he
  let _ : Finite ((Fin n → ℤ) ⧸ R) := Nat.finite_of_card_ne_zero (by simpa [hc] using hA)
  have ht : f.range = ⊤ := f.range.card_eq_iff_eq_top.mp (hr.trans (he.trans hc.symm))
  have full (x : Fin n → ℤ) : (7 : ℤ) • x ∈ R := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_smul]
    have h : R.mkQ x ∈ f.range := by rw [ht]; trivial
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp h
    rw [← ha]
    exact hk a
  have col (j : Fin n) : ∃ b, Matrix.toLin' A b =
      (7 : ℤ) • (fun i => (1 : Matrix (Fin n) (Fin n) ℤ) i j) :=
    LinearMap.mem_range.mp (full _)
  choose b hb using col
  refine ⟨(Matrix.of fun i j => b j i), ?_⟩
  ext i j
  exact congrFun (hb j) i

private lemma seven_residue {U : Type} [AddCommGroup U] [Module (ZMod 7) U]
    [Module.Finite (ZMod 7) U] :
    Nat.card U % 8 = 1 ∨ Nat.card U % 8 = 7 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod 7), Nat.card_eq_fintype_card, ZMod.card]
  generalize Module.finrank (ZMod 7) U = n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private lemma index_gap (d k : ℕ) (h : k ∣ d)
    (hb : d < 7 * k) (hr : d % 8 = 1) (hk : k % 8 = 1 ∨ k % 8 = 7) : k = d := by
  obtain ⟨m, rfl⟩ := h
  have hm : m < 7 := by
    rw [mul_comm 7] at hb
    exact Nat.lt_of_mul_lt_mul_left hb
  rw [Nat.mul_mod, Nat.mod_eq_of_lt (show m < 8 by omega)] at hr
  have : m = 1 := by rcases hk with hk | hk <;> rw [hk] at hr <;> omega
  rw [this, mul_one]

private lemma normalized_det {U V : Type} [Fintype U] [Fintype V] [DecidableEq U]
    (s : U) (X Y : Matrix U V ℤ)
    (hs : ∀ j, X s j = 9 * Y s j + 1)
    (ho : ∀ i, i ≠ s → ∀ j, X i j = Y i j)
    (hc : ∀ i, ∑ j, X i j = 0) :
    (X * Xᵀ).det = 9 * (X * Yᵀ).det := by
  let A := Y * Xᵀ
  have he : X * Xᵀ = A.updateRow s ((9 : ℤ) • (A s)) := by
    ext i j
    by_cases hi : i = s
    · subst i
      simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, A, Matrix.mul_apply,
        Matrix.transpose_apply, hs, add_mul, one_mul, Finset.sum_add_distrib, hc, add_zero,
        mul_assoc, Finset.mul_sum]
    · simp only [Matrix.updateRow_ne hi, A, Matrix.mul_apply, Matrix.transpose_apply, ho i hi]
  rw [he, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [← Matrix.det_transpose (X * Yᵀ), Matrix.transpose_mul, transpose_transpose]

private lemma gram_even {U V : Type} [Fintype V] (X : Matrix U V ℤ)
    (h : ∀ i, ∑ j, X i j = 0) (i) : 2 ∣ (X * Xᵀ) i i := by
  have hh : (2 : ℤ) ∣ ∑ j, (X i j * X i j - X i j) := by
    apply Finset.dvd_sum
    intro j _
    rw [← mul_sub_one]
    rcases (show 2 ∣ X i j ∨ 2 ∣ X i j - 1 by omega) with ha | ha
    · exact dvd_mul_of_dvd_left ha _
    · exact dvd_mul_of_dvd_right ha _
  simpa only [Finset.sum_sub_distrib, h, sub_zero, Matrix.mul_apply,
    Matrix.transpose_apply] using hh

/-- Search for a centered integer frame by minimizing det C relative to the
kernel size modulo seven. A possible first row of Y to try has one 3, fourteen
entries equal to -1 and all other entries zero. The other rows have sum zero.
The signed count can be evaluated by splitting the binary form into planes. -/
def H1 : Prop :=
  ∃ Y : Matrix (Fin 44) (Fin 99) ℤ,
    (∀ i, ∑ j, Y i j = if i = 0 then -11 else 0) ∧
    let X := Matrix.of fun i j => if i = 0 then 9 * Y i j + 1 else Y i j
    let G := X * Xᵀ
    let C := X * Yᵀ
    let k := Nat.card (LinearMap.ker (Matrix.toLin' (C.map (Int.castRingHom (ZMod 7)))))
    0 < C.det ∧ C.det.natAbs < 7 * k ∧
    (∑ v : Fin 44 → Bool,
      let x : Fin 44 → ℤ := fun i => if v i then 1 else 0
      if 4 ∣ x ⬝ᵥ (G *ᵥ x) then (1 : ℤ) else -1) = 2 ^ 22

/-- The binary Gauss sum criterion in dimension 44. The maximal nondegenerate
positive value excludes a nonzero radical by squaring the sum. Split into
22 planes with odd cross term modulo eight. Each plane with positive sum has
determinant 7 modulo eight and one with negative sum has determinant 3.
See W. Browder, Complete intersections and the Kervaire invariant, Prop. 2.15,
and J. Lurie, On simply laced Lie algebras and their minuscule representations,
Theorem 2.1.2 and the preceding binary count. -/
def H2 : Prop :=
  ∀ G : Matrix (Fin 44) (Fin 44) ℤ, Gᵀ = G → (∀ i, 2 ∣ G i i) →
    (∑ v : Fin 44 → Bool,
      let x : Fin 44 → ℤ := fun i => if v i then 1 else 0
      if 4 ∣ x ⬝ᵥ (G *ᵥ x) then (1 : ℤ) else -1) = 2 ^ 22 →
    G.det % 8 = 1

theorem main : H1 → H2 → OMA.R_mse_4740065_R1.H2 := by
  classical
  rintro ⟨Y, hy, hpos, hsmall, hsum⟩ h2
  let X := Matrix.of fun i j => if i = 0 then 9 * Y i j + 1 else Y i j
  let C := X * Yᵀ
  have hs (j) : X 0 j = 9 * Y 0 j + 1 := by simp [X]
  have ho (i) (hi : i ≠ 0) (j) : X i j = Y i j := by simp [X, hi]
  have hz (i) : ∑ j, X i j = 0 := by
    by_cases hi : i = 0
    · subst i
      simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum, hy]
      norm_num
    · simp only [ho i hi, hy, if_neg hi]
  have hdet := h2 (X * Xᵀ) (by rw [Matrix.transpose_mul, transpose_transpose])
    (gram_even X hz) hsum
  rw [normalized_det 0 X Y hs ho hz] at hdet
  change 0 < C.det at hpos
  change (9 * C.det) % 8 = 1 at hdet
  have hc : C.det.natAbs % 8 = 1 := by omega
  obtain ⟨hd, hi⟩ := seven_index C hpos.ne'
  obtain ⟨B, hb⟩ := hi (index_gap _ _ hd hsmall hc seven_residue)
  have hu := congrArg Matrix.transpose hb
  dsimp only [C] at hu
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, Matrix.transpose_smul,
    Matrix.transpose_one] at hu
  obtain ⟨T, ht, hinv, hdvd⟩ := scale_gram 0 X Y Bᵀ hs ho hz hu
  obtain ⟨hp, hrow, hsq⟩ := frame_projection X T hz ht hinv
  exact integral_from_frame _ hp hrow hsq
    (frame_residue 0 X T (Y 0) hs (by simpa using hy 0) hinv hdvd hrow)

end OMA.R_mse_4740065_R1_H2_R1

