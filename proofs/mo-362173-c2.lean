import OMAStatements.S_mo_362173_c2

namespace OMA.P_mo_362173_c2

open OMA.S_mo_362173_c2

private lemma single_apply_eq {n p : ℕ} (a b i j : Fin n) :
    Matrix.single a b (1 : ZMod p) i j = if i = a ∧ j = b then 1 else 0 := by
  simp only [Matrix.single_apply, eq_comm]

private lemma isUT_one (n p : ℕ) : isUT n (1 : Matrix (Fin n) (Fin n) (ZMod p)) := by
  constructor
  · intro i; simp
  · intro i j hji; simp [Matrix.one_apply_ne (ne_of_gt hji)]

private lemma isUT_mul {n p : ℕ} {A B : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : isUT n A) (hB : isUT n B) : isUT n (A * B) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.1 i, hB.1 i, one_mul]
    · intro k _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hA.2 i k hlt, zero_mul]
      · rw [hB.2 k i hgt, mul_zero]
    · intro h; simp at h
  · intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [hA.2 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hB.2 k j hjk, mul_zero]

private lemma isUT_det {n p : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)} (hA : isUT n A) :
    A.det = 1 := by
  have hut : A.IsUpperTriangular := fun i j hji => hA.2 i j hji
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => hA.1 i

private lemma isUT_sub_isStrictUT {n p : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)} (hA : isUT n A) :
    ∀ i j : Fin n, j ≤ i → (A - 1) i j = 0 := by
  intro i j hji
  rw [Matrix.sub_apply]
  rcases eq_or_lt_of_le hji with rfl | hlt
  · simp [hA.1]
  · simp [hA.2 i j hlt, Matrix.one_apply_ne (ne_of_gt hlt)]

private lemma pow_strictUT_entry_zero {n p : ℕ} {N : Matrix (Fin n) (Fin n) (ZMod p)}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hji
    rw [pow_zero, Matrix.one_apply_ne]
    intro heq; subst heq; omega
  | succ k ih =>
    intro i j hji
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : m.val < i.val + k
    · rw [ih i m hm, zero_mul]
    · have hjm : j ≤ m := by exact Fin.mk_le_mk.mpr (by omega)
      rw [hN m j hjm, mul_zero]

private lemma pow_strictUT_superdiag {n p : ℕ} {N : Matrix (Fin n) (Fin n) (ZMod p)}
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i : ℕ) (hi : i + k < n),
      (N ^ k) ⟨i, by omega⟩ ⟨i + k, hi⟩ =
        ∏ t : Fin k, N ⟨i + t.val, by have := t.isLt; omega⟩ ⟨i + t.val + 1, by have := t.isLt; omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have hfin : (⟨i + (k + 1), hi⟩ : Fin n) = ⟨i + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, pow_succ, Matrix.mul_apply, Finset.sum_eq_single ⟨i + k, by omega⟩]
    · rw [ih i (by omega), Fin.prod_univ_castSucc]
      rfl
    · intro m _ hne
      by_cases hm : m.val < i + k
      · rw [pow_strictUT_entry_zero hN k ⟨i, by omega⟩ m hm, zero_mul]
      · have hgt : i + k < m.val := by
          have : m.val ≠ i + k := fun h => hne (Fin.ext h)
          omega
        have hle : (⟨i + k + 1, by omega⟩ : Fin n) ≤ m := Fin.mk_le_mk.mpr (by omega)
        rw [hN m ⟨i + k + 1, by omega⟩ hle, mul_zero]
    · intro h; simp at h

private lemma isUT_inv {n p : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod p)} (hA : isUT n A) :
    isUT n A⁻¹ := by
  have hdet : IsUnit A.det := by rw [isUT_det hA]; exact isUnit_one
  let N : Matrix (Fin n) (Fin n) (ZMod p) := A - 1
  have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := isUT_sub_isStrictUT hA
  have hpowN : (-N) ^ n = 0 := by
    ext i j
    exact pow_strictUT_entry_zero (fun a b h => by simp [hN a b h]) n i j (by omega)
  let B : Matrix (Fin n) (Fin n) (ZMod p) := ∑ k ∈ Finset.range n, (-N) ^ k
  have hAB : A * B = 1 := by
    have hAeq : A = 1 - (-N) := by simp [N]
    rw [hAeq]
    have htel2 := mul_neg_geom_sum (-N) n
    have : (1 - (-N)) * B = 1 - (-N) ^ n := by
      dsimp [B]; exact htel2
    rw [this, hpowN, sub_zero]
  have hBeq : A⁻¹ = B := by
    have := congrArg (fun M => A⁻¹ * M) hAB
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hdet, Matrix.one_mul,
      Matrix.mul_one] at this
    exact this.symm
  rw [hBeq]
  constructor
  · intro i
    simp only [B, Matrix.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      exact pow_strictUT_entry_zero (fun a b h => by simp [hN a b h]) k i i (by omega)
    · intro h
      have : n = 0 := by simp at h; omega
      exact (Fin.elim0 (this ▸ i))
  · intro i j hji
    simp only [B, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    exact pow_strictUT_entry_zero (fun a b h => by simp [hN a b h]) k i j (by omega)

private lemma card_isUT (n p : ℕ) [NeZero p] :
    Nat.card {M : Matrix (Fin n) (Fin n) (ZMod p) // isUT n M} = p ^ (n * (n - 1) / 2) := by
  let idx := {q : Fin n × Fin n // q.1 < q.2}
  let e : {M : Matrix (Fin n) (Fin n) (ZMod p) // isUT n M} ≃ (idx → ZMod p) :=
    { toFun := fun M q => M.val q.val.1 q.val.2
      invFun := fun f =>
        ⟨Matrix.of fun i j =>
          if h : i < j then f ⟨(i, j), h⟩
          else if i = j then 1
          else 0,
         ⟨fun i => by simp,
          fun i j hji => by
            have h1 : ¬ (i < j) := not_lt.mpr (le_of_lt hji)
            have h2 : i ≠ j := ne_of_gt hji
            simp [h1, h2]⟩⟩
      left_inv := fun M => by
        apply Subtype.ext; ext i j
        simp only [Matrix.of_apply]
        by_cases h1 : i < j
        · simp [h1]
        · by_cases h2 : i = j
          · subst h2; simp [M.property.1]
          · have h3 : j < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
            simp [h1, h2, M.property.2 i j h3]
      right_inv := fun f => by
        funext q; simp [q.property] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card]
  congr 1
  have hcard : Fintype.card idx = n * (n - 1) / 2 := by
    have hsum : Fintype.card idx = ∑ j : Fin n, j.val := by
      let e2 : idx ≃ Σ j : Fin n, Fin j.val :=
        { toFun := fun q => ⟨q.val.2, ⟨q.val.1.val, q.property⟩⟩
          invFun := fun s => ⟨(⟨s.2.val, lt_trans s.2.isLt s.1.isLt⟩, s.1), s.2.isLt⟩
          left_inv := fun q => by cases q with | mk p hp => rfl
          right_inv := fun s => by cases s with | mk j i => rfl }
      rw [Fintype.card_congr e2, Fintype.card_sigma]
      simp
    rw [hsum, Fin.sum_univ_eq_sum_range (fun j => j), Finset.sum_range_id]
  exact hcard

private lemma regular_char (n p : ℕ) (hp : Nat.Prime p) (hn : 1 ≤ n)
    (M : Matrix (Fin n) (Fin n) (ZMod p)) (hM : isRegularUT n p M) :
    (∀ X : Matrix (Fin n) (Fin n) (ZMod p),
      (isUT n X ∧ X * M = M * X) ↔
        ∃ c : Fin n → ZMod p, c ⟨0, by omega⟩ = 1 ∧
          X = ∑ k : Fin n, c k • (M - 1) ^ k.val) ∧
    (∀ X Y : Matrix (Fin n) (Fin n) (ZMod p),
      isUT n X → isUT n Y → X * M = M * X → Y * M = M * Y → X * Y = Y * X) ∧
    Nat.card {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * M = M * X} = p ^ (n - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let N : Matrix (Fin n) (Fin n) (ZMod p) := M - 1
  have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := isUT_sub_isStrictUT hM.1
  have hsup : ∀ (k : ℕ) (i : ℕ) (hi : i + k < n),
      (N ^ k) ⟨i, by omega⟩ ⟨i + k, hi⟩ ≠ 0 := by
    intro k i hi
    rw [pow_strictUT_superdiag hN k i hi]
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    have hlt : i + t.val + 1 < n := by omega
    have hne : (⟨i + t.val, by omega⟩ : Fin n) ≠ ⟨i + t.val + 1, hlt⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [N, Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
    exact hM.2 (i + t.val) hlt
  have hlast_ne : ∀ k : Fin n,
      (N ^ k.val) ⟨n - 1 - k.val, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 := by
    intro k
    have := hsup k.val (n - 1 - k.val) (by omega)
    convert this using 2
    apply Fin.ext; dsimp; omega
  have hlast_zero : ∀ (k : Fin n) (i : Fin n), n - 1 - k.val < i.val →
      (N ^ k.val) i ⟨n - 1, by omega⟩ = 0 := by
    intro k i hi
    exact pow_strictUT_entry_zero hN k.val i ⟨n - 1, by omega⟩ (by omega)
  let eLast : Fin n → ZMod p := Pi.single ⟨n - 1, by omega⟩ 1
  have hNvec : ∀ (k : Fin n) (i : Fin n),
      (N ^ k.val).mulVec eLast i = (N ^ k.val) i ⟨n - 1, by omega⟩ := by
    intro k i
    simp only [Matrix.mulVec, dotProduct, eLast, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Existence of unique expansion of any vector w as ∑ c_k (N^k eLast)
  have hex_vec : ∀ w : Fin n → ZMod p,
      ∃ c : Fin n → ZMod p, w = ∑ k : Fin n, c k • (N ^ k.val).mulVec eLast := by
    have hrec : ∀ r : ℕ, r ≤ n → ∀ w : Fin n → ZMod p,
        (∀ i : Fin n, r ≤ i.val → w i = 0) →
        ∃ c : Fin n → ZMod p, w = ∑ k : Fin n, c k • (N ^ k.val).mulVec eLast := by
      intro r
      induction r with
      | zero =>
        intro _ w hw
        exact ⟨0, by funext i; simp [hw i (Nat.zero_le _)]⟩
      | succ r ih =>
        intro hr w hw
        -- w vanishes for i >= r + 1. Use k0 = n - 1 - r: (N^k0 eLast)_i = 0 for i > r, nonzero at i = r!
        let k0 : Fin n := ⟨n - 1 - r, by omega⟩
        let i0 : Fin n := ⟨r, by omega⟩
        have hden : (N ^ k0.val).mulVec eLast i0 ≠ 0 := by
          rw [hNvec]
          have := hlast_ne k0
          convert this using 2
          apply Fin.ext; dsimp [k0, i0]; omega
        let a : ZMod p := w i0 * ((N ^ k0.val).mulVec eLast i0)⁻¹
        let w' : Fin n → ZMod p := w - a • (N ^ k0.val).mulVec eLast
        have hw' : ∀ i : Fin n, r ≤ i.val → w' i = 0 := by
          intro i hi
          simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases heq : i.val = r
          · have hii : i = i0 := Fin.ext heq
            rw [hii, show a * (N ^ k0.val).mulVec eLast i0 = w i0 by
              dsimp [a]; rw [mul_assoc, inv_mul_cancel₀ hden, mul_one], sub_self]
          · have hgt : r + 1 ≤ i.val := by omega
            have hwi : w i = 0 := hw i hgt
            have hNi : (N ^ k0.val).mulVec eLast i = 0 := by
              rw [hNvec]
              exact hlast_zero k0 i (by dsimp [k0]; omega)
            simp [hwi, hNi]
        obtain ⟨c', hc'⟩ := ih (by omega) w' hw'
        let cNew : Fin n → ZMod p := c' + Pi.single k0 a
        refine ⟨cNew, ?_⟩
        have hsum : (∑ k : Fin n, cNew k • (N ^ k.val).mulVec eLast) =
            (∑ k : Fin n, c' k • (N ^ k.val).mulVec eLast) + a • (N ^ k0.val).mulVec eLast := by
          simp_rw [cNew, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k0]
          · simp
          · intro k _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; simp at h
        rw [hsum, ← hc']
        funext i; simp [w']
    intro w
    exact hrec n le_rfl w (fun i hi => by omega)
  -- Uniqueness of expansion of 0 as ∑ c_k (N^k eLast)
  have huniq_vec : ∀ c : Fin n → ZMod p,
      (∑ k : Fin n, c k • (N ^ k.val).mulVec eLast) = 0 → ∀ k : Fin n, c k = 0 := by
    intro c hc
    have hstr : ∀ d : ℕ, (hd : d < n) → c ⟨d, hd⟩ = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hd
        let i0 : Fin n := ⟨n - 1 - d, by omega⟩
        have heval := congrFun hc i0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        rw [Finset.sum_eq_single ⟨d, hd⟩] at heval
        · rw [hNvec] at heval
          exact (mul_eq_zero.mp heval).resolve_right (hlast_ne ⟨d, hd⟩)
        · intro k _ hne
          by_cases hk : k.val < d
          · rw [ih k.val hk k.isLt, zero_mul]
          · have hgt : d < k.val := by
              have : k.val ≠ d := fun h => hne (Fin.ext h)
              omega
            rw [hNvec, hlast_zero k i0 (by dsimp [i0]; omega), mul_zero]
        · intro h; simp at h
    intro k; exact hstr k.val k.isLt
  -- Main characterization of C_U(M)
  have hchar : ∀ X : Matrix (Fin n) (Fin n) (ZMod p),
      (isUT n X ∧ X * M = M * X) ↔
        ∃ c : Fin n → ZMod p, c ⟨0, by omega⟩ = 1 ∧
          X = ∑ k : Fin n, c k • N ^ k.val := by
    intro X
    constructor
    · rintro ⟨hXut, hXcomm⟩
      have hXN : X * N = N * X := by
        simp only [N, mul_sub, sub_mul, mul_one, one_mul, hXcomm]
      obtain ⟨c, hc⟩ := hex_vec (X.mulVec eLast)
      let Y : Matrix (Fin n) (Fin n) (ZMod p) := ∑ k : Fin n, c k • N ^ k.val
      have hYN : Y * N = N * Y := by
        simp only [Y, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [← pow_succ, ← pow_succ']
      have hpow_comm : ∀ (m : ℕ), X * N ^ m = N ^ m * X ∧ Y * N ^ m = N ^ m * Y := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          constructor
          · calc X * N ^ (m + 1) = (X * N ^ m) * N := by rw [pow_succ, Matrix.mul_assoc]
              _ = N ^ m * (X * N) := by rw [ihm.1, Matrix.mul_assoc]
              _ = N ^ m * (N * X) := by rw [hXN]
              _ = N ^ (m + 1) * X := by rw [← Matrix.mul_assoc, ← pow_succ]
          · calc Y * N ^ (m + 1) = (Y * N ^ m) * N := by rw [pow_succ, Matrix.mul_assoc]
              _ = N ^ m * (Y * N) := by rw [ihm.2, Matrix.mul_assoc]
              _ = N ^ m * (N * Y) := by rw [hYN]
              _ = N ^ (m + 1) * Y := by rw [← Matrix.mul_assoc, ← pow_succ]
      have hYe : Y.mulVec eLast = X.mulVec eLast := by
        rw [hc]
        simp only [Y, Matrix.sum_mulVec, Matrix.smul_mulVec]
      have hXeqY_on : ∀ k : Fin n, X.mulVec ((N ^ k.val).mulVec eLast) = Y.mulVec ((N ^ k.val).mulVec eLast) := by
        intro k
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (hpow_comm k.val).1, (hpow_comm k.val).2,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYe]
      have hXY : X = Y := by
        have hcol : ∀ j : Fin n, X.mulVec (Pi.single j 1) = Y.mulVec (Pi.single j 1) := by
          intro j
          obtain ⟨d, hd⟩ := hex_vec (Pi.single j 1)
          rw [hd, Matrix.mulVec_sum, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hXeqY_on k]
        ext i j
        have := congrFun (hcol j) i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
        exact this
      have hc0 : c ⟨0, by omega⟩ = 1 := by
        have hdiag := congrFun (congrFun hXY ⟨0, by omega⟩) ⟨0, by omega⟩
        rw [hXut.1] at hdiag
        simp only [Y, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hdiag
        rw [Finset.sum_eq_single ⟨0, by omega⟩] at hdiag
        · simpa using hdiag.symm
        · intro k _ hne
          have hk0 : 0 < k.val := by
            have : k.val ≠ 0 := fun h => hne (Fin.ext h)
            omega
          rw [pow_strictUT_entry_zero hN k.val ⟨0, by omega⟩ ⟨0, by omega⟩ (by omega), mul_zero]
        · intro h; simp at h
      exact ⟨c, hc0, hXY⟩
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [hc0]
        · intro k _ hne
          have hk0 : 0 < k.val := by
            have : k.val ≠ 0 := fun h => hne (Fin.ext h)
            omega
          rw [pow_strictUT_entry_zero hN k.val i i (by omega), mul_zero]
        · intro h; simp at h
      · intro i j hji
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro k _
        rw [pow_strictUT_entry_zero hN k.val i j (by omega), mul_zero]
      · have hcommN : (∑ k : Fin n, c k • N ^ k.val) * N = N * (∑ k : Fin n, c k • N ^ k.val) := by
          simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1; rw [← pow_succ, ← pow_succ']
        have hMeq : M = N + 1 := by simp [N]
        rw [hMeq, mul_add, add_mul, mul_one, one_mul, hcommN]
  have hab : ∀ X Y : Matrix (Fin n) (Fin n) (ZMod p),
      isUT n X → isUT n Y → X * M = M * X → Y * M = M * Y → X * Y = Y * X := by
    intro X Y hXu hYu hXc hYc
    obtain ⟨c, _, rfl⟩ := (hchar X).mp ⟨hXu, hXc⟩
    obtain ⟨d, _, rfl⟩ := (hchar Y).mp ⟨hYu, hYc⟩
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, smul_smul, mul_comm (d i) (c j), ← pow_add, ← pow_add, add_comm j.val i.val]
  have hcard : Nat.card {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * M = M * X} = p ^ (n - 1) := by
    let e : (Fin (n - 1) → ZMod p) ≃ {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * M = M * X} :=
      { toFun := fun f =>
          let c : Fin n → ZMod p := fun k => if h : k.val = 0 then 1 else f ⟨k.val - 1, by omega⟩
          ⟨∑ k : Fin n, c k • N ^ k.val,
            (hchar _).mpr ⟨c, by simp [c], rfl⟩⟩
        invFun := fun X j =>
          let c := ((hchar X.val).mp X.property).choose
          c ⟨j.val + 1, by omega⟩
        left_inv := fun f => by
          funext j
          dsimp only
          set X := ∑ k : Fin n, (if h : k.val = 0 then (1 : ZMod p) else f ⟨k.val - 1, by omega⟩) • N ^ k.val
          have hprop := ((hchar X).mp ((hchar X).mpr ⟨fun k => if h : k.val = 0 then 1 else f ⟨k.val - 1, by omega⟩, by simp, rfl⟩)).choose_spec
          set c := ((hchar X).mp ((hchar X).mpr ⟨fun k => if h : k.val = 0 then 1 else f ⟨k.val - 1, by omega⟩, by simp, rfl⟩)).choose
          have heq : (∑ k : Fin n, (c k - (if h : k.val = 0 then 1 else f ⟨k.val - 1, by omega⟩)) • (N ^ k.val).mulVec eLast) = 0 := by
            have hm : (∑ k : Fin n, (c k - (if h : k.val = 0 then 1 else f ⟨k.val - 1, by omega⟩)) • N ^ k.val) = 0 := by
              simp_rw [sub_smul, Finset.sum_sub_distrib]
              rw [← hprop.2, sub_self]
            have := congrArg (fun M => M.mulVec eLast) hm
            rw [Matrix.zero_mulVec, Matrix.sum_mulVec] at this
            simp only [Matrix.smul_mulVec] at this
            exact this
          have hck := huniq_vec _ heq ⟨j.val + 1, by omega⟩
          have : c ⟨j.val + 1, by omega⟩ = f j := by
            simp at hck
            exact sub_eq_zero.mp hck
          exact this
        right_inv := fun X => by
          apply Subtype.ext
          dsimp only
          have hspec := ((hchar X.val).mp X.property).choose_spec
          conv_rhs => rw [hspec.2]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          by_cases hk : k.val = 0
          · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
            simp [hk0, hspec.1]
          · simp only [hk, ↓reduceDIte]
            have : (⟨k.val - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
            rw [this] }
    rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hchar, hab, hcard⟩

private lemma center_case (n p : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    let Z : Matrix (Fin n) (Fin n) (ZMod p) :=
      1 + Matrix.single ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (1 : ZMod p)
    isUT n Z ∧
    (∀ X : Matrix (Fin n) (Fin n) (ZMod p), isUT n X → X * Z = Z * X) ∧
    Nat.card {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * Z = Z * X} =
      p ^ (n * (n - 1) / 2) ∧
    (∃ X Y : Matrix (Fin n) (Fin n) (ZMod p),
      isUT n X ∧ isUT n Y ∧ X * Z = Z * X ∧ Y * Z = Z * Y ∧ X * Y ≠ Y * X) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro Z
  let i0 : Fin n := ⟨0, by omega⟩
  let iL : Fin n := ⟨n - 1, by omega⟩
  have hZut : isUT n Z := by
    constructor
    · intro i
      have hne : ¬ (i = i0 ∧ i = iL) := by
        rintro ⟨h1, h2⟩
        have := congrArg Fin.val (h1.symm.trans h2)
        dsimp [i0, iL] at this; omega
      simp only [Z, Matrix.add_apply, Matrix.one_apply_eq, single_apply_eq]; rw [if_neg hne, add_zero]
    · intro i j hji
      have hne : ¬ (i = i0 ∧ j = iL) := by
        rintro ⟨rfl, rfl⟩
        have : iL.val < i0.val := hji
        dsimp [i0, iL] at this; omega
      simp only [Z, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), single_apply_eq]; rw [if_neg hne, add_zero]
  have hcomm : ∀ X : Matrix (Fin n) (Fin n) (ZMod p), isUT n X → X * Z = Z * X := by
    intro X hX
    have h1 : X * Matrix.single i0 iL (1 : ZMod p) = Matrix.single i0 iL (1 : ZMod p) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single i0]
      · simp only [single_apply_eq]
        by_cases hj : j = iL
        · subst hj
          by_cases hi : i = i0
          · subst hi; simp [hX.1]
          · have hlt : i0 < i := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) (Ne.symm hi)
            simp [hi, hX.2 i i0 hlt]
        · simp [hj]
      · intro k _ hne; simp [single_apply_eq, hne]
      · intro h; simp at h
    have h2 : Matrix.single i0 iL (1 : ZMod p) * X = Matrix.single i0 iL (1 : ZMod p) := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single iL]
      · simp only [single_apply_eq]
        by_cases hi : i = i0
        · subst hi
          by_cases hj : j = iL
          · subst hj; simp [hX.1]
          · have hlt : j < iL := lt_of_le_of_ne (Fin.mk_le_mk.mpr (by
              have := j.isLt; change j.val ≤ n - 1; omega)) hj
            simp [hj, hX.2 iL j hlt]
        · simp [hi]
      · intro k _ hne; simp [single_apply_eq, hne]
      · intro h; simp at h
    show X * (1 + Matrix.single i0 iL 1) = (1 + Matrix.single i0 iL 1) * X
    rw [mul_add, add_mul, mul_one, one_mul, h1, h2]
  have hcard : Nat.card {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * Z = Z * X} =
      p ^ (n * (n - 1) / 2) := by
    let e : {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X ∧ X * Z = Z * X} ≃
        {X : Matrix (Fin n) (Fin n) (ZMod p) // isUT n X} :=
      { toFun := fun X => ⟨X.val, X.property.1⟩
        invFun := fun X => ⟨X.val, ⟨X.property, hcomm X.val X.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, card_isUT]
  have hnonab : ∃ X Y : Matrix (Fin n) (Fin n) (ZMod p),
      isUT n X ∧ isUT n Y ∧ X * Z = Z * X ∧ Y * Z = Z * Y ∧ X * Y ≠ Y * X := by
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let X : Matrix (Fin n) (Fin n) (ZMod p) := 1 + Matrix.single i0 i1 1
    let Y : Matrix (Fin n) (Fin n) (ZMod p) := 1 + Matrix.single i1 i2 1
    have hXut : isUT n X := by
      constructor
      · intro i
        have hne : ¬ (i = i0 ∧ i = i1) := by
          rintro ⟨h1, h2⟩
          have := congrArg Fin.val (h1.symm.trans h2); dsimp [i0, i1] at this; omega
        simp only [X, Matrix.add_apply, Matrix.one_apply_eq, single_apply_eq, hne, ↓reduceIte, add_zero]
      · intro i j hji
        have hne : ¬ (i = i0 ∧ j = i1) := by
          rintro ⟨rfl, rfl⟩
          have : i1.val < i0.val := hji; dsimp [i0, i1] at this; omega
        simp only [X, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), single_apply_eq, hne,
          ↓reduceIte, add_zero]
    have hYut : isUT n Y := by
      constructor
      · intro i
        have hne : ¬ (i = i1 ∧ i = i2) := by
          rintro ⟨h1, h2⟩
          have := congrArg Fin.val (h1.symm.trans h2); dsimp [i1, i2] at this; omega
        simp only [Y, Matrix.add_apply, Matrix.one_apply_eq, single_apply_eq, hne, ↓reduceIte, add_zero]
      · intro i j hji
        have hne : ¬ (i = i1 ∧ j = i2) := by
          rintro ⟨rfl, rfl⟩
          have : i2.val < i1.val := hji; dsimp [i1, i2] at this; omega
        simp only [Y, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), single_apply_eq, hne,
          ↓reduceIte, add_zero]
    have hne : X * Y ≠ Y * X := by
      intro heq
      have h02 := congrFun (congrFun heq i0) i2
      have hi02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hi21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hi20 : i2 ≠ i0 := hi02.symm
      have hL : (X * Y) i0 i2 = 1 := by
        simp only [X, Y, mul_add, add_mul, mul_one, one_mul, Matrix.add_apply,
          Matrix.single_mul_single_same, Matrix.one_apply_ne hi02, single_apply_eq,
          hi01, hi21, and_false, false_and, and_self, ↓reduceIte]
        ring
      have hR : (Y * X) i0 i2 = 0 := by
        simp only [X, Y, mul_add, add_mul, mul_one, one_mul, Matrix.add_apply,
          Matrix.single_mul_single_of_ne _ _ _ _ hi20, Matrix.one_apply_ne hi02, single_apply_eq,
          hi01, hi21, and_false, false_and, ↓reduceIte, Matrix.zero_apply]
        ring
      rw [hL, hR] at h02
      have : Fact p.Prime := ⟨hp⟩
      exact one_ne_zero h02
    exact ⟨X, Y, hXut, hYut, hcomm X hXut, hcomm Y hYut, hne⟩
  exact ⟨hZut, hcomm, hcard, hnonab⟩

end OMA.P_mo_362173_c2

theorem OMA.solution : type_of% @OMA.S_mo_362173_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n p hp
    exact OMA.P_mo_362173_c2.card_isUT n p
  · intro n p
    exact ⟨OMA.P_mo_362173_c2.isUT_one n p,
      fun A B hA hB => ⟨OMA.P_mo_362173_c2.isUT_mul hA hB, OMA.P_mo_362173_c2.isUT_inv hA⟩,
      fun A hA => OMA.P_mo_362173_c2.isUT_det hA⟩
  · exact OMA.P_mo_362173_c2.regular_char
  · exact OMA.P_mo_362173_c2.center_case
  · intro p a b c x y z
    constructor
    · intro h
      have h02 := congrFun (congrFun h 0) 2
      simp [OMA.S_mo_362173_c2.U3, Matrix.mul_apply, Fin.sum_univ_three] at h02
      linear_combination h02
    · intro h
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [OMA.S_mo_362173_c2.U3, Matrix.mul_apply, Fin.sum_univ_three]; try ring; try linear_combination h)
