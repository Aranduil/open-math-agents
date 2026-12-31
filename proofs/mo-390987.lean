import OMAStatements.S_mo_390987
import Mathlib

namespace OMA.P_mo_390987

open OMA.S_mo_390987

theorem sumFin (n : ℕ) (f : Fin n → ℚ) : finSum n f = ∑ i, f i := by
  induction n <;> simp [finSum, Fin.sum_univ_castSucc, *]; rfl

variable {n k : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

abbrev asSq (A : Mat n) : Sq n := Matrix.of A

theorem mulMat (A B : Mat n) : asSq (matMul A B) = asSq A * asSq B := by
  ext
  exact sumFin _ _

theorem powerMat (A : Mat n) (m : ℕ) : asSq (matPow A m) = asSq A ^ m := by
  induction m <;> simp only [matPow, pow_zero, pow_succ, mulMat, *]; rfl

theorem interMatrix (B : BlockJordan n k) (x y : Fin k → ℚ) (hy : ∀ c, y c ≠ 0) (H : Sq n) :
    H * asSq (diagBlock B x) = asSq (diagBlock B y) * H ↔
      (∀ i j, x (B.blk j) ≠ y (B.blk i) → H i j = 0) ∧
      H * asSq B.N = asSq B.N * H := by
  let N := asSq B.N
  let S (x : Fin k → ℚ) : Sq n := Matrix.diagonal (x ∘ B.blk)
  have hD (x) : asSq (diagBlock B x) = S x + S x * N := by
    ext i j
    simp [S, N, diagBlock, matOne, Matrix.diagonal_apply, mul_add]
  have hSN (x) : S x * N = N * S x := by
    ext i j
    by_cases h : B.blk i = B.blk j
    · simp [S, h, mul_comm]
    · simp [S, N, B.N_block i j h]
  have hS : (∀ i j, x (B.blk j) ≠ y (B.blk i) → H i j = 0) ↔ S y * H = H * S x := by
    simp [← Matrix.ext_iff, S, mul_comm (H _ _), or_iff_not_imp_left, eq_comm (a := y _)]
  rw [hS, hD, hD]
  refine ⟨fun he => ?_, fun ⟨h1, h2⟩ => by rw [mul_add, add_mul, ← mul_assoc, ← h1, mul_assoc, h2, mul_assoc]⟩
  rw [mul_add, add_mul] at he
  have h1 : S y * H = H * S x := by
    rw [← hS]
    intro i j h
    let f := LinearMap.mulLeft ℚ (S y) - LinearMap.mulRight ℚ (S x)
    let g := LinearMap.mulRight ℚ (S x * N) - LinearMap.mulLeft ℚ (S y * N)
    have hn : IsNilpotent N := ⟨B.nilpDeg, by rw [← powerMat, B.N_nilp]; rfl⟩
    obtain ⟨m, hm⟩ : IsNilpotent g :=
      (LinearMap.commute_mulLeft_right _ _).symm.isNilpotent_sub
        ((LinearMap.isNilpotent_mulRight_iff ℚ _).mpr (Commute.isNilpotent_mul_left (hSN x) hn))
        ((LinearMap.isNilpotent_mulLeft_iff ℚ _).mpr (Commute.isNilpotent_mul_left (hSN y) hn))
    have e : (f ^ m) H = (g ^ m) H := by
      simp only [Module.End.pow_apply]
      refine Function.Commute.iterate_eq_of_map_eq (fun M => ?_) m ?_
      · simp [f, g, mul_sub, sub_mul, mul_assoc, ← hSN, Commute.left_comm (hSN y).symm]
        abel
      · simp [f, g]
        linear_combination (norm := noncomm_ring) -he
    have hf : ∀ m, (f ^ m) H i j = (y (B.blk i) - x (B.blk j)) ^ m * H i j := fun m => by
      induction m <;> simp [pow_succ', f, S, *]
      ring
    have := hf m
    rw [e, hm] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h.symm))
  refine ⟨h1, ?_⟩
  rw [← mul_assoc H, ← h1] at he
  have he := add_left_cancel he
  ext i j
  refine mul_left_cancel₀ (hy (B.blk i)) ?_
  simpa [S, mul_assoc] using congrFun (congrFun he i) j

theorem inter (B : BlockJordan n k) (x y : Fin k → ℚ) (hy : ∀ c, y c ≠ 0) (H : Mat n) :
    matMul H (diagBlock B x) = matMul (diagBlock B y) H ↔
      (∀ i j, x (B.blk j) ≠ y (B.blk i) → H i j = 0) ∧
      matMul H B.N = matMul B.N H := by
  have h := interMatrix B x y hy (asSq H)
  simp only [← mulMat] at h
  exact h

theorem first : Part1 := by
  intro n k B x y hx hy H hH
  have ix : Function.Injective x := fun _ _ => not_imp_not.mp (hx.2 _ _)
  have iy : Function.Injective y := fun _ _ => not_imp_not.mp (hy.2 _ _)
  refine ⟨(inter B x x hx.1 H).trans (by simp [IsBlockDiag, ix.eq_iff, ne_comm]), ?_,
    fun _ f g hf hg => funext fun c => iy ((hf c).trans (hg c).symm)⟩
  refine (inter B x y hy.1 H).trans ⟨fun ⟨hs, hc⟩ => ?_,
    fun ⟨f, g, _, _, hf, hs, hc⟩ => ⟨fun i j h => hs i j (fun e => h (by rw [e, hf])), hc⟩⟩
  have matchVal (c : Fin k) : ∃ d, y d = x c := by
    obtain ⟨j, rfl⟩ := B.nonempty c
    obtain ⟨G, _, hGH⟩ := hH
    by_contra! h
    simpa [matMul, sumFin, matOne, fun i => hs i j (h _).symm] using congrFun (congrFun hGH j) j
  choose f hf using matchVal
  let e := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp fun u v e => ix (by rw [← hf u, ← hf v, e]))
  exact ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply, hf,
    fun i j h => hs i j fun q => h (iy (q.symm.trans (hf _).symm)), hc⟩

theorem entries {p q : ℕ} {M : Fin p → Fin q → ℚ} (h : Intertwines p q M)
    (i j : ℕ) (hi : i < p) (hj : j < q) :
    M ⟨i, hi⟩ ⟨j, hj⟩ = if h' : i ≤ j then M ⟨0, by omega⟩ ⟨j-i, by omega⟩ else 0 := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have e := h ⟨i, by omega⟩ ⟨j, hj⟩
    cases j with
    | zero => simpa [hi] using e
    | succ j =>
      simpa [hi, ih j (by omega) (by omega), Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using e

theorem countSum (l : List ℕ) (m : ℕ) :
    (l.map (fun a => if m < a then 1 else 0)).sum = conjPart l m := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : m < a <;> simp_all [conjPart, Nat.add_comm]

theorem truncated (l : List ℕ) (m : ℕ) :
    (l.map (fun a => (l.map (fun b => min m (min a b))).sum)).sum = conjSqSum l m := by
  induction m with
  | zero => simp [conjSqSum]
  | succ m ih =>
    have e (a b : ℕ) : min (m+1) (min a b) =
        min m (min a b) + (if m < a then 1 else 0) * (if m < b then 1 else 0) := by
      split_ifs <;> omega
    simp only [conjSqSum, e, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right, countSum, ih]

theorem dims (l : List ℕ) (m : ℕ) (hm : ∀ a ∈ l, a ≤ m) :
    centDimSum l = conjSqSum l m ∧ centDimSum l ≤ l.sum * l.sum := by
  unfold centDimSum
  rw [← truncated]
  refine ⟨congrArg _ (List.map_congr_left fun a ha => congrArg _ (List.map_congr_left fun b _ => by
    have := hm a ha; omega)), ?_⟩
  refine (List.sum_le_sum (g := fun a => a * l.sum) fun a _ => ?_).trans (by simp [List.sum_map_mul_right])
  refine (List.sum_le_sum (g := (a * ·)) fun b _ => ?_).trans (List.sum_hom l (AddMonoidHom.mulLeft a)).le
  cases b <;> simp [Nat.le_mul_of_pos_right]

theorem second : Part2 := by
  refine ⟨fun p q v => ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ => ?_, funext fun ⟨t, ht⟩ => ?_⟩,
    fun p q M h => funext fun ⟨i, hi⟩ => funext fun ⟨j, hj⟩ => ?_, dims⟩
  · simp only [toeplitzBuild]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  · unfold toeplitzParam toeplitzBuild
    rw [dif_pos (by change 0 + q ≤ q - 1 - t + min p q; omega)]
    congr 2
    dsimp
    omega
  · rw [entries h i j hi hj]
    unfold toeplitzBuild toeplitzParam
    dsimp only
    split_ifs with hb hle hle
    · congr 2; omega
    · omega
    · have last := h ⟨p-1, by omega⟩ ⟨j-i+p, by omega⟩
      dsimp only at last
      rw [dif_neg (by omega), dif_pos (by omega), entries h, dif_pos (by omega)] at last
      convert last using 3 <;> omega
    · rfl

open PowerSeries

theorem convolution (P Q : ℕ → ℚ) (m k : ℕ) :
    convSum P Q m k = ∑ i ∈ Finset.range (m+1), P i * Q (k-i) := by
  induction m <;> simp [convSum, Finset.sum_range_succ, *]

abbrev series (p : QPoly) : PowerSeries ℚ := mk p.coeff

theorem series_mul (P Q : QPoly) : series (polyMul P Q) = series P * series Q := by
  ext i
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, polyMul, convolution]

theorem parity (n d : PowerSeries ℚ) (hd : d ≠ 0) : n * n ≠ X * (d * d) := fun h => by
  have := congrArg order h
  simp only [order_mul, order_X] at this
  rw [← coe_toNat_order hd] at this
  cases e : n.order <;> simp [e] at this <;> norm_cast at this <;> omega

theorem third : Part3 := by
  rintro ⟨a,b,c,d,u,v,ha,hb,hc,hd,hu,hv,hdet,h1,h2,h3,h4⟩
  have key (a b : RatFun) : rfEq a b ↔ series a.1 * series b.2 = series b.1 * series a.2 := by
    simp [rfEq, PolyEq, ← series_mul, PowerSeries.ext_iff]
  have nz (r : RatFun) (h : IsRatFun r) : series r.2 ≠ 0 := by
    obtain ⟨i, hi⟩ := h
    exact fun e => hi (by simpa using congrArg (coeff i) e)
  have vanish (a c u : RatFun) (ha : IsRatFun a) (hu : IsRatFun u)
      (h₁ : rfEq (rfMul rfT c) (rfMul a u)) (h₂ : rfEq a (rfMul c u)) : series c.1 = 0 := by
    have hX : series polyT = X := by ext; simp [polyT, coeff_X]
    have hOne : series polyOne = 1 := by ext; simp [polyOne]
    simp only [key, rfMul, rfT, series_mul, hX, hOne, one_mul] at h₁ h₂
    by_contra hc
    refine parity (series u.1) _ (nz u hu) (mul_right_cancel₀ (mul_ne_zero hc (nz a ha)) ?_)
    linear_combination -series u.2 * h₁ - series u.1 * h₂
  refine hdet ((key _ _).mpr ?_)
  simp [rfMul, series_mul, vanish a c u ha hu h1 h3, vanish b d v hb hv h2 h4]

theorem fourth : Part4 := by
  rintro ⟨a,b,c,d⟩ x y hxy htr hdet
  change a + d = x + y at htr
  change a*d - b*c = x*y at hdet
  obtain rfl : d = x + y - a := by linarith
  have ne (u : ℚ) (h : a ≠ u) : (a-u)*(y-x) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr hxy.symm)
  refine ⟨fun h => ⟨ne_of_eq_of_ne ?_ (ne _ h), ?_⟩, fun h => ⟨ne_of_eq_of_ne ?_ (ne _ h), ?_⟩,
    (ne_or_eq a y).imp_right fun h e => hxy (e.symm.trans h)⟩
  all_goals simp only [mat2Det, sec1, sec2, mat2Mul, mat2Diag, Mat2.mk.injEq]
  all_goals and_intros <;> linarith

end OMA.P_mo_390987

theorem OMA.solution : type_of% @OMA.S_mo_390987.main :=
  ⟨OMA.P_mo_390987.first, OMA.P_mo_390987.second, OMA.P_mo_390987.third, OMA.P_mo_390987.fourth⟩
