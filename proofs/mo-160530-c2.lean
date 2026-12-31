import OMAStatements.S_mo_160530_c2

open OMA.S_mo_160530_c2
open scoped BigOperators


namespace OMA.HadamardC2

def pat (a b c : Bool) : Fin 8 :=
  if a then
    if b then (if c then 0 else 1) else (if c then 2 else 3)
  else
    if b then (if c then 4 else 5) else (if c then 6 else 7)

def x (i : Fin 8) : ℤ := ![1,1,1,1,-1,-1,-1,-1] i
def y (i : Fin 8) : ℤ := ![1,1,-1,-1,1,1,-1,-1] i
def z (i : Fin 8) : ℤ := ![1,-1,1,-1,1,-1,1,-1] i

theorem xp (a b c : Bool) : x (pat a b c) = sgn a := by
  cases a <;> cases b <;> cases c <;> decide
theorem yp (a b c : Bool) : y (pat a b c) = sgn b := by
  cases a <;> cases b <;> cases c <;> decide
theorem zp (a b c : Bool) : z (pat a b c) = sgn c := by
  cases a <;> cases b <;> cases c <;> decide
theorem sgn_eq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide
theorem sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> decide

def fiber {n : ℕ} (p : Fin n → Fin 8) (j : Fin 8) :=
  Finset.univ.filter fun k => p k = j

def count {n : ℕ} (p : Fin n → Fin 8) (j : Fin 8) : ℤ :=
  (fiber p j).card

def moment (d w : Fin 8 → ℤ) : ℤ := ∑ j, d j * w j

theorem groupSum {n : ℕ} (p : Fin n → Fin 8) (u : Fin n → ℤ) (w : Fin 8 → ℤ) :
    moment (fun j => ∑ k ∈ fiber p j, u k) w = ∑ k, u k * w (p k) := by
  classical
  simp only [moment, fiber, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (p k)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem countMoment {n : ℕ} (p : Fin n → Fin 8) (w : Fin 8 → ℤ) :
    moment (count p) w = ∑ k, w (p k) := by
  unfold count
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, count] using groupSum p (fun _ => 1) w

theorem chooseSigns {n : ℕ} (p : Fin n → Fin 8) (d : Fin 8 → ℤ)
    (hd : ∀ j, -(count p j) ≤ d j ∧ d j ≤ count p j ∧ (count p j + d j) % 2 = 0) :
    ∃ u : Fin n → Bool, ∀ w, (∑ k, sgn (u k) * w (p k)) = moment d w := by
  classical
  let a (j : Fin 8) := ((count p j + d j) / 2).toNat
  have ha (j) : 2 * (a j : ℤ) = count p j + d j := by
    specialize hd j
    simp only [a, Int.toNat_of_nonneg (by omega : 0 ≤ (count p j + d j) / 2)]
    omega
  have hle (j) : a j ≤ (fiber p j).card := by
    have h := ha j
    have h' := (hd j).2.1
    unfold count at h h'
    omega
  choose s hs hc using fun j => Finset.exists_subset_card_eq (hle j)
  refine ⟨fun k => decide (k ∈ s (p k)), fun w => ?_⟩
  rw [← groupSum]
  congr 1
  funext j
  have he : ∀ k ∈ fiber p j,
      sgn (decide (k ∈ s (p k))) = (if k ∈ s j then (2 : ℤ) else 0) - 1 := by
    intro k hk
    have hkj : p k = j := (Finset.mem_filter.mp hk).2
    rw [hkj]
    by_cases hh : k ∈ s j <;> simp [sgn, hh]
  rw [Finset.sum_congr rfl he, Finset.sum_sub_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hs j)]
  have haj := ha j
  simp [hc, count] at haj ⊢
  omega

theorem fin8Sum (f : Fin 8 → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  abel

theorem fin4Sum (f : Fin 4 → ℤ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  abel

def weight (i : Fin 4) : Fin 8 → ℤ := ![fun _ => 1, x, y, z] i

set_option maxHeartbeats 2000000 in
theorem chooseCounts (m n : ℕ) (c : Fin 8 → ℤ)
    (hm : m ≤ 4) (hn : 4 ∣ n) (h8 : m = 4 → 8 ∣ n)
    (hc : ∀ j, 0 ≤ c j)
    (hnc : moment c (fun _ => 1) = n)
    (hzero : ∀ j (i : Fin 4), m ≤ (i : ℕ) → weight i j = -1 → c j = 0)
    (hpair : ∀ i j : Fin 4, (i : ℕ) < j → (j : ℕ) < m →
      moment c (fun a => weight i a * weight j a) = 0) :
    ∃ d : Fin 8 → ℤ,
      (∀ j, -(c j) ≤ d j ∧ d j ≤ c j ∧ (c j + d j) % 2 = 0) ∧
      (∀ i : Fin 4, (i : ℕ) < m → moment d (weight i) = 0) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h6 := hc 6
  have h7 := hc 7
  interval_cases m
  · exact ⟨c, fun j => by have := hc j; omega, fun i hi => by omega⟩
  · have z1 := hzero 1 3 (by decide) (by decide)
    have z2 := hzero 2 2 (by decide) (by decide)
    have z3 := hzero 3 2 (by decide) (by decide)
    have z4 := hzero 4 1 (by decide) (by decide)
    have z5 := hzero 5 1 (by decide) (by decide)
    have z6 := hzero 6 1 (by decide) (by decide)
    have z7 := hzero 7 1 (by decide) (by decide)
    simp [moment, fin8Sum] at hnc
    refine ⟨fun _ => 0, ?_, by simp [moment]⟩
    intro j
    fin_cases j <;> dsimp <;> omega
  · have z1 := hzero 1 3 (by decide) (by decide)
    have z2 := hzero 2 2 (by decide) (by decide)
    have z3 := hzero 3 2 (by decide) (by decide)
    have z5 := hzero 5 3 (by decide) (by decide)
    have z6 := hzero 6 2 (by decide) (by decide)
    have z7 := hzero 7 2 (by decide) (by decide)
    have e01 := hpair 0 1 (by decide) (by decide)
    simp only [moment, fin8Sum, mul_one] at hnc
    rw [moment, fin8Sum] at e01
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (1 : ℤ) + c 3 * (1 : ℤ) + c 4 * (-1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (-1 : ℤ) = 0 at e01
    simp only [mul_one, mul_neg_one] at e01
    refine ⟨fun _ => 0, ?_, by simp [moment]⟩
    intro j
    fin_cases j <;> dsimp <;> omega
  · have z1 := hzero 1 3 (by decide) (by decide)
    have z3 := hzero 3 3 (by decide) (by decide)
    have z5 := hzero 5 3 (by decide) (by decide)
    have z7 := hzero 7 3 (by decide) (by decide)
    have e01 := hpair 0 1 (by decide) (by decide)
    have e02 := hpair 0 2 (by decide) (by decide)
    have e12 := hpair 1 2 (by decide) (by decide)
    rw [moment, fin8Sum] at e01
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (1 : ℤ) + c 3 * (1 : ℤ) + c 4 * (-1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (-1 : ℤ) = 0 at e01
    simp only [mul_one, mul_neg_one] at e01
    rw [moment, fin8Sum] at e02
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (-1 : ℤ) + c 3 * (-1 : ℤ) + c 4 * (1 : ℤ) + c 5 * (1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (-1 : ℤ) = 0 at e02
    simp only [mul_one, mul_neg_one] at e02
    rw [moment, fin8Sum] at e12
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (-1 : ℤ) + c 3 * (-1 : ℤ) + c 4 * (-1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (1 : ℤ) + c 7 * (1 : ℤ) = 0 at e12
    simp only [mul_one, mul_neg_one] at e12
    have eqs : c 2 = c 0 ∧ c 4 = c 0 ∧ c 6 = c 0 := by omega
    let v : Fin 8 → ℤ := ![1,0,-1,0,-1,0,1,0]
    refine ⟨fun j => v j * (c 0 % 2), ?_, ?_⟩
    · intro j
      fin_cases j
      · change -(c 0) ≤ (1 : ℤ) * (c 0 % 2) ∧ (1 : ℤ) * (c 0 % 2) ≤ c 0 ∧ (c 0 + (1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 1) ≤ (0 : ℤ) * (c 0 % 2) ∧ (0 : ℤ) * (c 0 % 2) ≤ c 1 ∧ (c 1 + (0 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 2) ≤ (-1 : ℤ) * (c 0 % 2) ∧ (-1 : ℤ) * (c 0 % 2) ≤ c 2 ∧ (c 2 + (-1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 3) ≤ (0 : ℤ) * (c 0 % 2) ∧ (0 : ℤ) * (c 0 % 2) ≤ c 3 ∧ (c 3 + (0 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 4) ≤ (-1 : ℤ) * (c 0 % 2) ∧ (-1 : ℤ) * (c 0 % 2) ≤ c 4 ∧ (c 4 + (-1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 5) ≤ (0 : ℤ) * (c 0 % 2) ∧ (0 : ℤ) * (c 0 % 2) ≤ c 5 ∧ (c 5 + (0 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 6) ≤ (1 : ℤ) * (c 0 % 2) ∧ (1 : ℤ) * (c 0 % 2) ≤ c 6 ∧ (c 6 + (1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 7) ≤ (0 : ℤ) * (c 0 % 2) ∧ (0 : ℤ) * (c 0 % 2) ≤ c 7 ∧ (c 7 + (0 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
    · intro i hi
      have hv : moment v (weight i) = 0 := by
        fin_cases i
        · decide
        · decide
        · decide
        · exact False.elim ((by decide : ¬ (3 : ℕ) < 3) hi)
      calc
        _ = moment v (weight i) * (c 0 % 2) := by
          simp only [moment, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hv, zero_mul]
  · have e01 := hpair 0 1 (by decide) (by decide)
    have e02 := hpair 0 2 (by decide) (by decide)
    have e03 := hpair 0 3 (by decide) (by decide)
    have e12 := hpair 1 2 (by decide) (by decide)
    have e13 := hpair 1 3 (by decide) (by decide)
    have e23 := hpair 2 3 (by decide) (by decide)
    simp only [moment, fin8Sum, mul_one] at hnc
    rw [moment, fin8Sum] at e01
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (1 : ℤ) + c 3 * (1 : ℤ) + c 4 * (-1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (-1 : ℤ) = 0 at e01
    simp only [mul_one, mul_neg_one] at e01
    rw [moment, fin8Sum] at e02
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (-1 : ℤ) + c 3 * (-1 : ℤ) + c 4 * (1 : ℤ) + c 5 * (1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (-1 : ℤ) = 0 at e02
    simp only [mul_one, mul_neg_one] at e02
    rw [moment, fin8Sum] at e03
    change c 0 * (1 : ℤ) + c 1 * (-1 : ℤ) + c 2 * (1 : ℤ) + c 3 * (-1 : ℤ) + c 4 * (1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (1 : ℤ) + c 7 * (-1 : ℤ) = 0 at e03
    simp only [mul_one, mul_neg_one] at e03
    rw [moment, fin8Sum] at e12
    change c 0 * (1 : ℤ) + c 1 * (1 : ℤ) + c 2 * (-1 : ℤ) + c 3 * (-1 : ℤ) + c 4 * (-1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (1 : ℤ) + c 7 * (1 : ℤ) = 0 at e12
    simp only [mul_one, mul_neg_one] at e12
    rw [moment, fin8Sum] at e13
    change c 0 * (1 : ℤ) + c 1 * (-1 : ℤ) + c 2 * (1 : ℤ) + c 3 * (-1 : ℤ) + c 4 * (-1 : ℤ) + c 5 * (1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (1 : ℤ) = 0 at e13
    simp only [mul_one, mul_neg_one] at e13
    rw [moment, fin8Sum] at e23
    change c 0 * (1 : ℤ) + c 1 * (-1 : ℤ) + c 2 * (-1 : ℤ) + c 3 * (1 : ℤ) + c 4 * (1 : ℤ) + c 5 * (-1 : ℤ) + c 6 * (-1 : ℤ) + c 7 * (1 : ℤ) = 0 at e23
    simp only [mul_one, mul_neg_one] at e23
    have eqs : c 3 = c 0 ∧ c 5 = c 0 ∧ c 6 = c 0 ∧
        c 2 = c 1 ∧ c 4 = c 1 ∧ c 7 = c 1 := by omega
    have hdiv := h8 rfl
    have hp : c 1 % 2 = c 0 % 2 := by omega
    let v : Fin 8 → ℤ := ![1,-1,-1,1,-1,1,1,-1]
    refine ⟨fun j => v j * (c 0 % 2), ?_, ?_⟩
    · intro j
      fin_cases j
      · change -(c 0) ≤ (1 : ℤ) * (c 0 % 2) ∧ (1 : ℤ) * (c 0 % 2) ≤ c 0 ∧ (c 0 + (1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 1) ≤ (-1 : ℤ) * (c 0 % 2) ∧ (-1 : ℤ) * (c 0 % 2) ≤ c 1 ∧ (c 1 + (-1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 2) ≤ (-1 : ℤ) * (c 0 % 2) ∧ (-1 : ℤ) * (c 0 % 2) ≤ c 2 ∧ (c 2 + (-1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 3) ≤ (1 : ℤ) * (c 0 % 2) ∧ (1 : ℤ) * (c 0 % 2) ≤ c 3 ∧ (c 3 + (1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 4) ≤ (-1 : ℤ) * (c 0 % 2) ∧ (-1 : ℤ) * (c 0 % 2) ≤ c 4 ∧ (c 4 + (-1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 5) ≤ (1 : ℤ) * (c 0 % 2) ∧ (1 : ℤ) * (c 0 % 2) ≤ c 5 ∧ (c 5 + (1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 6) ≤ (1 : ℤ) * (c 0 % 2) ∧ (1 : ℤ) * (c 0 % 2) ≤ c 6 ∧ (c 6 + (1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
      · change -(c 7) ≤ (-1 : ℤ) * (c 0 % 2) ∧ (-1 : ℤ) * (c 0 % 2) ≤ c 7 ∧ (c 7 + (-1 : ℤ) * (c 0 % 2)) % 2 = 0
        omega
    · intro i hi
      have hv : moment v (weight i) = 0 := by
        fin_cases i <;> decide
      calc
        _ = moment v (weight i) * (c 0 % 2) := by
          simp only [moment, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hv, zero_mul]

def column {n : ℕ} (A : Fin 4 → Fin n → Bool) (k : Fin n) : Fin 8 :=
  pat (A 1 k == A 0 k) (A 2 k == A 0 k) (A 3 k == A 0 k)

theorem weightColumn {n : ℕ} (A : Fin 4 → Fin n → Bool) (k : Fin n) (i : Fin 4) :
    weight i (column A k) = sgn (A i k == A 0 k) := by
  fin_cases i
  · simp [weight, sgn]
  · exact xp _ _ _
  · exact yp _ _ _
  · exact zp _ _ _

theorem extend {n m : ℕ} (hn : 4 ∣ n) (hm : m ≤ 4) (h8 : m = 4 → 8 ∣ n)
    (M : Fin m → Fin n → Bool) (hM : Ortho M) :
    ∃ r : Fin n → Bool, ∀ i, dot r (M i) = 0 := by
  by_cases hm0 : 0 < m
  swap
  · exact ⟨fun _ => true, fun i => by have := i.isLt; omega⟩
  let A (i : Fin 4) : Fin n → Bool :=
    if h : (i : ℕ) < m then M ⟨i, h⟩ else M ⟨0, hm0⟩
  let p := column A
  have hA0 (k : Fin n) : A 0 k = M ⟨0, hm0⟩ k := congrFun (dif_pos hm0) k
  have hA (i : Fin 4) (hi : (i : ℕ) < m) : A i = M ⟨i, hi⟩ := dif_pos hi
  obtain ⟨d, hd, hdm⟩ := chooseCounts m n (count p) hm hn h8
    (fun _ => Int.natCast_nonneg _) (by rw [countMoment]; simp) (by
      intro j i hi hij
      have he : fiber p j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hp := (Finset.mem_filter.mp hk).2
        rw [← hp, weightColumn] at hij
        have hAi : A i k = A 0 k := by
          rw [hA0]
          exact congrFun (dif_neg (not_lt.mpr hi)) k
        simp [hAi, sgn] at hij
      simp [count, he]) (by
        intro i j hij hj
        have hi := lt_trans hij hj
        have hne : (⟨i, hi⟩ : Fin m) ≠ ⟨j, hj⟩ := by
          intro e
          exact (ne_of_lt hij) (congrArg (Fin.val : Fin m → ℕ) e)
        calc
          _ = dot (A i) (A j) := by
            rw [countMoment, dot]
            apply Finset.sum_congr rfl
            intro k _
            change weight i (column A k) * weight j (column A k) = _
            rw [weightColumn, weightColumn, sgn_eq, sgn_eq]
            calc
              _ = sgn (A i k) * sgn (A j k) * (sgn (A 0 k) * sgn (A 0 k)) := by ring
              _ = _ := by rw [sgn_sq, mul_one]
          _ = 0 := by rw [hA i hi, hA j hj]; exact hM _ _ hne)
  obtain ⟨u, hu⟩ := chooseSigns p d hd
  refine ⟨fun k => u k == A 0 k, fun i => ?_⟩
  let j : Fin 4 := ⟨i, by omega⟩
  have hj : (j : ℕ) < m := i.isLt
  calc
    _ = ∑ k, sgn (u k) * weight j (p k) := by
      apply Finset.sum_congr rfl
      intro k _
      change sgn (u k == A 0 k) * sgn (M i k) =
        sgn (u k) * weight j (column A k)
      rw [weightColumn, sgn_eq, sgn_eq, hA j hj]
      change sgn (u k) * sgn (A 0 k) * sgn (M i k) =
        sgn (u k) * (sgn (M i k) * sgn (A 0 k))
      ring
    _ = 0 := (hu (weight j)).trans (hdm j hj)

def walsh (i j : Fin 4) : ℤ :=
  (![![1,1,1,1], ![1,1,-1,-1], ![1,-1,1,-1], ![1,-1,-1,1]] : Fin 4 → Fin 4 → ℤ) i j

theorem walshSign (i j : Fin 4) : sgn (decide (walsh i j = 1)) = walsh i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem walshOrtho (i j : Fin 4) (hij : i ≠ j) :
    (∑ k, walsh i k * walsh j k) = 0 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem witness (n : ℕ) (hn : n % 8 = 4) :
    ∃ M : Fin 4 → Fin n → Bool, Nonextendable M := by
  obtain ⟨q, rfl⟩ : 4 ∣ n := by omega
  let e : Fin 4 × Fin q ≃ Fin (4 * q) := finProdFinEquiv
  let M (i : Fin 4) (k : Fin (4 * q)) := decide (walsh i (e.symm k).1 = 1)
  have hm (i : Fin 4) (k : Fin 4 × Fin q) : sgn (M i (e k)) = walsh i k.1 := by
    simpa only [M, e.symm_apply_apply] using walshSign i k.1
  refine ⟨M, ?_, ?_⟩
  · intro i j hij
    unfold dot
    rw [← e.sum_comp (fun k => sgn (M i k) * sgn (M j k)), Fintype.sum_prod_type]
    simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, walshOrtho i j hij, mul_zero]
  · rintro ⟨r, hr⟩
    let a (j : Fin 4) : ℤ := ∑ k : Fin q, sgn (r (e (j, k)))
    have ha (i : Fin 4) : (∑ j, a j * walsh i j) = 0 := by
      have h := hr i
      unfold dot at h
      rw [← e.sum_comp (fun k => sgn (r k) * sgn (M i k)), Fintype.sum_prod_type] at h
      simpa only [hm, ← Finset.sum_mul, a] using h
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    have h3 := ha 3
    rw [fin4Sum] at h0 h1 h2 h3
    change a 0 * (1 : ℤ) + a 1 * (1 : ℤ) + a 2 * (1 : ℤ) + a 3 * (1 : ℤ) = 0 at h0
    change a 0 * (1 : ℤ) + a 1 * (1 : ℤ) + a 2 * (-1 : ℤ) + a 3 * (-1 : ℤ) = 0 at h1
    change a 0 * (1 : ℤ) + a 1 * (-1 : ℤ) + a 2 * (1 : ℤ) + a 3 * (-1 : ℤ) = 0 at h2
    change a 0 * (1 : ℤ) + a 1 * (-1 : ℤ) + a 2 * (-1 : ℤ) + a 3 * (1 : ℤ) = 0 at h3
    simp only [mul_one, mul_neg_one] at h0 h1 h2 h3
    have hz : a 0 = 0 := by omega
    have hpar : a 0 = 2 * (∑ k : Fin q, if r (e (0,k)) then (1 : ℤ) else 0) - q := by
      have hq : (q : ℤ) = ∑ _ : Fin q, (1 : ℤ) := by simp
      conv_rhs => rw [hq]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      cases r (e (0,k)) <;> decide
    omega

end OMA.HadamardC2

open OMA.HadamardC2

theorem OMA.solution : type_of% @OMA.S_mo_160530_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn _ m hm M hM
    exact extend hn (by omega) (by omega) M hM
  · intro n hn _
    refine ⟨?_, witness n⟩
    rintro ⟨M, hM, hx⟩
    by_contra h
    exact hx (extend hn (by decide) (fun _ => by omega) M hM)
  · intro n hn
    refine ⟨witness n hn, ?_⟩
    intro m hm
    obtain ⟨M, hM, hx⟩ := hm
    by_contra h
    exact hx (extend (by omega) (by omega) (by omega) M hM)
  · intro n hn _ m hm
    obtain ⟨M, hM, hx⟩ := hm
    by_contra h
    exact hx (extend (by omega) (by omega) (fun _ => hn) M hM)
