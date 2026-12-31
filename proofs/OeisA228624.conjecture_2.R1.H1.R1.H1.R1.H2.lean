import OMAReductions.R_OeisA228624_conjecture_2_R1_H1_R1_H1_R1

-- Step OeisA228624.conjecture_2.R1.H1.R1.H1.R1.H2
-- Two-vector Hankel invertibility certificates over ZMod 2 for 326 < n ≤ 476.

/-!
We prove that for every `n` with `326 < n ≤ 476`, there exists `k ≤ n` with `n - k ≤ 2 * n.log2`
(here `n.log2 = 8`, so `n - k ≤ 16`) such that the leading `k × k` cube-sum Hankel matrix over
`ZMod 2` has nonzero determinant.

Ten values of `k` cover the entire band `(326, 476]`:
`327, 342, 356, 373, 389, 406, 423, 440, 455, 471`.

For each `k`, we certify invertibility of the Hankel matrix `H` over `ZMod 2` using only two
vectors `u, q : Fin k → ZMod 2` satisfying `H u = e_{k-1}` and `(H q)_i = h_{i+k}`:
the shift recurrence `v' = shift_right(v) - v_{k-1} q`, `w = v' - (H v')_{k-1} u` steps any
solution of `H v = e_r` (`r > 0`) to a solution of `H w = e_{r-1}`, so downward induction on `r`
yields a right inverse of `H` and hence `det H ≠ 0`.

Each vector is stored bit-reversed as a single `k`-bit natural number, so checking `H u = e_{k-1}`
and `(H q)_i = h_{i+k}` reduces to XORing the eight shifted copies corresponding to the cubes
`8, 27, 64, 125, 216, 343, 512, 729` and masking to `k` bits.
-/

namespace OMA.A228624_conj2_H2

private def cubeList : List ℕ := [8, 27, 64, 125, 216, 343, 512, 729]

private lemma exists_cube_iff {s : ℕ} (hlo : 2 ≤ s) (hhi : s < 1000) :
    (∃ m ≤ s, m ^ 3 = s) ↔ s ∈ cubeList := by
  constructor
  · rintro ⟨m, _, rfl⟩
    have hm1 : 2 ≤ m := by
      by_contra h
      have : m ≤ 1 := by omega
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hm2 : m < 10 := by
      by_contra h
      have : 10 ≤ m := by omega
      have hpow : 10 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left this 3
      omega
    have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cubeList]
  · intro hs
    simp only [cubeList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩,
            ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩]

private def hval (t : ℕ) : ZMod 2 :=
  if t + 2 ∈ cubeList then 1 else 0

private def Hmat (k : ℕ) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  fun i j => hval (i.val + j.val)

private lemma cube_mat_eq (k : ℕ) (hk : k ≤ 476) :
    (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) = Hmat k := by
  ext i j
  simp only [Hmat, hval, exists_cube_iff (s := i.val + j.val + 2) (by omega) (by omega)]

/-- Two-vector Hankel invertibility criterion over `ZMod 2`. -/
private lemma hankel_det_ne_zero (k : ℕ) (hk : 0 < k) (h : ℕ → ZMod 2)
    (u q : Fin k → ZMod 2)
    (hu : ∀ i : Fin k, ∑ j : Fin k, h (i.val + j.val) * u j =
      if i.val = k - 1 then 1 else 0)
    (hq : ∀ i : Fin k, ∑ j : Fin k, h (i.val + j.val) * q j = -h (i.val + k)) :
    (Matrix.of (fun i j : Fin k => h (i.val + j.val))).det ≠ 0 := by
  have hcol : ∀ d : ℕ, d < k →
      ∃ v : Fin k → ZMod 2, ∀ i : Fin k, ∑ j : Fin k, h (i.val + j.val) * v j =
        if i.val = k - 1 - d then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨u, ?_⟩
      simpa using hu
    | succ d ih =>
      intro hd
      obtain ⟨v, hv⟩ := ih (by omega)
      let v' : Fin k → ZMod 2 := fun j =>
        (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) - v ⟨k - 1, by omega⟩ * q j
      let c : ZMod 2 := ∑ j : Fin k, h (k - 1 + j.val) * v' j
      refine ⟨fun j => v' j - c * u j, fun i => ?_⟩
      have hsplit : ∑ j : Fin k, h (i.val + j.val) * (v' j - c * u j) =
          (∑ j : Fin k, h (i.val + j.val) * v' j) -
            c * (∑ j : Fin k, h (i.val + j.val) * u j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      rw [hsplit, hu i]
      by_cases hi : i.val = k - 1
      · have hne : k - 1 ≠ k - 1 - (d + 1) := by omega
        simp only [hi, ↓reduceIte, mul_one, if_neg hne]
        change c - c = 0
        exact sub_self c
      · have hilt : i.val + 1 < k := by omega
        simp only [hi, ↓reduceIte, mul_zero, sub_zero]
        have hv' : ∑ j : Fin k, h (i.val + j.val) * v' j =
            (∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) -
            v ⟨k - 1, by omega⟩ * (∑ j : Fin k, h (i.val + j.val) * q j) := by
          simp_rw [v', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
        rw [hv', hq i]
        have hshift :
            (∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) +
            h (i.val + k) * v ⟨k - 1, by omega⟩ =
            ∑ m : Fin k, h (i.val + 1 + m.val) * v m := by
          let f : Fin k → ZMod 2 := fun m => h (i.val + 1 + m.val) * v m
          have hlhs : ∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) =
              ∑ m : Fin k, if m.val < k - 1 then f m else 0 := by
            have h1 : ∀ j : Fin k,
                h (i.val + j.val) * (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) =
                if hj : 0 < j.val then h (i.val + 1 + (j.val - 1)) * v ⟨j.val - 1, by omega⟩
                else 0 := by
              intro j
              by_cases hj : 0 < j.val
              · simp only [hj, ↓reduceDIte]
                have : i.val + j.val = i.val + 1 + (j.val - 1) := by omega
                rw [this]
              · simp [hj]
            simp_rw [h1]
            let g : ℕ → ZMod 2 := fun m =>
              if hm : m < k then h (i.val + 1 + m) * v ⟨m, hm⟩ else 0
            have eq1 : ∑ j : Fin k, (if hj : 0 < j.val then
                h (i.val + 1 + (j.val - 1)) * v ⟨j.val - 1, by omega⟩ else 0) =
                ∑ j ∈ Finset.range k, if 0 < j then g (j - 1) else 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : 0 < j.val
              · simp only [hj, ↓reduceDIte, ↓reduceIte, g]
                have hlt' : j.val - 1 < k := by omega
                simp [hlt']
              · simp [hj]
            have eq2 : ∑ m : Fin k, (if m.val < k - 1 then f m else 0) =
                ∑ m ∈ Finset.range (k - 1), g m := by
              have hr : ∑ m ∈ Finset.range k, (if m < k - 1 then g m else 0) =
                  ∑ m ∈ Finset.range (k - 1), g m := by
                rw [← Finset.sum_filter]
                congr 1
                ext m
                simp only [Finset.mem_filter, Finset.mem_range]
                omega
              rw [← hr, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hm : m.val < k - 1
              · simp [hm, f, g, m.isLt]
              · simp [hm]
            rw [eq1, eq2]
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, Finset.sum_range_succ']
            simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos', Nat.add_sub_cancel]
          rw [hlhs]
          have hlast : ∑ m : Fin k, f m =
              (∑ m : Fin k, if m.val < k - 1 then f m else 0) + f ⟨k - 1, by omega⟩ := by
            have : ∀ m : Fin k, f m = (if m.val < k - 1 then f m else 0) +
                (if m.val = k - 1 then f m else 0) := by
              intro m
              by_cases hm : m.val < k - 1
              · have hne' : m.val ≠ k - 1 := by omega
                simp [hm, hne']
              · have heq' : m.val = k - 1 := by omega
                simp [heq']
            rw [show (∑ m : Fin k, f m) = ∑ m : Fin k,
                ((if m.val < k - 1 then f m else 0) + (if m.val = k - 1 then f m else 0)) from
                Finset.sum_congr rfl fun m _ => this m, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
            · simp
            · intro m _ hm
              have : m.val ≠ k - 1 := fun h => hm (Fin.ext h)
              simp [this]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          have hf_last : f ⟨k - 1, by omega⟩ = h (i.val + k) * v ⟨k - 1, by omega⟩ := by
            simp only [f]
            congr 2
            omega
          rw [hlast, hf_last]
        have hsub : (∑ j : Fin k, h (i.val + j.val) *
            (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) -
            v ⟨k - 1, by omega⟩ * -h (i.val + k) =
            (∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) +
            h (i.val + k) * v ⟨k - 1, by omega⟩ := by ring
        rw [hsub, hshift, hv ⟨i.val + 1, hilt⟩]
        by_cases heq : i.val = k - 1 - (d + 1)
        · have h1 : i.val + 1 = k - 1 - d := by omega
          rw [if_pos h1, if_pos heq]
        · have h1 : i.val + 1 ≠ k - 1 - d := by omega
          rw [if_neg h1, if_neg heq]
  let B : Matrix (Fin k) (Fin k) (ZMod 2) := fun j r =>
    Classical.choose (hcol (k - 1 - r.val) (by omega)) j
  have hHB : Matrix.of (fun i j : Fin k => h (i.val + j.val)) * B = 1 := by
    ext i r
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hr := Classical.choose_spec (hcol (k - 1 - r.val) (by omega)) i
    simp only [Matrix.of_apply, B] at hr ⊢
    rw [hr]
    have hidx : k - 1 - (k - 1 - r.val) = r.val := by omega
    rw [hidx]
    by_cases h_eq : i = r
    · subst h_eq; simp
    · have : i.val ≠ r.val := Fin.val_ne_of_ne h_eq
      simp [h_eq, this]
  intro h0
  have hdet := congrArg Matrix.det hHB
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet
  exact zero_ne_one hdet

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private lemma b2z_foldl_xor (l : List Bool) (init : Bool) :
    b2z (l.foldl xor init) = b2z init + (l.map b2z).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, b2z_xor, add_assoc]

private lemma testBit_foldl_xor {α : Type*} (l : List α) (f : α → ℕ) (init i : ℕ) :
    (l.foldl (fun acc x => acc ^^^ f x) init).testBit i =
      l.foldl (fun b x => xor b ((f x).testBit i)) (init.testBit i) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_xor]

private def shiftTerm (r k c : ℕ) : ℕ :=
  if c ≤ k + 1 then r >>> (k + 1 - c) else r <<< (c - k - 1)

private def applyCubes (r k : ℕ) : ℕ :=
  (cubeList.foldl (fun acc c => acc ^^^ shiftTerm r k c) 0) &&& ((1 <<< k) - 1)

private def rhsQ (k : ℕ) : ℕ :=
  cubeList.foldl (fun acc c => if k + 2 ≤ c ∧ c < 2 * k + 2 then acc ^^^ (1 <<< (c - k - 2)) else acc) 0

private lemma testBit_shiftTerm {r k c i : ℕ} (hr : r < 2 ^ k) (hi : i < k) :
    (shiftTerm r k c).testBit i =
      (if i + 2 ≤ c ∧ c - i - 2 < k then r.testBit (k - 1 - (c - i - 2)) else false) := by
  unfold shiftTerm
  by_cases hc : c ≤ k + 1
  · simp only [hc, ↓reduceIte, Nat.testBit_shiftRight]
    by_cases hcond : i + 2 ≤ c
    · have hj : c - i - 2 < k := by omega
      simp only [hcond, hj, and_self, ↓reduceIte]
      congr 1; omega
    · have hnot : ¬ (i + 2 ≤ c ∧ c - i - 2 < k) := fun h => hcond h.1
      simp only [hnot, ↓reduceIte]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp only [hc, ↓reduceIte, Nat.testBit_shiftLeft]
    by_cases hge : c - k - 1 ≤ i
    · have hcond : i + 2 ≤ c ∧ c - i - 2 < k := by omega
      simp only [hcond, and_self, ↓reduceIte, ge_iff_le, hge, decide_true, Bool.true_and]
      congr 1; omega
    · have hnot : ¬ (i + 2 ≤ c ∧ c - i - 2 < k) := by omega
      simp only [hnot, ↓reduceIte, ge_iff_le, hge, decide_false, Bool.false_and]

private lemma testBit_applyCubes {r k i : ℕ} (hr : r < 2 ^ k) (hi : i < k) :
    b2z ((applyCubes r k).testBit i) =
      ∑ j : Fin k, hval (i + j.val) * b2z (r.testBit (k - 1 - j.val)) := by
  unfold applyCubes
  rw [Nat.testBit_and]
  have hmask : ((1 <<< k) - 1).testBit i = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [hmask, Bool.and_true, testBit_foldl_xor, Nat.zero_testBit]
  have hmap_eq : ∀ (l : List ℕ) (init : Bool),
      l.foldl (fun b c => xor b ((shiftTerm r k c).testBit i)) init =
        (l.map (fun c => (shiftTerm r k c).testBit i)).foldl xor init := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons a t ih => simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [hmap_eq, b2z_foldl_xor]
  rw [show b2z false = 0 from rfl, zero_add, List.map_map]
  have hnodup : cubeList.Nodup := by decide
  rw [show (cubeList.map (b2z ∘ fun c => (shiftTerm r k c).testBit i)).sum =
      (cubeList.map (fun c => b2z ((shiftTerm r k c).testBit i))).sum from rfl,
      ← List.sum_toFinset (fun c => b2z ((shiftTerm r k c).testBit i)) hnodup]
  have hterm : ∀ c ∈ cubeList.toFinset,
      b2z ((shiftTerm r k c).testBit i) =
        if i + 2 ≤ c ∧ c - i - 2 < k then b2z (r.testBit (k - 1 - (c - i - 2))) else 0 := by
    intro c _
    rw [testBit_shiftTerm hr hi]
    split <;> simp [b2z]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hrhs : ∑ j : Fin k, hval (i + j.val) * b2z (r.testBit (k - 1 - j.val)) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => i + j.val + 2 ∈ cubeList),
        b2z (r.testBit (k - 1 - j.val)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hval
    by_cases hc : i + j.val + 2 ∈ cubeList <;> simp [hc]
  rw [hrhs]
  refine Finset.sum_bij (fun c hc => ⟨c - i - 2, by
      simp only [Finset.mem_filter, List.mem_toFinset] at hc; omega⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hc ⊢
    have heq : i + (c - i - 2) + 2 = c := by omega
    rw [heq]; exact hc.1
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, List.mem_toFinset] at hc₁ hc₂
    have hv : c₁ - i - 2 = c₂ - i - 2 := congrArg Fin.val heq
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨i + j.val + 2, ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hj, by omega, by omega⟩
    · apply Fin.ext; change i + j.val + 2 - i - 2 = j.val; omega
  · intro c _
    rfl

private lemma testBit_rhsQ {k i : ℕ} (hi : i < k) :
    b2z ((rhsQ k).testBit i) = hval (i + k) := by
  unfold rhsQ hval
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc c => if k + 2 ≤ c ∧ c < 2 * k + 2
        then acc ^^^ (1 <<< (c - k - 2)) else acc) init).testBit i =
      l.foldl (fun b c => xor b (if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)) (init.testBit i) := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      split_ifs with ha
      · rw [ih, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp only [eq_comm (a := i)]
      · rw [Bool.xor_false]; exact ih init
  rw [hfold, Nat.zero_testBit]
  have hmap_eq : ∀ (l : List ℕ) (init : Bool),
      l.foldl (fun b c => xor b (if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)) init =
      (l.map (fun c => if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)).foldl xor init := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons a t ih => simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [hmap_eq, b2z_foldl_xor]
  rw [show b2z false = 0 from rfl, zero_add, List.map_map]
  have hnodup : cubeList.Nodup := by decide
  rw [show (cubeList.map (b2z ∘ fun c => if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)).sum =
      (cubeList.map (fun c => b2z (if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false))).sum from rfl,
      ← List.sum_toFinset _ hnodup]
  by_cases hmem : i + k + 2 ∈ cubeList
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (i + k + 2)]
    · have hcond : k + 2 ≤ i + k + 2 ∧ i + k + 2 < 2 * k + 2 := by omega
      have heq : i = i + k + 2 - k - 2 := by omega
      rw [if_pos hcond, decide_eq_true heq]; rfl
    · intro c _ hc
      by_cases hcond : k + 2 ≤ c ∧ c < 2 * k + 2
      · have hne : i ≠ c - k - 2 := by omega
        rw [if_pos hcond, decide_eq_false hne]; rfl
      · rw [if_neg hcond]; rfl
    · intro hnot; exact (hnot (List.mem_toFinset.mpr hmem)).elim
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' : c ∈ cubeList := List.mem_toFinset.mp hc
    by_cases hcond : k + 2 ≤ c ∧ c < 2 * k + 2
    · have hne : i ≠ c - k - 2 := by
        intro heq
        apply hmem
        have : i + k + 2 = c := by omega
        rw [this]; exact hc'
      rw [if_pos hcond, decide_eq_false hne]; rfl
    · rw [if_neg hcond]; rfl

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x
  · change -(0 : ZMod 2) = 0; simp
  · change -(1 : ZMod 2) = 1; decide

private lemma cert_k (k : ℕ) (hk : 0 < k) (ru rq : ℕ)
    (hru_lt : ru < 2 ^ k) (hrq_lt : rq < 2 ^ k)
    (hru : applyCubes ru k = 1 <<< (k - 1))
    (hrq : applyCubes rq k = rhsQ k) :
    (Hmat k).det ≠ 0 := by
  refine hankel_det_ne_zero k hk hval
    (fun j => b2z (ru.testBit (k - 1 - j.val)))
    (fun j => b2z (rq.testBit (k - 1 - j.val))) ?_ ?_
  · intro i
    rw [← testBit_applyCubes hru_lt i.isLt, hru, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hi : i.val = k - 1 <;> simp [b2z, hi, eq_comm]
  · intro i
    rw [← testBit_applyCubes hrq_lt i.isLt, hrq, testBit_rhsQ i.isLt, zmod2_neg_eq]

private lemma det_ne_zero_327 : (Hmat 327).det ≠ 0 :=
  cert_k 327 (by norm_num)
    0x7fdf58bc5a914db62f16a45c9660d222450c2e8eb5229b6c5e2d48a6db178b522e4b3069115d594ffb
    0x62e36127af67c71849ebd9fd9a7e5e03939e7cfc5ecf8e3093d7b3e38c24f5ecfecd3f2f01ab2c5f59
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_342 : (Hmat 342).det ≠ 0 :=
  cert_k 342 (by norm_num)
    0x110eb12ce8f843ac4b3a3e12cac4eb129bbac4a2ad58875896747c21d6259d1f09656275895cd3d37dbe54
    0x38af32de8fccabccb7a3f32de6cbb32d32eccb42901c57996f47e655e65bd1f996f365d996a1d9577fc7c2
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_356 : (Hmat 356).det ≠ 0 :=
  cert_k 356 (by norm_num)
    0x45583135560c6fbc4d558313441573ca055cf2900022ac189aab0637de26aac189a20ab9e547f6487d561d39b
    0x889002222400cc488889002200226604889981000044480111120066244444801100113302ccdcc2a22422e84
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_373 : (Hmat 373).det ≠ 0 :=
  cert_k 373 (by norm_num)
    0x6168005b0b0026176ce2c005a8db33d1616ef4400030b4002d8580130bb6716002d46d99e8d1df7a7b0b187c177a2
    0x1692fcfd148b341ae203a2cfd4e71f4a2293ba8d000b497e7e8a459a0d7101d167ea738fa507db21bb948e90a5dd46
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_389 : (Hmat 389).det ≠ 0 :=
  cert_k 389 (by norm_num)
    0x12075ec76593e420e9eab1e648d1a240cbeeb067aa3303af63b2c9f21074f558f32468d12077f006f4b08a65f75833d51d
    0x1f4b762bd9456fd89e5a6d4a9f4953e07a0a2958782aa5bb15eca2b7ec4f2d36a54fa4a9f0224e6287e5503d0514ac3c12
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_406 : (Hmat 406).det ≠ 0 :=
  cert_k 406 (by norm_num)
    0x41c29f48da342d1f3629668651ae6342e711c83fd72abd2fa46d1a168f9b14b34328d731a1324a7b5731a17388e41feb852e3
    0x3fc0afdefadd79251e0fb192a7dff8333f06d3620d89cd4cef7d6ebc928f07d8c953effc19a043c66ffc199f8369b106cb168d
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_423 : (Hmat 423).det ≠ 0 :=
  cert_k 423 (by norm_num)
    0xf50b016c6dbfeba8e1a370663508e401ae7037d03f7e7921f496dff5d470d1b8331a84720022331a847200d7381be81f827e50a15
    0x4833b76d22510e075d536cd87b54b5a3fc3f158ef101e031af28288703aea9b66c3daa5ad1b62c3daa5ad1fe1f8ac77892fcf50cdc
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_440 : (Hmat 440).det ≠ 0 :=
  cert_k 440 (by norm_num)
    0xafec0b5b3646c863eff16d46cf54c2f0329ed9e2ae7da2590600748c31f7f8b6a367aa6178b6a367aa6178194f6cf157152a2e55cdabf4
    0xe35b558a952bbf03e3308b46e4bcdb314df04fa9f16633f789c8e7a281f19845a3725e6d9845a3725e6d98a6f827d4f88bcf2ea641393e
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_455 : (Hmat 455).det ≠ 0 :=
  cert_k 455 (by norm_num)
    0x7f7a0e158715b9ee701f4d989c2e701fb36c80057e34c0b0603be5259b680fa6cc4e17380fa6cc4e17380fd9b64002bf05bedbb57c37fcb628
    0x77cdff2a1726408929cea504468929ce4a9fb8dd0782cb8deb404dac531fe75282234494e75282234494e7254fdc6e83dc96b93f25ef460bc5
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma det_ne_zero_471 : (Hmat 471).det ≠ 0 :=
  cert_k 471 (by norm_num)
    0x4f38cf0b7048ae5aae6d3a88ae5aae6da4f9304c4efcf84c6c963bd9f6ad772944572d57369d44572d5736d27c9826276db215f4970fc76dfd20da
    0xfa731f56d5dabd0b349415dabd0b3495e13c83a69f209b2aea8eb4d64474fd7aed5e859a4a0aed5e859a4af09e41d34faed152a0f22cc460f75bb
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma log2_eq_eight {n : ℕ} (hlo : 326 < n) (hhi : n ≤ 476) : n.log2 = 8 := by
  rw [Nat.log2_eq_iff (by omega)]
  constructor <;> omega

end OMA.A228624_conj2_H2

open OMA.A228624_conj2_H2 in
theorem OMA.solution : OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H1_R1.H2 := by
  intro n hlo hhi
  have hlog : n.log2 = 8 := log2_eq_eight hlo hhi
  rw [hlog]
  by_cases h_327 : n < 342
  · refine ⟨327, by omega, by omega, ?_⟩
    rw [cube_mat_eq 327 (by norm_num)]
    exact det_ne_zero_327
  by_cases h_342 : n < 356
  · refine ⟨342, by omega, by omega, ?_⟩
    rw [cube_mat_eq 342 (by norm_num)]
    exact det_ne_zero_342
  by_cases h_356 : n < 373
  · refine ⟨356, by omega, by omega, ?_⟩
    rw [cube_mat_eq 356 (by norm_num)]
    exact det_ne_zero_356
  by_cases h_373 : n < 389
  · refine ⟨373, by omega, by omega, ?_⟩
    rw [cube_mat_eq 373 (by norm_num)]
    exact det_ne_zero_373
  by_cases h_389 : n < 406
  · refine ⟨389, by omega, by omega, ?_⟩
    rw [cube_mat_eq 389 (by norm_num)]
    exact det_ne_zero_389
  by_cases h_406 : n < 423
  · refine ⟨406, by omega, by omega, ?_⟩
    rw [cube_mat_eq 406 (by norm_num)]
    exact det_ne_zero_406
  by_cases h_423 : n < 440
  · refine ⟨423, by omega, by omega, ?_⟩
    rw [cube_mat_eq 423 (by norm_num)]
    exact det_ne_zero_423
  by_cases h_440 : n < 455
  · refine ⟨440, by omega, by omega, ?_⟩
    rw [cube_mat_eq 440 (by norm_num)]
    exact det_ne_zero_440
  by_cases h_455 : n < 471
  · refine ⟨455, by omega, by omega, ?_⟩
    rw [cube_mat_eq 455 (by norm_num)]
    exact det_ne_zero_455
  refine ⟨471, by omega, by omega, ?_⟩
  rw [cube_mat_eq 471 (by norm_num)]
  exact det_ne_zero_471
