import OMAStatements.S_mo_408619_c2
import Mathlib

/- Proof of OMA.S_mo_408619_c2.main: Strassen multiplication and recursive block inversion as one program.
   One work array (number 2). A block is (row offset, column offset, size). All procedures use the variable layout
   0 size N | 1,2 first source | 3,4 second source | 5,6 destination | 7 free row f | 8 half size h | 9,10 loop counters.
   Contract (Upd): the destination block gets the value, every other cell in a row < f is unchanged, rows ≥ f are scratch.
   Temporaries of one level sit side by side in rows f..f+h-1 (slot q = column q*h); recursive calls get free row f+h.
   Sources are never read after the first write to the destination, so aliasing is harmless.
   Every command is a linear-combination fill, a call of MUL (1) or a call of INV (2). -/

namespace T1M408619
open Matrix Finset OMA.S_mo_408619_c2

/-! ### program text -/

abbrev V (x : ℕ) : NExpr := .var x

/-- `q * h` as an expression -/
def mulN : ℕ → NExpr
  | 0 => .num 0
  | q + 1 => .add (mulN q) (V 8)

/-- base variable plus `b` half sizes -/
def off (x b : ℕ) : NExpr := .add (V x) (mulN b)

/-- `∑ q < n, γ q * A[R q + i, C q + j]` -/
def lin (A : ℕ) (γ : ℕ → ℚ) (R C : ℕ → NExpr) : ℕ → RExpr
  | 0 => .num 0
  | n + 1 => .add (lin A γ R C n)
      (.mul (.num (γ n)) (.get A (.add (R n) (V 9)) (.add (C n) (V 10))))

def fill (B : ℕ) (r c : NExpr) (e : RExpr) : Prog :=
  .loop 9 (V 8) (.loop 10 (V 8) (.put B (.add r (V 9)) (.add c (V 10)) e))

def tab (L : List (List ℚ)) (l q : ℕ) : ℚ := (L.getD l []).getD q 0

def sa : ℕ → ℕ → ℚ := tab [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
def sb : ℕ → ℕ → ℚ := tab [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
def sc : ℕ → ℕ → ℚ := tab [[1,0,0,1,-1,0,1],[0,0,1,0,1],[0,1,0,1],[1,-1,1,0,0,1]]
/-- quadrants of the inverse from the slots X Y Z W S V U Q R -/
def ic : ℕ → ℕ → ℚ := tab [[1,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,-1],[0,0,0,0,0,1]]

/-- one of the seven products -/
def prodStep (l : ℕ) : Prog :=
  .seq (fill 2 (V 7) (mulN 7) (lin 2 (sa l) (fun q => off 1 (q / 2)) (fun q => off 2 (q % 2)) 4))
  (.seq (fill 2 (V 7) (mulN 8) (lin 2 (sb l) (fun q => off 3 (q / 2)) (fun q => off 4 (q % 2)) 4))
    (.call 1 [V 8, V 7, mulN 7, V 7, mulN 8, V 7, mulN l, off 7 1]))

def prods : ℕ → Prog
  | 0 => .skip
  | l + 1 => .seq (prods l) (prodStep l)

/-- write the quadrants of the destination from the slots -/
def quads (ns : ℕ) (γ : ℕ → ℕ → ℚ) : ℕ → Prog
  | 0 => .skip
  | n + 1 => .seq (quads ns γ n)
      (fill 2 (off 5 (n / 2)) (off 6 (n % 2)) (lin 2 (γ n) (fun _ => V 7) (fun q => mulN q) ns))

def mulP : Prog := .ifLt (.num 1) (V 0)
  (.seq (.set 8 (.half (V 0))) (.seq (prods 7) (quads 7 sc 4)))
  (.put 2 (V 5) (V 6) (.mul (.get 2 (V 1) (V 2)) (.get 2 (V 3) (V 4))))

/-- slot `l` := (block at `r1 c1`) * (block at `r2 c2`) -/
def mulTo (l : ℕ) (r1 c1 r2 c2 : NExpr) : Prog :=
  .call 1 [V 8, r1, c1, r2, c2, V 7, mulN l, off 7 1]
def invTo (l : ℕ) (r1 c1 : NExpr) : Prog :=
  .call 2 [V 8, r1, c1, r1, c1, V 7, mulN l, off 7 1]

def invSteps : Prog :=
  .seq (invTo 0 (off 1 0) (off 2 0))
  (.seq (mulTo 1 (off 1 1) (off 2 0) (V 7) (mulN 0))
  (.seq (mulTo 2 (V 7) (mulN 0) (off 1 0) (off 2 1))
  (.seq (mulTo 3 (V 7) (mulN 1) (off 1 0) (off 2 1))
  (.seq (fill 2 (V 7) (mulN 4) (lin 2 (fun q => if q = 0 then 1 else -1)
      (fun q => if q = 0 then off 1 1 else V 7) (fun q => if q = 0 then off 2 1 else mulN 3) 2))
  (.seq (invTo 5 (V 7) (mulN 4))
  (.seq (mulTo 6 (V 7) (mulN 2) (V 7) (mulN 5))
  (.seq (mulTo 7 (V 7) (mulN 5) (V 7) (mulN 1))
    (mulTo 8 (V 7) (mulN 6) (V 7) (mulN 1)))))))))

def invP : Prog := .ifLt (.num 1) (V 0)
  (.seq (.set 8 (.half (V 0))) (.seq invSteps (quads 9 ic 4)))
  (.put 2 (V 5) (V 6) (.div (.num 1) (.get 2 (V 1) (V 2))))

def dbl : Prog := .loop 9 (V 0) (.ifLt (V 8) (V 0) (.set 8 (.add (V 8) (V 8))) .skip)
def padP : Prog := .loop 9 (V 8) (.ifLt (V 9) (V 0) .skip (.put 2 (V 9) (V 9) (.num 1)))
def copyP (B A : ℕ) : Prog :=
  fill B (.num 0) (.num 0) (lin A (fun _ => 1) (fun _ => .num 0) (fun _ => .num 0) 1)

def mainP : Prog := .seq (.set 8 (.num 1)) (.seq dbl (.seq (copyP 2 0) (.seq padP
  (.seq (.call 2 [V 8, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, V 8]) (copyP 1 2)))))

def procs : List Prog := [mainP, mulP, invP]

/-! ### blocks and contracts -/

/-- the block of size `h` at `(r, c)` -/
def blk (m : ℕ → ℕ → ℝ) (r c h : ℕ) : Matrix (Fin h) (Fin h) ℝ := fun i j => m (r + i) (c + j)

def InB (r c h i j : ℕ) : Prop := r ≤ i ∧ i < r + h ∧ c ≤ j ∧ j < c + h

def Upd (F r c h : ℕ) (M : Matrix (Fin h) (Fin h) ℝ) (m m' : ℕ → ℕ → ℝ) : Prop :=
  blk m' r c h = M ∧ ∀ i j, i < F → ¬ InB r c h i j → m' i j = m i j

def Disj (r c r' c' h : ℕ) : Prop := r + h ≤ r' ∨ r' + h ≤ r ∨ c + h ≤ c' ∨ c' + h ≤ c

def Tr (p : Prog) (s : State) (Q : State → Prop) (T : ℕ) : Prop :=
  ∃ s' t, Runs procs p s s' t ∧ Q s' ∧ t ≤ T

/-- variables below 9 have the values `v` -/
def Env (v : ℕ → ℕ) (s : State) : Prop := ∀ x < 9, s.var x = v x

def Addr (v : ℕ → ℕ) (e : NExpr) (a : ℕ) : Prop := ∀ s, Env v s → e.eval s = a

/-- fill cost -/
def FC (h : ℕ) : ℕ := 1 + h * (1 + (1 + h * (1 + 1)))

def MulOK (k T : ℕ) : Prop := ∀ (s : State) (N : ℕ), N = 2 ^ k → s.var 0 = N →
  s.var 1 + N ≤ s.var 7 → s.var 3 + N ≤ s.var 7 → s.var 5 + N ≤ s.var 7 →
  Tr mulP s (fun s' => Upd (s.var 7) (s.var 5) (s.var 6) N
    (blk (s.mem 2) (s.var 1) (s.var 2) N * blk (s.mem 2) (s.var 3) (s.var 4) N)
    (s.mem 2) (s'.mem 2)) T

/-- all leading minors nonzero -/
def LP (m : ℕ → ℕ → ℝ) (r c N : ℕ) : Prop := ∀ j ≤ N, (blk m r c j).det ≠ 0

def InvOK (k T : ℕ) : Prop := ∀ (s : State) (N : ℕ), N = 2 ^ k → s.var 0 = N →
  s.var 1 + N ≤ s.var 7 → s.var 5 + N ≤ s.var 7 → LP (s.mem 2) (s.var 1) (s.var 2) N →
  Tr invP s (fun s' => Upd (s.var 7) (s.var 5) (s.var 6) N
    (blk (s.mem 2) (s.var 1) (s.var 2) N)⁻¹ (s.mem 2) (s'.mem 2)) T

def join {h : ℕ} (A B C D : Matrix (Fin h) (Fin h) ℝ) : Matrix (Fin (h + h)) (Fin (h + h)) ℝ :=
  (fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- slot phase: rows below `f` as in `m0`, slots `q < l` hold `W q` -/
def Slots (m0 : ℕ → ℕ → ℝ) (f h : ℕ) (W : ℕ → Matrix (Fin h) (Fin h) ℝ) (l : ℕ)
    (m : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, i < f → m i j = m0 i j) ∧ ∀ q < l, blk m f (q * h) h = W q

/-! ### the class of matrices, exponents -/

lemma sum_ext_subtype {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : {i // p i} → ℝ) :
    ∑ j, (if h : p j then f ⟨j, h⟩ else 0) = ∑ t, f t := by
  simp only [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun x _ => ⟨x.1, (mem_filter.1 x.2).2⟩) (by simp) ?_ ?_ (by simp)
  · intro a _ b _ h; ext; simpa using congrArg Subtype.val h
  · intro b _; exact ⟨⟨b.1, by simp [b.2]⟩, by simp⟩

/-- split off the diagonal term -/
lemma sum_split {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ) (i : ι) :
    ∑ j, g j = g i + ∑ j ∈ univ.filter (fun j => j ≠ i), g j := by
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp [and_comm]

/-- Every principal submatrix of an invertible matrix of the class is invertible
(so recursive block inversion never needs pivoting). -/
theorem principal_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h1 : ∀ i, A i i = 1) (h2 : ∀ i j, i ≠ j → A i j ≤ 0)
    (h3 : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), |A i j| ≤ 1) (hA : A.det ≠ 0)
    (p : ι → Prop) [DecidablePred p] :
    (A.submatrix (Subtype.val : {i // p i} → ι) Subtype.val).det ≠ 0 := by
  intro hB
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hB
  set z : ι → ℝ := fun j => if h : p j then x ⟨j, h⟩ else 0 with hz
  have hrow : ∀ i, p i → ∑ j, A i j * z j = 0 := by
    intro i hi
    have := congrFun hx ⟨i, hi⟩
    simp only [mulVec, dotProduct, submatrix_apply, Pi.zero_apply] at this
    rw [← this, ← sum_ext_subtype p (fun t => A i t.1 * x t)]
    apply Finset.sum_congr rfl; intro j _; simp only [hz]; split_ifs <;> simp
  obtain ⟨t0, ht0⟩ : ∃ t, x t ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  have : Nonempty ι := ⟨t0.1⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ (fun j => |z j|) univ_nonempty
  set m := |z i0| with hm
  have hle : ∀ j, |z j| ≤ m := fun j => hi0 j (mem_univ j)
  have hmpos : 0 < m := by
    have : z t0.1 = x t0 := by simp [hz, t0.2]
    have := hle t0.1; rw [‹z t0.1 = x t0›] at this
    exact lt_of_lt_of_le (abs_pos.mpr ht0) this
  have key : ∀ i, |z i| = m → (∑ j ∈ univ.filter (fun j => j ≠ i), |A i j| = 1) ∧
      ∀ j, j ≠ i → A i j ≠ 0 → |z j| = m := by
    intro i him
    have hpi : p i := by
      by_contra h; have : z i = 0 := by simp [hz, h]
      rw [this] at him; simp at him; linarith
    have h0 := hrow i hpi
    rw [sum_split _ i, h1, one_mul] at h0
    have e1 : m ≤ ∑ j ∈ univ.filter (fun j => j ≠ i), |A i j| * |z j| := by
      rw [← him, show z i = -∑ j ∈ univ.filter (fun j => j ≠ i), A i j * z j by linarith,
        abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl; intro j _; rw [abs_mul]
    set F := univ.filter (fun j => j ≠ i)
    have e2 : ∑ j ∈ F, |A i j| * |z j| =
        m * ∑ j ∈ F, |A i j| - ∑ j ∈ F, |A i j| * (m - |z j|) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hnn : ∀ j ∈ F, 0 ≤ |A i j| * (m - |z j|) :=
      fun j _ => mul_nonneg (abs_nonneg _) (by linarith [hle j])
    have hs0 : 0 ≤ ∑ j ∈ F, |A i j| * (m - |z j|) := Finset.sum_nonneg hnn
    have hS := h3 i
    have hSm : m * ∑ j ∈ F, |A i j| ≤ m := by nlinarith
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hlt : ∑ j ∈ F, |A i j| < 1 := lt_of_le_of_ne hS hne
      have : m * ∑ j ∈ F, |A i j| < m := by nlinarith
      linarith
    · have hz0 : ∑ j ∈ F, |A i j| * (m - |z j|) = 0 := by linarith
      intro j hji hA0
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz0 j (by simp [F, hji])
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (abs_eq_zero.1 h) hA0
      · linarith
  set q : ι → Prop := fun i => |z i| = m with hq
  have hsum : ∀ i, q i → ∑ j : {j // q j}, A i j.1 = 0 := by
    intro i hi
    obtain ⟨hs1, hs2⟩ := key i hi
    rw [← sum_ext_subtype q (fun t => A i t.1), sum_split _ i]
    simp only [show q i from hi, dite_true, h1]
    have : ∑ j ∈ univ.filter (fun j => j ≠ i), (if h : q j then A i j else 0)
        = -∑ j ∈ univ.filter (fun j => j ≠ i), |A i j| := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j hj
      have hji : j ≠ i := (mem_filter.1 hj).2
      rw [abs_of_nonpos (h2 i j hji.symm), neg_neg]
      split_ifs with h
      · rfl
      · by_contra hA0; exact h (hs2 j hji (Ne.symm hA0))
    rw [this, hs1]; ring
  set B' := A.submatrix (Subtype.val : {i // q i} → ι) Subtype.val
  have hB' : B'.det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h; have := congrFun h ⟨i0, rfl⟩; simp at this
    · funext i; simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, B', submatrix_apply]
      exact hsum i.1 i.2
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hB'
  apply hA
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i => if h : q i then u ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro h; apply hu0; funext t
    have := congrFun h t.1; simpa [t.2] using this
  · funext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    rw [show (∑ i, (if h : q i then u ⟨i, h⟩ else 0) * A i j) =
        ∑ i, (if h : q i then u ⟨i, h⟩ * A i j else 0) by
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp,
      sum_ext_subtype q (fun t => u t * A t.1 j)]
    by_cases hj : q j
    · have := congrFun hu ⟨j, hj⟩
      simpa [vecMul, dotProduct, B'] using this
    · apply Finset.sum_eq_zero; intro i _
      have hij : j ≠ i.1 := fun h => hj (h ▸ i.2)
      by_cases hA0 : A i.1 j = 0
      · simp [hA0]
      · exact absurd ((key i.1 i.2).2 j hij hA0) hj

/-- The leading `k × k` block of an invertible matrix of the class is invertible. -/
theorem leading_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h1 : ∀ i, A i i = 1) (h2 : ∀ i j, i ≠ j → A i j ≤ 0)
    (h3 : ∀ i, ∑ j ∈ univ.filter (fun j => j ≠ i), |A i j| ≤ 1) (hA : A.det ≠ 0) (k : ℕ) :
    (A.submatrix (Subtype.val : {i : Fin n // i.val < k} → Fin n) Subtype.val).det ≠ 0 :=
  principal_det_ne_zero A h1 h2 h3 hA _

theorem logb_two_seven_lt : Real.logb 2 7 < 3 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

theorem seven_pow_le (k n : ℕ) (h : 2 ^ k ≤ 2 * (n + 1)) :
    (7 : ℝ) ^ k ≤ 7 * ((n : ℝ) + 1) ^ Real.logb 2 7 := by
  have h7 : (7 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ Real.logb 2 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  have hc : 0 ≤ Real.logb 2 7 := Real.logb_nonneg (by norm_num) (by norm_num)
  rw [h7]
  calc ((2 : ℝ) ^ k) ^ Real.logb 2 7 ≤ (2 * ((n : ℝ) + 1)) ^ Real.logb 2 7 := by
        apply Real.rpow_le_rpow (by positivity) _ hc
        exact_mod_cast h
    _ = 7 * ((n : ℝ) + 1) ^ Real.logb 2 7 := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-! ### matrix lemmas -/

theorem blk_two (m : ℕ → ℕ → ℝ) (r c h : ℕ) : blk m r c (h + h) =
    join (blk m r c h) (blk m r (c + h) h) (blk m (r + h) c h) (blk m (r + h) (c + h) h) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [join, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp [blk, add_left_comm, add_comm]

theorem join_mul {h : ℕ} (A B C D A' B' C' D' : Matrix (Fin h) (Fin h) ℝ) :
    join A B C D * join A' B' C' D' =
    join (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  unfold join
  rw [submatrix_mul_equiv, fromBlocks_multiply]

theorem join_one {h : ℕ} : join (1 : Matrix (Fin h) (Fin h) ℝ) 0 0 1 = 1 := by
  unfold join
  rw [fromBlocks_one, submatrix_one_equiv]

theorem join_inv {h : ℕ} (A B C D : Matrix (Fin h) (Fin h) ℝ) (hA : A.det ≠ 0)
    (hS : (D - C * A⁻¹ * B).det ≠ 0) : (join A B C D)⁻¹ =
    join (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * (C * A⁻¹)) (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
      (-((D - C * A⁻¹ * B)⁻¹ * (C * A⁻¹))) (D - C * A⁻¹ * B)⁻¹ := by
  have h1 : A * A⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)
  have h2 : (D - C * A⁻¹ * B) * (D - C * A⁻¹ * B)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hS)
  generalize (D - C * A⁻¹ * B)⁻¹ = W at *
  generalize A⁻¹ = X at *
  apply inv_eq_right_inv
  rw [join_mul, ← join_one]
  congr 1
  · calc _ = A * X + (A * X) * (B * W * (C * X)) - B * W * (C * X) := by noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc _ = B * W - (A * X) * (B * W) := by noncomm_ring
      _ = 0 := by rw [h1]; noncomm_ring
  · calc _ = C * X - ((D - C * X * B) * W) * (C * X) := by noncomm_ring
      _ = 0 := by rw [h2]; noncomm_ring
  · calc _ = (D - C * X * B) * W := by noncomm_ring
      _ = 1 := h2

/-- leading minors of the Schur complement do not vanish -/
theorem schur_lead (m : ℕ → ℕ → ℝ) (r c h j : ℕ) (hj : j ≤ h) (H : LP m r c (h + h)) :
    ((blk m (r + h) (c + h) h - blk m (r + h) c h * (blk m r c h)⁻¹ * blk m r (c + h) h).submatrix
      (Fin.castLE hj) (Fin.castLE hj)).det ≠ 0 := by
  have hA := H h (by omega)
  have hj' := H (h + j) (by omega)
  let _ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hA)
  have e : (blk m r c (h + j)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (blk m r c h) ((blk m r (c + h) h).submatrix id (Fin.castLE hj))
        ((blk m (r + h) c h).submatrix (Fin.castLE hj) id)
        ((blk m (r + h) (c + h) h).submatrix (Fin.castLE hj) (Fin.castLE hj)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [blk, add_assoc]
  rw [← det_submatrix_equiv_self finSumFinEquiv, e, det_fromBlocks₁₁, invOf_eq_nonsing_inv] at hj'
  exact right_ne_zero_of_mul hj'

/-! ### program logic -/

@[simp] lemma setVar_var (s : State) (x v y : ℕ) :
    (s.setVar x v).var y = if y = x then v else s.var y := rfl
@[simp] lemma setVar_mem (s : State) (x v : ℕ) : (s.setVar x v).mem = s.mem := rfl
@[simp] lemma setMem_var (s : State) (A i j : ℕ) (v : ℝ) : (s.setMem A i j v).var = s.var := rfl
@[simp] lemma setMem_mem (s : State) (A i j : ℕ) (v : ℝ) (B i' j' : ℕ) :
    (s.setMem A i j v).mem B i' j' = if B = A ∧ i' = i ∧ j' = j then v else s.mem B i' j' := rfl

lemma Tr.mono {p s Q T} {Q' : State → Prop} {T' : ℕ} (h : Tr p s Q T) (hQ : ∀ s', Q s' → Q' s')
    (hT : T ≤ T') : Tr p s Q' T' := by
  obtain ⟨s', t, h1, h2, h3⟩ := h
  exact ⟨s', t, h1, hQ _ h2, h3.trans hT⟩

lemma Tr.seq {p q s Q T} {R : State → Prop} {T' : ℕ} (h : Tr p s Q T)
    (h' : ∀ s1, Q s1 → Tr q s1 R T') : Tr (.seq p q) s R (T + T') := by
  obtain ⟨s1, t, h1, h2, h3⟩ := h
  obtain ⟨s2, t', h4, h5, h6⟩ := h' s1 h2
  exact ⟨s2, t + t', .seq h1 h4, h5, by omega⟩

lemma Tr.skip {s} {Q : State → Prop} (h : Q s) : Tr .skip s Q 1 := ⟨s, 1, .skip s, h, le_rfl⟩
lemma Tr.set {s x e} {Q : State → Prop} (h : Q (s.setVar x (e.eval s))) : Tr (.set x e) s Q 1 :=
  ⟨_, 1, .set x e s, h, le_rfl⟩
lemma Tr.put {s A i j e} {Q : State → Prop} (h : Q (s.setMem A (i.eval s) (j.eval s) (e.eval s))) :
    Tr (.put A i j e) s Q 1 := ⟨_, 1, .put A i j e s, h, le_rfl⟩

lemma Tr.ite {s e f p q} {Q : State → Prop} {T : ℕ} (h1 : e.eval s < f.eval s → Tr p s Q T)
    (h2 : ¬ e.eval s < f.eval s → Tr q s Q T) : Tr (.ifLt e f p q) s Q (1 + T) := by
  by_cases h : e.eval s < f.eval s
  · obtain ⟨s', t, a, b, c⟩ := h1 h
    exact ⟨s', 1 + t, .ifTrue h a, b, by omega⟩
  · obtain ⟨s', t, a, b, c⟩ := h2 h
    exact ⟨s', 1 + t, .ifFalse h a, b, by omega⟩

lemma Tr.loop {x e p s} (P : ℕ → State → Prop) (N T : ℕ) (hN : e.eval s = N) (h0 : P 0 s)
    (hs : ∀ i < N, ∀ t, P i t → Tr p (t.setVar x i) (P (i + 1)) T) :
    Tr (.loop x e p) s (P N) (1 + N * (1 + T)) := by
  have key : ∀ d i s, i + d = N → P i s →
      ∃ s' t, RunsLoop procs p x i N s s' t ∧ P N s' ∧ t ≤ d * (1 + T) := by
    intro d
    induction d with
    | zero =>
      intro i s hi hP
      obtain rfl : i = N := by omega
      exact ⟨s, 0, .done le_rfl, hP, by simp⟩
    | succ d ih =>
      intro i s hi hP
      obtain ⟨s1, t1, a1, b1, c1⟩ := hs i (by omega) s hP
      obtain ⟨s2, t2, a2, b2, c2⟩ := ih (i + 1) s1 (by omega) b1
      exact ⟨s2, 1 + t1 + t2, .step (by omega) a1 a2, b2, by rw [add_mul]; omega⟩
  obtain ⟨s', t, a, b, c⟩ := key N 0 s (by omega) h0
  exact ⟨s', 1 + t, .loop (hN ▸ a), b, by omega⟩

lemma Tr.call {k args q s T} {Q : State → Prop} (hk : procs[k]? = some q)
    (h : Tr q (callState s args) (fun s' => Q { s with mem := s'.mem }) T) :
    Tr (.call k args) s Q (1 + args.length + T) := by
  obtain ⟨s', t, a, b, c⟩ := h
  exact ⟨_, _, .call hk a, b, by omega⟩

/-! ### addresses, fills -/

lemma Env.setVar {v s} (h : Env v s) {x a : ℕ} (hx : 9 ≤ x) : Env v (s.setVar x a) := by
  intro y hy; rw [setVar_var, if_neg (by omega), h y hy]

lemma Addr.var (v : ℕ → ℕ) {x : ℕ} (hx : x < 9) : Addr v (V x) (v x) := fun _ h => h x hx
lemma Addr.num (v : ℕ → ℕ) (a : ℕ) : Addr v (.num a) a := fun _ _ => rfl
lemma Addr.mulN (v : ℕ → ℕ) (q : ℕ) : Addr v (mulN q) (q * v 8) := by
  intro s h
  induction q with
  | zero => simp [T1M408619.mulN, NExpr.eval]
  | succ q ih => simp only [T1M408619.mulN, NExpr.eval, ih, h 8 (by omega)]; ring
lemma Addr.off (v : ℕ → ℕ) {x : ℕ} (hx : x < 9) (b : ℕ) : Addr v (off x b) (v x + b * v 8) := by
  intro s h
  simp only [T1M408619.off, NExpr.eval, h x hx, Addr.mulN v b s h]

theorem fill_spec (B : ℕ) (r c : NExpr) (e : RExpr) (v : ℕ → ℕ) (r0 c0 F : ℕ) (s : State)
    (hv : Env v s) (hr : Addr v r r0) (hc : Addr v c c0) (M : Matrix (Fin (v 8)) (Fin (v 8)) ℝ)
    (he : ∀ t, Env v t → (∀ A i j, ¬ (A = B ∧ InB r0 c0 (v 8) i j) → t.mem A i j = s.mem A i j) →
      ∀ i j : Fin (v 8), t.var 9 = i → t.var 10 = j → e.eval t = M i j) :
    Tr (fill B r c e) s (fun s' => Env v s' ∧ Upd F r0 c0 (v 8) M (s.mem B) (s'.mem B) ∧
      ∀ A, A ≠ B → s'.mem A = s.mem A) (FC (v 8)) := by
  have key := Tr.loop (x := 9) (e := V 8) (p := .loop 10 (V 8) (.put B (.add r (V 9)) (.add c (V 10)) e))
    (s := s) (fun i t => Env v t ∧
      (∀ A i j, ¬ (A = B ∧ InB r0 c0 (v 8) i j) → t.mem A i j = s.mem A i j) ∧
      ∀ a b : Fin (v 8), a.1 < i → t.mem B (r0 + a) (c0 + b) = M a b)
    (v 8) (1 + v 8 * (1 + 1)) (hv 8 (by omega))
    ⟨hv, fun _ _ _ _ => rfl, fun a b h => absurd h (Nat.not_lt_zero _)⟩ ?_
  · refine key.mono ?_ le_rfl
    rintro s' ⟨h1, h2, h3⟩
    refine ⟨h1, ⟨?_, fun i j _ hij => h2 B i j (by tauto)⟩, fun A hA => ?_⟩
    · ext a b; exact h3 a b a.2
    · funext i j; exact h2 A i j (by tauto)
  · rintro i hi t ⟨h1, h2, h3⟩
    have h1' : Env v (t.setVar 9 i) := h1.setVar (by omega)
    refine (Tr.loop (x := 10) (e := V 8) (s := t.setVar 9 i) (fun j u => u.var 9 = i ∧ Env v u ∧
      (∀ A i j, ¬ (A = B ∧ InB r0 c0 (v 8) i j) → u.mem A i j = s.mem A i j) ∧
      ∀ a b : Fin (v 8), (a.1 < i ∨ a.1 = i ∧ b.1 < j) → u.mem B (r0 + a) (c0 + b) = M a b)
      (v 8) 1 (h1' 8 (by omega)) ⟨by simp, h1', h2, ?_⟩ ?_).mono ?_ le_rfl
    · intro a b h; exact h3 a b (by omega)
    · rintro j hj u ⟨g0, g1, g2, g3⟩
      have g1' : Env v (u.setVar 10 j) := g1.setVar (by omega)
      apply Tr.put
      have hE := he _ g1' g2 ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using g0) (by simp)
      rw [hE]
      have e1 : (NExpr.add r (V 9)).eval (u.setVar 10 j) = r0 + i := by
        simp only [NExpr.eval, hr _ g1']; simpa using g0
      have e2 : (NExpr.add c (V 10)).eval (u.setVar 10 j) = c0 + j := by
        simp only [NExpr.eval, hc _ g1']; simp
      rw [e1, e2]
      refine ⟨by simpa using g0, fun x hx => by simpa using g1' x hx, ?_, ?_⟩
      · intro A a b h
        rw [setMem_mem, if_neg]
        · exact g2 A a b h
        · rintro ⟨rfl, rfl, rfl⟩
          exact h ⟨rfl, by unfold InB; omega⟩
      · intro a b h
        rw [setMem_mem]
        split_ifs with hh
        · obtain rfl : a = ⟨i, hi⟩ := Fin.ext (by have := hh.2.1; simp; omega)
          obtain rfl : b = ⟨j, hj⟩ := Fin.ext (by have := hh.2.2; simp; omega)
          rfl
        · exact g3 a b (by by_contra hn; apply hh; refine ⟨rfl, ?_, ?_⟩ <;> omega)
    · rintro u ⟨-, g1, g2, g3⟩
      exact ⟨g1, g2, fun a b h => g3 a b (by have := b.2; omega)⟩

theorem lin_spec (A B : ℕ) (r c : NExpr) (v : ℕ → ℕ) (r0 c0 F : ℕ) (s : State)
    (hv : Env v s) (hr : Addr v r r0) (hc : Addr v c c0) (γ : ℕ → ℚ) (R C : ℕ → NExpr)
    (R0 C0 : ℕ → ℕ) (n : ℕ) (hR : ∀ q < n, Addr v (R q) (R0 q)) (hC : ∀ q < n, Addr v (C q) (C0 q))
    (hD : A = B → ∀ q < n, Disj (R0 q) (C0 q) r0 c0 (v 8)) :
    Tr (fill B r c (lin A γ R C n)) s (fun s' => Env v s' ∧ Upd F r0 c0 (v 8)
        (∑ q ∈ range n, (γ q : ℝ) • blk (s.mem A) (R0 q) (C0 q) (v 8)) (s.mem B) (s'.mem B) ∧
      ∀ A', A' ≠ B → s'.mem A' = s.mem A') (FC (v 8)) := by
  apply fill_spec B r c _ v r0 c0 F s hv hr hc
  intro t ht hm i j hi hj
  induction n with
  | zero => simp [lin, RExpr.eval]
  | succ n ih =>
    rw [sum_range_succ, Matrix.add_apply, ← ih (fun q hq => hR q (by omega))
      (fun q hq => hC q (by omega)) (fun h q hq => hD h q (by omega))]
    simp only [lin, RExpr.eval, NExpr.eval, hR n (by omega) t ht, hC n (by omega) t ht, hi, hj]
    rw [hm]
    · rfl
    · rintro ⟨h1, h2⟩
      have := hD h1 n (by omega)
      have := i.2; have := j.2
      unfold Disj InB at *; omega

/-! ### blocks, slots -/

lemma blk_congr {m m' : ℕ → ℕ → ℝ} {r c h : ℕ}
    (H : ∀ i j, r ≤ i → i < r + h → c ≤ j → j < c + h → m i j = m' i j) :
    blk m r c h = blk m' r c h := by
  ext i j
  exact H _ _ (by omega) (by omega) (by omega) (by omega)

lemma Upd.other {F r c h r' c' : ℕ} {M : Matrix (Fin h) (Fin h) ℝ} {m m' : ℕ → ℕ → ℝ}
    (H : Upd F r c h M m m') (hF : r' + h ≤ F) (hD : Disj r' c' r c h) :
    blk m' r' c' h = blk m r' c' h := by
  apply blk_congr
  intro i j h1 h2 h3 h4
  apply H.2 i j (by omega)
  unfold InB; unfold Disj at hD; omega

lemma slot_disj (r h : ℕ) {q l : ℕ} (hq : q ≠ l) : Disj r (q * h) r (l * h) h := by
  unfold Disj
  rcases Nat.lt_or_gt_of_ne hq with H | H
  · have := Nat.mul_le_mul_right h H; rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right h H; rw [Nat.succ_mul] at this; omega

variable {m0 m m' : ℕ → ℕ → ℝ} {f h l : ℕ} {W : ℕ → Matrix (Fin h) (Fin h) ℝ}

lemma Slots.scr (H : Slots m0 f h W l m) {p : ℕ} (hp : l ≤ p) {M : Matrix (Fin h) (Fin h) ℝ}
    (U : Upd (f + h) f (p * h) h M m m') : Slots m0 f h W l m' := by
  refine ⟨fun i j hi => ?_, fun q hq => ?_⟩
  · rw [U.2 i j (by omega) (by unfold InB; omega), H.1 i j hi]
  · rw [U.other le_rfl (slot_disj f h (by omega)), H.2 q hq]

lemma Slots.step (H : Slots m0 f h W l m) (U : Upd (f + h) f (l * h) h (W l) m m') :
    Slots m0 f h W (l + 1) m' := by
  refine ⟨(H.scr le_rfl U).1, fun q hq => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
  · exact (H.scr le_rfl U).2 q hq
  · exact U.1

lemma Slots.low (H : Slots m0 f h W l m) {r c n : ℕ} (hr : r + n ≤ f) :
    blk m r c n = blk m0 r c n :=
  blk_congr fun i j _ _ _ _ => H.1 i j (by omega)

/-! ### calls -/

lemma mul_call {k T : ℕ} (H : MulOK k T) {v : ℕ → ℕ} {s : State} (hv : Env v s)
    (h8 : v 8 = 2 ^ k) (l : ℕ) {r1 c1 r2 c2 : NExpr} {R1 C1 R2 C2 : ℕ}
    (a1 : Addr v r1 R1) (a2 : Addr v c1 C1) (a3 : Addr v r2 R2) (a4 : Addr v c2 C2)
    (h1 : R1 ≤ v 7) (h2 : R2 ≤ v 7) :
    Tr (mulTo l r1 c1 r2 c2) s (fun s' => Env v s' ∧ Upd (v 7 + v 8) (v 7) (l * v 8) (v 8)
      (blk (s.mem 2) R1 C1 (v 8) * blk (s.mem 2) R2 C2 (v 8)) (s.mem 2) (s'.mem 2)) (9 + T) := by
  refine Tr.call (q := mulP) rfl ?_
  set u := callState s [V 8, r1, c1, r2, c2, V 7, mulN l, off 7 1] with hu
  have e0 : u.var 0 = v 8 := hv 8 (by omega)
  have e1 : u.var 1 = R1 := a1 s hv
  have e2 : u.var 2 = C1 := a2 s hv
  have e3 : u.var 3 = R2 := a3 s hv
  have e4 : u.var 4 = C2 := a4 s hv
  have e5 : u.var 5 = v 7 := hv 7 (by omega)
  have e6 : u.var 6 = l * v 8 := Addr.mulN v l s hv
  have e7 : u.var 7 = v 7 + v 8 := by
    have := Addr.off v (x := 7) (by omega) 1 s hv
    rw [one_mul] at this; exact this
  have := H u (v 8) h8 e0 (by omega) (by omega) (by omega)
  simp only [e1, e2, e3, e4, e5, e6, e7] at this
  exact this.mono (fun s' h => ⟨hv, h⟩) le_rfl

lemma inv_call {k T : ℕ} (H : InvOK k T) {v : ℕ → ℕ} {s : State} (hv : Env v s)
    (h8 : v 8 = 2 ^ k) (l : ℕ) {r1 c1 : NExpr} {R1 C1 : ℕ}
    (a1 : Addr v r1 R1) (a2 : Addr v c1 C1)
    (h1 : R1 ≤ v 7) (hL : LP (s.mem 2) R1 C1 (v 8)) :
    Tr (invTo l r1 c1) s (fun s' => Env v s' ∧ Upd (v 7 + v 8) (v 7) (l * v 8) (v 8)
      (blk (s.mem 2) R1 C1 (v 8))⁻¹ (s.mem 2) (s'.mem 2)) (9 + T) := by
  refine Tr.call (q := invP) rfl ?_
  set u := callState s [V 8, r1, c1, r1, c1, V 7, mulN l, off 7 1] with hu
  have e0 : u.var 0 = v 8 := hv 8 (by omega)
  have e1 : u.var 1 = R1 := a1 s hv
  have e2 : u.var 2 = C1 := a2 s hv
  have e5 : u.var 5 = v 7 := hv 7 (by omega)
  have e6 : u.var 6 = l * v 8 := Addr.mulN v l s hv
  have e7 : u.var 7 = v 7 + v 8 := by
    have := Addr.off v (x := 7) (by omega) 1 s hv
    rw [one_mul] at this; exact this
  have := H u (v 8) h8 e0 (by omega) (by omega) (by rw [e1, e2]; exact hL)
  simp only [e1, e2, e5, e6, e7] at this
  exact this.mono (fun s' h => ⟨hv, h⟩) le_rfl

/-! ### Strassen -/

/-- linear combination of the quadrants of the block at `(r, c)` -/
noncomputable def QS (γ : ℕ → ℚ) (m : ℕ → ℕ → ℝ) (r c h : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  ∑ q ∈ range 4, (γ q : ℝ) • blk m (r + q / 2 * h) (c + q % 2 * h) h

lemma quad_le {q h : ℕ} (hq : q < 4) : q / 2 * h ≤ h := by
  have := Nat.mul_le_mul_right h (show q / 2 ≤ 1 by omega); omega

lemma prodStep_spec {k T : ℕ} (H : MulOK k T) {v : ℕ → ℕ} {s : State} (hv : Env v s)
    (h8 : v 8 = 2 ^ k) (h1 : v 1 + (v 8 + v 8) ≤ v 7) (h2 : v 3 + (v 8 + v 8) ≤ v 7)
    {l : ℕ} (hl : l < 7) {W : ℕ → Matrix (Fin (v 8)) (Fin (v 8)) ℝ}
    (hW : W l = QS (sa l) m0 (v 1) (v 2) (v 8) * QS (sb l) m0 (v 3) (v 4) (v 8))
    (hS : Slots m0 (v 7) (v 8) W l (s.mem 2)) :
    Tr (prodStep l) s (fun s' => Env v s' ∧ Slots m0 (v 7) (v 8) W (l + 1) (s'.mem 2))
      (FC (v 8) + (FC (v 8) + (9 + T))) := by
  have a7 : Addr v (V 7) (v 7) := Addr.var v (by omega)
  refine (lin_spec 2 2 _ _ v _ _ (v 7 + v 8) s hv a7 (Addr.mulN v 7) (sa l) _ _
    (fun q => v 1 + q / 2 * v 8) (fun q => v 2 + q % 2 * v 8) 4
    (fun q _ => Addr.off v (by omega) _) (fun q _ => Addr.off v (by omega) _)
    (fun _ q hq => ?_)).seq ?_
  · have := quad_le (h := v 8) hq; left; omega
  rintro s1 ⟨hv1, U1, -⟩
  have S1 := hS.scr hl.le U1
  refine (lin_spec 2 2 _ _ v _ _ (v 7 + v 8) s1 hv1 a7 (Addr.mulN v 8) (sb l) _ _
    (fun q => v 3 + q / 2 * v 8) (fun q => v 4 + q % 2 * v 8) 4
    (fun q _ => Addr.off v (by omega) _) (fun q _ => Addr.off v (by omega) _)
    (fun _ q hq => ?_)).seq ?_
  · have := quad_le (h := v 8) hq; left; omega
  rintro s2 ⟨hv2, U2, -⟩
  have S2 := S1.scr (by omega) U2
  refine (mul_call H hv2 h8 l a7 (Addr.mulN v 7) a7 (Addr.mulN v 8) le_rfl le_rfl).mono ?_ le_rfl
  rintro s3 ⟨hv3, U3⟩
  refine ⟨hv3, S2.step ?_⟩
  rw [U2.other le_rfl (slot_disj _ _ (by omega)), U1.1, U2.1] at U3
  rw [hW]
  convert U3 using 2
  · refine sum_congr rfl fun q hq => ?_
    rw [hS.low (by have := quad_le (h := v 8) (mem_range.1 hq); omega)]
  · refine sum_congr rfl fun q hq => ?_
    rw [S1.low (by have := quad_le (h := v 8) (mem_range.1 hq); omega)]

lemma prods_spec {k T : ℕ} (H : MulOK k T) {v : ℕ → ℕ} {s : State} (hv : Env v s)
    (h8 : v 8 = 2 ^ k) (h1 : v 1 + (v 8 + v 8) ≤ v 7) (h2 : v 3 + (v 8 + v 8) ≤ v 7) :
    ∀ l ≤ 7, Tr (prods l) s (fun s' => Env v s' ∧ Slots (s.mem 2) (v 7) (v 8)
      (fun l => QS (sa l) (s.mem 2) (v 1) (v 2) (v 8) * QS (sb l) (s.mem 2) (v 3) (v 4) (v 8))
      l (s'.mem 2)) (1 + l * (FC (v 8) + (FC (v 8) + (9 + T)))) := by
  intro l
  induction l with
  | zero =>
    intro _; rw [Nat.zero_mul]
    exact Tr.skip ⟨hv, fun _ _ _ => rfl, fun q hq => by omega⟩
  | succ l ih =>
    intro hl
    refine ((ih (by omega)).seq (T' := FC (v 8) + (FC (v 8) + (9 + T))) fun s1 h => ?_).mono
      (fun _ h => h) ?_
    · exact prodStep_spec H h.1 h8 h1 h2 (by omega) rfl h.2
    · rw [Nat.succ_mul]; omega

/-! ### writing the destination -/

def Quads (m1 : ℕ → ℕ → ℝ) (f r c h : ℕ) (G : ℕ → Matrix (Fin h) (Fin h) ℝ) (n : ℕ)
    (m : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, i < f + h → ¬ InB r c (h + h) i j → m i j = m1 i j) ∧
  ∀ p < n, blk m (r + p / 2 * h) (c + p % 2 * h) h = G p

lemma quad_disj (r c h : ℕ) {p n : ℕ} (hp : p < 4) (hn : n < 4) (hpn : p ≠ n) :
    Disj (r + p / 2 * h) (c + p % 2 * h) (r + n / 2 * h) (c + n % 2 * h) h := by
  unfold Disj
  interval_cases p <;> interval_cases n <;> simp at hpn ⊢

lemma quads_spec {v : ℕ → ℕ} {s : State} (hv : Env v s) (h5 : v 5 + (v 8 + v 8) ≤ v 7)
    {ns : ℕ} (γ : ℕ → ℕ → ℚ) {W : ℕ → Matrix (Fin (v 8)) (Fin (v 8)) ℝ}
    (hS : Slots m0 (v 7) (v 8) W ns (s.mem 2)) :
    ∀ n ≤ 4, Tr (quads ns γ n) s (fun s' => Env v s' ∧ Quads (s.mem 2) (v 7) (v 5) (v 6) (v 8)
      (fun p => ∑ q ∈ range ns, (γ p q : ℝ) • W q) n (s'.mem 2)) (1 + n * FC (v 8)) := by
  intro n
  induction n with
  | zero =>
    intro _; rw [Nat.zero_mul]
    exact Tr.skip ⟨hv, fun _ _ _ _ => rfl, fun q hq => by omega⟩
  | succ n ih =>
    intro hn
    refine ((ih (by omega)).seq (T' := FC (v 8)) ?_).mono (fun _ h => h) (by rw [Nat.succ_mul]; omega)
    rintro s1 ⟨hv1, K1, K2⟩
    have q1 := quad_le (h := v 8) (show n < 4 by omega)
    have q2 := Nat.mul_le_mul_right (v 8) (show n % 2 ≤ 1 by omega)
    refine (lin_spec 2 2 _ _ v _ _ (v 7 + v 8) s1 hv1 (Addr.off v (by omega) _)
      (Addr.off v (by omega) _) (γ n) _ _ (fun _ => v 7) (fun q => q * v 8) ns
      (fun q _ => Addr.var v (by omega)) (fun q _ => Addr.mulN v q)
      (fun _ q hq => by right; left; omega)).mono ?_ le_rfl
    rintro s2 ⟨hv2, U, -⟩
    refine ⟨hv2, fun i j hi hij => ?_, fun p hp => ?_⟩
    · rw [U.2 i j hi (by unfold InB at *; omega), K1 i j hi hij]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
      · rw [U.other (by have := quad_le (h := v 8) (show p < 4 by omega); omega)
          (quad_disj _ _ _ (by omega) (by omega) (by omega)), K2 p hp]
      · rw [U.1]
        refine sum_congr rfl fun q hq => ?_
        rw [← hS.2 q (mem_range.1 hq)]
        congr 1
        apply blk_congr
        intro i j _ _ _ _
        exact K1 i j (by omega) (by unfold InB; omega)

lemma quads_fin {m1 : ℕ → ℕ → ℝ} {r c : ℕ} {G : ℕ → Matrix (Fin h) (Fin h) ℝ}
    (hS : Slots m0 f h W l m1) (hQ : Quads m1 f r c h G 4 m) :
    Upd f r c (h + h) (join (G 0) (G 1) (G 2) (G 3)) m0 m := by
  refine ⟨?_, fun i j hi hij => ?_⟩
  · rw [blk_two, ← hQ.2 0 (by omega), ← hQ.2 1 (by omega), ← hQ.2 2 (by omega),
      ← hQ.2 3 (by omega)]
    simp
  · rw [hQ.1 i j (by omega) hij, hS.1 i j hi]

/-- the quadrants of the product as combinations of the seven products -/
noncomputable def StG (m0 : ℕ → ℕ → ℝ) (r c r' c' h : ℕ) (p : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
  ∑ q ∈ range 7, (sc p q : ℝ) • (QS (sa q) m0 r c h * QS (sb q) m0 r' c' h)

/-- Strassen's identities -/
lemma strassen (m0 : ℕ → ℕ → ℝ) (r c r' c' h : ℕ) :
    join (StG m0 r c r' c' h 0) (StG m0 r c r' c' h 1) (StG m0 r c r' c' h 2)
      (StG m0 r c r' c' h 3) = blk m0 r c (h + h) * blk m0 r' c' (h + h) := by
  rw [blk_two, blk_two, join_mul]
  simp only [StG, QS, sum_range_succ, range_zero, sum_empty, sa, sb, sc, tab, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_nil, Rat.cast_one, Rat.cast_zero, Rat.cast_neg, one_smul,
    zero_smul, neg_smul, zero_add, add_zero, Nat.zero_div, Nat.zero_mod, zero_mul,
    Nat.reduceDiv, Nat.reduceMod, one_mul]
  congr 1 <;> noncomm_ring

lemma FC_le {h : ℕ} (hh : 1 ≤ h) : FC h ≤ 5 * (h * h) := by
  unfold FC; nlinarith

/-- valuation of the locals after `h := N / 2` -/
lemma env_half {s : State} {h : ℕ} (h0 : s.var 0 = h + h) :
    Env (fun x => if x = 8 then h else s.var x) (s.setVar 8 ((NExpr.half (V 0)).eval s)) := by
  intro x _
  simp only [setVar_var, NExpr.eval, h0]
  split_ifs <;> omega

theorem mul_spec (k : ℕ) : ∃ T, MulOK k T ∧ T + 53 * 4 ^ k ≤ 55 * 7 ^ k := by
  induction k with
  | zero =>
    refine ⟨2, ?_, by norm_num⟩
    intro s N hN h0 h1 h2 h3
    obtain rfl : N = 1 := by simpa using hN
    refine Tr.ite (T := 1) (fun h => ?_) (fun _ => ?_)
    · simp only [NExpr.eval, h0] at h; omega
    · refine Tr.put ⟨?_, ?_⟩
      · ext i j
        simp [blk, NExpr.eval, RExpr.eval, mul_apply]
      · intro i j _ hij
        rw [setMem_mem, if_neg]
        rintro ⟨-, rfl, rfl⟩
        apply hij; simp [InB, NExpr.eval]
  | succ k ih =>
    obtain ⟨T, hT, hc⟩ := ih
    refine ⟨1 + (1 + ((1 + 7 * (FC (2 ^ k) + (FC (2 ^ k) + (9 + T)))) + (1 + 4 * FC (2 ^ k)))), ?_, ?_⟩
    · intro s N hN h0 h1 h2 h3
      obtain ⟨h, hh⟩ : ∃ h, h = 2 ^ k := ⟨_, rfl⟩
      have hh1 : 1 ≤ h := hh ▸ Nat.one_le_two_pow
      obtain rfl : N = h + h := by rw [hN, hh]; ring
      rw [← hh]
      refine Tr.ite (fun _ => ?_) (fun hn => ?_)
      swap
      · exfalso; apply hn; simp only [NExpr.eval, h0]; omega
      have hE := env_half h0
      set v : ℕ → ℕ := fun x => if x = 8 then h else s.var x with hvdef
      refine (Tr.set (Q := fun s1 => Env v s1 ∧ s1.mem = s.mem) ⟨hE, rfl⟩).seq ?_
      rintro s1 ⟨hv, hm⟩
      refine (prods_spec hT hv hh h1 h2 7 le_rfl).seq ?_
      rintro s2 ⟨hv2, S2⟩
      refine (quads_spec hv2 h3 sc S2 4 le_rfl).mono ?_ le_rfl
      rintro s3 ⟨hv3, Q3⟩
      have := quads_fin S2 Q3
      rw [hm] at this
      rw [← strassen]
      exact this
    · have h1 := FC_le (Nat.one_le_two_pow (n := k))
      have h2 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
      have h3 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      rw [h2] at h1
      rw [pow_succ, pow_succ]
      omega

/-! ### block inversion -/

lemma LP.congr {m m' : ℕ → ℕ → ℝ} {r c r' c' N : ℕ} (H : LP m r c N)
    (h : blk m' r' c' N = blk m r c N) : LP m' r' c' N := by
  intro j hj
  have e : ∀ (m : ℕ → ℕ → ℝ) (r c : ℕ), blk m r c j =
      (blk m r c N).submatrix (Fin.castLE hj) (Fin.castLE hj) := fun _ _ _ => rfl
  rw [e, h, ← e]
  exact H j hj

/-- the nine slots of one level of the block inversion -/
noncomputable def IW {h : ℕ} (A B C D : Matrix (Fin h) (Fin h) ℝ) : ℕ → Matrix (Fin h) (Fin h) ℝ
  | 0 => A⁻¹
  | 1 => C * A⁻¹
  | 2 => A⁻¹ * B
  | 3 => C * A⁻¹ * B
  | 4 => D - C * A⁻¹ * B
  | 5 => (D - C * A⁻¹ * B)⁻¹
  | 6 => A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹
  | 7 => (D - C * A⁻¹ * B)⁻¹ * (C * A⁻¹)
  | 8 => A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * (C * A⁻¹)
  | _ => 0

lemma ic_join {h : ℕ} (A B C D : Matrix (Fin h) (Fin h) ℝ) (hA : A.det ≠ 0)
    (hS : (D - C * A⁻¹ * B).det ≠ 0) (G : ℕ → Matrix (Fin h) (Fin h) ℝ)
    (hG : G = fun p => ∑ q ∈ range 9, (ic p q : ℝ) • IW A B C D q) :
    join (G 0) (G 1) (G 2) (G 3) = (join A B C D)⁻¹ := by
  rw [join_inv A B C D hA hS, hG]
  simp only [sum_range_succ, range_zero, sum_empty, ic, tab, List.getD_cons_zero,
    List.getD_cons_succ, List.getD_nil, Rat.cast_one, Rat.cast_zero, Rat.cast_neg, one_smul,
    zero_smul, neg_smul, zero_add, add_zero, IW]

/-- one multiplication step in the slot phase -/
lemma mulTo_step {k T : ℕ} (H : MulOK k T) {v : ℕ → ℕ} {s : State} (hv : Env v s)
    (h8 : v 8 = 2 ^ k) {l : ℕ} {W : ℕ → Matrix (Fin (v 8)) (Fin (v 8)) ℝ}
    (hS : Slots m0 (v 7) (v 8) W l (s.mem 2)) {r1 c1 r2 c2 : NExpr} {R1 C1 R2 C2 : ℕ}
    (a1 : Addr v r1 R1) (a2 : Addr v c1 C1) (a3 : Addr v r2 R2) (a4 : Addr v c2 C2)
    (h1 : R1 ≤ v 7) (h2 : R2 ≤ v 7)
    (hW : blk (s.mem 2) R1 C1 (v 8) * blk (s.mem 2) R2 C2 (v 8) = W l) :
    Tr (mulTo l r1 c1 r2 c2) s
      (fun s' => Env v s' ∧ Slots m0 (v 7) (v 8) W (l + 1) (s'.mem 2)) (9 + T) := by
  refine (mul_call H hv h8 l a1 a2 a3 a4 h1 h2).mono ?_ le_rfl
  rintro s' ⟨h, U⟩
  exact ⟨h, hS.step (hW ▸ U)⟩

lemma invTo_step {k T : ℕ} (H : InvOK k T) {v : ℕ → ℕ} {s : State} (hv : Env v s)
    (h8 : v 8 = 2 ^ k) {l : ℕ} {W : ℕ → Matrix (Fin (v 8)) (Fin (v 8)) ℝ}
    (hS : Slots m0 (v 7) (v 8) W l (s.mem 2)) {r1 c1 : NExpr} {R1 C1 : ℕ}
    (a1 : Addr v r1 R1) (a2 : Addr v c1 C1)
    (h1 : R1 ≤ v 7) (hL : LP (s.mem 2) R1 C1 (v 8))
    (hW : (blk (s.mem 2) R1 C1 (v 8))⁻¹ = W l) :
    Tr (invTo l r1 c1) s
      (fun s' => Env v s' ∧ Slots m0 (v 7) (v 8) W (l + 1) (s'.mem 2)) (9 + T) := by
  refine (inv_call H hv h8 l a1 a2 h1 hL).mono ?_ le_rfl
  rintro s' ⟨h, U⟩
  exact ⟨h, hS.step (hW ▸ U)⟩

lemma invSteps_spec {k M T : ℕ} (HM : MulOK k M) (HI : InvOK k T) {v : ℕ → ℕ} {s : State}
    (hv : Env v s) (h8 : v 8 = 2 ^ k) (h1 : v 1 + (v 8 + v 8) ≤ v 7)
    (hL : LP (s.mem 2) (v 1) (v 2) (v 8 + v 8)) :
    Tr invSteps s (fun s' => Env v s' ∧ Slots (s.mem 2) (v 7) (v 8)
      (IW (blk (s.mem 2) (v 1) (v 2) (v 8)) (blk (s.mem 2) (v 1) (v 2 + v 8) (v 8))
        (blk (s.mem 2) (v 1 + v 8) (v 2) (v 8)) (blk (s.mem 2) (v 1 + v 8) (v 2 + v 8) (v 8)))
      9 (s'.mem 2)) (2 * (9 + T) + 6 * (9 + M) + FC (v 8)) := by
  set A := blk (s.mem 2) (v 1) (v 2) (v 8) with hA
  set B := blk (s.mem 2) (v 1) (v 2 + v 8) (v 8) with hB
  set C := blk (s.mem 2) (v 1 + v 8) (v 2) (v 8) with hC
  set D := blk (s.mem 2) (v 1 + v 8) (v 2 + v 8) (v 8) with hD
  have a7 : Addr v (V 7) (v 7) := Addr.var v (by omega)
  have r0 : Addr v (off 1 0) (v 1) := by simpa using Addr.off v (x := 1) (by omega) 0
  have r1 : Addr v (off 1 1) (v 1 + v 8) := by simpa using Addr.off v (x := 1) (by omega) 1
  have c0 : Addr v (off 2 0) (v 2) := by simpa using Addr.off v (x := 2) (by omega) 0
  have c1 : Addr v (off 2 1) (v 2 + v 8) := by simpa using Addr.off v (x := 2) (by omega) 1
  have hS0 : Slots (s.mem 2) (v 7) (v 8) (IW A B C D) 0 (s.mem 2) :=
    ⟨fun _ _ _ => rfl, fun q hq => by omega⟩
  have hT : 2 * (9 + T) + 6 * (9 + M) + FC (v 8) = (9 + T) + ((9 + M) + ((9 + M) + ((9 + M) +
    (FC (v 8) + ((9 + T) + ((9 + M) + ((9 + M) + (9 + M)))))))) := by ring
  rw [hT]
  refine (invTo_step HI hv h8 hS0 r0 c0 (by omega) (fun j hj => hL j (by omega)) rfl).seq ?_
  rintro s1 ⟨v1, S1⟩
  refine (mulTo_step HM v1 h8 S1 r1 c0 a7 (Addr.mulN v 0) (by omega) le_rfl ?_).seq ?_
  · rw [S1.low (by omega), S1.2 0 (by omega)]; rfl
  rintro s2 ⟨v2, S2⟩
  refine (mulTo_step HM v2 h8 S2 a7 (Addr.mulN v 0) r0 c1 le_rfl (by omega) ?_).seq ?_
  · rw [S2.2 0 (by omega), S2.low (by omega)]; rfl
  rintro s3 ⟨v3, S3⟩
  refine (mulTo_step HM v3 h8 S3 a7 (Addr.mulN v 1) r0 c1 le_rfl (by omega) ?_).seq ?_
  · rw [S3.2 1 (by omega), S3.low (by omega)]; rfl
  rintro s4 ⟨v4, S4⟩
  refine (lin_spec 2 2 _ _ v _ _ (v 7 + v 8) s4 v4 a7 (Addr.mulN v 4) _ _ _
    (fun q => if q = 0 then v 1 + v 8 else v 7) (fun q => if q = 0 then v 2 + v 8 else 3 * v 8) 2
    (fun q _ => ?_) (fun q _ => ?_) (fun _ q hq => ?_)).seq ?_
  · split_ifs
    exacts [r1, a7]
  · split_ifs
    exacts [c1, Addr.mulN v 3]
  · unfold Disj; split_ifs <;> omega
  rintro s5 ⟨v5, U5, -⟩
  have S5 := S4.step (m' := s5.mem 2) (by
    convert U5 using 1
    rw [sum_range_succ, sum_range_one]
    simp only [if_true, one_ne_zero, if_false]
    rw [S4.low (by omega), S4.2 3 (by omega)]
    simp [IW, sub_eq_add_neg, hD])
  have hb4 : blk (s5.mem 2) (v 7) (4 * v 8) (v 8) = D - C * A⁻¹ * B := S5.2 4 (by omega)
  refine (invTo_step HI v5 h8 S5 a7 (Addr.mulN v 4) le_rfl ?_ ?_).seq ?_
  · intro j hj
    have := schur_lead (s.mem 2) (v 1) (v 2) (v 8) j hj hL
    rw [← hA, ← hB, ← hC, ← hD, ← hb4] at this
    exact this
  · rw [hb4]; rfl
  rintro s6 ⟨v6, S6⟩
  refine (mulTo_step HM v6 h8 S6 a7 (Addr.mulN v 2) a7 (Addr.mulN v 5) le_rfl le_rfl ?_).seq ?_
  · rw [S6.2 2 (by omega), S6.2 5 (by omega)]; rfl
  rintro s7 ⟨v7, S7⟩
  refine (mulTo_step HM v7 h8 S7 a7 (Addr.mulN v 5) a7 (Addr.mulN v 1) le_rfl le_rfl ?_).seq ?_
  · rw [S7.2 5 (by omega), S7.2 1 (by omega)]; rfl
  rintro s8 ⟨v8, S8⟩
  refine mulTo_step HM v8 h8 S8 a7 (Addr.mulN v 6) a7 (Addr.mulN v 1) le_rfl le_rfl ?_
  rw [S8.2 6 (by omega), S8.2 1 (by omega)]; rfl

theorem inv_spec (k : ℕ) : InvOK k (100 * 7 ^ k) := by
  induction k with
  | zero =>
    intro s N hN h0 h1 h3 hL
    obtain rfl : N = 1 := by simpa using hN
    refine (Tr.ite (T := 1) (fun h => ?_) (fun _ => ?_)).mono (fun _ h => h) (by norm_num)
    · simp only [NExpr.eval, h0] at h; omega
    · refine Tr.put ⟨?_, ?_⟩
      · symm
        apply inv_eq_right_inv
        have := hL 1 le_rfl
        rw [det_fin_one] at this
        ext i j
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
        simp only [blk, Fin.val_zero, add_zero] at this
        simp [blk, NExpr.eval, RExpr.eval, mul_apply, this]
      · intro i j _ hij
        rw [setMem_mem, if_neg]
        rintro ⟨-, rfl, rfl⟩
        apply hij; simp [InB, NExpr.eval]
  | succ k ih =>
    obtain ⟨M, hM, hc⟩ := mul_spec k
    intro s N hN h0 h1 h3 hL
    obtain ⟨h, hh⟩ : ∃ h, h = 2 ^ k := ⟨_, rfl⟩
    have hh1 : 1 ≤ h := hh ▸ Nat.one_le_two_pow
    obtain rfl : N = h + h := by rw [hN, hh]; ring
    have hcost : 1 + (1 + ((2 * (9 + 100 * 7 ^ k) + 6 * (9 + M) + FC h) + (1 + 4 * FC h))) ≤
        100 * 7 ^ (k + 1) := by
      have h1 := FC_le hh1
      have h2 : h * h = 4 ^ k := by rw [hh, ← mul_pow]; norm_num
      have h4 : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) _
      have h3 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by omega)
      rw [h2] at h1
      rw [pow_succ]
      omega
    refine Tr.mono ?_ (fun _ h => h) hcost
    refine Tr.ite (fun _ => ?_) (fun hn => ?_)
    swap
    · exfalso; apply hn; simp only [NExpr.eval, h0]; omega
    have hE := env_half h0
    set v : ℕ → ℕ := fun x => if x = 8 then h else s.var x with hvdef
    refine (Tr.set (Q := fun s1 => Env v s1 ∧ s1.mem = s.mem) ⟨hE, rfl⟩).seq ?_
    rintro s1 ⟨hv, hm⟩
    rw [← hm] at hL ⊢
    refine (invSteps_spec hM ih hv hh h1 hL).seq ?_
    rintro s2 ⟨hv2, S2⟩
    refine (quads_spec hv2 h3 ic S2 4 le_rfl).mono ?_ le_rfl
    rintro s3 ⟨hv3, Q3⟩
    have := quads_fin S2 Q3
    have d1 : (blk (s1.mem 2) (v 1) (v 2) (v 8)).det ≠ 0 := hL (v 8) (Nat.le_add_right h h)
    have d2 : (blk (s1.mem 2) (v 1 + v 8) (v 2 + v 8) (v 8) - blk (s1.mem 2) (v 1 + v 8) (v 2) (v 8) *
        (blk (s1.mem 2) (v 1) (v 2) (v 8))⁻¹ * blk (s1.mem 2) (v 1) (v 2 + v 8) (v 8)).det ≠ 0 :=
      schur_lead (s1.mem 2) (v 1) (v 2) (v 8) (v 8) le_rfl hL
    rw [ic_join _ _ _ _ d1 d2 _ rfl, ← blk_two] at this
    exact this

/-! ### padding -/

section pad
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- the array with `A` in the corner and the identity below it -/
def Pad (P : ℕ) (m : ℕ → ℕ → ℝ) : Prop := ∀ i j, i < P → j < P →
  m i j = if h : i < n ∧ j < n then A ⟨i, h.1⟩ ⟨j, h.2⟩ else if i = j then 1 else 0

variable {A}

lemma Pad.block {d e : ℕ} {m : ℕ → ℕ → ℝ} (H : Pad A (n + d) m) (he : e ≤ d) :
    blk m 0 0 (n + e) = (fromBlocks A 0 0 (1 : Matrix (Fin e) (Fin e) ℝ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
  ext i j
  have h := H i j (by omega) (by omega)
  have h' : blk m 0 0 (n + e) i j = m i j := by simp [blk]
  rw [h', h]
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  have el : ∀ i : Fin n, ((finSumFinEquiv (Sum.inl i) : Fin (n + e)) : ℕ) = i := fun _ => rfl
  have er : ∀ i : Fin e, ((finSumFinEquiv (Sum.inr i) : Fin (n + e)) : ℕ) = n + i := fun _ => rfl
  rcases i with i | i <;> rcases j with j | j <;> simp only [el, er]
  · simp
  · have := i.2
    rw [dif_neg (by omega), if_neg (by omega)]; rfl
  · have := j.2
    rw [dif_neg (by omega), if_neg (by omega)]; rfl
  · rw [dif_neg (by omega)]
    simp [one_apply, Fin.ext_iff]

lemma Pad.lead {P : ℕ} {m : ℕ → ℕ → ℝ} (H : Pad A P m) (hP : n ≤ P)
    (hA : A.det ≠ 0) (hl : ∀ k : ℕ, (A.submatrix (Subtype.val : {i : Fin n // i.val < k} → Fin n)
      Subtype.val).det ≠ 0) : LP m 0 0 P := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hP
  rcases le_total j n with h | h
  · let e : Fin j ≃ {i : Fin n // i.val < j} :=
      ⟨fun i => ⟨Fin.castLE h i, i.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have := hl j
    rw [← det_submatrix_equiv_self e] at this
    convert this using 2
    ext a b
    have h' : blk m 0 0 j a b = m a b := by simp [blk]
    rw [h', H a b (by omega) (by omega), dif_pos ⟨by omega, by omega⟩]
    rfl
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [H.block (by omega), det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact hA

lemma Pad.inv {P : ℕ} {m : ℕ → ℕ → ℝ} (H : Pad A P m) (hP : n ≤ P) (hA : A.det ≠ 0)
    (i j : Fin n) : (blk m 0 0 P)⁻¹ (Fin.castLE hP i) (Fin.castLE hP j) = A⁻¹ i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hP
  have h : (blk m 0 0 (n + d))⁻¹ = (fromBlocks A⁻¹ 0 0 (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    apply inv_eq_right_inv
    rw [H.block le_rfl, submatrix_mul_equiv, fromBlocks_multiply]
    simp [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)]
  rw [h]
  have e : ∀ i : Fin n, Fin.castLE hP i = finSumFinEquiv (Sum.inl i) := fun _ => rfl
  rw [e, e]
  simp only [submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁]

end pad

/-! ### the main procedure -/

lemma dbl_spec (s : State) (n : ℕ) (h0 : s.var 0 = n) (h8 : s.var 8 = 1) :
    Tr dbl s (fun s' => s'.mem = s.mem ∧ s'.var 0 = n ∧
      ∃ k, s'.var 8 = 2 ^ k ∧ 2 ^ k ≤ 2 * (n + 1) ∧ n ≤ 2 ^ k) (1 + n * (1 + (1 + 1))) := by
  refine (Tr.loop (x := 9) (e := V 0) (s := s) (fun i t => t.mem = s.mem ∧ t.var 0 = n ∧
      ∃ k, t.var 8 = 2 ^ k ∧ 2 ^ k ≤ 2 * (n + 1) ∧ (n ≤ 2 ^ k ∨ i < 2 ^ k)) n (1 + 1) h0
    ⟨rfl, h0, 0, by simpa using h8, by simp; omega, by simp⟩ ?_).mono ?_ le_rfl
  · rintro i hi t ⟨h1, h2, k, h3, h4, h5⟩
    refine Tr.ite (fun h => ?_) (fun h => ?_) <;>
      simp only [NExpr.eval, setVar_var, h2, h3] at h <;> norm_num at h
    · refine Tr.set ⟨h1, by simpa using h2, k + 1, ?_, ?_, ?_⟩
      · simp [NExpr.eval, h3, pow_succ]; ring
      · rw [pow_succ]; omega
      · rw [pow_succ]; right; omega
    · exact Tr.skip ⟨h1, by simpa using h2, k, by simpa using h3, h4, Or.inl h⟩
  · rintro t ⟨h1, h2, k, h3, h4, h5⟩
    exact ⟨h1, h2, k, h3, h4, by omega⟩

lemma copy_spec (B A : ℕ) (hAB : A ≠ B) {v : ℕ → ℕ} {s : State} (hv : Env v s) :
    Tr (copyP B A) s (fun s' => Env v s' ∧ blk (s'.mem B) 0 0 (v 8) = blk (s.mem A) 0 0 (v 8) ∧
      ∀ A', A' ≠ B → s'.mem A' = s.mem A') (FC (v 8)) := by
  refine (lin_spec A B _ _ v _ _ 0 s hv (Addr.num v 0) (Addr.num v 0) (fun _ => 1) _ _
    (fun _ => 0) (fun _ => 0) 1 (fun _ _ => Addr.num v 0) (fun _ _ => Addr.num v 0)
    (fun h => absurd h hAB)).mono ?_ le_rfl
  rintro s' ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, h3⟩
  rw [h2.1]; simp

lemma pad_spec {v : ℕ → ℕ} {s : State} (hv : Env v s) :
    Tr padP s (fun s' => Env v s' ∧ ∀ a b, s'.mem 2 a b =
      if a = b ∧ v 0 ≤ a ∧ a < v 8 then 1 else s.mem 2 a b) (1 + v 8 * (1 + (1 + 1))) := by
  refine Tr.loop (fun i t => Env v t ∧ ∀ a b, t.mem 2 a b =
      if a = b ∧ v 0 ≤ a ∧ a < i then 1 else s.mem 2 a b) (v 8) (1 + 1) (hv 8 (by omega))
    ⟨hv, fun a b => by simp⟩ ?_
  rintro i hi t ⟨h1, h2⟩
  have h1' : Env v (t.setVar 9 i) := h1.setVar (by omega)
  have e9 : (t.setVar 9 i).var 9 = i := by simp
  have e0 := h1' 0 (by omega)
  refine Tr.ite (fun h => ?_) (fun h => ?_) <;> simp only [NExpr.eval, e9, e0] at h
  · refine Tr.skip ⟨h1', fun a b => ?_⟩
    rw [setVar_mem, h2]
    congr 1
    apply propext; constructor <;> rintro ⟨x, y, z⟩ <;> refine ⟨x, y, ?_⟩ <;> omega
  · refine Tr.put ⟨h1', fun a b => ?_⟩
    rw [setMem_mem, setVar_mem, h2]
    simp only [NExpr.eval, RExpr.eval, e9, true_and, Rat.cast_one]
    split_ifs <;> first | rfl | omega

lemma main_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (hl : ∀ k : ℕ, (A.submatrix (Subtype.val : {i : Fin n // i.val < k} → Fin n)
      Subtype.val).det ≠ 0) :
    ∃ k, 2 ^ k ≤ 2 * (n + 1) ∧ Tr mainP (input A)
      (fun s' => ∀ i j : Fin n, s'.mem 1 i j = A⁻¹ i j) (128 * 7 ^ k) := by
  have hfirst := Tr.set (s := input A) (x := 8) (e := .num 1)
    (Q := fun t => t.mem = (input A).mem ∧ t.var 0 = n ∧ t.var 8 = 1)
    ⟨rfl, by simp [input], by simp [NExpr.eval]⟩
  obtain ⟨s0, t0, r0, ⟨m0', v00, v08⟩, c0⟩ := hfirst
  obtain ⟨s1, t1, r1, ⟨m1, v0, k, v8, hk1, hk2⟩, c1⟩ := dbl_spec s0 n v00 v08
  refine ⟨k, hk1, ?_⟩
  have hcost : 1 + ((1 + n * (1 + (1 + 1))) + (FC (2 ^ k) + ((1 + 2 ^ k * (1 + (1 + 1))) +
      ((1 + 8 + 100 * 7 ^ k) + FC (2 ^ k))))) ≤ 128 * 7 ^ k := by
    have h1 := FC_le (Nat.one_le_two_pow (n := k))
    have h2 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
    have h3 : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) _
    have h5 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [h2] at h1
    omega
  refine Tr.mono ?_ (fun _ h => h) hcost
  refine Tr.seq (Q := fun s => s0 = s) ⟨s0, t0, r0, rfl, c0⟩ ?_
  rintro _ rfl
  refine Tr.seq (Q := fun s => s1 = s) ⟨s1, t1, r1, rfl, c1⟩ ?_
  rintro _ rfl
  have hv : Env s1.var s1 := fun _ _ => rfl
  set v := s1.var with hvdef
  rw [← v8]
  refine (copy_spec 2 0 (by omega) hv).seq ?_
  rintro s3 ⟨hv3, C3, -⟩
  refine (pad_spec hv3).seq ?_
  rintro s4 ⟨hv4, M4⟩
  have hPad : Pad A (v 8) (s4.mem 2) := by
    intro i j hi hj
    have h3 : s3.mem 2 i j = s1.mem 0 i j := by
      simpa [blk] using congrFun (congrFun C3 ⟨i, hi⟩) ⟨j, hj⟩
    rw [M4, h3, m1, m0', v0]
    simp only [input, true_and]
    by_cases h : i < n ∧ j < n
    · rw [if_neg (by omega), dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h]
      by_cases hij : i = j
      · rw [if_pos (by omega), if_pos hij]
      · rw [if_neg (by tauto), if_neg hij]
  have hP : n ≤ v 8 := by omega
  refine Tr.seq (Q := fun s => Env v s ∧ blk (s.mem 2) 0 0 (v 8) = (blk (s4.mem 2) 0 0 (v 8))⁻¹)
    ?_ ?_
  · refine Tr.call (q := invP) rfl ?_
    set u := callState s4 [V 8, .num 0, .num 0, .num 0, .num 0, .num 0, .num 0, V 8] with hu
    have e0 : u.var 0 = v 8 := hv4 8 (by omega)
    have e1 : u.var 1 = 0 := rfl
    have e2 : u.var 2 = 0 := rfl
    have e5 : u.var 5 = 0 := rfl
    have e6 : u.var 6 = 0 := rfl
    have e7 : u.var 7 = v 8 := hv4 8 (by omega)
    have := inv_spec k u (v 8) v8 e0 (by omega) (by omega)
      (by rw [e1, e2]; exact hPad.lead hP hA hl)
    simp only [e1, e2, e5, e6, e7] at this
    exact this.mono (fun s' h => ⟨hv4, h.1⟩) le_rfl
  · rintro s5 ⟨hv5, I5⟩
    refine (copy_spec 1 2 (by omega) hv5).mono ?_ le_rfl
    rintro s6 ⟨-, C6, -⟩ i j
    rw [← hPad.inv hP hA, ← I5, ← C6]
    simp [blk]

end T1M408619

theorem OMA.solution : type_of% @OMA.S_mo_408619_c2.main := by
  refine ⟨T1M408619.procs, 896, Real.logb 2 7, T1M408619.logb_two_seven_lt, ?_⟩
  intro n A h1 h2 h3 hA
  obtain ⟨k, hk, s', t, hr, hQ, ht⟩ := T1M408619.main_spec A hA
    (T1M408619.leading_det_ne_zero A h1 h2 h3 hA)
  refine ⟨s', t, hr, hQ, ?_⟩
  have h7 := T1M408619.seven_pow_le k n hk
  have ht' : (t : ℝ) ≤ 128 * 7 ^ k := by exact_mod_cast ht
  linarith
