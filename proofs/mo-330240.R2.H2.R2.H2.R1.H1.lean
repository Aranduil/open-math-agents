import OMAReductions.R_mo_330240_R2_H2_R2_H2_R1

-- Step mo-330240.R2.H2.R2.H2.R1.H1
-- Credit: @Qnia28

/-!
# A finite bound for the odd part 1 modulo 4 in Monsky's Example 2

Source: https://mathoverflow.net/questions/330240 . The pivot criterion is
the one used by @rongou in `reductions/mo-330240.R2.lean`.

The cubic recurrence has symmetric symbol F(s,t) = (s+t)^3 + st.
Convolving a separating functional with the rows gives a table U on which
F acts by a symmetric outer product. In characteristic two, F raised to
a power of two acts by the same stencil at that spacing. Its diagonal
recovers one coefficient of the functional.
-/

namespace MonskyDyadic

open Polynomial OMA.S_mo_330240 Finset

private abbrev K := ZMod 2
private abbrev R := (ZMod 2)[X]
private abbrev Table := ℕ → ℕ → K

private lemma cubic (n : ℕ) :
    A (n+3) = X^3 * A n + X^2 * A (n+1) + X * A (n+2) + X * A (n+1) := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    rw [show A (n+1+3) = X^4 * A n + X^2 * A (n+1) + X * A (n+2) by rfl,
        show n+1+2 = n+3 by omega, ih]
    have two : (2 : R) = 0 := CharP.cast_eq_zero _ 2
    ring_nf
    simp [two]

private def step (s : ℕ) (u : Table) (i j : ℕ) : K :=
  u (i+3*s) j + u (i+2*s) (j+s) + u (i+s) (j+2*s) + u i (j+3*s) + u (i+s) (j+s)

private lemma twice (s : ℕ) (u : Table) : step (s+s) u = step s (step s u) := by
  funext i j
  simp only [step]
  ring_nf
  simp [show (2 : K) = 0 by decide, show (3 : K) = 1 by decide, show (4 : K) = 0 by decide]

private def Sym (u : Table) : Prop := ∀ i j, u i j = u j i

private lemma step_sym {u : Table} (h : Sym u) (s : ℕ) : Sym (step s u) := by
  intro i j
  unfold step
  rw [h (i+3*s) j, h (i+2*s) (j+s), h (i+s) (j+2*s), h i (j+3*s), h (i+s) (j+s)]
  abel

private lemma step_diag {u : Table} (h : Sym u) (s i : ℕ) :
    step s u i i = u (i+s) (i+s) := by
  unfold step
  rw [h (i+3*s) i, h (i+2*s) (i+s)]
  rw [add_assoc (u i (i+3*s)), CharTwo.add_self_eq_zero, add_zero,
    CharTwo.add_self_eq_zero, zero_add]

private lemma scaled {u : Table} {a : ℕ → K} (h : ∀ i j, step 1 u i j = a i * a j)
    (e : ℕ) : Sym (step (2^e) u) ∧
      ∀ i, step (2^e) u i i = a (i+2^e-1) * a (i+2^e-1) := by
  induction e with
  | zero =>
    simp only [pow_zero, Nat.add_sub_cancel]
    exact ⟨fun i j => by rw [h, h, mul_comm], fun i => h i i⟩
  | succ e ih =>
    rw [pow_succ, mul_two, twice]
    refine ⟨step_sym ih.1 _, fun i => ?_⟩
    rw [step_diag ih.1, ih.2, Nat.add_assoc]

private noncomputable def term (L : R →ₗ[K] K) (i j k : ℕ) : K :=
  L (X^k) * L (X^i * A (j-(k+1)))

private noncomputable def grid (L : R →ₗ[K] K) (i j : ℕ) : K :=
  ∑ k ∈ range j, term L i j k

variable (L : R →ₗ[K] K)

private lemma grid_step (i j : ℕ) : step 1 (grid L) i j = L (X^i) * L (X^j) := by
  have recTerm (k : ℕ) (hk : k ∈ range j) :
      term L i (j+3) k = term L (i+3) j k + term L (i+2) (j+1) k +
        term L (i+1) (j+2) k + term L (i+1) (j+1) k := by
    have := mem_range.mp hk
    unfold term
    rw [show j+3-(k+1) = j-(k+1)+3 by omega, cubic,
      show j+2-(k+1) = j-(k+1)+2 by omega, show j+1-(k+1) = j-(k+1)+1 by omega]
    simp only [mul_add, map_add, ← mul_assoc, pow_add, pow_one]
  have e1 (r : ℕ) : grid L r (j+1) = ∑ k ∈ range j, term L r (j+1) k := by
    simp [grid, sum_range_succ, term, A]
  have e2 (r : ℕ) : grid L r (j+2) = ∑ k ∈ range j, term L r (j+2) k := by
    simp [grid, sum_range_succ, term, A]
  have e3 : grid L i (j+3) = (∑ k ∈ range j, term L i (j+3) k) + L (X^j) * L (X^i) := by
    simp [grid, sum_range_succ, term, A]
  unfold step
  simp only [mul_one, e1, e2, e3, sum_congr rfl recTerm, sum_add_distrib]
  unfold grid
  ring_nf
  simp [show (2 : K) = 0 by decide]

private lemma grid_low {d : ℕ} (low : ∀ k < d, L (X^k) = 0)
    (i j : ℕ) (small : i+j ≤ 2*d+2) : grid L i j = 0 := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    match j with
    | 0 | 1 | 2 => simp [grid, term, sum_range_succ, A]
    | j+3 =>
      have p : L (X^i) * L (X^j) = 0 := by
        by_cases hi : i < d
        · rw [low _ hi, zero_mul]
        · rw [low j (by omega), mul_zero]
      have g := grid_step L i j
      simp only [step, mul_one, p] at g
      simpa only [ih j (by omega) (i+3) (by omega), ih (j+1) (by omega) (i+2) (by omega),
        ih (j+2) (by omega) (i+1) (by omega), ih (j+1) (by omega) (i+1) (by omega),
        zero_add, add_zero] using g

private def skew (u : Table) (i j : ℕ) : K := u i j + u j i

private lemma skew_step {u : Table} (h : Sym (step 1 u)) (i j : ℕ) :
    step 1 (skew u) i j = 0 := by
  calc
    _ = step 1 u i j + step 1 u j i := by unfold step skew; abel
    _ = 0 := by rw [h i j, CharTwo.add_self_eq_zero]

private lemma shift_four {v : Table} (h : ∀ i j, step 1 v i j = 0) (i j : ℕ) :
    v (i+4) j + v i (j+4) = v (i+2) (j+1) + v (i+1) (j+2) := by
  have e := congrArg₂ (· + ·) (h (i+1) j) (h i (j+1))
  simp only [step, mul_one, Nat.add_assoc, zero_add] at e
  have cancel (a b c : K) (p : a+b+c = 0) : a = b+c := by
    rw [add_assoc] at p
    rw [← add_zero a, ← CharTwo.add_self_eq_zero (b+c), ← add_assoc, p, zero_add]
  apply cancel
  rw [← e]
  ring_nf
  simp [show (2 : K) = 0 by decide]

-- The first two possible nonzero antidiagonals are constant at every
-- fourth position. Their boundary values determine the central entries.
private lemma diagonal {u : Table} (h : Sym (step 1 u)) (b : ℕ)
    (low : ∀ i j, i+j ≤ 8*b+2 → u i j = 0) :
    step 1 u (4*b) (4*b) = skew u 0 (8*b+3) + skew u 0 (8*b+4) := by
  let v := skew u
  have hv : ∀ i j, step 1 v i j = 0 := skew_step h
  have vs (i j : ℕ) : v i j = v j i := add_comm _ _
  have vz (i j : ℕ) (hij : i+j ≤ 8*b+2) : v i j = 0 := by
    simp only [v, skew, low i j hij, low j i (by omega), zero_add]
  have edge (r j : ℕ) (hr : 4*r+j = 8*b+3) : v (4*r) j = v 0 (8*b+3) := by
    induction r generalizing j with
    | zero => rw [show j=8*b+3 by omega]
    | succ r ih =>
      rw [show 4*(r+1) = 4*r+4 by omega]
      have e := shift_four hv (4*r) j
      rw [ih (j+4) (by omega), vz (4*r+2) (j+1) (by omega),
        vz (4*r+1) (j+2) (by omega), zero_add] at e
      exact add_right_cancel (e.trans (CharTwo.add_self_eq_zero _).symm)
  have nextEdge (r s : ℕ) (hr : 4*r+4*s = 8*b+4) : v (4*r) (4*s) = v 0 (8*b+4) := by
    induction r generalizing s with
    | zero => rw [show 4*s=8*b+4 by omega]
    | succ r ih =>
      have e := shift_four hv (4*r) (4*s)
      rw [show 4*s+4=4*(s+1) by omega, ih (s+1) (by omega)] at e
      have c := hv (4*r) (4*s)
      simp only [step, mul_one] at c
      rw [vs (4*r+3), edge s _ (by omega), edge r _ (by omega),
        vz (4*r+1) (4*s+1) (by omega), add_zero, add_comm _ (v 0 (8*b+3)),
        ← add_assoc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at c
      rw [show 4*(r+1) = 4*r+4 by omega]
      exact add_right_cancel ((e.trans c).trans (CharTwo.add_self_eq_zero _).symm)
  let a := 4*b
  have near : v (a+1) (a+2) = v 0 (8*b+4) := by
    have e := hv a (a+1)
    have z : v a (a+1+3) = v 0 (8*b+4) := by
      rw [show a+1+3=4*(b+1) by unfold a; omega]
      exact nextEdge b (b+1) (by omega)
    have self : v (a+2) (a+1+1) = 0 := CharTwo.add_self_eq_zero _
    simp only [step, mul_one, self, z, add_zero, vs (a+3) (a+1),
      CharTwo.add_self_eq_zero, zero_add] at e
    exact add_left_cancel (e.trans (CharTwo.add_self_eq_zero _).symm)
  have far : v a (a+3) = v 0 (8*b+3) := edge b _ (by unfold a; omega)
  change step 1 u a a = _
  calc
    _ = v a (a+3) + v (a+1) (a+2) + u (a+1) (a+1) := by
      simp only [step, mul_one, v, skew]
      abel
    _ = _ := by rw [far, near, low _ _ (by unfold a; omega), add_zero]

/-- The two boundary sums give a quadratic identity for *any* linear
functional vanishing in degrees below `d`. -/
theorem moment_identity (e b d : ℕ)
    (hd : d+1 = (4*b+1)*2^e) (low : ∀ k < d, L (X^k) = 0) :
    L (X^d) * L (X^d) =
      (∑ k ∈ range ((8*b+3)*2^e), L (X^k) * L (A ((8*b+3)*2^e-(k+1)))) +
      (∑ k ∈ range ((8*b+4)*2^e), L (X^k) * L (A ((8*b+4)*2^e-(k+1)))) := by
  let q := 2^e
  let u : Table := fun i j => grid L (i*q) (j*q)
  have lift (i j : ℕ) : step 1 u i j = step q (grid L) (i*q) (j*q) := by
    simp only [step, u, mul_one, add_mul, one_mul]
  obtain ⟨symm, diag⟩ := scaled (grid_step L) e
  have hs : Sym (step 1 u) := fun i j => by rw [lift, lift]; exact symm _ _
  have small (i j : ℕ) (h : i+j ≤ 8*b+2) : u i j = 0 := by
    apply grid_low L low
    rw [← add_mul]
    exact (Nat.mul_le_mul_right q h).trans (by
      change (8*b+2)*2^e ≤ _
      rw [show 8*b+2 = 2*(4*b+1) by omega, mul_assoc, ← hd]
      omega)
  have z := diagonal hs b small
  have eq : 4*b*2^e + 2^e - 1 = d := by rw [← Nat.succ_mul, ← hd]; omega
  rw [lift] at z
  change step (2^e) (grid L) (4*b*2^e) (4*b*2^e) = _ at z
  rw [diag, eq] at z
  simpa only [skew, u, q, zero_mul, grid, term, pow_zero, one_mul, range_zero,
    sum_empty, add_zero] using z

private lemma kill (e b d : ℕ) (hd : d+1 = (4*b+1)*2^e)
    (ann : ∀ n ≤ d+1+2*2^e, L (A n) = 0) (low : ∀ k < d, L (X^k) = 0) :
    L (X^d) = 0 := by
  have van (r : ℕ) (hr : r ≤ 8*b+4) :
      (∑ k ∈ range (r*2^e), L (X^k) * L (A (r*2^e-(k+1)))) = 0 := by
    apply sum_eq_zero
    intro k _
    by_cases hk : k < d
    · rw [low k hk, zero_mul]
    · have bound := Nat.mul_le_mul_right (2^e) hr
      rw [show 8*b+4 = 2*(4*b+1)+2 by omega, add_mul, mul_assoc, ← hd] at bound
      rw [ann _ (by omega), mul_zero]
  apply mul_self_eq_zero.mp
  rw [moment_identity L e b d hd low, van _ (by omega), van _ (by omega), zero_add]

end MonskyDyadic

theorem OMA.solution : OMA.R_mo_330240_R2_H2_R2_H2_R1.H1 := by
  intro d _ e b hd L ann low
  exact MonskyDyadic.kill L e b d hd ann low
