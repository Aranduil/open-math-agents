import OMAStatements.S_oeis_a183356

namespace OMA.S_oeis_a183356

open PowerSeries

/-- The ways to add m rows below c (with p above c) and finish the scan. -/
def N (p : Option (Fin 4 → Fin 4)) (c : Fin 4 → Fin 4) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Fin 4 → Fin 4, if okRows p c (List.ofFn y) = true then 1 else 0

theorem sum_cons (m : ℕ) (f : List (Fin 4 → Fin 4) → ℕ) :
    ∑ x : Fin (m + 1) → Fin 4 → Fin 4, f (List.ofFn x) =
      ∑ c : Fin 4 → Fin 4, ∑ y : Fin m → Fin 4 → Fin 4, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 4 → Fin 4).sum_comp]
  rw [Fintype.sum_prod_type (f := fun q : (Fin 4 → Fin 4) × (Fin m → Fin 4 → Fin 4) =>
    f (List.ofFn ((Fin.consEquiv fun _ => Fin 4 → Fin 4) q)))]
  simp [List.ofFn_succ]

theorem N_zero (p : Option (Fin 4 → Fin 4)) (c : Fin 4 → Fin 4) :
    N p c 0 = if rowOK p c none = true then 1 else 0 := by
  simp [N, okRows]

theorem N_succ (p : Option (Fin 4 → Fin 4)) (c : Fin 4 → Fin 4) (m : ℕ) :
    N p c (m + 1) = ∑ r : Fin 4 → Fin 4, if rowOK p c (some r) = true then N (some c) r m else 0 := by
  have h := sum_cons m (fun l => if okRows p c l = true then 1 else 0)
  unfold N
  rw [h]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : rowOK p c (some r) = true
  · rw [if_pos hr]
    apply Finset.sum_congr rfl
    intro y _
    simp only [okRows, hr, Bool.true_and]
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro y _
    have hr' := Bool.eq_false_iff.mpr hr
    have hk : okRows p c (r :: List.ofFn y) = false := by
      simp only [okRows, hr', Bool.false_and]
    simp [hk]

/-- x and y differ, compared as natural numbers (cheap for the kernel). -/
def nd2 (x y : Fin 4) : Bool := !Nat.beq x.val y.val

/-- x, y, z are pairwise different. -/
def nd3 (x y z : Fin 4) : Bool := nd2 x y && nd2 x z && nd2 y z

/-- x, y, z, t are pairwise different. -/
def nd4 (x y z t : Fin 4) : Bool := nd2 x y && nd2 x z && nd2 x t && nd2 y z && nd2 y t && nd2 z t

theorem nodup2 (x y : Fin 4) : decide ([x, y].Nodup) = nd2 x y := by
  revert x y
  decide +kernel

theorem nodup3 (x y z : Fin 4) : decide ([x, y, z].Nodup) = nd3 x y z := by
  revert x y z
  decide +kernel

theorem nodup4 (x y z t : Fin 4) : decide ([x, y, z, t].Nodup) = nd4 x y z t := by
  revert x y z t
  decide +kernel

/-- The condition of the last row, for the class with u = (p0, p2) above and v = (c1, c3). -/
def baseX (u v : Fin 4 × Fin 4) : Bool := nd2 u.1 v.1 && nd3 u.2 v.1 v.2

/-- The condition of the last row, for the class with u = (p1, p3) above and v = (c0, c2). -/
def baseY (u v : Fin 4 × Fin 4) : Bool := nd3 u.1 v.1 v.2 && nd2 u.2 v.2

/-- The condition of a row with a row below it, for the class with u = (p0, p2) above,
v = (c1, c3) and w = (t0, t2) below. -/
def stepX (u v w : Fin 4 × Fin 4) : Bool := nd3 u.1 w.1 v.1 && nd4 u.2 w.2 v.1 v.2

/-- The condition of a row with a row below it, for the class with u = (p1, p3) above,
v = (c0, c2) and w = (t1, t3) below. -/
def stepY (u v w : Fin 4 × Fin 4) : Bool := nd4 u.1 w.1 v.1 v.2 && nd3 u.2 w.2 v.2

theorem rowOK_ss (p c t : Fin 4 → Fin 4) : rowOK (some p) c (some t) =
    (stepX (p 0, p 2) (c 1, c 3) (t 0, t 2) && stepY (p 1, p 3) (c 0, c 2) (t 1, t 3)) := by
  rw [Bool.eq_iff_iff]
  simp only [rowOK, stepX, stepY, ← nodup3, ← nodup4, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨h 0, h 2⟩, h 1, h 3⟩
  · rintro ⟨⟨h0, h2⟩, h1, h3⟩ j
    fin_cases j
    exacts [h0, h1, h2, h3]

theorem rowOK_sn (p c : Fin 4 → Fin 4) : rowOK (some p) c none =
    (baseX (p 0, p 2) (c 1, c 3) && baseY (p 1, p 3) (c 0, c 2)) := by
  rw [Bool.eq_iff_iff]
  simp only [rowOK, baseX, baseY, ← nodup2, ← nodup3, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨h 0, h 2⟩, h 1, h 3⟩
  · rintro ⟨⟨h0, h2⟩, h1, h3⟩ j
    fin_cases j
    exacts [h0, h1, h2, h3]

theorem rowOK_ns (c s : Fin 4 → Fin 4) : rowOK none c (some s) =
    (baseX (s 0, s 2) (c 1, c 3) && baseY (s 1, s 3) (c 0, c 2)) := by
  rw [Bool.eq_iff_iff]
  simp only [rowOK, baseX, baseY, ← nodup2, ← nodup3, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨h 0, h 2⟩, h 1, h 3⟩
  · rintro ⟨⟨h0, h2⟩, h1, h3⟩ j
    fin_cases j
    exacts [h0, h1, h2, h3]

theorem rowOK_nn (c : Fin 4 → Fin 4) : rowOK none c none = (nd2 (c 0) (c 2) && nd2 (c 1) (c 3)) := by
  rw [Bool.eq_iff_iff]
  simp only [rowOK, ← nodup2, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨h 1, h 2⟩
  · rintro ⟨h1, h2⟩ j
    fin_cases j
    exacts [List.nodup_singleton _, h1, h2, List.nodup_singleton _]

/-- The row with (x0, x2) = w and (x1, x3) = w'. -/
def mkRow (w w' : Fin 4 × Fin 4) : Fin 4 → Fin 4 := ![w.1, w'.1, w.2, w'.2]

theorem mkRow_eta (t : Fin 4 → Fin 4) : mkRow (t 0, t 2) (t 1, t 3) = t := by
  funext j
  fin_cases j <;> rfl

theorem mkRow_0 (w w' : Fin 4 × Fin 4) : mkRow w w' 0 = w.1 := rfl

theorem mkRow_1 (w w' : Fin 4 × Fin 4) : mkRow w w' 1 = w'.1 := rfl

theorem mkRow_2 (w w' : Fin 4 × Fin 4) : mkRow w w' 2 = w.2 := rfl

theorem mkRow_3 (w w' : Fin 4 × Fin 4) : mkRow w w' 3 = w'.2 := rfl

theorem mkRow_02 (w w' : Fin 4 × Fin 4) : (mkRow w w' 0, mkRow w w' 2) = w := rfl

theorem mkRow_13 (w w' : Fin 4 × Fin 4) : (mkRow w w' 1, mkRow w w' 3) = w' := rfl

/-- A row as its two column pairs, columns 0 and 2 and columns 1 and 3. -/
def rowEquiv : (Fin 4 → Fin 4) ≃ (Fin 4 × Fin 4) × (Fin 4 × Fin 4) where
  toFun t := ((t 0, t 2), (t 1, t 3))
  invFun q := mkRow q.1 q.2
  left_inv t := mkRow_eta t
  right_inv _ := rfl

theorem sum_row (g : (Fin 4 → Fin 4) → ℕ) :
    ∑ t : Fin 4 → Fin 4, g t = ∑ w : Fin 4 × Fin 4, ∑ w' : Fin 4 × Fin 4, g (mkRow w w') :=
  (Fintype.sum_equiv rowEquiv g (fun q => g (mkRow q.1 q.2)) (fun t => congrArg g (mkRow_eta t).symm)).trans
    (Fintype.sum_prod_type' (fun w w' => g (mkRow w w')))

theorem ite_and_one (x y : Bool) :
    (if (x && y) = true then 1 else 0) = (if x = true then 1 else 0) * (if y = true then (1 : ℕ) else 0) := by
  cases x <;> cases y <;> rfl

theorem ite_and_mul (x y : Bool) (f g : ℕ) :
    (if (x && y) = true then g * f else 0) = (if x = true then f else 0) * (if y = true then g else 0) := by
  cases x <;> cases y <;> simp [mul_comm]

theorem sum_row_split (P Q : Fin 4 × Fin 4 → Bool) (F G : Fin 4 × Fin 4 → ℕ) :
    ∑ t : Fin 4 → Fin 4, (if (P (t 0, t 2) && Q (t 1, t 3)) = true then G (t 1, t 3) * F (t 0, t 2) else 0) =
      (∑ w : Fin 4 × Fin 4, if P w = true then F w else 0) *
        ∑ w' : Fin 4 × Fin 4, if Q w' = true then G w' else 0 := by
  rw [sum_row, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun w' _ => ?_))
  exact ite_and_mul (P w) (Q w') (F w) (G w')

/-- The ways to finish one color class with m more rows, from the pair u of the row above and the
pair v of the current row; u holds columns 0 and 2 when b is true and columns 1 and 3 otherwise. -/
def K : ℕ → Bool → Fin 4 × Fin 4 → Fin 4 × Fin 4 → ℕ
  | 0, true, u, v => if baseX u v = true then 1 else 0
  | 0, false, u, v => if baseY u v = true then 1 else 0
  | m + 1, true, u, v => ∑ w : Fin 4 × Fin 4, if stepX u v w = true then K m false v w else 0
  | m + 1, false, u, v => ∑ w : Fin 4 × Fin 4, if stepY u v w = true then K m true v w else 0

theorem KX (m : ℕ) (u v : Fin 4 × Fin 4) :
    K (m + 1) true u v = ∑ w : Fin 4 × Fin 4, if stepX u v w = true then K m false v w else 0 := rfl

theorem KY (m : ℕ) (u v : Fin 4 × Fin 4) :
    K (m + 1) false u v = ∑ w : Fin 4 × Fin 4, if stepY u v w = true then K m true v w else 0 := rfl

/-- The scan count is the product of the two class counts. -/
theorem N_eq (m : ℕ) : ∀ p c : Fin 4 → Fin 4,
    N (some p) c m = K m true (p 0, p 2) (c 1, c 3) * K m false (p 1, p 3) (c 0, c 2) := by
  induction m with
  | zero =>
    intro p c
    rw [N_zero, rowOK_sn]
    exact ite_and_one _ _
  | succ m ih =>
    intro p c
    rw [N_succ, KX, KY]
    simp only [rowOK_ss, ih]
    exact sum_row_split (stepX (p 0, p 2) (c 1, c 3)) (stepY (p 1, p 3) (c 0, c 2))
      (K m false (c 1, c 3)) (K m true (c 0, c 2))

-- Only the equalities of the four colors matter. In a legal state
-- the two possible repeated-color pairs give different continuations.
def counts (b : Bool) (u v : Fin 4 × Fin 4) : ℕ × ℕ :=
  if (if b then baseX u v else baseY u v) then
    if u.1 = u.2 then (1,1)
    else if (if b then u.1 = v.2 else u.2 = v.1) then (1,2)
    else (2,3)
  else (0,0)

def t1 b u v := (counts b u v).1
def t2 b u v := (counts b u v).2

lemma K1 (b : Bool) (u v : Fin 4 × Fin 4) : K 1 b u v = t1 b u v := by
  cases b
  · rw [KY]
    simp only [K]
    revert u v
    decide +kernel
  · rw [KX]
    simp only [K]
    revert u v
    decide +kernel

lemma K2 (b : Bool) (u v : Fin 4 × Fin 4) : K 2 b u v = t2 b u v := by
  cases b
  · rw [KY]
    simp only [K1]
    revert u v
    decide +kernel
  · rw [KX]
    simp only [K1]
    revert u v
    decide +kernel

lemma K3 (b : Bool) (u v : Fin 4 × Fin 4) : K 3 b u v = t2 b u v + t1 b u v := by
  cases b
  · rw [KY]
    simp only [K2]
    revert u v
    decide +kernel
  · rw [KX]
    simp only [K2]
    revert u v
    decide +kernel

/-- The Fibonacci recurrence of the class counts, on every class state, from one row on. -/
theorem K_rec (m : ℕ) : ∀ b u v, K (m + 3) b u v = K (m + 2) b u v + K (m + 1) b u v := by
  induction m with
  | zero =>
    intro b u v
    rw [K3,K2,K1]
  | succ m ih =>
    intro b u v
    cases b
    · rw [KY (m + 3), KY (m + 2), KY (m + 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs
      · exact ih _ _ _
      · rfl
    · rw [KX (m + 3), KX (m + 2), KX (m + 1), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      split_ifs
      · exact ih _ _ _
      · rfl

/-- The number of valid n X 4 arrays. -/
def cnt (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin n → Fin 4 → Fin 4 => valid (List.ofFn x) = true).card

theorem a_eq (n : ℕ) : a n = cnt n / 4 := rfl

theorem cnt_succ (n : ℕ) : cnt (n + 1) = ∑ c : Fin 4 → Fin 4, N none c n := by
  have h := sum_cons n (fun l => if valid l = true then 1 else 0)
  unfold cnt
  rw [Finset.card_filter, h]
  rfl

theorem cnt_one : cnt 1 = 144 := by
  rw [cnt_succ]
  simp only [N_zero, rowOK_nn]
  rw [sum_row]
  simp only [mkRow_0, mkRow_1, mkRow_2, mkRow_3]
  decide +kernel

/-- The first color class, summed over its first two rows. -/
def SX (n : ℕ) : ℕ :=
  ∑ v : Fin 4 × Fin 4, ∑ w : Fin 4 × Fin 4, if baseX w v = true then K n false v w else 0

/-- The second color class, summed over its first two rows. -/
def SY (n : ℕ) : ℕ :=
  ∑ v : Fin 4 × Fin 4, ∑ w : Fin 4 × Fin 4, if baseY w v = true then K n true v w else 0

theorem cnt_add_two (n : ℕ) : cnt (n + 2) = SX n * SY n := by
  have h : ∀ c : Fin 4 → Fin 4, N none c (n + 1) =
      (∑ w : Fin 4 × Fin 4, if baseX w (c 1, c 3) = true then K n false (c 1, c 3) w else 0) *
        ∑ w' : Fin 4 × Fin 4, if baseY w' (c 0, c 2) = true then K n true (c 0, c 2) w' else 0 := by
    intro c
    rw [N_succ]
    simp only [rowOK_ns, N_eq]
    exact sum_row_split (fun w => baseX w (c 1, c 3)) (fun w' => baseY w' (c 0, c 2))
      (K n false (c 1, c 3)) (K n true (c 0, c 2))
  rw [cnt_succ]
  simp only [h]
  rw [sum_row]
  simp only [mkRow_02, mkRow_13]
  rw [SX, SY, Finset.sum_mul_sum]
  exact Finset.sum_comm

theorem SX_rec (n : ℕ) : SX (n + 3) = SX (n + 2) + SX (n + 1) := by
  unfold SX
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [K_rec]
  split_ifs <;> simp

theorem SY_rec (n : ℕ) : SY (n + 3) = SY (n + 2) + SY (n + 1) := by
  unfold SY
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [K_rec]
  split_ifs <;> simp

lemma SX_vals : SX 0 = 48 ∧ SX 1 = 72 ∧ SX 2 = 120 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SX]
    simp only [K]
    decide +kernel
  · rw [SX]
    simp only [K1]
    decide +kernel
  · rw [SX]
    simp only [K2]
    decide +kernel

lemma SY_vals : SY 0 = 48 ∧ SY 1 = 72 ∧ SY 2 = 120 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [SY]
    simp only [K]
    decide +kernel
  · rw [SY]
    simp only [K1]
    decide +kernel
  · rw [SY]
    simp only [K2]
    decide +kernel

theorem SX_fib : ∀ n, SX n = 24 * Nat.fib (n + 3)
  | 0 => by rw [SX_vals.1]; rfl
  | 1 => by rw [SX_vals.2.1]; rfl
  | 2 => by rw [SX_vals.2.2]; rfl
  | n + 3 => by
    have h : Nat.fib (n + 3 + 3) = Nat.fib (n + 1 + 3) + Nat.fib (n + 2 + 3) := Nat.fib_add_two
    rw [SX_rec, SX_fib (n + 2), SX_fib (n + 1), h]
    ring

theorem SY_fib : ∀ n, SY n = 24 * Nat.fib (n + 3)
  | 0 => by rw [SY_vals.1]; rfl
  | 1 => by rw [SY_vals.2.1]; rfl
  | 2 => by rw [SY_vals.2.2]; rfl
  | n + 3 => by
    have h : Nat.fib (n + 3 + 3) = Nat.fib (n + 1 + 3) + Nat.fib (n + 2 + 3) := Nat.fib_add_two
    rw [SY_rec, SY_fib (n + 2), SY_fib (n + 1), h]
    ring

theorem a_one : a 1 = 36 := by
  rw [a_eq, cnt_one]

/-- Metcalfe's form, a(n) = (12 Fibonacci(n+1))^2 for n >= 2. -/
theorem a_fib (n : ℕ) : a (n + 2) = (12 * Nat.fib (n + 3)) ^ 2 := by
  rw [a_eq, cnt_add_two, SX_fib, SY_fib,
    show 24 * Nat.fib (n + 3) * (24 * Nat.fib (n + 3)) = 4 * (12 * Nat.fib (n + 3)) ^ 2 by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- a(n) = 2 a(n-1) + 2 a(n-2) - a(n-3), for n >= 5. -/
theorem a_rec (m : ℕ) : (a (m + 5) : ℤ) = 2 * a (m + 4) + 2 * a (m + 3) - a (m + 2) := by
  have h5 : a (m + 5) = (12 * Nat.fib (m + 6)) ^ 2 := a_fib (m + 3)
  have h4 : a (m + 4) = (12 * Nat.fib (m + 5)) ^ 2 := a_fib (m + 2)
  have h3 : a (m + 3) = (12 * Nat.fib (m + 4)) ^ 2 := a_fib (m + 1)
  have h2 : a (m + 2) = (12 * Nat.fib (m + 3)) ^ 2 := a_fib m
  have f6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  have f5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  rw [h5, h4, h3, h2, f6, f5]
  push_cast
  ring

/-- Barker's g.f., as A(x) (1 + x)(1 - 3x + x^2) = 36x(1 + 14x + 2x^2 - 3x^3) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * ((1 + X) * (1 - 3 * X + X ^ 2)) =
    36 * X * (1 + 14 * X + 2 * X ^ 2 - 3 * X ^ 3) := by
  have v1 : a 1 = 36 := a_one
  have v2 : a 2 = 576 := (a_fib 0).trans (by norm_num)
  have v3 : a 3 = 1296 := (a_fib 1).trans (by norm_num)
  have v4 : a 4 = 3600 := (a_fib 2).trans (by norm_num)
  ring_nf
  ext (_|_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc,v1,v2,v3,v4] <;> try norm_num
  have h := a_rec m
  omega

/-- Barker's closed form, for n > 1. -/
theorem closed (n : ℕ) (hn : 1 < n) : (a n : ℝ) = 9 / 5 * 2 ^ ((3 : ℤ) - n) *
    ((-1) ^ n * 2 ^ (2 + n) + (3 - Real.sqrt 5) ^ (1 + n) + (3 + Real.sqrt 5) ^ (1 + n)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hZ1 : (2 : ℝ) ^ ((3 : ℤ) - n) * 2 ^ (1 + n) = 16 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (3 : ℤ) - n + ((1 + n : ℕ) : ℤ) = 4 by push_cast; ring]
    norm_num
  have hZ2 : (2 : ℝ) ^ ((3 : ℤ) - n) * 2 ^ (2 + n) = 32 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (3 : ℤ) - n + ((2 + n : ℕ) : ℤ) = 5 by push_cast; ring]
    norm_num
  have hp : (3 + Real.sqrt 5) ^ (1 + n) = 2 ^ (1 + n) * (Real.goldenRatio ^ (n + 1)) ^ 2 := by
    rw [show 3 + Real.sqrt 5 = 2 * Real.goldenRatio ^ 2 by
      rw [Real.goldenRatio_sq, Real.goldenRatio]; ring, mul_pow, ← pow_mul, ← pow_mul,
      show 2 * (1 + n) = (n + 1) * 2 by ring]
  have hq : (3 - Real.sqrt 5) ^ (1 + n) = 2 ^ (1 + n) * (Real.goldenConj ^ (n + 1)) ^ 2 := by
    rw [show 3 - Real.sqrt 5 = 2 * Real.goldenConj ^ 2 by
      rw [Real.goldenConj_sq, Real.goldenConj]; ring, mul_pow, ← pow_mul, ← pow_mul,
      show 2 * (1 + n) = (n + 1) * 2 by ring]
  have hpq : Real.goldenRatio ^ (n + 1) * Real.goldenConj ^ (n + 1) = -(-1) ^ n := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, pow_succ]
    ring
  have hf : (a n : ℝ) = 144 * ((Real.goldenRatio ^ (n + 1) - Real.goldenConj ^ (n + 1)) ^ 2 / 5) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_fib k]
    push_cast
    rw [Real.coe_fib_eq, mul_pow, div_pow, h5]
    ring
  rw [hf, hp, hq]
  linear_combination (-9 / 5 * ((Real.goldenRatio ^ (n + 1)) ^ 2 + (Real.goldenConj ^ (n + 1)) ^ 2)) * hZ1 +
    (-9 / 5 * (-1) ^ n) * hZ2 + (-288 / 5) * hpq

end OMA.S_oeis_a183356

open OMA.S_oeis_a183356 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183356.main :=
  ⟨gf,closed,fun n hn => by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    exact a_fib k⟩
