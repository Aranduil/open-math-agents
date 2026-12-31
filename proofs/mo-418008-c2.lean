import OMAStatements.S_mo_418008_c2

-- Problem: Symmetric recurrence for the count of boxed plane partitions (MathOverflow 418008)
-- Upstream: open-math-agents statements/mo-418008-c2.lean (declaration OMA.S_mo_418008_c2.main)
-- Credit: @Qnia28
-- The diagonals of a boxed plane partition form an interlacing chain. Such chains are counted by a determinant
-- (row telescoping, `A_det`), which a Vandermonde evaluation turns into MacMahon's product (`A_rect`, `boxed_eq`).
open Matrix Finset Polynomial

/-- `x (x+1) ⋯ (x+k-1) / k!` -/
def p (x : ℚ) (k : ℕ) : ℚ := (∏ i ∈ range k, (x + i)) / k.factorial

theorem p_rec (x : ℚ) (k : ℕ) : p (x + 1) (k + 1) - p (x + 1) k = p x (k + 1) := by
  have h : ((k + 1).factorial : ℚ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2 : ∏ i ∈ range k, (x + ((i + 1 : ℕ) : ℚ)) = ∏ i ∈ range k, (x + 1 + i) :=
    prod_congr rfl fun i _ => by push_cast; ring
  rw [p, p, p, h, prod_range_succ, prod_range_succ' (fun i : ℕ => x + (i : ℚ)), h2]
  field_simp
  push_cast
  ring

theorem p_neg (a k : ℕ) (h : a < k) : p (-(a : ℚ)) k = 0 := by
  rw [p, prod_eq_zero (mem_range.2 h) (by ring), zero_div]

theorem p_nat (a k : ℕ) : p ((a : ℚ) + 1) k * (a.factorial * k.factorial) = (a + k).factorial := by
  induction k with
  | zero => simp [p]
  | succ k ih =>
    have h0 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h1 : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [p, div_mul_eq_mul_div, div_eq_iff h0] at ih
    rw [p, prod_range_succ, div_mul_eq_mul_div, div_eq_iff h1, ← add_assoc,
      Nat.factorial_succ (a + k), Nat.cast_mul]
    have e : (∏ i ∈ range k, ((a : ℚ) + 1 + i)) * a.factorial = (a + k).factorial := by
      apply mul_right_cancel₀ h0
      rw [← ih]; ring
    rw [← e]; push_cast; ring

/-- coefficient of `z^k` in `(1-z)^(-x)` -/
def h (x : ℚ) (k : ℤ) : ℚ := if 0 ≤ k then p x k.toNat else 0

theorem h_neg (x : ℚ) (k : ℤ) (hk : k < 0) : h x k = 0 := if_neg (not_le.2 hk)
theorem h_nat (x : ℚ) (k : ℕ) : h x k = p x k := by simp [h]

theorem h_rec (x : ℚ) (k : ℤ) : h (x + 1) k - h (x + 1) (k - 1) = h x k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [h_neg _ _ hk, h_neg _ _ hk, h_neg _ _ (by omega), sub_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    cases m with
    | zero => rw [h_neg _ (((0 : ℕ) : ℤ) - 1) (by simp), h_nat, h_nat]; simp [p]
    | succ m =>
      have : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℕ) := by push_cast; ring
      rw [this, h_nat, h_nat, h_nat, p_rec]

theorem h_sum (x : ℚ) (c : ℤ) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ y ∈ Icc a b, h x (y + c) = h (x + 1) (b + c) - h (x + 1) (a + c - 1) := by
  have := sum_Ico_sub (fun y : ℕ => h (x + 1) (y + c - 1)) hab
  rw [← Finset.Ico_add_one_right_eq_Icc]
  convert this using 1
  · refine sum_congr rfl fun y _ => ?_
    rw [← h_rec]
    congr 2
    push_cast; ring
  · congr 2
    push_cast; ring

variable {n : ℕ}

def lo (l : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  Fin.cases 0 (fun k => l k.castSucc) i

/-- the rows interlacing with `l` -/
def I (l : Fin (n + 1) → ℕ) : Finset (Fin (n + 1) → ℕ) :=
  Fintype.piFinset fun i => Icc (lo l i) (l i)

theorem mem_I {l u : Fin (n + 1) → ℕ} :
    u ∈ I l ↔ (∀ i, u i ≤ l i) ∧ ∀ i : Fin n, l i.castSucc ≤ u i.succ := by
  simp only [I, Fintype.mem_piFinset, mem_Icc]
  constructor
  · intro h
    exact ⟨fun i => (h i).2, fun i => (h i.succ).1⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨Fin.cases (Nat.zero_le _) h2 i, h1 i⟩

theorem mono_I {l u : Fin (n + 1) → ℕ} (hu : u ∈ I l) : Monotone u := by
  rw [mem_I] at hu
  exact Fin.monotone_iff_le_succ.2 fun i => (hu.1 _).trans (hu.2 i)

/-- number of interlacing chains of length `m` from `0` to `l` -/
def A : ℕ → (Fin (n + 1) → ℕ) → ℕ
  | 0, l => if l = 0 then 1 else 0
  | m + 1, l => ∑ u ∈ I l, A m u

def M (m : ℕ) (l : Fin (n + 1) → ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => h ((m : ℚ) - n + (j : ℕ)) ((l i : ℤ) + ((i : ℕ) - (j : ℕ)))

theorem A_det (m : ℕ) : ∀ l : Fin (n + 1) → ℕ, Monotone l → (A m l : ℚ) = (M m l).det := by
  induction m with
  | zero =>
    intro l hl
    by_cases h0 : l = 0
    · subst h0
      rw [Matrix.det_of_isLowerTriangular]
      · simp [A, M, h, p]
      · intro i j hij
        have : (i : ℕ) < j := hij
        exact h_neg _ _ (by simp only [Pi.zero_apply]; omega)
    · rw [Matrix.det_eq_zero_of_row_eq_zero (Fin.last n)]
      · simp [A, h0]
      · intro j
        have hpos : 0 < l (Fin.last n) := by
          by_contra hc
          apply h0
          funext i
          have := hl (Fin.le_last i)
          simp only [Pi.zero_apply]; omega
        have hj := j.is_le
        have e1 : ((0 : ℕ) : ℚ) - n + (j : ℕ) = -((n - j : ℕ) : ℚ) := by
          rw [Nat.cast_sub hj]; push_cast; ring
        have e2 : ((l (Fin.last n) : ℤ) + (((Fin.last n : Fin (n+1)) : ℕ) - (j : ℕ))) =
            ((l (Fin.last n) + (n - j) : ℕ) : ℤ) := by
          rw [Fin.val_last]; omega
        rw [M, e1, e2, h_nat, p_neg _ _ (by omega)]
  | succ m ih =>
    intro l hl
    have s1 : (A (m + 1) l : ℚ) = ∑ u ∈ I l, (M m u).det := by
      rw [A, Nat.cast_sum]
      exact sum_congr rfl fun u hu => ih u (mono_I hu)
    have s2 := (Matrix.detRowAlternating (R := ℚ) (n := Fin (n + 1))).toMultilinearMap.map_sum_finset
      (fun i (y : ℕ) => fun j : Fin (n + 1) =>
        h ((m : ℚ) - n + (j : ℕ)) ((y : ℤ) + ((i : ℕ) - (j : ℕ))))
      (fun i => Icc (lo l i) (l i))
    have s3 : (A (m + 1) l : ℚ) = Matrix.det (fun i => ∑ y ∈ Icc (lo l i) (l i),
      fun j : Fin (n + 1) => h ((m : ℚ) - n + (j : ℕ)) ((y : ℤ) + ((i : ℕ) - (j : ℕ)))) := by
      rw [s1]; exact s2.symm
    rw [s3]
    symm
    have e : ∀ j : Fin (n + 1), ((m + 1 : ℕ) : ℚ) - n + (j : ℕ) = (m : ℚ) - n + (j : ℕ) + 1 := by
      intro j; push_cast; ring
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1)
    · intro j
      rw [Finset.sum_apply, h_sum _ _ _ _ (by simp [lo]), M, e]
      rw [h_neg _ (((lo l 0 : ℕ) : ℤ) + _ - 1) (by simp [lo]; omega), sub_zero]
    · intro i j
      have : l i.castSucc ≤ l i.succ := hl (Fin.castSucc_lt_succ).le
      rw [Finset.sum_apply, h_sum _ _ _ _ (by simp only [lo, Fin.cases_succ]; omega), M, M, e, one_mul]
      have : (((lo l i.succ : ℕ) : ℤ) + (((i.succ : Fin (n+1)) : ℕ) - (j : ℕ)) - 1) =
        (l i.castSucc : ℤ) + (((i.castSucc : Fin (n+1)) : ℕ) - (j : ℕ)) := by
        simp only [lo, Fin.cases_succ, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
      rw [this]; ring

/-- the product formula -/
def P (r s t : ℕ) : ℚ :=
  ∏ i ∈ range r, ((i.factorial : ℚ) * (s + t + i).factorial / ((s + i).factorial * (t + i).factorial))

theorem vand (n t : ℕ) : Matrix.det (fun i j : Fin (n + 1) => (((t + i).descFactorial j : ℕ) : ℚ)) =
    ∏ i ∈ range (n + 1), (i.factorial : ℚ) := by
  have h1 := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i : Fin (n + 1) => ((i : ℕ) : ℚ) + t) (fun j => descPochhammer ℚ j)
    (fun j => descPochhammer_natDegree ℚ j) (fun j => monic_descPochhammer ℚ j)
  rw [Matrix.det_vandermonde_add, Matrix.det_vandermonde_id_eq_superFactorial] at h1
  have h2 : (fun i j : Fin (n + 1) => (((t + i).descFactorial j : ℕ) : ℚ)) =
      Matrix.of (fun i j : Fin (n + 1) => ((descPochhammer ℚ j).eval (((i : ℕ) : ℚ) + t))) := by
    ext i j
    rw [Matrix.of_apply, ← descPochhammer_eval_eq_descFactorial]
    congr 1; push_cast; ring
  rw [h2, ← h1, ← Nat.prod_range_succ_factorial]
  push_cast; rfl

theorem A_rect (n s t : ℕ) : (A (n + 1 + s) (fun _ : Fin (n + 1) => t) : ℚ) = P (n + 1) s t := by
  rw [A_det _ _ monotone_const]
  have hM : M (n + 1 + s) (fun _ : Fin (n + 1) => t) = fun i j : Fin (n + 1) =>
      ((s + t + i).factorial / (t + i).factorial : ℚ) *
        ((1 / (s + j).factorial : ℚ) * (((t + i).descFactorial j : ℕ) : ℚ)) := by
    ext i j
    have e1 : ((n + 1 + s : ℕ) : ℚ) - n + (j : ℕ) = ((s + j : ℕ) : ℚ) + 1 := by push_cast; ring
    rw [M, e1]
    rcases lt_or_ge (t + (i : ℕ)) j with hj | hj
    · rw [h_neg _ _ (by omega), Nat.descFactorial_of_lt hj]; simp
    · have e2 : ((t : ℤ) + ((i : ℕ) - (j : ℕ))) = ((t + i - j : ℕ) : ℤ) := by omega
      have a1 := p_nat (s + j) (t + i - j)
      have a2 : ((t + i - j).factorial : ℚ) * ((t + i).descFactorial j : ℕ) = (t + i).factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hj
      rw [show s + (j : ℕ) + (t + i - j) = s + t + i by omega] at a1
      rw [e2, h_nat, ← a1, ← a2]
      have b1 : ((t + i - j).factorial : ℚ) ≠ 0 := by positivity
      have b2 : ((s + (j : ℕ)).factorial : ℚ) ≠ 0 := by positivity
      have b3 : (((t + i).descFactorial j : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.2 hj).ne'
      field_simp
  rw [hM]
  have h1 := Matrix.det_mul_column (fun i : Fin (n + 1) => ((s + t + i).factorial / (t + i).factorial : ℚ))
    (fun i j : Fin (n + 1) => (1 / (s + j).factorial : ℚ) * (((t + i).descFactorial j : ℕ) : ℚ))
  have h2 := Matrix.det_mul_row (fun j : Fin (n + 1) => (1 / (s + j).factorial : ℚ))
    (fun i j : Fin (n + 1) => (((t + i).descFactorial j : ℕ) : ℚ))
  refine h1.trans ?_
  refine (congrArg _ h2).trans ?_
  rw [vand, P, Fin.prod_univ_eq_prod_range (fun i => ((s + t + i).factorial / (t + i).factorial : ℚ)),
    Fin.prod_univ_eq_prod_range (fun i => (1 / (s + i).factorial : ℚ)), ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  field_simp

/-- the chains as eventually constant functions -/
def IsC (m : ℕ) (l : Fin (n + 1) → ℕ) (g : ℕ → Fin (n + 1) → ℕ) : Prop :=
  g 0 = 0 ∧ (∀ k < m, g k ∈ I (g (k + 1))) ∧ ∀ k, m ≤ k → g k = l

theorem chains (m : ℕ) : ∀ l : Fin (n + 1) → ℕ,
    ∃ S : Finset (ℕ → Fin (n + 1) → ℕ), S.card = A m l ∧ ∀ g, g ∈ S ↔ IsC m l g := by
  classical
  induction m with
  | zero =>
    intro l
    by_cases h0 : l = 0
    · refine ⟨{fun _ => 0}, by simp [A, h0], fun g => ?_⟩
      rw [mem_singleton, h0]
      constructor
      · rintro rfl
        exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl⟩
      · rintro ⟨-, -, h⟩
        funext k
        exact h k (Nat.zero_le k)
    · refine ⟨∅, by simp [A, h0], fun g => ?_⟩
      simp only [notMem_empty, false_iff]
      rintro ⟨h1, -, h⟩
      exact h0 ((h 0 le_rfl).symm.trans h1)
  | succ m ih =>
    intro l
    choose S hS using ih
    refine ⟨(I l).biUnion fun u => (S u).image fun g k => if k ≤ m then g k else l, ?_, fun g => ?_⟩
    · rw [card_biUnion]
      · rw [A]
        refine sum_congr rfl fun u _ => ?_
        rw [card_image_of_injOn, (hS u).1]
        intro g hg g' hg' he
        have hg := ((hS u).2 g).1 hg
        have hg' := ((hS u).2 g').1 hg'
        funext k
        rcases le_or_gt k m with hk | hk
        · have := congrFun he k
          simpa [hk] using this
        · rw [hg.2.2 k hk.le, hg'.2.2 k hk.le]
      · intro u _ u' _ hne
        rw [Function.onFun, disjoint_left]
        intro x hx hx'
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
        obtain ⟨g', hg', he⟩ := mem_image.1 hx'
        have hg := ((hS u).2 g).1 hg
        have hg' := ((hS u').2 g').1 hg'
        have := congrFun he m
        simp only [le_refl, if_true] at this
        rw [hg.2.2 m le_rfl, hg'.2.2 m le_rfl] at this
        exact hne this.symm
    · simp only [mem_biUnion, mem_image]
      constructor
      · rintro ⟨u, hu, g, hg, rfl⟩
        obtain ⟨h1, h2, h3⟩ := ((hS u).2 g).1 hg
        refine ⟨by simp [h1], fun k hk => ?_, fun k hk => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · simp only [hk.le, Nat.succ_le_of_lt hk, if_true]
            exact h2 k hk
          · simp only [le_refl, if_true, Nat.not_succ_le_self, if_false]
            rw [h3 k le_rfl]; exact hu
        · exact if_neg (by omega)
      · rintro ⟨h1, h2, h3⟩
        refine ⟨g m, ?_, fun k => if k ≤ m then g k else g m, ?_, ?_⟩
        · have := h2 m (Nat.lt_succ_self m)
          rwa [h3 (m + 1) le_rfl] at this
        · rw [(hS _).2]
          refine ⟨by simp [h1], fun k hk => ?_, fun k hk => ?_⟩
          · simp only [hk.le, Nat.succ_le_of_lt hk, if_true]
            exact h2 k (by omega)
          · dsimp only
            split_ifs with hh
            · rw [le_antisymm hh hk]
            · rfl
        · funext k
          dsimp only
          split_ifs with hh
          · rfl
          · exact (h3 k (by omega)).symm

section
variable {m : ℕ} {l : Fin (n + 1) → ℕ} {g : ℕ → Fin (n + 1) → ℕ} (hg : IsC m l g)
include hg

theorem st1 (k : ℕ) (a : Fin (n + 1)) : g k a ≤ g (k + 1) a := by
  rcases lt_or_ge k m with hk | hk
  · exact (mem_I.1 (hg.2.1 k hk)).1 a
  · rw [hg.2.2 k hk, hg.2.2 (k + 1) (by omega)]

theorem mono1 (a : Fin (n + 1)) {k k' : ℕ} (h : k ≤ k') : g k a ≤ g k' a :=
  monotone_nat_of_le_succ (f := fun k => g k a) (fun k => st1 hg k a) h

theorem st2 {k : ℕ} (hk : k < m) (a : ℕ) (ha : a + 1 < n + 1) :
    g (k + 1) ⟨a, by omega⟩ ≤ g k ⟨a + 1, ha⟩ :=
  (mem_I.1 (hg.2.1 k hk)).2 ⟨a, by omega⟩

theorem mono2 (d : ℕ) : ∀ (k a : ℕ) (ha : a + d < n + 1), k + d ≤ m →
    g (k + d) ⟨a, by omega⟩ ≤ g k ⟨a + d, ha⟩ := by
  induction d with
  | zero => intro k a ha _; exact le_rfl
  | succ d ih =>
    intro k a ha hk
    have h1 := ih (k + 1) a (by omega) (by omega)
    have h2 := st2 hg (k := k) (by omega) (a + d) (by omega)
    rw [show k + (d + 1) = k + 1 + d by omega]
    exact h1.trans h2
end

theorem card_box (n s t : ℕ) :
    Fintype.card {f : Fin (n + 1) × Fin s → Fin (t + 1) //
      ∀ i₁ i₂ : Fin (n + 1), ∀ j₁ j₂ : Fin s, i₁ ≤ i₂ → j₁ ≤ j₂ → f (i₂, j₂) ≤ f (i₁, j₁)} =
    A (n + 1 + s) (fun _ : Fin (n + 1) => t) := by
  classical
  obtain ⟨S, hS, hm⟩ := chains (n + 1 + s) (fun _ : Fin (n + 1) => t)
  rw [← hS, ← Finset.card_univ]
  have hle : ∀ g ∈ S, ∀ k a, g k a ≤ t := by
    intro g hg k a
    have hg := (hm g).1 hg
    have h1 := mono1 hg a (Nat.le_max_left k (n + 1 + s))
    rwa [hg.2.2 _ (Nat.le_max_right k (n + 1 + s))] at h1
  symm
  refine Finset.card_bij'
    (fun g hg => ⟨fun x => ⟨g (s + x.1 - x.2) ⟨n - x.1, by omega⟩,
      Nat.lt_succ_of_le (hle g hg _ _)⟩, ?_⟩)
    (fun f _ k a => if h1 : a.1 + k < n + 1 then 0 else
      if h2 : n + 1 + s ≤ a.1 + k then t else
        (f.1 (⟨n - a, by omega⟩, ⟨s + n - a - k, by omega⟩) : ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨i₁, h1⟩ ⟨i₂, h2⟩ ⟨j₁, h3⟩ ⟨j₂, h4⟩ hi hj
    have hg := (hm g).1 hg
    simp only [Fin.mk_le_mk] at hi hj ⊢
    have e1 := mono2 hg (i₂ - i₁) (s + i₁ - j₂) (n - i₂) (by omega) (by omega)
    have e2 := mono1 hg ⟨n - i₁, by omega⟩ (show s + i₁ - j₂ ≤ s + i₁ - j₁ by omega)
    have e3 : s + i₁ - j₂ + (i₂ - i₁) = s + i₂ - j₂ := by omega
    have e4 : n - i₂ + (i₂ - i₁) = n - i₁ := by omega
    simp only [e3, e4] at e1
    exact e1.trans e2
  · intro g hg; exact mem_univ _
  · rintro ⟨f, hf⟩ -
    rw [hm]
    refine ⟨?_, fun k hk => ?_, fun k hk => ?_⟩
    · funext a
      have := a.2
      exact dif_pos (by omega)
    · rw [mem_I]
      constructor
      · intro a
        have := a.2
        dsimp only
        split_ifs <;> first | omega | exact Nat.zero_le _ | exact Nat.le_of_lt_succ (Fin.is_lt _) | skip
        exact hf _ _ _ _ le_rfl (Fin.mk_le_mk.2 (by omega))
      · intro a
        have := a.2
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | omega | exact Nat.zero_le _ | exact Nat.le_of_lt_succ (Fin.is_lt _) | skip
        exact hf _ _ _ _ (Fin.mk_le_mk.2 (by omega)) (Fin.mk_le_mk.2 (by omega))
    · funext a
      dsimp only
      rw [dif_neg (by omega), dif_pos (by omega)]
  · intro g hg
    have hg := (hm g).1 hg
    funext k a
    obtain ⟨a, ha⟩ := a
    dsimp only
    split_ifs with h1 h2
    · have e := mono2 hg k 0 a h1 (by omega)
      rw [hg.1, Nat.zero_add] at e
      exact (Nat.le_zero.1 e).symm
    · rcases le_or_gt (n + 1 + s) k with hk | hk
      · rw [hg.2.2 k hk]
      · have e := mono2 hg (n + 1 + s - k) k (a - (n + 1 + s - k)) (by omega) (by omega)
        rw [hg.2.2 _ (by omega)] at e
        have e3 : a - (n + 1 + s - k) + (n + 1 + s - k) = a := by omega
        simp only [e3] at e
        exact le_antisymm e (hle g ((hm g).2 hg) k _)
    · have e1 : s + (n - a) - (s + n - a - k) = k := by omega
      have e2 : n - (n - a) = a := by omega
      simp only [e1, e2]
  · rintro ⟨f, hf⟩ -
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp only
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 3
    · ext; simp; omega
    · ext; simp; omega

theorem boxed_eq (r s t : ℕ) : OMA.S_mo_418008_c2.boxed r s t = P r s t := by
  cases r with
  | zero =>
    have : Unique {f : Fin 0 × Fin s → Fin (t + 1) //
        ∀ i₁ i₂ : Fin 0, ∀ j₁ j₂ : Fin s, i₁ ≤ i₂ → j₁ ≤ j₂ → f (i₂, j₂) ≤ f (i₁, j₁)} :=
      { default := ⟨fun x => x.1.elim0, fun i => i.elim0⟩
        uniq := fun f => Subtype.ext (funext fun x => x.1.elim0) }
    rw [OMA.S_mo_418008_c2.boxed, P, range_zero, prod_empty, Fintype.card_eq_one_iff_nonempty_unique.2 ⟨this⟩,
      Nat.cast_one]
  | succ n =>
    rw [← A_rect, ← card_box]
    unfold OMA.S_mo_418008_c2.boxed
    congr!

theorem P_one (r s t : ℕ) (h : s = 0 ∨ t = 0) : P r s t = 1 := by
  refine prod_eq_one fun i _ => ?_
  have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((s + i).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((t + i).factorial : ℚ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq (mul_ne_zero h2 h3)]
  rcases h with rfl | rfl
  · simp
  · simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_418008_c2.main := by
  constructor
  · intro r s
    simp only [boxed_eq]
    exact ⟨P_one _ _ _ (Or.inr rfl), P_one _ _ _ (Or.inl rfl), by simp [P]⟩
  · intro r s t
    simp only [boxed_eq]
    have hr : ∀ s t, P (r + 1) s t = P r s t *
        ((r.factorial : ℚ) * (s + t + r).factorial / ((s + r).factorial * (t + r).factorial)) :=
      fun s t => prod_range_succ _ _
    simp only [hr]
    have f1 : ((s + 1 + (t + 1) + r).factorial : ℚ) =
        ((r : ℚ) + s + t + 2) * (((r : ℚ) + s + t + 1) * (s + t + r).factorial) := by
      rw [show s + 1 + (t + 1) + r = s + t + r + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f2 : ((s + 1 + t + r).factorial : ℚ) = ((r : ℚ) + s + t + 1) * (s + t + r).factorial := by
      rw [show s + 1 + t + r = s + t + r + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have f3 : ((s + (t + 1) + r).factorial : ℚ) = ((r : ℚ) + s + t + 1) * (s + t + r).factorial := by
      rw [show s + (t + 1) + r = s + t + r + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [f1, f2, f3]
    have g1 : ((s + r).factorial : ℚ) ≠ 0 := by positivity
    have g2 : ((t + r).factorial : ℚ) ≠ 0 := by positivity
    have g3 : ((s + 1 + r).factorial : ℚ) ≠ 0 := by positivity
    have g4 : ((t + 1 + r).factorial : ℚ) ≠ 0 := by positivity
    field_simp
