import OMAStatements.S_mo_265886_c2

open OMA.S_mo_265886_c2

private def cvec (a s : ℤ) : Fin 2 → ℤ := ![a, a + s]
private def dvec (a s : ℤ) : Fin 2 → ℤ := ![a - s, a]
private def witness : Fin 3 → ℤ := ![1, -2, 1]

private theorem gcd_one (x y u w : ℤ) (h : u * x + w * y = 1) :
    Int.gcd x y = 1 := by
  have hd : (Int.gcd x y : ℤ) ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) _)
  exact Nat.dvd_one.mp (by exact_mod_cast hd)

private theorem independent_rows (a s : ℤ) (ha : (a : ℝ) ≠ 0) :
    LinearIndependent ℝ (bidiagonalRows (cvec a s) (dvec a s)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg (0 : Fin 3)
  have h2 := congrFun hg (2 : Fin 3)
  simp [Fin.sum_univ_two, bidiagonalRows, cvec, dvec, Pi.add_apply, Pi.smul_apply] at h0 h2
  have haZ : a ≠ 0 := fun h => ha (by exact_mod_cast h)
  fin_cases i
  · simpa [haZ] using h0
  · simpa [haZ] using h2

private theorem in_rows (a s : ℤ) (ha : (a : ℝ) ≠ 0) :
    (fun i => (witness i : ℝ)) ∈
      Submodule.span ℝ (Set.range (bidiagonalRows (cvec a s) (dvec a s))) := by
  let r := bidiagonalRows (cvec a s) (dvec a s)
  have h : (a : ℝ) • (fun i => (witness i : ℝ)) = r 0 - r 1 := by
    funext i
    fin_cases i <;> norm_num [r, bidiagonalRows, cvec, dvec, witness, Pi.smul_apply,
      Pi.sub_apply] <;> ring
  have hmem : r 0 - r 1 ∈ Submodule.span ℝ (Set.range r) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨1, rfl⟩)
  have hh := Submodule.smul_mem (Submodule.span ℝ (Set.range r)) (a : ℝ)⁻¹ hmem
  rwa [← h, smul_smul, inv_mul_cancel₀ ha, one_smul] at hh

private theorem prod_rows (a s : ℤ) :
    (∏ i, cvec a s i * dvec a s i) = (a * (a - s)) * ((a + s) * a) := by
  simp [Fin.prod_univ_two, cvec, dvec]

private theorem bounds (a s : ℤ) (q : ℝ) (hs : 0 ≤ (s : ℝ))
    (h : q < (a : ℝ) - (s : ℝ)) :
    ∀ i, q < |(cvec a s i : ℝ)| ∧ q < |(dvec a s i : ℝ)| := by
  intro i
  fin_cases i <;> simp [cvec, dvec] <;>
    constructor <;> apply lt_of_lt_of_le _ (le_abs_self _) <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265886_c2.main) := by
  intro hm
  obtain ⟨T₀, _, hT₀⟩ := hm 2 (by decide)
  let T : ℝ := max T₀ 2
  have hT : (2 : ℝ) ≤ T := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (T ^ 2 + T + 3)
  let a : ℤ := n + 1
  have ha : T ^ 2 + T + 3 < (a : ℝ) - 1 := by simpa [a] using hn
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by nlinarith [sq_nonneg T]
  have ha2 : (1 : ℝ) ≤ (a : ℝ) - 1 := by nlinarith [sq_nonneg T]
  let P : ℤ := (a * (a - 1)) * ((a + 1) * a)
  have hp : (a : ℝ) ≤ (P : ℝ) := by
    push_cast [P]
    have hleft : (a : ℝ) ≤ (a : ℝ) * ((a : ℝ) - 1) := by
      simpa using mul_le_mul_of_nonneg_left ha2 (show 0 ≤ (a : ℝ) by linarith)
    have hright : (1 : ℝ) ≤ ((a : ℝ) + 1) * (a : ℝ) := by
      simpa using mul_le_mul (show (1 : ℝ) ≤ (a : ℝ) + 1 by linarith) ha1
        (by norm_num : (0 : ℝ) ≤ 1) (show 0 ≤ (a : ℝ) + 1 by linarith)
    simpa using mul_le_mul hleft hright (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (by linarith) (by linarith))
  let b : ℤ := 2 * P + 1
  have hb : (b : ℝ) = 2 * (P : ℝ) + 1 := by push_cast [b]; ring
  have hc := bounds a 1 T (by norm_num) (by push_cast; nlinarith [sq_nonneg T])
  have he := bounds b P (T ^ 2) (by linarith) (by rw [hb]; linarith)
  have hg : ∀ i, Int.gcd (cvec a 1 i) (dvec a 1 i) = 1 ∧
      Int.gcd (cvec b P i) (dvec b P i) = 1 := by
    intro i
    fin_cases i
    · change Int.gcd a (a - 1) = 1 ∧ Int.gcd b (b - P) = 1
      exact ⟨gcd_one _ _ 1 (-1) (by ring), gcd_one _ _ (-1) 2 (by dsimp [b]; ring)⟩
    · change Int.gcd (a + 1) a = 1 ∧ Int.gcd (b + P) b = 1
      exact ⟨gcd_one _ _ 1 (-1) (by ring), gcd_one _ _ (-2) 3 (by dsimp [b]; ring)⟩
  have hprod : Int.gcd (∏ i, cvec a 1 i * dvec a 1 i)
      (∏ i, cvec b P i * dvec b P i) = 1 := by
    rw [prod_rows, prod_rows]
    change Int.gcd P _ = 1
    refine gcd_one _ _ (-(12 * P ^ 3 + 28 * P ^ 2 + 23 * P + 8)) 1 ?_
    dsimp [b]
    ring
  have han : (a : ℝ) ≠ 0 := by linarith
  have hbn : (b : ℝ) ≠ 0 := by rw [hb]; linarith
  have hv : witness ≠ 0 := by
    intro h
    have hh := congrFun h (0 : Fin 3)
    norm_num [witness] at hh
  obtain ⟨i, hi⟩ := hT₀ T (le_max_left _ _) (cvec a 1) (dvec a 1) (cvec b P) (dvec b P)
    (independent_rows a 1 han) (independent_rows b P hbn)
    (fun i => ⟨(hc i).1, (hc i).2, (he i).1, (he i).2⟩) hg hprod witness hv
    (in_rows a 1 han) (in_rows b P hbn)
  fin_cases i <;> norm_num [witness] at hi <;>
    (try rw [abs_of_nonneg (show 0 ≤ T by linarith)] at hi) <;>
    nlinarith [sq_nonneg (T - 2)]
