import OMAStatements.S_mo_302352

namespace LatticeDiscrepancy302352

open OMA.S_mo_302352 Polynomial Set MeasureTheory Filter
open scoped BigOperators Topology

/-- Each quadratic factor multiplies the uniform coefficient bound by at most $1 + 2 + 1$. -/
private theorem coeff_bound (n : ℕ) (u : Fin n → ℝ) (hu : ∀ i, |u i| ≤ 2) (k : ℕ) :
    |(∏ i, (X ^ 2 - C (u i) * X + 1 : ℝ[X])).coeff k| ≤ 4 ^ n := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [Fin.prod_univ_succ, mul_comm]
    let p : ℝ[X] := ∏ i : Fin n, (X ^ 2 - C (u i.succ) * X + 1)
    change |(p * (X ^ 2 - C (u 0) * X + 1)).coeff k| ≤ _
    have hp (j : ℕ) : |p.coeff j| ≤ (4 : ℝ) ^ n :=
      ih (fun i => u i.succ) (fun i => hu i.succ) j
    rw [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_add, coeff_sub,
      coeff_mul_X_pow', ← pow_one X, coeff_mul_X_pow']
    have h₂ : |(if 2 ≤ k then p.coeff (k - 2) else 0)| ≤ (4 : ℝ) ^ n := by
      split_ifs <;> first | exact hp _ | simp
    have h₁ : |(if 1 ≤ k then (p * C (u 0)).coeff (k - 1) else 0)| ≤
        4 ^ n * 2 := by
      split_ifs
      · rw [coeff_mul_C, abs_mul]
        exact mul_le_mul (hp _) (hu _) (abs_nonneg _) (by positivity)
      · simp
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (4 ^ n + 4 ^ n * 2) + 4 ^ n :=
        add_le_add (le_trans
          (by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) _)
          (add_le_add h₂ h₁)) (hp k)
      _ = _ := by ring

private theorem body_bound {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ body n) (i : Fin n) :
    |x i| ≤ 4 ^ n := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact coeff_bound n u (fun j => abs_le.mpr (hu j)) _

private noncomputable def intervalIndices (l r a h : ℝ) : Finset ℤ :=
  Finset.Icc ⌈(l - a) / h⌉ ⌊(r - a) / h⌋

private theorem mem_intervalIndices {l r a h : ℝ} (hh : 0 < h) {z : ℤ} :
    z ∈ intervalIndices l r a h ↔ a + (z : ℝ) * h ∈ Icc l r := by
  rw [intervalIndices, Finset.mem_Icc, Int.ceil_le, Int.le_floor, mem_Icc,
    div_le_iff₀ hh, le_div_iff₀ hh]
  constructor <;> rintro ⟨hl, hr⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem interval_count {l r a h : ℝ} (hlr : l ≤ r) (hh : 0 < h) :
    r - l - h ≤ ((intervalIndices l r a h).card : ℝ) * h ∧
      ((intervalIndices l r a h).card : ℝ) * h ≤ r - l + h := by
  let x := (l - a) / h
  let y := (r - a) / h
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hh.le
  have hceil : ⌈x⌉ ≤ ⌊y⌋ + 1 := (Int.ceil_mono hxy).trans (Int.ceil_le_floor_add_one y)
  have hc : ((intervalIndices l r a h).card : ℝ) = (⌊y⌋ : ℝ) + 1 - (⌈x⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ hceil
  have hyx : y - x = (r - l) / h := by
    dsimp [x, y]
    rw [← sub_div]
    congr 1
    ring
  have hlo : y - x - 1 ≤ ((intervalIndices l r a h).card : ℝ) := by
    linarith [Int.lt_floor_add_one y, Int.ceil_lt_add_one x]
  have hhi : ((intervalIndices l r a h).card : ℝ) ≤ y - x + 1 := by
    linarith [Int.floor_le y, Int.le_ceil x]
  rw [hyx, ← div_self hh.ne', ← sub_div] at hlo
  rw [hyx, ← div_self hh.ne', ← add_div] at hhi
  exact ⟨(div_le_iff₀ hh).mp hlo, (le_div_iff₀ hh).mp hhi⟩

/-- Multiplying the coordinate counts bounds the normalized count in the containing box. -/
private theorem grid_bound {n : ℕ} {S : Set (Fin n → ℝ)} {R : ℝ} (hR : 0 ≤ R)
    (hS : ∀ x ∈ S, ∀ i, |x i| ≤ R) (a h : Fin n → ℝ) (hh : ∀ i, 0 < h i) :
    (gridPoints S a h).Finite ∧
      ((gridPoints S a h).ncard : ℝ) * (∏ i, h i) ≤ ∏ i, (h i + 2 * R) := by
  classical
  let indices (i : Fin n) := intervalIndices (-R) R (a i) (h i)
  let box := Fintype.piFinset indices
  have hs : gridPoints S a h ⊆ (box : Set (Fin n → ℤ)) := by
    intro z hz
    refine Fintype.mem_piFinset.mpr fun i => (mem_intervalIndices (hh i)).mpr ?_
    exact abs_le.mp (hS _ hz i)
  refine ⟨box.finite_toSet.subset hs, ?_⟩
  have hc : (gridPoints S a h).ncard ≤ box.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hs box.finite_toSet
  calc
    _ ≤ (box.card : ℝ) * (∏ i, h i) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Finset.prod_nonneg fun i _ => (hh i).le)
    _ = ∏ i, ((indices i).card : ℝ) * h i := by
      simp only [box, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_mul_distrib]
    _ ≤ ∏ i, (h i + 2 * R) := by
      refine Finset.prod_le_prod
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hh i).le) fun i _ => ?_
      have hi := (interval_count (l := -R) (r := R) (a := a i) (by linarith) (hh i)).2
      dsimp [indices]
      linarith

private theorem le_mesh {m : ℕ} (h : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    h i ≤ mesh h :=
  Finset.le_sup' h (Finset.mem_univ i)

private theorem mesh_const (m : ℕ) (D : ℝ) :
    mesh (fun _ : Fin (m + 1) => D) = D :=
  Finset.sup'_const _ _

/-- After removing the constant term, the quotient of the shifted power by its argument
is nondecreasing. -/
private theorem power_div_bound {b x t : ℝ} (hb : 0 ≤ b) (hx : 0 < x)
    (hxt : x ≤ t) (n : ℕ) :
    (x + b)^n / x ≤ (t + b)^n / t + b^n / x := by
  have ht := hx.trans_le hxt
  induction n with
  | zero =>
    simp only [pow_zero]
    linarith [show 0 ≤ 1 / t by positivity]
  | succ n ih =>
    have step {y : ℝ} (hy : 0 < y) :
        (y + b)^(n + 1) / y = (y + b)^n + b * ((y + b)^n / y) := by
      rw [pow_succ]
      field_simp
    rw [step hx, step ht, pow_succ]
    have hp : (x + b)^n ≤ (t + b)^n := by
      gcongr
    have hm := mul_le_mul_of_nonneg_left ih hb
    linarith only [hp, hm, show b * (b^n / x) = b^n * b / x by ring]

private theorem explicit_upper (m : ℕ) {A D : ℝ}
    (hA : A ∈ upperBounds (errors (body (m + 1)) 1)) :
    explicitBound m A D ∈ upperBounds (errors (body (m + 1)) D) := by
  let b := 2 * (4 : ℝ)^(m + 1)
  let t := max 1 D
  let v := (volume (body (m + 1))).toReal
  have hb : 0 ≤ b := by positivity
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have h0 : 0 ≤ A := hA (Set.mem_insert _ _)
  rintro e (he | ⟨a, h, hh, hD, rfl⟩)
  · change e = 0 at he
    rw [he]
    exact h0.trans (le_max_left _ _)
  change discrepancy (body (m + 1)) a h ≤ max A ((t + b)^(m + 1) / t + b^(m + 1) + v)
  by_cases hs : mesh h ≤ 1
  · exact (hA (Set.mem_insert_of_mem _ ⟨a, h, hh, hs, rfl⟩)).trans (le_max_left _ _)
  have hmesh : 1 ≤ mesh h := (lt_of_not_ge hs).le
  have hpos : 0 < mesh h := by linarith
  have hp := (grid_bound (R := 4 ^ (m + 1)) (by positivity)
    (fun _ hx => body_bound hx) a h hh).2
  change _ ≤ ∏ i, (h i + b) at hp
  have hp' : (∏ i, (h i + b)) ≤ (mesh h + b)^(m + 1) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => add_nonneg (hh i).le hb)
        (fun i _ => add_le_add (le_mesh h i) (le_refl b))
  have hn : 0 ≤ ((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hh i).le)
  apply le_max_of_le_right
  change |((gridPoints (body (m + 1)) a h).ncard : ℝ) * (∏ i, h i) - v| / mesh h ≤ _
  calc
    _ ≤ ((mesh h + b)^(m + 1) + v) / mesh h := by
      apply div_le_div_of_nonneg_right _ hpos.le
      have hcount := hp.trans hp'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ (t + b)^(m + 1) / t + b^(m + 1) + v := by
      rw [add_div]
      have hxt : mesh h ≤ t := hD.trans (le_max_right _ _)
      have hpow := (power_div_bound hb hpos hxt (m + 1)).trans
        (add_le_add le_rfl (div_le_self (pow_nonneg hb (m + 1)) hmesh))
      exact add_le_add hpow (div_le_self hv hmesh)

/-- A grid of spacing $D$ shifted through a body point contributes at least one lattice point. -/
private theorem best_lower (m : ℕ) {D : ℝ} (hD : 0 < D)
    (hLUB : IsLUB (errors (body (m + 1)) D) (best (body (m + 1)) D)) :
    D^m - (volume (body (m + 1))).toReal / D ≤ best (body (m + 1)) D := by
  let a := coeffVector (m + 1) (fun _ => 0)
  let h : Fin (m + 1) → ℝ := fun _ => D
  have ha : a ∈ body (m + 1) := ⟨fun _ => 0, fun _ => by norm_num [Set.mem_Icc], rfl⟩
  have hh : ∀ i, 0 < h i := fun _ => hD
  have hmesh : mesh h = D := mesh_const m D
  have hprod : ∏ i, h i = D^(m + 1) := by simp [h]
  have hfin := (grid_bound (R := 4 ^ (m + 1)) (by positivity)
    (fun _ hx => body_bound hx) a h hh).1
  have hcount : 1 ≤ (gridPoints (body (m + 1)) a h).ncard := by
    apply (Set.ncard_pos hfin).mpr
    exact ⟨fun _ => 0, by simpa [gridPoints] using ha⟩
  have hmem : discrepancy (body (m + 1)) a h ∈ errors (body (m + 1)) D :=
    Set.mem_insert_of_mem _ ⟨a, h, hh, hmesh.le, rfl⟩
  refine le_trans ?_ (hLUB.1 hmem)
  unfold discrepancy
  rw [hmesh, hprod, ← mul_div_cancel_right₀ (D^m) hD.ne', ← sub_div, ← pow_succ]
  apply div_le_div_of_nonneg_right _ hD.le
  refine le_trans (sub_le_sub_right ?_ _) (le_abs_self _)
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hcount)

private theorem body_one :
    body 1 = Icc (fun _ : Fin 1 => (-2 : ℝ)) (fun _ => 2) := by
  have hc (u : Fin 1 → ℝ) (i : Fin 1) : coeffVector 1 u i = -u i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    norm_num [coeffVector, Fin.prod_univ_one, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_one]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [hc]
    · exact neg_le_neg_iff.mpr (hu i).2
    · exact neg_le_iff_add_nonneg.mpr (by linarith [(hu i).1])
  · rintro ⟨hl, hr⟩
    refine ⟨fun i => -x i, fun i => ⟨?_, ?_⟩, ?_⟩
    · have h : x i ≤ 2 := hr i
      linarith
    · have h : -2 ≤ x i := hl i
      linarith
    · ext i
      simp [hc]

private theorem discrepancy_one_le (a h : Fin 1 → ℝ) (hh : ∀ i, 0 < h i) :
    discrepancy (body 1) a h ≤ 1 := by
  classical
  let indices (i : Fin 1) := intervalIndices (-2) 2 (a i) (h i)
  have hg : gridPoints (body 1) a h = (Fintype.piFinset indices : Set (Fin 1 → ℤ)) := by
    ext z
    rw [SetLike.mem_coe, Fintype.mem_piFinset]
    change (fun i => a i + (z i : ℝ) * h i) ∈ body 1 ↔ ∀ i, z i ∈ indices i
    rw [body_one]
    exact ⟨fun hz i => (mem_intervalIndices (hh i)).mpr ⟨hz.1 i, hz.2 i⟩,
      fun hz => ⟨fun i => ((mem_intervalIndices (hh i)).mp (hz i)).1,
        fun i => ((mem_intervalIndices (hh i)).mp (hz i)).2⟩⟩
  have hcount : (gridPoints (body 1) a h).ncard = (indices 0).card := by
    rw [hg, Set.ncard_coe_finset, Fintype.card_piFinset, Fin.prod_univ_one]
  have hv : (volume (body 1)).toReal = 4 := by
    rw [body_one, Real.volume_Icc_pi_toReal (fun _ => by norm_num)]
    norm_num [Fin.prod_univ_one]
  have hm : mesh h = h 0 := by
    calc
      mesh h = mesh (fun _ : Fin 1 => h 0) := by
        congr 1
        exact funext fun i => congrArg h (Subsingleton.elim i 0)
      _ = h 0 := mesh_const 0 _
  rw [discrepancy, hv, hcount, hm, Fin.prod_univ_one, div_le_iff₀ (hh 0), one_mul, abs_le]
  have hi := interval_count (l := -2) (r := 2) (a := a 0) (by norm_num) (hh 0)
  change 2 - (-2) - h 0 ≤ ((indices 0).card : ℝ) * h 0 ∧
    ((indices 0).card : ℝ) * h 0 ≤ 2 - (-2) + h 0 at hi
  constructor <;> linarith [hi.1, hi.2]

private theorem best_one_le {D : ℝ} (hLUB : IsLUB (errors (body 1) D) (best (body 1) D)) :
    best (body 1) D ≤ 1 := by
  apply hLUB.2
  rintro e (he | ⟨a, h, hh, _, rfl⟩)
  · change e = 0 at he
    rw [he]
    exact zero_le_one
  · exact discrepancy_one_le a h hh

private theorem best_limit (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hLUB : ∀ D : ℝ, 0 < D → IsLUB (errors (body (m + 1)) D) (best (body (m + 1)) D))
    (hbound : ∀ D : ℝ, 0 < D → best (body (m + 1)) D ≤ explicitBound m A D) :
    Tendsto (fun D => best (body (m + 1)) D / D^m) atTop (𝓝 1) := by
  let v := (volume (body (m + 1))).toReal
  let b := 2 * (4 : ℝ)^(m + 1)
  have hlo : Tendsto (fun D : ℝ => 1 - v / D^(m + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := v)).div_atTop
      (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero m))
    simpa only [sub_zero] using h.const_sub (1 : ℝ)
  have hlow : ∀ᶠ D : ℝ in atTop, 1 - v / D^(m + 1) ≤ best (body (m + 1)) D / D^m := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
    have hpos : 0 < D := by linarith
    have h := div_le_div_of_nonneg_right (best_lower m hpos (hLUB D hpos))
      (pow_nonneg hpos.le m)
    calc
      _ = (D^m - v / D) / D^m := by
        rw [sub_div, div_self (pow_ne_zero _ hpos.ne'), div_div, mul_comm D, ← pow_succ]
      _ ≤ _ := h
  by_cases hm : m = 0
  · subst m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds hlow ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
    simpa using best_one_le (hLUB D (by linarith))
  · let c := A + b^(m + 1) + v
    have hb : 0 ≤ b := by positivity
    have hv : 0 ≤ v := ENNReal.toReal_nonneg
    have hbDiv : Tendsto (fun D : ℝ => b / D) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcDiv : Tendsto (fun D : ℝ => c / D^m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop hm)
    have hhi : Tendsto (fun D : ℝ => (1 + b / D)^(m + 1) + c / D^m) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using ((hbDiv.const_add (1 : ℝ)).pow (m + 1)).add hcDiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi hlow ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with D hD
    have hpos : 0 < D := by linarith
    have h := hbound D hpos
    change best (body (m + 1)) D ≤ max A
      ((max 1 D + b)^(m + 1) / max 1 D + b^(m + 1) + v) at h
    rw [max_eq_right hD] at h
    have hexpr : 0 ≤ (D + b)^(m + 1) / D + b^(m + 1) + v := by positivity
    have hmax := max_le (le_add_of_nonneg_right hexpr) (le_add_of_nonneg_left hA)
    calc
      _ ≤ (A + ((D + b)^(m + 1) / D + b^(m + 1) + v)) / D^m :=
        div_le_div_of_nonneg_right (h.trans hmax) (pow_nonneg hpos.le m)
      _ = (1 + b / D)^(m + 1) + c / D^m := by
        have hratio : (D + b) / D = 1 + b / D := by rw [add_div, div_self hpos.ne']
        have hpower : (D + b)^(m + 1) / D / D^m = (1 + b / D)^(m + 1) := by
          rw [div_div, mul_comm D, ← pow_succ, ← div_pow, hratio]
        rw [show A + ((D + b)^(m + 1) / D + b^(m + 1) + v) =
          (D + b)^(m + 1) / D + c by dsimp [c]; ring, add_div, hpower]

end LatticeDiscrepancy302352

open OMA.S_mo_302352 LatticeDiscrepancy302352 Set in
theorem OMA.solution : type_of% @OMA.S_mo_302352.main := by
  intro m A hA
  have hupper (D : ℝ) := explicit_upper m (D := D) hA
  have hLUB (D : ℝ) : IsLUB (errors (body (m + 1)) D) (best (body (m + 1)) D) :=
    isLUB_csSup ⟨0, Set.mem_insert _ _⟩ ⟨_, hupper D⟩
  exact ⟨fun D _ => ⟨hupper D, hLUB D⟩,
    best_limit m (hA (Set.mem_insert _ _)) (fun D _ => hLUB D)
      (fun D _ => (hLUB D).2 (hupper D))⟩
