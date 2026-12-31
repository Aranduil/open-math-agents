import OMAStatements.S_mo_133561_c2
import Mathlib

/-! Proof of mo-133561-c2. With `a i` and `d i` the half sum and half difference of the two
entries of part `i`, the form on unit vectors perpendicular to `1` is
`4m + (20 - 8m) Σ d² + 8m Σ (d - mean d)²`, and `Σ a² + Σ d² = 1/2`. -/

namespace OMA.P_mo_133561_c2
open OMA.S_mo_133561_c2
open Finset

lemma quad_eq_aux {U : Type} [Fintype U] [DecidableEq U] (W : U → U → ℝ) (x : U → ℝ) :
    quad W x = ∑ u, (∑ w, W u w) * x u ^ 2 - ∑ u, ∑ v, x u * W u v * x v := by
  unfold quad lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∀ v, x u * ((if u = v then ∑ w, W u w else 0) - W u v) * x v
      = (if u = v then (∑ w, W u w) * x u ^ 2 else 0) - x u * W u v * x v := by
    intro v; split_ifs with h
    · subst h; ring
    · ring
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma sum_ne {m : ℕ} (i : Fin m) (c : ℝ) (y : Fin m → ℝ) :
    ∑ j, (if i = j then 0 else c) * y j = c * (∑ j, y j) - c * y i := by
  have : ∀ j, (if i = j then 0 else c) * y j = c * y j - (if i = j then c * y j else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]

lemma sum_eq' {m : ℕ} (i : Fin m) (c : ℝ) (y : Fin m → ℝ) :
    ∑ j, (if i = j then c else 0) * y j = c * y i := by
  have : ∀ j, (if i = j then c else 0) * y j = (if i = j then c * y j else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma rowX {m : ℕ} (x : V m → ℝ) (i : Fin m) (s : Bool) :
    ∑ v, weights m (i, s) v * x v = 5 * x (i, !s) + 4 * ∑ j, x (j, s) - 4 * x (i, s) := by
  cases s <;>
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, weights, Bool.true_eq_false,
      Bool.false_eq_true, if_true, if_false, Bool.not_true, Bool.not_false]
    simp only [Finset.sum_add_distrib, sum_ne, sum_eq']
    ring

lemma rowX' {m : ℕ} (x : V m → ℝ) (u : V m) :
    ∑ v, weights m u v * x v = 5 * x (u.1, !u.2) + 4 * ∑ j, x (j, u.2) - 4 * x u := by
  obtain ⟨i, s⟩ := u; exact rowX x i s

lemma rowW' {m : ℕ} (u : V m) : ∑ w, weights m u w = 4 * m + 1 := by
  have := rowX' (fun _ => (1 : ℝ)) u
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]; ring

lemma quad_weights (m : ℕ) (x : V m → ℝ) :
    quad (weights m) x = (4 * m + 5) * ∑ i, (x (i, false) ^ 2 + x (i, true) ^ 2)
      - 10 * ∑ i, x (i, false) * x (i, true)
      - 4 * ((∑ i, x (i, false)) ^ 2 + (∑ i, x (i, true)) ^ 2) := by
  rw [quad_eq_aux]
  have e2 : ∀ u : V m, ∑ v, x u * weights m u v * x v = x u * ∑ v, weights m u v * x v := by
    intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_; ring
  simp only [e2, rowW', rowX']
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have a1 : ∑ i, x (i, true) * (5 * x (i, false)) = 5 * ∑ i, x (i, false) * x (i, true) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have a2 : ∑ i, x (i, false) * (5 * x (i, true)) = 5 * ∑ i, x (i, false) * x (i, true) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have a3 : ∀ s : Bool, ∑ i, x (i, s) * (4 * ∑ j, x (j, s)) = 4 * (∑ j, x (j, s)) ^ 2 := by
    intro s; rw [sq, ← Finset.sum_mul]; ring
  have a4 : ∀ s : Bool, ∑ i, x (i, s) * (4 * x (i, s)) = 4 * ∑ i, x (i, s) ^ 2 := by
    intro s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have a5 : ∀ s : Bool, ∑ i, (4 * (m:ℝ) + 1) * x (i, s) ^ 2 = (4 * m + 1) * ∑ i, x (i, s) ^ 2 := by
    intro s; rw [Finset.mul_sum]
  rw [a4, a4]
  have b1 : ∑ i, x (i, true) * x (i, false) * 5 = (∑ i, x (i, false) * x (i, true)) * 5 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have b2 : ∑ i, x (i, false) * x (i, true) * 5 = (∑ i, x (i, false) * x (i, true)) * 5 := by
    rw [Finset.sum_mul]
  ring_nf
  rw [b1, b2]
  ring

lemma unit_iff {m : ℕ} (x : V m → ℝ) :
    unit x ↔ (∑ i, x (i, false) + ∑ i, x (i, true) = 0 ∧
      ∑ i, (x (i, false) ^ 2 + x (i, true) ^ 2) = 1) := by
  unfold unit
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

lemma err_eq {m : ℕ} (x : V m → ℝ) :
    err x = 2 * ∑ i, ((x (i, false) - x (i, true)) / 2) ^ 2 := by
  unfold err
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The decomposition of the Laplacian form on unit vectors. -/
lemma decomp {m : ℕ} (hm : 0 < m) (x : V m → ℝ) (hx : unit x) :
    let a := fun i => (x (i, false) + x (i, true)) / 2
    let d := fun i => (x (i, false) - x (i, true)) / 2
    quad (weights m) x = 4 * m + (20 - 8 * m) * ∑ i, d i ^ 2
        + 8 * m * ∑ i, (d i - (∑ j, d j) / m) ^ 2 ∧
      ∑ i, a i ^ 2 + ∑ i, d i ^ 2 = 1 / 2 ∧ ∑ i, a i = 0 ∧ err x = 2 * ∑ i, d i ^ 2 := by
  intro a d
  rw [unit_iff] at hx
  obtain ⟨h1, h2⟩ := hx
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set F := ∑ i, x (i, false) with hF
  set G := ∑ i, x (i, true) with hG
  set Sff := ∑ i, x (i, false) ^ 2 with hSff
  set Stt := ∑ i, x (i, true) ^ 2 with hStt
  set Sft := ∑ i, x (i, false) * x (i, true) with hSft
  have h2' : Sff + Stt = 1 := by rw [← h2, Finset.sum_add_distrib]
  have eA : ∑ i, a i ^ 2 = (Sff + 2 * Sft + Stt) / 4 := by
    simp only [a, Sff, Stt, Sft, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have eD : ∑ i, d i ^ 2 = (Sff - 2 * Sft + Stt) / 4 := by
    simp only [d, Sff, Stt, Sft, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have ea : ∑ i, a i = (F + G) / 2 := by
    simp only [a, F, G, Finset.sum_div, ← Finset.sum_add_distrib]
  have ed : ∑ i, d i = (F - G) / 2 := by
    simp only [d, F, G, Finset.sum_div, ← Finset.sum_sub_distrib]
  have eV : ∑ i, (d i - (∑ j, d j) / m) ^ 2 = ∑ i, d i ^ 2 - (∑ j, d j) ^ 2 / m := by
    set c := (∑ j, d j) / m with hc
    have : ∀ i, (d i - c) ^ 2 = d i ^ 2 - 2 * c * d i + c ^ 2 := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hc]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quad_weights, eV, eD, ed, h2, ← hF, ← hG, ← hSft]
    have hG' : G = -F := by linarith
    have hS' : Stt = 1 - Sff := by linarith
    rw [hG', hS']
    field_simp
    ring
  · rw [eA, eD]; linarith
  · rw [ea, h1]; ring
  · exact err_eq x

lemma weights_ok (m : ℕ) (u v : V m) : 0 ≤ weights m u v ∧ weights m u v = weights m v u := by
  unfold weights
  refine ⟨by split_ifs <;> norm_num, ?_⟩
  by_cases h1 : u.1 = v.1 <;> by_cases h2 : u.2 = v.2 <;>
    simp [h1, h2, eq_comm]

lemma pairW_eq {m : ℕ} (i j : Fin m) (h : i ≠ j) : pairW i j = weights 2 := by
  funext u v
  obtain ⟨a, s⟩ := u
  obtain ⟨b, t⟩ := v
  fin_cases a <;> fin_cases b <;> simp [pairW, weights, h, h.symm]

/-- Sum of nonnegative squares vanishing. -/
lemma sq_sum_zero {m : ℕ} (f : Fin m → ℝ) (h : ∑ i, f i ^ 2 = 0) (i : Fin m) : f i = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j))).1 h i (Finset.mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

noncomputable def zG (m : ℕ) : V m → ℝ := fun u => (if u.2 then -1 else 1) / Real.sqrt (2 * m)

lemma globalMin {m : ℕ} (hm : 3 ≤ m) : MinWith (weights m) 10 1 := by
  have hm0 : 0 < m := by omega
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set r := 1 / Real.sqrt (2 * m) with hr
  have hr2 : r ^ 2 = 1 / (2 * m) := by
    rw [hr, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hmr : (m : ℝ) * r ^ 2 = 1 / 2 := by rw [hr2]; field_simp
  have zf : ∀ i, zG m (i, false) = r := fun i => by simp [zG, hr]
  have zt : ∀ i, zG m (i, true) = -r := fun i => by simp [zG, hr]; ring
  have hz : unit (zG m) := by
    rw [unit_iff]; simp only [zf, zt, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    constructor <;> nlinarith [hmr]
  -- the form on any unit vector
  have key : ∀ y, unit y →
      quad (weights m) y = 10 + (8 * m - 20) * ∑ i, ((y (i, false) + y (i, true)) / 2) ^ 2
        + 8 * m * ∑ i, ((y (i, false) - y (i, true)) / 2 -
            (∑ j, (y (j, false) - y (j, true)) / 2) / m) ^ 2 := by
    intro y hy
    obtain ⟨hq, hAB, -, -⟩ := decomp hm0 y hy
    simp only at hq hAB
    linear_combination hq + (20 - 8 * (m : ℝ)) * hAB
  have hq10 : quad (weights m) (zG m) = 10 := by
    rw [key _ hz]; simp only [zf, zt]
    have : ∀ i : Fin m, (r + -r) / 2 = 0 := fun _ => by ring
    try simp only [this]
    have hm' : (m : ℝ) ≠ 0 := by positivity
    simp [Finset.sum_const, Finset.card_univ]
    right; field_simp; ring
  refine ⟨zG m, ⟨hz, fun y hy => ?_⟩, hq10, ?_, ?_⟩
  · rw [hq10, key y hy]
    have h1 : 0 ≤ ∑ i, ((y (i, false) + y (i, true)) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, ((y (i, false) - y (i, true)) / 2 -
            (∑ j, (y (j, false) - y (j, true)) / 2) / m) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  · rw [err_eq]; simp only [zf, zt]
    simp [Finset.sum_const, Finset.card_univ]
    nlinarith [hmr]
  · rintro y ⟨hy, hmin⟩
    have hle := hmin _ hz
    rw [hq10, key y hy] at hle
    set A := ∑ i, ((y (i, false) + y (i, true)) / 2) ^ 2 with hA
    set c := (∑ j, (y (j, false) - y (j, true)) / 2) / m with hc
    set Vv := ∑ i, ((y (i, false) - y (i, true)) / 2 - c) ^ 2 with hV
    have h1 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ Vv := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA0 : A = 0 := by nlinarith
    have hV0 : Vv = 0 := by nlinarith
    have ha : ∀ i, (y (i, false) + y (i, true)) / 2 = 0 :=
      sq_sum_zero (fun i => (y (i, false) + y (i, true)) / 2) hA0
    have hd : ∀ i, (y (i, false) - y (i, true)) / 2 = c := fun i => by
      have := sq_sum_zero (fun i => (y (i, false) - y (i, true)) / 2 - c) hV0 i
      linarith
    obtain ⟨-, hAB, -, -⟩ := decomp hm0 y hy
    simp only at hAB
    rw [← hA, hA0] at hAB
    simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hAB
    have hc2 : c ^ 2 = r ^ 2 := by
      rw [hr2]; field_simp; linarith
    have yf : ∀ i, y (i, false) = c := fun i => by linarith [ha i, hd i]
    have yt : ∀ i, y (i, true) = -c := fun i => by linarith [ha i, hd i]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hc2 with h | h
    · left; funext u; obtain ⟨i, s⟩ := u
      cases s
      · rw [yf, zf, h]
      · rw [yt, zt, h]
    · right; funext u; obtain ⟨i, s⟩ := u
      cases s
      · simp only [Pi.neg_apply]; rw [yf, zf, h]
      · simp only [Pi.neg_apply]; rw [yt, zt, h]

noncomputable def zL : V 2 → ℝ := fun u => if u.1 = 0 then 1 / 2 else -1 / 2

lemma localMin : MinWith (weights 2) 8 0 := by
  have z0 : ∀ s, zL (0, s) = 1 / 2 := fun s => by simp [zL]
  have z1 : ∀ s, zL (1, s) = -1 / 2 := fun s => by simp [zL]
  have hz : unit zL := by
    rw [unit_iff]; simp only [Fin.sum_univ_two, z0, z1]; norm_num
  have key : ∀ y, unit y →
      quad (weights 2) y = 8 + 4 * ∑ i, ((y (i, false) - y (i, true)) / 2) ^ 2
        + 16 * ∑ i, ((y (i, false) - y (i, true)) / 2 -
            (∑ j, (y (j, false) - y (j, true)) / 2) / 2) ^ 2 := by
    intro y hy
    obtain ⟨hq, -, -, -⟩ := decomp (by norm_num : 0 < 2) y hy
    simp only at hq
    rw [hq]; push_cast; ring
  have hq8 : quad (weights 2) zL = 8 := by
    rw [key _ hz]; simp only [Fin.sum_univ_two, z0, z1]; norm_num
  refine ⟨zL, ⟨hz, fun y hy => ?_⟩, hq8, ?_, ?_⟩
  · rw [hq8, key y hy]
    have h1 : 0 ≤ ∑ i, ((y (i, false) - y (i, true)) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, ((y (i, false) - y (i, true)) / 2 -
            (∑ j, (y (j, false) - y (j, true)) / 2) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · rw [err_eq]; simp only [Fin.sum_univ_two, z0, z1]; norm_num
  · rintro y ⟨hy, hmin⟩
    have hle := hmin _ hz
    rw [hq8, key y hy] at hle
    have h1 : 0 ≤ ∑ i, ((y (i, false) - y (i, true)) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i, ((y (i, false) - y (i, true)) / 2 -
            (∑ j, (y (j, false) - y (j, true)) / 2) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB : ∑ i, ((y (i, false) - y (i, true)) / 2) ^ 2 = 0 := by linarith
    have hd := sq_sum_zero (fun i => (y (i, false) - y (i, true)) / 2) hB
    have hd0 := hd 0
    have hd1 := hd 1
    rw [unit_iff] at hy
    obtain ⟨hs, hn⟩ := hy
    simp only [Fin.sum_univ_two] at hs hn
    have e1 : y (1, false) = - y (0, false) := by linarith
    have e2 : y (0, true) = y (0, false) := by linarith
    have e3 : y (1, true) = - y (0, false) := by linarith
    rw [e1, e2, e3] at hn
    have hsq : y (0, false) ^ 2 = (1 / 2) ^ 2 := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · left; funext u; obtain ⟨i, s⟩ := u
      fin_cases i <;> cases s <;> simp [zL] <;> linarith
    · right; funext u; obtain ⟨i, s⟩ := u
      fin_cases i <;> cases s <;> simp [zL] <;> linarith

lemma err_le {m : ℕ} (x : V m → ℝ) (hx : unit x) : err x ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [err]
  · obtain ⟨-, hAB, -, he⟩ := decomp h x hx
    simp only at hAB he
    rw [he]
    have : 0 ≤ ∑ i, ((x (i, false) + x (i, true)) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

theorem main_stmt : ∀ m : ℕ, 3 ≤ m →
    (∀ u v : V m, 0 ≤ weights m u v ∧ weights m u v = weights m v u) ∧
    (∀ i j : Fin m, i ≠ j → MinWith (pairW i j) 8 0) ∧
    MinWith (weights m) 10 1 ∧
    (∀ x : V m → ℝ, unit x → err x ≤ 1) := by
  intro m hm
  refine ⟨weights_ok m, fun i j h => ?_, globalMin hm, err_le⟩
  rw [pairW_eq i j h]; exact localMin

end OMA.P_mo_133561_c2

theorem OMA.solution : type_of% @OMA.S_mo_133561_c2.main :=
  OMA.P_mo_133561_c2.main_stmt
