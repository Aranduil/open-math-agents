import OMAStatements.S_oeis_a228213

namespace OMA.S_oeis_a228213

open Finset



/-- Values as integers. -/
def v {n : ℕ} (x : Fin (n + 2) → Fin 4) (i : ℕ) : ℤ := if h : i < n + 2 then ((x ⟨i, h⟩ : ℕ) : ℤ) else 0

lemma v_bounds {n : ℕ} (x : Fin (n + 2) → Fin 4) (i : ℕ) : 0 ≤ v x i ∧ v x i ≤ 3 := by
  unfold v
  split_ifs
  · have := (x ⟨i, by omega⟩).isLt
    constructor <;> omega
  · omega

/-- Equal second differences force a linear difference. -/
lemma linear_of_d2 {n : ℕ} (x y : Fin (n + 2) → Fin 4) (h : d2 n x = d2 n y) :
    ∀ i, i < n + 2 → v y i - v x i = (v y 0 - v x 0) + i * ((v y 1 - v x 1) - (v y 0 - v x 0)) := by
  have step : ∀ i, i < n → (v y (i + 2) - v x (i + 2)) - 2 * (v y (i + 1) - v x (i + 1)) +
      (v y i - v x i) = 0 := by
    intro i hi
    have := congrFun h ⟨i, hi⟩
    simp only [d2] at this
    unfold v
    rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega), dif_pos (by omega),
      dif_pos (by omega), dif_pos (by omega)]
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    match i, ih, hi with
    | 0, _, _ => ring
    | 1, _, _ => ring
    | j + 2, ih, hi =>
      have h1 := ih (j + 1) (by omega) (by omega)
      have h0 := ih j (by omega) (by omega)
      have hs := step j (by omega)
      push_cast at h1 h0 ⊢
      linear_combination hs + 2 * h1 - h0

lemma ext_of_v {n : ℕ} (x y : Fin (n + 2) → Fin 4) (h : ∀ i, i < n + 2 → v x i = v y i) : x = y := by
  funext i
  have := h i.1 i.2
  unfold v at this
  rw [dif_pos i.2, dif_pos i.2] at this
  exact Fin.ext (by exact_mod_cast this)

/-- Arrays with some entry 0. -/
def Z (n : ℕ) : Finset (Fin (n + 2) → Fin 4) := Finset.univ.filter (fun x => ∃ k, x k = 0)

/-- Shift an array down by its minimum. -/
def shift {n : ℕ} (x : Fin (n + 2) → Fin 4) : Fin (n + 2) → Fin 4 :=
  fun i => ⟨(x i : ℕ) - (Finset.univ.image (fun j => (x j : ℕ))).min' (by simp), by omega⟩

lemma shift_mem {n : ℕ} (x : Fin (n + 2) → Fin 4) : shift x ∈ Z n := by
  simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (fun j => (x j : ℕ))) (by simp))
  refine ⟨k, Fin.ext ?_⟩
  simp only [shift, Fin.val_zero]
  omega

lemma d2_shift {n : ℕ} (x : Fin (n + 2) → Fin 4) : d2 n (shift x) = d2 n x := by
  funext i
  simp only [d2, shift]
  have hle : ∀ j, (Finset.univ.image (fun j => (x j : ℕ))).min' (by simp) ≤ (x j : ℕ) :=
    fun j => Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have h1 := hle ⟨i.1 + 2, by omega⟩
  have h2 := hle ⟨i.1 + 1, by omega⟩
  have h3 := hle ⟨i.1, by omega⟩
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
  ring

lemma card_Z (n : ℕ) : (Z n).card = 4 ^ (n + 2) - 3 ^ (n + 2) := by
  have hcompl : (Finset.univ.filter (fun x : Fin (n + 2) → Fin 4 => ¬ ∃ k, x k = 0)).card =
      3 ^ (n + 2) := by
    have : (Finset.univ.filter (fun x : Fin (n + 2) → Fin 4 => ¬ ∃ k, x k = 0)) =
        Fintype.piFinset (fun _ => (Finset.univ.filter (fun c : Fin 4 => c ≠ 0))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, not_exists]
    rw [this, Fintype.card_piFinset]
    simp [Finset.prod_const]
    rfl
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n + 2) → Fin 4))) (fun x => ∃ k, x k = 0)
  rw [hcompl, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at htot
  unfold Z
  omega

/-- x has a slope-one partner with a zero entry: some a with x + a + i in 0..3 having a 0. -/
def partner (n : ℕ) (x : Fin (n + 2) → Fin 4) : Prop :=
  ∃ a : Fin 7, (∀ i : Fin (n + 2), 0 ≤ ((x i : ℕ) : ℤ) + ((a : ℕ) - 3 : ℤ) + (i : ℕ) ∧
    ((x i : ℕ) : ℤ) + ((a : ℕ) - 3 : ℤ) + (i : ℕ) ≤ 3) ∧
    ∃ k : Fin (n + 2), ((x k : ℕ) : ℤ) + ((a : ℕ) - 3 : ℤ) + (k : ℕ) = 0

instance (n : ℕ) : DecidablePred (partner n) := fun x => by unfold partner; infer_instance

/-- Canonical arrays: a zero entry and no slope-one partner. -/
def canon (n : ℕ) (x : Fin (n + 2) → Fin 4) : Prop := (∃ k, x k = 0) ∧ ¬ partner n x

instance (n : ℕ) : DecidablePred (canon n) := fun x => by unfold canon; infer_instance

lemma v_fin {n : ℕ} (x : Fin (n + 2) → Fin 4) (i : Fin (n + 2)) : v x i.1 = ((x i : ℕ) : ℤ) := by
  unfold v; rw [dif_pos i.2]

/-- Adding a linear function a + i. -/
def addLin {n : ℕ} (x : Fin (n + 2) → Fin 4) (a : ℤ)
    (h : ∀ i : Fin (n + 2), 0 ≤ ((x i : ℕ) : ℤ) + a + (i : ℕ) ∧ ((x i : ℕ) : ℤ) + a + (i : ℕ) ≤ 3) :
    Fin (n + 2) → Fin 4 :=
  fun i => ⟨(((x i : ℕ) : ℤ) + a + (i : ℕ)).toNat, by have := h i; omega⟩

lemma addLin_val {n : ℕ} (x : Fin (n + 2) → Fin 4) (a : ℤ) (h) (i : Fin (n + 2)) :
    (((addLin x a h i : Fin 4) : ℕ) : ℤ) = ((x i : ℕ) : ℤ) + a + (i : ℕ) := by
  simp only [addLin]
  have := h i
  omega

lemma d2_addLin {n : ℕ} (x : Fin (n + 2) → Fin 4) (a : ℤ) (h) : d2 n (addLin x a h) = d2 n x := by
  funext i
  simp only [d2]
  rw [addLin_val, addLin_val, addLin_val]
  push_cast
  ring

lemma slope_small {n : ℕ} (hn : 3 ≤ n) (x y : Fin (n + 2) → Fin 4) (h : d2 n x = d2 n y) :
    let b := (v y 1 - v x 1) - (v y 0 - v x 0); b = -1 ∨ b = 0 ∨ b = 1 := by
  intro b
  have e := linear_of_d2 x y h 4 (by omega)
  have := v_bounds x 4
  have := v_bounds y 4
  have := v_bounds x 0
  have := v_bounds y 0
  norm_num at e
  unfold b;omega

lemma canon_inj (n : ℕ) (hn : 3 ≤ n) :
    Set.InjOn (d2 n) (Finset.univ.filter (canon n) : Set (Fin (n + 2) → Fin 4)) := by
  intro x hx y hy h
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, canon] at hx hy
  obtain ⟨⟨kx, hkx⟩, hpx⟩ := hx
  obtain ⟨⟨ky, hky⟩, hpy⟩ := hy
  have hl := linear_of_d2 x y h
  have hs := slope_small hn x y h
  set c := v y 0 - v x 0 with hc
  set b := (v y 1 - v x 1) - (v y 0 - v x 0) with hb
  have cb : -3 ≤ c ∧ c ≤ 3 := by
    have := v_bounds x 0; have := v_bounds y 0; constructor <;> linarith
  have hvx : v x kx.1 = 0 := by rw [v_fin, hkx]; rfl
  have hvy : v y ky.1 = 0 := by rw [v_fin, hky]; rfl
  rcases hs with hb1 | hb0 | hb1
  · -- slope -1: y has a partner
    exfalso
    apply hpy
    have hcn : 0 ≤ 3 - c ∧ 3 - c < 7 := by constructor <;> linarith
    refine ⟨⟨(3 - c).toNat, by omega⟩, fun i => ?_, kx, ?_⟩
    · have e := hl i.1 i.2
      rw [v_fin, v_fin, hb1] at e
      have := (x i).isLt
      have := (y i).isLt
      simp only
      constructor <;> push_cast at e ⊢ <;> omega
    · have e := hl kx.1 kx.2
      rw [hb1, hvx] at e
      have := v_fin y kx
      simp only
      push_cast at e ⊢
      omega
  · -- slope 0: equal
    apply ext_of_v
    intro i hi
    have e := hl i hi
    rw [hb0, mul_zero, add_zero] at e
    have ex := hl kx.1 kx.2
    have ey := hl ky.1 ky.2
    rw [hb0, mul_zero, add_zero, hvx] at ex
    rw [hb0, mul_zero, add_zero, hvy] at ey
    have := v_bounds y kx.1
    have := v_bounds x ky.1
    have hc0 : c = 0 := by linarith
    linarith
  · -- slope 1: x has a partner
    exfalso
    apply hpx
    have hcn : 0 ≤ c + 3 ∧ c + 3 < 7 := by constructor <;> linarith
    refine ⟨⟨(c + 3).toNat, by omega⟩, fun i => ?_, ky, ?_⟩
    · have e := hl i.1 i.2
      rw [v_fin, v_fin, hb1] at e
      have := (y i).isLt
      have := (x i).isLt
      simp only
      constructor <;> push_cast at e ⊢ <;> omega
    · have e := hl ky.1 ky.2
      rw [hb1, hvy] at e
      have := v_fin x ky
      simp only
      push_cast at e ⊢
      omega

lemma canon_surj (n : ℕ) (hn : 3 ≤ n) :
    Finset.univ.image (d2 n) = (Finset.univ.filter (canon n)).image (d2 n) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    have hz := shift_mem x
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_cases hp : partner n (shift x)
    · obtain ⟨a, hrange, k, hk⟩ := hp
      refine ⟨addLin (shift x) (((a : ℕ) : ℤ) - 3) hrange, ⟨⟨k, Fin.ext ?_⟩, ?_⟩,
        by rw [d2_addLin, d2_shift]⟩
      · have := addLin_val (shift x) (((a : ℕ) : ℤ) - 3) hrange k
        rw [hk] at this
        simp only [Fin.val_zero]
        omega
      · rintro ⟨a', hrange', k', hk'⟩
        have e0 := hrange' ⟨0, by omega⟩
        have e1 := hrange' ⟨n + 1, by omega⟩
        rw [addLin_val] at e0 e1
        have := (shift x ⟨0, by omega⟩).isLt
        have := (shift x ⟨n + 1, by omega⟩).isLt
        have := a.isLt
        have := a'.isLt
        simp only at e0 e1
        push_cast at e0 e1
        omega
    · exact ⟨shift x, ⟨hz, hp⟩, d2_shift x⟩
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩

lemma a_eq_canon (n : ℕ) (hn : 3 ≤ n) : a n = (Finset.univ.filter (canon n)).card := by
  unfold a
  rw [canon_surj n hn, Finset.card_image_of_injOn (canon_inj n hn)]

theorem a_one : a 1 = 13 := by decide +kernel

theorem a_two : a 2 = 103 := by decide +kernel

-- A partner of slope one forces the last entry to be small and
-- the first entry to be large. For long arrays this is impossible.
lemma ends {n} (x : Fin (n+2) → Fin 4) (h : partner n x) :
    n ≤ (x 0).val + 2 ∧ n + (x (Fin.last (n+1))).val ≤ 5 := by
  obtain ⟨a,h,_⟩ := h
  have := (h 0).1
  have := (h (Fin.last (n+1))).2
  simp only [Fin.val_zero,Fin.val_last] at *
  omega

theorem closed_form (n : ℕ) (hn : 5 < n) : a n = 4 ^ (2 + n) - 3 ^ (2 + n) := by
  rw [a_eq_canon n (by omega),Nat.add_comm 2 n,← card_Z]
  exact congrArg Finset.card (filter_congr fun x _ =>
    and_iff_left fun h => by have := ends x h;omega)

def loss (n : ℕ) (r s : Fin 4) :=
  if n ≤ r.val+2 ∧ n+s.val ≤ 5 then
    ∑ z : Fin n → Fin 4,
      let x : Fin (n+2) → Fin 4 := Fin.cons r (Fin.snoc z s)
      if (∃ k,x k = 0) ∧ partner n x then 1 else 0
  else 0

lemma adjust (n : ℕ) (hn : 3 ≤ n) : a n = 4^(n+2)-3^(n+2)-∑ r, ∑ s, loss n r s := by
  have h := card_filter_add_card_filter_not (s := Z n) (partner n)
  have e : ((Z n).filter (partner n)).card = ∑ r, ∑ s, loss n r s := by
    rw [Z,filter_filter,card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [← (Fin.snocEquiv _).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    unfold loss
    split
    · rfl
    · rename_i hn
      refine sum_eq_zero fun z _ => if_neg fun h => hn ?_
      simpa [Fin.consEquiv,Fin.snocEquiv] using ends _ h.2
  rw [e,card_Z,Z,filter_filter] at h
  rw [a_eq_canon n hn,← h,Nat.add_sub_cancel_left]
  rfl

set_option maxHeartbeats 3000000 in
lemma small : a 3 = 625 ∧ a 4 = 3151 ∧ a 5 = 14053 := by
  refine ⟨?_,?_,?_⟩ <;> rw [adjust _ (by omega)] <;> decide +kernel

open PowerSeries

lemma a_cast (n : ℕ) (hn : 5 < n) : (a n : ℚ) = 4 ^ (n + 2) - 3 ^ (n + 2) := by
  rw [closed_form n hn, Nat.add_comm 2 n, Nat.cast_sub (Nat.pow_le_pow_left (by norm_num) _)]
  push_cast; ring

set_option maxHeartbeats 1200000 in
lemma mul_den : A * den = num := by
  obtain ⟨v3,v4,v5⟩ := small
  unfold A den num
  have v1 := a_one
  have v2 := a_two
  have v := a_cast
  generalize a = f at *
  ring_nf
  ext (_|_|_|_|_|_|_|_|m) <;>
    simp only [map_add,map_sub,map_neg,← map_ofNat C,coeff_C_mul,coeff_mul_C,coeff_X,coeff_mul_X_pow',coeff_X_pow,coeff_mk] <;>
    simp [v1,v2,v3,v4,v5,Nat.add_assoc] <;>
    try norm_num
  all_goals simp (disch := omega) only [v] <;> ring

/-- Barker's two conjectures. -/
theorem conjecture : A = num * den⁻¹ ∧ ∀ n : ℕ, 5 < n → a n = 4 ^ (2 + n) - 3 ^ (2 + n) := by
  refine ⟨?_, closed_form⟩
  have h : constantCoeff den ≠ 0 := by simp [den]
  rw [← mul_den, mul_assoc, PowerSeries.mul_inv_cancel _ h, mul_one]

end OMA.S_oeis_a228213

theorem OMA.solution : type_of% @OMA.S_oeis_a228213.main :=
  OMA.S_oeis_a228213.conjecture
