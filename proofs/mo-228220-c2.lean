import OMAStatements.S_mo_228220_c2

namespace OMA.P_mo_228220_c2

open OMA.S_mo_228220_c2

/-! ### Self-contained MacMahon boxed plane partition theorem (reused from our mo-418008-c2) -/

private def macMahon (r s t : ℕ) : ℚ :=
  ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range s, ∏ k ∈ Finset.range t,
    ((i : ℚ) + j + k + 2) / ((i : ℚ) + j + k + 1)

private lemma macMahon_pos (r s t : ℕ) : 0 < macMahon r s t := by
  unfold macMahon
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => ?_
  positivity

private lemma macMahon_ne_zero (r s t : ℕ) : macMahon r s t ≠ 0 :=
  ne_of_gt (macMahon_pos r s t)

private lemma macMahon_zero_r (s t : ℕ) : macMahon 0 s t = 1 := by simp [macMahon]
private lemma macMahon_zero_s (r t : ℕ) : macMahon r 0 t = 1 := by simp [macMahon]
private lemma macMahon_zero_t (r s : ℕ) : macMahon r s 0 = 1 := by simp [macMahon]

private lemma prod_telescope (a : ℚ) (ha : 0 < a) (n : ℕ) :
    (∏ k ∈ Finset.range n, (a + k + 1) / (a + k)) = (a + n) / a := by
  induction n with
  | zero => simp [ne_of_gt ha]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : a ≠ 0 := ne_of_gt ha
    have h2 : a + n ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma macMahon_t_prod (r s t : ℕ) :
    macMahon r s t =
      ∏ i ∈ Finset.range r, ∏ j ∈ Finset.range s,
        ((i : ℚ) + j + t + 1) / ((i : ℚ) + j + 1) := by
  unfold macMahon
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have h := prod_telescope ((i : ℚ) + j + 1) (by positivity) t
  convert h using 2 <;> ring

private lemma macMahon_one_s (r t : ℕ) :
    macMahon r 1 t = (((r + t).choose r : ℕ) : ℚ) := by
  rw [macMahon_t_prod]
  simp only [Finset.range_one, Finset.prod_singleton, Nat.cast_zero, add_zero]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    have hch : (r + 1 + t).choose (r + 1) * (r + 1) = (r + t).choose r * (r + t + 1) := by
      have h2 := Nat.add_one_mul_choose_eq (r + t) r
      have h3 : r + 1 + t = r + t + 1 := by omega
      rw [h3]
      linarith [h2]
    have hchq : (((r + 1 + t).choose (r + 1) : ℕ) : ℚ) * ((r : ℚ) + 1) =
        (((r + t).choose r : ℕ) : ℚ) * ((r : ℚ) + t + 1) := by
      exact_mod_cast hch
    have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    linarith

private lemma macMahon_s_succ (r s t : ℕ) :
    macMahon r (s + 1) t =
      macMahon r s t * ∏ i ∈ Finset.range r, ((i : ℚ) + s + t + 1) / ((i : ℚ) + s + 1) := by
  rw [macMahon_t_prod, macMahon_t_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_range_succ]

private lemma macMahon_r_succ (r s t : ℕ) :
    macMahon (r + 1) s t =
      macMahon r s t * ∏ j ∈ Finset.range s, ((r : ℚ) + j + t + 1) / ((r : ℚ) + j + 1) := by
  rw [macMahon_t_prod, macMahon_t_prod, Finset.prod_range_succ]

private lemma macMahon_t_succ (r s t : ℕ) :
    macMahon r s (t + 1) =
      macMahon r s t * ∏ j ∈ Finset.range s, ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1) := by
  rw [macMahon_t_prod, macMahon_t_prod]
  have h1 : ∀ i ∈ Finset.range r,
      (∏ j ∈ Finset.range s, ((i : ℚ) + j + (t + 1 : ℕ) + 1) / ((i : ℚ) + j + 1)) =
      (∏ j ∈ Finset.range s, ((i : ℚ) + j + t + 1) / ((i : ℚ) + j + 1)) *
      (∏ j ∈ Finset.range s, ((i : ℚ) + j + t + 2) / ((i : ℚ) + j + t + 1)) := by
    intro i _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have ha : (i : ℚ) + j + 1 ≠ 0 := by positivity
    have hb : (i : ℚ) + j + t + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := prod_telescope ((j : ℚ) + t + 1) (by positivity) r
  convert h using 2 <;> ring

private lemma macMahon_desnanot (r s t : ℕ) :
    macMahon (r + 1) (s + 2) (t + 1) * macMahon (r + 1) s (t + 1) =
      macMahon (r + 1) (s + 1) (t + 1) ^ 2 -
        macMahon (r + 2) (s + 1) t * macMahon r (s + 1) (t + 2) := by
  have hratio1 : macMahon (r + 1) (s + 2) (t + 1) * macMahon (r + 1) s (t + 1) =
      macMahon (r + 1) (s + 1) (t + 1) ^ 2 *
        ((((s : ℚ) + 1) * ((r : ℚ) + s + t + 3)) /
          (((r : ℚ) + s + 2) * ((s : ℚ) + t + 2))) := by
    rw [macMahon_s_succ (r + 1) (s + 1) (t + 1), macMahon_s_succ (r + 1) s (t + 1)]
    have hp : (∏ i ∈ Finset.range (r + 1),
          ((i : ℚ) + (s + 1 : ℕ) + (t + 1 : ℕ) + 1) / ((i : ℚ) + (s + 1 : ℕ) + 1)) =
        (∏ i ∈ Finset.range (r + 1),
          ((i : ℚ) + s + (t + 1 : ℕ) + 1) / ((i : ℚ) + s + 1)) *
        ((((s : ℚ) + 1) * ((r : ℚ) + s + t + 3)) /
          (((r : ℚ) + s + 2) * ((s : ℚ) + t + 2))) := by
      have hdiv : ∀ i ∈ Finset.range (r + 1),
          (((i : ℚ) + (s + 1 : ℕ) + (t + 1 : ℕ) + 1) / ((i : ℚ) + (s + 1 : ℕ) + 1)) =
          (((i : ℚ) + s + (t + 1 : ℕ) + 1) / ((i : ℚ) + s + 1)) *
            (((i : ℚ) + s + t + 3) / ((i : ℚ) + s + t + 2)) /
            (((i : ℚ) + s + 2) / ((i : ℚ) + s + 1)) := by
        intro i _
        have h1 : (i : ℚ) + s + 1 ≠ 0 := by positivity
        have h2 : (i : ℚ) + s + 2 ≠ 0 := by positivity
        have h3 : (i : ℚ) + s + t + 2 ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [Finset.prod_congr rfl hdiv, Finset.prod_div_distrib, Finset.prod_mul_distrib]
      have ht1 := prod_telescope ((s : ℚ) + t + 2) (by positivity) (r + 1)
      have ht2 := prod_telescope ((s : ℚ) + 1) (by positivity) (r + 1)
      have ht1' : (∏ i ∈ Finset.range (r + 1), ((i : ℚ) + s + t + 3) / ((i : ℚ) + s + t + 2)) =
          ((r : ℚ) + s + t + 3) / ((s : ℚ) + t + 2) := by
        convert ht1 using 2 <;> push_cast <;> ring
      have ht2' : (∏ i ∈ Finset.range (r + 1), ((i : ℚ) + s + 2) / ((i : ℚ) + s + 1)) =
          ((r : ℚ) + s + 2) / ((s : ℚ) + 1) := by
        convert ht2 using 2 <;> push_cast <;> ring
      rw [ht1', ht2']
      have ha : (s : ℚ) + 1 ≠ 0 := by positivity
      have hb : (r : ℚ) + s + 2 ≠ 0 := by positivity
      have hc : (s : ℚ) + t + 2 ≠ 0 := by positivity
      field_simp
    rw [hp]; ring
  have hratio2 : macMahon (r + 2) (s + 1) t * macMahon r (s + 1) (t + 2) =
      macMahon (r + 1) (s + 1) (t + 1) ^ 2 *
        ((((r : ℚ) + 1) * ((t : ℚ) + 1)) /
          (((r : ℚ) + s + 2) * ((s : ℚ) + t + 2))) := by
    have hA : macMahon (r + 2) (s + 1) t * ∏ j ∈ Finset.range (s + 1),
          ((r + 1 : ℕ) + j + t + 1 : ℚ) / ((j : ℚ) + t + 1) =
        macMahon (r + 1) (s + 1) (t + 1) * ∏ j ∈ Finset.range (s + 1),
          (((r + 1 : ℕ) : ℚ) + j + t + 1) / (((r + 1 : ℕ) : ℚ) + j + 1) := by
      have h1 := macMahon_r_succ (r + 1) (s + 1) t
      have h2 := macMahon_t_succ (r + 1) (s + 1) t
      rw [h1, h2]; ring
    have hB : macMahon r (s + 1) (t + 2) * ∏ j ∈ Finset.range (s + 1),
          ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((r : ℚ) + j + 1) =
        macMahon (r + 1) (s + 1) (t + 1) * ∏ j ∈ Finset.range (s + 1),
          ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1) := by
      have h1 := macMahon_r_succ r (s + 1) (t + 1)
      have h2 := macMahon_t_succ r (s + 1) (t + 1)
      rw [h1, h2]; ring
    have hpA : (∏ j ∈ Finset.range (s + 1), ((r + 1 : ℕ) + j + t + 1 : ℚ) / ((j : ℚ) + t + 1)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun j _ => by positivity)
    have hpB : (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((r : ℚ) + j + 1)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun j _ => by positivity)
    have hprod := congrArg₂ (· * ·) hA hB
    have hsimp :
        (∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / (((r + 1 : ℕ) : ℚ) + j + 1)) *
        (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1)) =
        ((∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) *
         (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((r : ℚ) + j + 1))) *
        ((((r : ℚ) + 1) * ((t : ℚ) + 1)) /
          (((r : ℚ) + s + 2) * ((s : ℚ) + t + 2))) := by
      have ht_r := prod_telescope ((r : ℚ) + 1) (by positivity) (s + 1)
      have ht_t := prod_telescope ((t : ℚ) + 1) (by positivity) (s + 1)
      have hr_inv :
          (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + 1) / (((r + 1 : ℕ) : ℚ) + j + 1)) =
          ((r : ℚ) + 1) / ((r : ℚ) + s + 2) := by
        have : (∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + 1) / ((r : ℚ) + j + 1)) =
            ((r : ℚ) + s + 2) / ((r : ℚ) + 1) := by
          convert ht_r using 2 <;> push_cast <;> ring
        have hpos : ((r : ℚ) + s + 2) / ((r : ℚ) + 1) ≠ 0 := by positivity
        rw [← inv_div ((r : ℚ) + s + 2), ← this, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ => by simp [inv_div]
      have ht_inv :
          (∏ j ∈ Finset.range (s + 1), ((j : ℚ) + t + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1)) =
          ((t : ℚ) + 1) / ((s : ℚ) + t + 2) := by
        have : (∏ j ∈ Finset.range (s + 1), ((j : ℚ) + (t + 1 : ℕ) + 1) / ((j : ℚ) + t + 1)) =
            ((s : ℚ) + t + 2) / ((t : ℚ) + 1) := by
          convert ht_t using 2 <;> push_cast <;> ring
        rw [← inv_div ((s : ℚ) + t + 2), ← this, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ => by simp [inv_div]
      have hstep :
          (∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / (((r + 1 : ℕ) : ℚ) + j + 1)) *
          (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1)) =
          ((∏ j ∈ Finset.range (s + 1), ((r + 1 : ℕ) + j + t + 1 : ℚ) / ((j : ℚ) + t + 1)) *
           (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((r : ℚ) + j + 1))) *
          ((∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + 1) / (((r + 1 : ℕ) : ℚ) + j + 1)) *
           (∏ j ∈ Finset.range (s + 1), ((j : ℚ) + t + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1))) := by
        simp only [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (r : ℚ) + j + 1 ≠ 0 := by positivity
        have h2 : (r : ℚ) + j + 2 ≠ 0 := by positivity
        have h3 : (j : ℚ) + t + 1 ≠ 0 := by positivity
        have h4 : (j : ℚ) + t + 2 ≠ 0 := by positivity
        push_cast; field_simp
      rw [hstep, hr_inv, ht_inv]
      simp only [mul_assoc]; congr 1; rw [div_mul_div_comm]
    have hmul_ne :
        (∏ j ∈ Finset.range (s + 1), ((r + 1 : ℕ) + j + t + 1 : ℚ) / ((j : ℚ) + t + 1)) *
        (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((r : ℚ) + j + 1)) ≠ 0 :=
      mul_ne_zero hpA hpB
    apply mul_right_cancel₀ hmul_ne
    calc macMahon (r + 2) (s + 1) t * macMahon r (s + 1) (t + 2) * _
        = (macMahon (r + 2) (s + 1) t * ∏ j ∈ Finset.range (s + 1), ((r + 1 : ℕ) + j + t + 1 : ℚ) / ((j : ℚ) + t + 1)) *
          (macMahon r (s + 1) (t + 2) * ∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((r : ℚ) + j + 1)) := by ring
      _ = (macMahon (r + 1) (s + 1) (t + 1) * ∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / (((r + 1 : ℕ) : ℚ) + j + 1)) *
          (macMahon (r + 1) (s + 1) (t + 1) * ∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1)) := hprod
      _ = macMahon (r + 1) (s + 1) (t + 1) ^ 2 *
          ((∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / (((r + 1 : ℕ) : ℚ) + j + 1)) *
           (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + (t + 1 : ℕ) + 1) / ((j : ℚ) + (t + 1 : ℕ) + 1))) := by ring
      _ = _ := by rw [hsimp]; ring
  rw [hratio1, hratio2]
  have hd1 : (r : ℚ) + s + 2 ≠ 0 := by positivity
  have hd2 : (s : ℚ) + t + 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma macMahon_rec (r s t : ℕ) :
    ((r : ℚ) + s + t + 1) *
        (macMahon (r + 1) (s + 1) (t + 1) *
          macMahon (r + 1) s t * macMahon r (s + 1) t * macMahon r s (t + 1)) =
      ((r : ℚ) + s + t + 2) *
        (macMahon (r + 1) (s + 1) t * macMahon (r + 1) s (t + 1) *
          macMahon r (s + 1) (t + 1) * macMahon r s t) := by
  -- Expand the t+1 factors using macMahon_t_succ
  rw [macMahon_t_succ (r + 1) (s + 1) t,
      macMahon_t_succ (r + 1) s t,
      macMahon_t_succ r (s + 1) t,
      macMahon_t_succ r s t]
  have hratio_s :
      (∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) *
      (∏ j ∈ Finset.range s, ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) =
      (((r : ℚ) + s + t + 2) / ((r : ℚ) + s + t + 1)) *
      ((∏ j ∈ Finset.range s, (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) *
       (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1))) := by
    rw [Finset.prod_range_succ (fun j => (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) s,
        Finset.prod_range_succ (fun j => ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) s]
    have ha : (r : ℚ) + s + t + 1 ≠ 0 := by positivity
    have hb : (s : ℚ) + t + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hd : (r : ℚ) + s + t + 1 ≠ 0 := by positivity
  calc ((r : ℚ) + s + t + 1) *
        (macMahon (r + 1) (s + 1) t *
          (∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) *
          macMahon (r + 1) s t * macMahon r (s + 1) t *
          (macMahon r s t * ∏ j ∈ Finset.range s, ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)))
      = ((r : ℚ) + s + t + 1) *
          ((∏ j ∈ Finset.range (s + 1), (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) *
           (∏ j ∈ Finset.range s, ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1))) *
          (macMahon (r + 1) (s + 1) t * macMahon (r + 1) s t * macMahon r (s + 1) t * macMahon r s t) := by ring
    _ = ((r : ℚ) + s + t + 1) *
          ((((r : ℚ) + s + t + 2) / ((r : ℚ) + s + t + 1)) *
           ((∏ j ∈ Finset.range s, (((r + 1 : ℕ) : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)) *
            (∏ j ∈ Finset.range (s + 1), ((r : ℚ) + j + t + 1) / ((j : ℚ) + t + 1)))) *
          (macMahon (r + 1) (s + 1) t * macMahon (r + 1) s t * macMahon r (s + 1) t * macMahon r s t) := by
          rw [hratio_s]
    _ = _ := by field_simp

/-! ### Part 2: Desnanot-Jacobi identity -/

private def del0Last (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨fun i => ⟨i.1 + 1, by omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma det_mid_block {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (d0 d1 : R)
    (hc0 : ∀ i, M i 0 = if i = 0 then d0 else 0)
    (hcl : ∀ i, M i (Fin.last (n + 1)) = if i = Fin.last (n + 1) then d1 else 0) :
    M.det = d0 * d1 * (M.submatrix (del0Last n) (del0Last n)).det := by
  rw [Matrix.det_succ_column M 0]
  rw [Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, zero_add, pow_zero, one_mul, hc0 0, ↓reduceIte]
    have hM1 := M.submatrix (Fin.succAbove 0) (Fin.succAbove 0)
    rw [Matrix.det_succ_column (M.submatrix (Fin.succAbove 0) (Fin.succAbove 0)) (Fin.last n)]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_last, hcl (Fin.last (n + 1)),
        ↓reduceIte, Fin.val_last]
      have hsign : (-1 : R) ^ (n + n) = 1 := by
        rw [← two_mul, pow_mul]; simp
      rw [hsign, one_mul]
      have hsub : (M.submatrix Fin.succ Fin.succ).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove =
          M.submatrix (del0Last n) (del0Last n) := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, del0Last]
        rfl
      rw [hsub]; ring
    · intro i _ hi
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succ_last, hcl (Fin.succ i)]
      have hne : Fin.succ i ≠ Fin.last (n + 1) := by
        intro h
        exact hi (Fin.ext (by have := congrArg Fin.val h; simpa using this))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    simp [hc0 i, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma det_two_cols_id {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hmid : ∀ (k : Fin n) (i : Fin (n + 2)), B i (del0Last n k) = if i = del0Last n k then 1 else 0) :
    B.det = B 0 0 * B (Fin.last (n + 1)) (Fin.last (n + 1)) -
      B 0 (Fin.last (n + 1)) * B (Fin.last (n + 1)) 0 := by
  have haux : ∀ (m : ℕ) (C : Matrix (Fin (m + 2)) (Fin (m + 2)) R),
      (∀ (k : Fin m) (i : Fin (m + 2)), C i (del0Last m k) = if i = del0Last m k then 1 else 0) →
      C.det = C 0 0 * C (Fin.last (m + 1)) (Fin.last (m + 1)) -
        C 0 (Fin.last (m + 1)) * C (Fin.last (m + 1)) 0 := by
    intro m
    induction m with
    | zero =>
      intro C _
      rw [Matrix.det_fin_two]
      rfl
    | succ m ih =>
      intro C hC
      let k0 : Fin (m + 3) := del0Last (m + 1) 0
      rw [Matrix.det_succ_column C k0]
      rw [Finset.sum_eq_single k0]
      · rw [hC 0 k0, if_pos rfl, mul_one]
        have hsign : (-1 : R) ^ (k0.1 + k0.1) = 1 := by rw [← two_mul, pow_mul]; simp
        rw [hsign, one_mul]
        have hC' : ∀ (k : Fin m) (i : Fin (m + 2)),
            (C.submatrix k0.succAbove k0.succAbove) i (del0Last m k) =
              if i = del0Last m k then 1 else 0 := by
          intro k i
          simp only [Matrix.submatrix_apply]
          have hcol : k0.succAbove (del0Last m k) = del0Last (m + 1) k.succ := by
            ext
            simp only [k0, del0Last, Fin.succAbove, Fin.val_succ, Fin.lt_def, Fin.val_castSucc]
            change (if (k.1 + 1 : ℕ) < 1 then k.1 + 1 else k.1 + 1 + 1) = k.1 + 2
            simp
          rw [hcol, hC k.succ]
          have : (k0.succAbove i = del0Last (m + 1) k.succ) ↔ (i = del0Last m k) := by
            rw [← hcol]
            exact k0.succAbove_right_injective.eq_iff
          simp [this]
        rw [ih _ hC']
        have hs0 : k0.succAbove 0 = 0 := by
          apply Fin.ext
          change (if (0 : Fin (m + 2)).castSucc < k0 then (0 : Fin (m + 2)).castSucc else (0 : Fin (m + 2)).succ).1 = 0
          rw [if_pos (by change (0 : ℕ) < 1; omega)]; rfl
        have hsl : k0.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) := by
          apply Fin.ext
          change (if (Fin.last (m + 1)).castSucc < k0 then (Fin.last (m + 1)).castSucc else (Fin.last (m + 1)).succ).1 = m + 2
          rw [if_neg (by change ¬ (m + 1 < 1); omega)]; rfl
        simp only [Matrix.submatrix_apply, hs0, hsl]
      · intro i _ hi
        rw [hC 0 i, if_neg hi, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact haux n B hmid

private lemma adjugate_eq_cofactor {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin (m + 1)) :
    A.adjugate i j = (-1 : R) ^ (j.1 + i.1) * (A.submatrix j.succAbove i.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row (A.updateRow j (Pi.single i 1)) j]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    congr 2
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.updateRow_ne (Fin.succAbove_ne j a)]
  · intro b _ hb
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma desnanot_jacobi_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (hdet : A.det ≠ 0) :
    A.det * (A.submatrix (del0Last n) (del0Last n)).det =
      (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det *
        (A.submatrix (Fin.succAbove (Fin.last (n + 1))) (Fin.succAbove (Fin.last (n + 1)))).det -
      (A.submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last (n + 1)))).det *
        (A.submatrix (Fin.succAbove (Fin.last (n + 1))) (Fin.succAbove 0)).det := by
  let L : Fin (n + 2) := Fin.last (n + 1)
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) R := fun i j =>
    if j = 0 then A.adjugate i 0
    else if j = L then A.adjugate i L
    else if i = j then 1 else 0
  have hBmid : ∀ (k : Fin n) (i : Fin (n + 2)), B i (del0Last n k) = if i = del0Last n k then 1 else 0 := by
    intro k i
    have hne0 : del0Last n k ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; change k.1 + 1 = 0 at hv; omega
    have hneL : del0Last n k ≠ L := by
      intro h; have hv := congrArg Fin.val h; change k.1 + 1 = n + 1 at hv; omega
    dsimp only [B]; rw [if_neg hne0, if_neg hneL]
  have hBdet : B.det = A.adjugate 0 0 * A.adjugate L L - A.adjugate 0 L * A.adjugate L 0 := by
    rw [det_two_cols_id B hBmid]
    have h0L : (0 : Fin (n + 2)) ≠ L := by
      intro h; have hv := congrArg Fin.val h; change 0 = n + 1 at hv; omega
    dsimp only [B]; simp [h0L, h0L.symm, L]
  have hmul : A * A.adjugate = A.det • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :=
    Matrix.mul_adjugate A
  have hAB0 : ∀ i, (A * B) i 0 = if i = 0 then A.det else 0 := by
    intro i
    have h := congrFun (congrFun hmul i) 0
    have heq : (A * B) i 0 = (A * A.adjugate) i 0 := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [B]; rw [if_pos rfl]
    rw [heq, h]; simp [Matrix.smul_apply, Matrix.one_apply]
  have hABL : ∀ i, (A * B) i L = if i = L then A.det else 0 := by
    intro i
    have h0L : L ≠ (0 : Fin (n + 2)) := by
      intro h; have hv := congrArg Fin.val h; dsimp [L] at hv; omega
    have h := congrFun (congrFun hmul i) L
    have heq : (A * B) i L = (A * A.adjugate) i L := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [B]; rw [if_neg h0L, if_pos rfl]
    rw [heq, h]; simp [Matrix.smul_apply, Matrix.one_apply]
  have hABsub : (A * B).submatrix (del0Last n) (del0Last n) =
      A.submatrix (del0Last n) (del0Last n) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, hBmid j]
    simp
  have hABdet : (A * B).det = A.det * A.det * (A.submatrix (del0Last n) (del0Last n)).det := by
    rw [det_mid_block (A * B) A.det A.det hAB0 hABL, hABsub]
  rw [Matrix.det_mul, hBdet] at hABdet
  have hcancel : A.det * (A.submatrix (del0Last n) (del0Last n)).det =
      A.adjugate 0 0 * A.adjugate L L - A.adjugate 0 L * A.adjugate L 0 := by
    apply mul_left_cancel₀ hdet
    calc A.det * (A.det * (A.submatrix (del0Last n) (del0Last n)).det)
        = A.det * A.det * (A.submatrix (del0Last n) (del0Last n)).det := by ring
      _ = A.det * (A.adjugate 0 0 * A.adjugate L L - A.adjugate 0 L * A.adjugate L 0) := hABdet.symm
  rw [hcancel]
  rw [adjugate_eq_cofactor A 0 0, adjugate_eq_cofactor A L L,
      adjugate_eq_cofactor A 0 L, adjugate_eq_cofactor A L 0]
  have hs00 : (-1 : R) ^ ((0 : Fin (n + 2)).1 + (0 : Fin (n + 2)).1) = 1 := by simp
  have hsLL : (-1 : R) ^ (L.1 + L.1) = 1 := by rw [← two_mul, pow_mul]; simp
  have hs0L : (-1 : R) ^ (L.1 + (0 : Fin (n + 2)).1) * (-1 : R) ^ ((0 : Fin (n + 2)).1 + L.1) = 1 := by
    rw [← pow_add, Fin.val_zero, add_zero, zero_add, ← two_mul, pow_mul]; simp
  rw [hs00, hsLL, one_mul, one_mul]
  calc (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det *
        (A.submatrix (Fin.succAbove L) (Fin.succAbove L)).det -
      (-1 : R) ^ (L.1 + (0 : Fin (n + 2)).1) *
        (A.submatrix (Fin.succAbove L) (Fin.succAbove 0)).det *
      ((-1 : R) ^ ((0 : Fin (n + 2)).1 + L.1) *
        (A.submatrix (Fin.succAbove 0) (Fin.succAbove L)).det)
      = (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det *
          (A.submatrix (Fin.succAbove L) (Fin.succAbove L)).det -
        ((-1 : R) ^ (L.1 + (0 : Fin (n + 2)).1) * (-1 : R) ^ ((0 : Fin (n + 2)).1 + L.1)) *
          ((A.submatrix (Fin.succAbove 0) (Fin.succAbove L)).det *
           (A.submatrix (Fin.succAbove L) (Fin.succAbove 0)).det) := by ring
    _ = _ := by rw [hs0L, one_mul]

private lemma desnanot_jacobi {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ) :
    A.det * (A.submatrix (del0Last n) (del0Last n)).det =
      (A.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det *
        (A.submatrix (Fin.succAbove (Fin.last (n + 1))) (Fin.succAbove (Fin.last (n + 1)))).det -
      (A.submatrix (Fin.succAbove 0) (Fin.succAbove (Fin.last (n + 1)))).det *
        (A.submatrix (Fin.succAbove (Fin.last (n + 1))) (Fin.succAbove 0)).det := by
  let P : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial ℚ) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) (Polynomial ℚ))
  have hPdet_ne : P.det ≠ 0 := by
    intro hzero
    have hcoeff : P.det.coeff (n + 2) = 1 := by
      rw [Matrix.det_apply, Polynomial.finset_sum_coeff]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (n + 2)))]
      · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul]
        have hmon : (∏ i : Fin (n + 2), P i i).Monic ∧ (∏ i : Fin (n + 2), P i i).natDegree = n + 2 := by
          have heach : ∀ i : Fin (n + 2), (P i i).Monic ∧ (P i i).natDegree = 1 := by
            intro i
            have : P i i = Polynomial.X + Polynomial.C (A i i) := by
              simp [P, add_comm]
            rw [this]
            exact ⟨Polynomial.monic_X_add_C _, Polynomial.natDegree_X_add_C _⟩
          refine ⟨Polynomial.monic_prod_of_monic _ _ (fun i _ => (heach i).1), ?_⟩
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (heach i).1)]
          simp [fun i => (heach i).2]
        have hlc := hmon.1.leadingCoeff
        rwa [Polynomial.leadingCoeff, hmon.2] at hlc
      · intro σ _ hσ
        have hdeg_le : ∀ i : Fin (n + 2), (P (σ i) i).natDegree ≤ if σ i = i then 1 else 0 := by
          intro i
          by_cases h : σ i = i
          · rw [if_pos h, h]
            have : P i i = Polynomial.X + Polynomial.C (A i i) := by simp [P, add_comm]
            rw [this, Polynomial.natDegree_X_add_C]
          · rw [if_neg h]
            have : P (σ i) i = Polynomial.C (A (σ i) i) := by simp [P, h]
            rw [this, Polynomial.natDegree_C]
        have hlt : (∑ i : Fin (n + 2), if σ i = i then (1 : ℕ) else 0) < n + 2 := by
          have hex : ∃ i : Fin (n + 2), σ i ≠ i := by
            by_contra hall; push Not at hall
            exact hσ (Equiv.ext hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have hle : ∀ i ∈ Finset.univ, (if σ i = i then (1 : ℕ) else 0) ≤ 1 := fun i _ => by split_ifs <;> omega
          have := Finset.sum_lt_sum hle ⟨i₀, Finset.mem_univ _, by simp [hi₀]⟩
          simpa using this
        have hprod_deg : (∏ i : Fin (n + 2), P (σ i) i).natDegree ≤
            ∑ i : Fin (n + 2), (P (σ i) i).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have htot : (∏ i : Fin (n + 2), P (σ i) i).natDegree < n + 2 :=
          lt_of_le_of_lt (le_trans hprod_deg (Finset.sum_le_sum fun i _ => hdeg_le i)) hlt
        rw [show (Equiv.Perm.sign σ • ∏ i : Fin (n + 2), P (σ i) i) =
            ((Equiv.Perm.sign σ : ℤ) : Polynomial ℚ) * ∏ i : Fin (n + 2), P (σ i) i by
              simp [Units.smul_def, zsmul_eq_mul]]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · simp [hs, Polynomial.coeff_eq_zero_of_natDegree_lt htot]
        · simp [hs, Polynomial.coeff_eq_zero_of_natDegree_lt htot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hzero] at hcoeff
    simp at hcoeff
  have hdj := desnanot_jacobi_of_det_ne_zero P hPdet_ne
  let ev := Polynomial.evalRingHom (0 : ℚ)
  have hmap : ev.mapMatrix P = A := by
    ext i j
    by_cases h : i = j <;> simp [ev, P, Matrix.one_apply, h]
  have hsub_map : ∀ {k : ℕ} (f g : Fin k → Fin (n + 2)),
      ev (P.submatrix f g).det = (A.submatrix f g).det := by
    intro k f g
    rw [RingHom.map_det]
    congr 1; ext i j
    simpa [RingHom.mapMatrix_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hmap (f i)) (g j)
  have h := congrArg ev hdj
  simp only [map_mul, map_sub] at h
  rw [RingHom.map_det, hmap, hsub_map, hsub_map, hsub_map, hsub_map, hsub_map] at h
  exact h

/-! ### Part 3: Binomial matrix determinant equals MacMahon's formula -/

private def binomMat (r s t : ℕ) : Matrix (Fin s) (Fin s) ℚ :=
  fun j k => if k.1 ≤ r + j.1 then (((r + t).choose (r + j.1 - k.1) : ℕ) : ℚ) else 0

private lemma det_binomMat_zero_r (s t : ℕ) : (binomMat 0 s t).det = 1 := by
  have htri : (binomMat 0 s t).BlockTriangular (OrderDual.toDual) := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    simp [binomMat, show ¬ j.1 ≤ i.1 by omega]
  rw [Matrix.det_of_lowerTriangular _ htri]
  simp [binomMat]

private lemma det_binomMat_zero_t (r s : ℕ) : (binomMat r s 0).det = 1 := by
  have htri : (binomMat r s 0).BlockTriangular id := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    simp only [binomMat, add_zero]
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · rfl
  rw [Matrix.det_of_upperTriangular htri]
  simp [binomMat]

private lemma det_binomMat_eq_macMahon (r s t : ℕ) :
    (binomMat r s t).det = macMahon r s t := by
  induction s using Nat.strong_induction_on generalizing r t with
  | h s ih =>
    match s with
    | 0 => simp [macMahon_zero_s]
    | 1 =>
      rw [Matrix.det_fin_one, macMahon_one_s]
      simp [binomMat]
    | s' + 2 =>
      cases r with
      | zero => rw [det_binomMat_zero_r, macMahon_zero_r]
      | succ r' =>
        cases t with
        | zero => rw [det_binomMat_zero_t, macMahon_zero_t]
        | succ t' =>
          have hdj := desnanot_jacobi (binomMat (r' + 1) (s' + 2) (t' + 1))
          have hsub_mid : (binomMat (r' + 1) (s' + 2) (t' + 1)).submatrix (del0Last s') (del0Last s') =
              binomMat (r' + 1) s' (t' + 1) := by
            ext i j; simp only [Matrix.submatrix_apply, binomMat, del0Last]
            change (if j.1 + 1 ≤ r' + 1 + (i.1 + 1) then (((r' + 1 + (t' + 1)).choose (r' + 1 + (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ) else 0) = _
            have hiff : (j.1 + 1 ≤ r' + 1 + (i.1 + 1)) ↔ (j.1 ≤ r' + 1 + i.1) := by omega
            simp only [hiff]
            split_ifs
            · exact congrArg Nat.cast (congrArg _ (by omega))
            · rfl
          have hsub_00 : (binomMat (r' + 1) (s' + 2) (t' + 1)).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
              binomMat (r' + 1) (s' + 1) (t' + 1) := by
            ext i j; simp only [Matrix.submatrix_apply, binomMat, Fin.succAbove_zero, Fin.val_succ]
            have hiff : (j.1 + 1 ≤ r' + 1 + (i.1 + 1)) ↔ (j.1 ≤ r' + 1 + i.1) := by omega
            simp only [hiff]
            split_ifs
            · exact congrArg Nat.cast (congrArg _ (by omega))
            · rfl
          have hsub_LL : (binomMat (r' + 1) (s' + 2) (t' + 1)).submatrix
              (Fin.succAbove (Fin.last (s' + 1))) (Fin.succAbove (Fin.last (s' + 1))) =
              binomMat (r' + 1) (s' + 1) (t' + 1) := by
            ext i j; simp [binomMat, Fin.succAbove_last]
          have hsub_0L : (binomMat (r' + 1) (s' + 2) (t' + 1)).submatrix
              (Fin.succAbove 0) (Fin.succAbove (Fin.last (s' + 1))) =
              binomMat (r' + 2) (s' + 1) t' := by
            ext i j
            simp only [Matrix.submatrix_apply, binomMat, Fin.succAbove_zero, Fin.succAbove_last,
              Fin.val_succ, Fin.val_castSucc]
            have h1 : r' + 1 + (i.1 + 1) = r' + 2 + i.1 := by omega
            have h2 : r' + 1 + (t' + 1) = r' + 2 + t' := by omega
            rw [h1, h2]
          have hsub_L0 : (binomMat (r' + 1) (s' + 2) (t' + 1)).submatrix
              (Fin.succAbove (Fin.last (s' + 1))) (Fin.succAbove 0) =
              binomMat r' (s' + 1) (t' + 2) := by
            ext i j
            simp only [Matrix.submatrix_apply, binomMat, Fin.succAbove_zero, Fin.succAbove_last,
              Fin.val_succ, Fin.val_castSucc]
            have hsum : r' + 1 + (t' + 1) = r' + (t' + 2) := by omega
            rw [hsum]
            by_cases h1 : j.1 + 1 ≤ r' + 1 + i.1
            · have h2 : j.1 ≤ r' + i.1 := by omega
              simp only [if_pos h1, if_pos h2]
              congr 2; omega
            · have h2 : ¬ j.1 ≤ r' + i.1 := by omega
              simp [h1, h2]
          rw [hsub_mid, hsub_00, hsub_LL, hsub_0L, hsub_L0] at hdj
          rw [ih s' (by omega), ih (s' + 1) (by omega), ih (s' + 1) (by omega), ih (s' + 1) (by omega)] at hdj
          rw [← sq] at hdj
          have hmac := macMahon_desnanot r' s' t'
          apply mul_right_cancel₀ (macMahon_ne_zero (r' + 1) s' (t' + 1))
          rw [hdj, hmac]

/-! ### Part 4: Lindstrom-Gessel-Viennot involution -/

private def eastCount (n : ℕ) (S : Finset (Fin n)) (m : ℕ) : ℕ :=
  (S.filter (fun i => i.1 < m)).card

private lemma eastCount_zero (n : ℕ) (S : Finset (Fin n)) : eastCount n S 0 = 0 := by
  simp [eastCount]

private lemma eastCount_full (n : ℕ) (S : Finset (Fin n)) : eastCount n S n = S.card := by
  unfold eastCount
  congr 1
  ext i
  simp [i.2]

private lemma eastCount_succ (n : ℕ) (S : Finset (Fin n)) (m : ℕ) (hm : m < n) :
    eastCount n S (m + 1) = eastCount n S m + if ⟨m, hm⟩ ∈ S then 1 else 0 := by
  unfold eastCount
  by_cases hmem : ⟨m, hm⟩ ∈ S
  · rw [if_pos hmem]
    have heq : S.filter (fun i => i.1 < m + 1) = insert ⟨m, hm⟩ (S.filter (fun i => i.1 < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hi, hlt⟩
        by_cases h : i.1 = m
        · left; exact Fin.ext h
        · right; exact ⟨hi, by omega⟩
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨hmem, Nat.lt_succ_self m⟩
        · exact ⟨hi, by omega⟩
    rw [heq, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hmem, add_zero]
    congr 1; ext i
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨hi, hlt⟩
      refine ⟨hi, ?_⟩
      by_contra hge
      have : i = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      exact hmem (this ▸ hi)
    · intro ⟨hi, hlt⟩; exact ⟨hi, by omega⟩

private lemma eastCount_mono (n : ℕ) (S : Finset (Fin n)) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    eastCount n S m₁ ≤ eastCount n S m₂ :=
  Finset.card_le_card fun _ hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, lt_of_lt_of_le hi.2 h⟩

private def xPos (j : ℕ) {n : ℕ} (S : Finset (Fin n)) (m : ℕ) : ℤ :=
  -(j : ℤ) + (eastCount n S m : ℤ)

private def swapSuffix {n : ℕ} (m : ℕ) (S₁ S₂ : Finset (Fin n)) : Finset (Fin n) :=
  S₁.filter (fun i => i.1 < m) ∪ S₂.filter (fun i => m ≤ i.1)

private lemma eastCount_swapSuffix_le {n : ℕ} (m : ℕ) (S₁ S₂ : Finset (Fin n))
    {k : ℕ} (hk : k ≤ m) :
    eastCount n (swapSuffix m S₁ S₂) k = eastCount n S₁ k := by
  unfold eastCount swapSuffix
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, hlt1⟩ | ⟨_, hge⟩, hlt2⟩
    · exact ⟨h1, hlt2⟩
    · omega
  · intro ⟨h1, hlt⟩
    exact ⟨Or.inl ⟨h1, lt_of_lt_of_le hlt hk⟩, hlt⟩

private lemma swapSuffix_card {n : ℕ} (m : ℕ) (S₁ S₂ : Finset (Fin n)) :
    (swapSuffix m S₁ S₂).card = eastCount n S₁ m + (S₂.card - eastCount n S₂ m) := by
  unfold swapSuffix eastCount
  rw [Finset.card_union_of_disjoint]
  · congr 1
    have hpart := Finset.card_filter_add_card_filter_not (s := S₂) (p := fun i : Fin n => i.1 < m)
    have hneg : S₂.filter (fun i : Fin n => ¬ i.1 < m) = S₂.filter (fun i : Fin n => m ≤ i.1) := by
      congr 1; ext i; simp [not_lt]
    rw [hneg] at hpart
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

private lemma swapSuffix_invol_left {n : ℕ} (m : ℕ) (S₁ S₂ : Finset (Fin n)) :
    swapSuffix m (swapSuffix m S₁ S₂) (swapSuffix m S₂ S₁) = S₁ := by
  ext i
  simp only [swapSuffix, Finset.mem_union, Finset.mem_filter]
  by_cases h : i.1 < m
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

private abbrev PathSet (r t j k : ℕ) :=
  {S : Finset (Fin (r + t)) // k ≤ r + j ∧ S.card = r + j - k}

private lemma card_pathSet (r t j k : ℕ) :
    (Fintype.card (PathSet r t j k) : ℚ) =
      if k ≤ r + j then (((r + t).choose (r + j - k) : ℕ) : ℚ) else 0 := by
  by_cases h : k ≤ r + j
  · rw [if_pos h]
    have heq : PathSet r t j k ≃ {S : Finset (Fin (r + t)) // S.card = r + j - k} :=
      ⟨fun x => ⟨x.1, x.2.2⟩, fun x => ⟨x.1, h, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr heq]
    have hpc : Fintype.card {S : Finset (Fin (r + t)) // S.card = r + j - k} =
        ((Finset.univ : Finset (Fin (r + t))).powersetCard (r + j - k)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩,
        fun x => ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [hpc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    have : IsEmpty (PathSet r t j k) := ⟨fun x => h x.2.1⟩
    simp

private abbrev Config (r s t : ℕ) :=
  Σ σ : Equiv.Perm (Fin s), ∀ j : Fin s, PathSet r t j.1 (σ j).1

private lemma config_ext {r s t : ℕ} {c₁ c₂ : Config r s t}
    (h₁ : c₁.1 = c₂.1) (h₂ : ∀ j : Fin s, (c₁.2 j).1 = (c₂.2 j).1) : c₁ = c₂ := by
  obtain ⟨σ₁, P₁⟩ := c₁
  obtain ⟨σ₂, P₂⟩ := c₂
  dsimp only at h₁ h₂
  subst h₁
  congr 1
  funext j
  exact Subtype.ext (h₂ j)

private def isInter {r s t : ℕ} (c : Config r s t) : Prop :=
  ∃ m : ℕ, m ≤ r + t ∧ ∃ j₁ j₂ : Fin s, j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m

private instance instDecidableIsInter {r s t : ℕ} (c : Config r s t) : Decidable (isInter c) := by
  unfold isInter; infer_instance

private instance instDecidablePredNonInter {r s t : ℕ} :
    DecidablePred (fun P : ∀ j : Fin s, PathSet r t j.1 j.1 => ¬ isInter ⟨1, P⟩) := fun P =>
  inferInstance

private lemma strictMono_perm_eq_one {s : ℕ} (σ : Equiv.Perm (Fin s))
    (hsm : ∀ a b : Fin s, a < b → σ a < σ b) : σ = 1 := by
  have hge : ∀ (f : Fin s → Fin s), (∀ a b, a < b → f a < f b) → ∀ i : Fin s, i.1 ≤ (f i).1 := by
    intro f hf ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 : (f ⟨i, by omega⟩).1 < (f ⟨i + 1, hi⟩).1 := hf ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.lt_def])
      have h2 : i ≤ (f ⟨i, by omega⟩).1 := ih (by omega)
      dsimp only; omega
  have hsymm : ∀ a b : Fin s, a < b → σ.symm a < σ.symm b := by
    intro a b hab
    by_contra hge'; push Not at hge'
    rcases eq_or_lt_of_le hge' with heq | hlt
    · exact ne_of_lt hab (by rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, heq])
    · have := hsm _ _ hlt
      simp at this
      exact not_lt.mpr (le_of_lt hab) this
  ext i
  exact le_antisymm (by have := hge σ.symm hsymm (σ i); simpa using this) (hge σ hsm i)

private lemma xPos_strict_of_nonInter {r s t : ℕ} (c : Config r s t) (hni : ¬ isInter c)
    {j₁ j₂ : Fin s} (hjl : j₁ < j₂) :
    ∀ m ≤ r + t, xPos j₂.1 (c.2 j₂).1 m < xPos j₁.1 (c.2 j₁).1 m := by
  intro m hm
  induction m with
  | zero =>
    simp only [xPos, eastCount_zero, Nat.cast_zero, add_zero]
    have : j₁.1 < j₂.1 := hjl
    omega
  | succ m ih =>
    have hprev := ih (by omega)
    have hne : xPos j₁.1 (c.2 j₁).1 (m + 1) ≠ xPos j₂.1 (c.2 j₂).1 (m + 1) := fun heq =>
      hni ⟨m + 1, hm, j₁, j₂, hjl, heq⟩
    have hm_lt : m < r + t := by omega
    unfold xPos at hprev hne ⊢
    rw [eastCount_succ _ _ m hm_lt, eastCount_succ _ _ m hm_lt] at hne ⊢
    split_ifs at hne ⊢ <;> omega

private lemma det_binomMat_eq_card_nonInter (r s t : ℕ) :
    (binomMat r s t).det =
      ((Fintype.card {P : ∀ j : Fin s, PathSet r t j.1 j.1 // ¬ isInter ⟨1, P⟩} : ℕ) : ℚ) := by
  have hdet : (binomMat r s t).det =
      ∑ c : Config r s t, ((Equiv.Perm.sign c.1 : ℤ) : ℚ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, binomMat]
    have hcard : (Fintype.card (∀ j : Fin s, PathSet r t j.1 (σ j).1) : ℚ) =
        ∏ j : Fin s, if (σ j).1 ≤ r + j.1 then (((r + t).choose (r + j.1 - (σ j).1) : ℕ) : ℚ) else 0 := by
      rw [Fintype.card_pi, Nat.cast_prod]
      exact Finset.prod_congr rfl fun j _ => card_pathSet r t j.1 (σ j).1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, hcard]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Config r s t => isInter c)]
  have hinter_zero : ∑ c ∈ Finset.univ.filter (fun c : Config r s t => isInter c),
      ((Equiv.Perm.sign c.1 : ℤ) : ℚ) = 0 := by
    let getTrip (c : Config r s t) (h : isInter c) : ℕ × Fin s × Fin s :=
      let m := Nat.find h
      let hm := Nat.find_spec h
      let S1 : Finset (Fin s) := Finset.univ.filter fun j₁ =>
        ∃ j₂ : Fin s, j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m
      let hS1 : S1.Nonempty := by
        obtain ⟨_, j₁, j₂, hlt, heq⟩ := hm
        exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₂, hlt, heq⟩⟩
      let j₁ := S1.min' hS1
      let S2 : Finset (Fin s) := Finset.univ.filter fun j₂ =>
        j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m
      let hS2 : S2.Nonempty := by
        have := (Finset.mem_filter.mp (Finset.min'_mem S1 hS1)).2
        obtain ⟨j₂, hlt, heq⟩ := this
        exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
      (m, j₁, S2.min' hS2)
    have htrip_spec : ∀ (c : Config r s t) (h : isInter c),
        let (m, j₁, j₂) := getTrip c h
        m ≤ r + t ∧ j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m ∧
        (∀ m' < m, ∀ a b : Fin s, a < b → xPos a.1 (c.2 a).1 m' ≠ xPos b.1 (c.2 b).1 m') := by
      intro c h
      dsimp only [getTrip]
      have hm := Nat.find_spec h
      have hmin : ∀ m' < Nat.find h, ¬ (m' ≤ r + t ∧ ∃ j₁ j₂ : Fin s, j₁ < j₂ ∧
          xPos j₁.1 (c.2 j₁).1 m' = xPos j₂.1 (c.2 j₂).1 m') := fun m' hlt => Nat.find_min h hlt
      let S1 : Finset (Fin s) := Finset.univ.filter fun j₁ =>
        ∃ j₂ : Fin s, j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 (Nat.find h) = xPos j₂.1 (c.2 j₂).1 (Nat.find h)
      have hS1 : S1.Nonempty := by
        obtain ⟨_, j₁, j₂, hlt, heq⟩ := hm
        exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j₂, hlt, heq⟩⟩
      let j₁ := S1.min' hS1
      let S2 : Finset (Fin s) := Finset.univ.filter fun j₂ =>
        j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 (Nat.find h) = xPos j₂.1 (c.2 j₂).1 (Nat.find h)
      have hS2 : S2.Nonempty := by
        obtain ⟨j₂, hlt, heq⟩ := (Finset.mem_filter.mp (Finset.min'_mem S1 hS1)).2
        exact ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, heq⟩⟩
      have h2 := (Finset.mem_filter.mp (Finset.min'_mem S2 hS2)).2
      exact ⟨hm.1, h2.1, h2.2, fun m' hlt a b hab heq =>
        hmin m' hlt ⟨le_trans (le_of_lt hlt) hm.1, a, b, hab, heq⟩⟩
    let flip (c : Config r s t) (h : isInter c) : Config r s t :=
      let m := (getTrip c h).1
      let j₁ := (getTrip c h).2.1
      let j₂ := (getTrip c h).2.2
      have hsp : m ≤ r + t ∧ j₁ < j₂ ∧ xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m ∧
          (∀ m' < m, ∀ a b : Fin s, a < b → xPos a.1 (c.2 a).1 m' ≠ xPos b.1 (c.2 b).1 m') :=
        htrip_spec c h
      let σ' := c.1 * Equiv.swap j₁ j₂
      ⟨σ', fun j =>
        if hj1 : j = j₁ then
          ⟨swapSuffix m (c.2 j₁).1 (c.2 j₂).1, by
            have hx : (eastCount (r + t) (c.2 j₁).1 m : ℤ) - (eastCount (r + t) (c.2 j₂).1 m : ℤ) =
                (j₁.1 : ℤ) - (j₂.1 : ℤ) := by
              have hxe : xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m := hsp.2.2.1
              unfold xPos at hxe; omega
            have hc1 : (c.2 j₁).1.card = r + j₁.1 - (c.1 j₁).1 := (c.2 j₁).2.2
            have hc2 : (c.2 j₂).1.card = r + j₂.1 - (c.1 j₂).1 := (c.2 j₂).2.2
            have hm_le : m ≤ r + t := hsp.1
            have hle2 : eastCount (r + t) (c.2 j₂).1 m ≤ (c.2 j₂).1.card := by
              rw [← eastCount_full]; exact eastCount_mono _ _ hm_le
            have hk2 := (c.2 j₂).2.1
            have hcard := swapSuffix_card m (c.2 j₁).1 (c.2 j₂).1
            have hσ : σ' j₁ = c.1 j₂ := by simp [σ']
            rw [hj1, hσ]
            constructor <;> omega⟩
        else if hj2 : j = j₂ then
          ⟨swapSuffix m (c.2 j₂).1 (c.2 j₁).1, by
            have hx : (eastCount (r + t) (c.2 j₂).1 m : ℤ) - (eastCount (r + t) (c.2 j₁).1 m : ℤ) =
                (j₂.1 : ℤ) - (j₁.1 : ℤ) := by
              have hxe : xPos j₁.1 (c.2 j₁).1 m = xPos j₂.1 (c.2 j₂).1 m := hsp.2.2.1
              unfold xPos at hxe; omega
            have hc1 : (c.2 j₁).1.card = r + j₁.1 - (c.1 j₁).1 := (c.2 j₁).2.2
            have hc2 : (c.2 j₂).1.card = r + j₂.1 - (c.1 j₂).1 := (c.2 j₂).2.2
            have hm_le : m ≤ r + t := hsp.1
            have hle1 : eastCount (r + t) (c.2 j₁).1 m ≤ (c.2 j₁).1.card := by
              rw [← eastCount_full]; exact eastCount_mono _ _ hm_le
            have hk1 := (c.2 j₁).2.1
            have hcard := swapSuffix_card m (c.2 j₂).1 (c.2 j₁).1
            have hσ : σ' j₂ = c.1 j₁ := by simp [σ']
            rw [hj2, hσ]
            constructor <;> omega⟩
        else
          ⟨(c.2 j).1, by
            have hσ : σ' j = c.1 j := by simp [σ', Equiv.swap_apply_of_ne_of_ne hj1 hj2]
            rw [hσ]; exact (c.2 j).2⟩⟩
    have hflip_xPos : ∀ (c : Config r s t) (h : isInter c) (j : Fin s) (m' : ℕ),
        m' ≤ (getTrip c h).1 →
        xPos j.1 ((flip c h).2 j).1 m' = xPos j.1 (c.2 j).1 m' := by
      intro c h j m' hm'
      dsimp only [flip, xPos]
      split_ifs with h1 h2
      · subst h1; simp [eastCount_swapSuffix_le _ _ _ hm']
      · subst h2; simp [eastCount_swapSuffix_le _ _ _ hm']
      · rfl
    have hflip_inter : ∀ (c : Config r s t) (h : isInter c), isInter (flip c h) := by
      intro c h
      have hsp : (getTrip c h).1 ≤ r + t ∧ (getTrip c h).2.1 < (getTrip c h).2.2 ∧
          xPos (getTrip c h).2.1.1 (c.2 (getTrip c h).2.1).1 (getTrip c h).1 =
            xPos (getTrip c h).2.2.1 (c.2 (getTrip c h).2.2).1 (getTrip c h).1 ∧
          (∀ m' < (getTrip c h).1, ∀ a b : Fin s, a < b → xPos a.1 (c.2 a).1 m' ≠ xPos b.1 (c.2 b).1 m') :=
        htrip_spec c h
      refine ⟨(getTrip c h).1, hsp.1, (getTrip c h).2.1, (getTrip c h).2.2, hsp.2.1, ?_⟩
      rw [hflip_xPos c h _ _ le_rfl, hflip_xPos c h _ _ le_rfl]
      exact hsp.2.2.1
    have hflip_trip : ∀ (c : Config r s t) (h : isInter c),
        getTrip (flip c h) (hflip_inter c h) = getTrip c h := by
      intro c h
      have hsp : (getTrip c h).1 ≤ r + t ∧ (getTrip c h).2.1 < (getTrip c h).2.2 ∧
          xPos (getTrip c h).2.1.1 (c.2 (getTrip c h).2.1).1 (getTrip c h).1 =
            xPos (getTrip c h).2.2.1 (c.2 (getTrip c h).2.2).1 (getTrip c h).1 ∧
          (∀ m' < (getTrip c h).1, ∀ a b : Fin s, a < b → xPos a.1 (c.2 a).1 m' ≠ xPos b.1 (c.2 b).1 m') :=
        htrip_spec c h
      have hfind_eq : Nat.find (hflip_inter c h) = (getTrip c h).1 := by
        apply le_antisymm
        · exact Nat.find_min' _ ⟨hsp.1, (getTrip c h).2.1, (getTrip c h).2.2, hsp.2.1, by
            rw [hflip_xPos c h _ _ le_rfl, hflip_xPos c h _ _ le_rfl]; exact hsp.2.2.1⟩
        · by_contra hlt; push Not at hlt
          obtain ⟨_, a, b, hab, heq⟩ := Nat.find_spec (hflip_inter c h)
          rw [hflip_xPos c h a _ (le_of_lt hlt), hflip_xPos c h b _ (le_of_lt hlt)] at heq
          exact hsp.2.2.2 _ hlt a b hab heq
      have hfx : ∀ j' : Fin s, xPos j'.1 ((flip c h).2 j').1 (Nat.find h) = xPos j'.1 (c.2 j').1 (Nat.find h) :=
        fun j' => hflip_xPos c h j' (getTrip c h).1 le_rfl
      have hfind_c : (getTrip c h).1 = Nat.find h := rfl
      have hmin_gen : ∀ (m₁ m₂ : ℕ) (f₁ f₂ : Fin s → Finset (Fin (r + t)))
          (hf : ∀ j', xPos j'.1 (f₁ j') m₁ = xPos j'.1 (f₂ j') m₂)
          (hn₁ : (Finset.univ.filter fun j₁ : Fin s => ∃ j₂, j₁ < j₂ ∧ xPos j₁.1 (f₁ j₁) m₁ = xPos j₂.1 (f₁ j₂) m₁).Nonempty)
          (hn₂ : (Finset.univ.filter fun j₁ : Fin s => ∃ j₂, j₁ < j₂ ∧ xPos j₁.1 (f₂ j₁) m₂ = xPos j₂.1 (f₂ j₂) m₂).Nonempty),
          (Finset.univ.filter fun j₁ : Fin s => ∃ j₂, j₁ < j₂ ∧ xPos j₁.1 (f₁ j₁) m₁ = xPos j₂.1 (f₁ j₂) m₁).min' hn₁ =
          (Finset.univ.filter fun j₁ : Fin s => ∃ j₂, j₁ < j₂ ∧ xPos j₁.1 (f₂ j₁) m₂ = xPos j₂.1 (f₂ j₂) m₂).min' hn₂ := by
        intro m₁ m₂ f₁ f₂ hf hn₁ hn₂
        have hs : (Finset.univ.filter fun j₁ : Fin s => ∃ j₂, j₁ < j₂ ∧ xPos j₁.1 (f₁ j₁) m₁ = xPos j₂.1 (f₁ j₂) m₁) =
            (Finset.univ.filter fun j₁ : Fin s => ∃ j₂, j₁ < j₂ ∧ xPos j₁.1 (f₂ j₁) m₂ = xPos j₂.1 (f₂ j₂) m₂) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf]
        exact le_antisymm (Finset.min'_le _ _ ((Finset.ext_iff.mp hs _).mpr (Finset.min'_mem _ _))) (Finset.min'_le _ _ ((Finset.ext_iff.mp hs _).mp (Finset.min'_mem _ _)))
      dsimp only [getTrip]
      refine Prod.ext (hfind_eq.trans hfind_c) ?_
      have h1 : ∀ (a b : Fin s), a = b →
          ∀ (p₁ : (Finset.univ.filter fun j₂ : Fin s => a < j₂ ∧ xPos a.1 ((flip c h).2 a).1 (Nat.find (hflip_inter c h)) = xPos j₂.1 ((flip c h).2 j₂).1 (Nat.find (hflip_inter c h))).Nonempty)
            (p₂ : (Finset.univ.filter fun j₂ : Fin s => b < j₂ ∧ xPos b.1 (c.2 b).1 (Nat.find h) = xPos j₂.1 (c.2 j₂).1 (Nat.find h)).Nonempty),
          (a, (Finset.univ.filter fun j₂ : Fin s => a < j₂ ∧ xPos a.1 ((flip c h).2 a).1 (Nat.find (hflip_inter c h)) = xPos j₂.1 ((flip c h).2 j₂).1 (Nat.find (hflip_inter c h))).min' p₁) =
          (b, (Finset.univ.filter fun j₂ : Fin s => b < j₂ ∧ xPos b.1 (c.2 b).1 (Nat.find h) = xPos j₂.1 (c.2 j₂).1 (Nat.find h)).min' p₂) := by
        intro a b hab p₁ p₂
        subst hab
        have hs : (Finset.univ.filter fun j₂ : Fin s => a < j₂ ∧ xPos a.1 ((flip c h).2 a).1 (Nat.find (hflip_inter c h)) = xPos j₂.1 ((flip c h).2 j₂).1 (Nat.find (hflip_inter c h))) =
            (Finset.univ.filter fun j₂ : Fin s => a < j₂ ∧ xPos a.1 (c.2 a).1 (Nat.find h) = xPos j₂.1 (c.2 j₂).1 (Nat.find h)) := by
          ext j₂; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfind_eq, hfind_c, hfx]
        have hme : ∀ {A B : Finset (Fin s)}, A = B → ∀ (ha : A.Nonempty) (hb : B.Nonempty), A.min' ha = B.min' hb := by
          intro A B heq ha hb; subst heq; rfl
        exact Prod.ext rfl (hme hs p₁ p₂)
      exact h1 _ _ (hmin_gen _ _ _ _ (fun j' => by rw [hfind_eq, hfind_c, hfx]) _ _) _ _
    refine Finset.sum_involution (fun c hc => flip c (Finset.mem_filter.mp hc).2) ?_ ?_ ?_ ?_
    · intro c hc
      have h := (Finset.mem_filter.mp hc).2
      have hsp := htrip_spec c h
      dsimp only [flip]
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (ne_of_lt hsp.2.1)]
      simp
    · intro c hc _
      have h := (Finset.mem_filter.mp hc).2
      have hsp := htrip_spec c h
      intro heq
      have h1 : (flip c h).1 = c.1 := congrArg Sigma.fst heq
      dsimp only [flip] at h1
      have hsw : Equiv.swap (getTrip c h).2.1 (getTrip c h).2.2 = 1 := by
        have := congrArg (c.1⁻¹ * ·) h1
        simpa [mul_assoc] using this
      have := Equiv.Perm.ext_iff.mp hsw (getTrip c h).2.1
      simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at this
      exact (ne_of_lt hsp.2.1) this.symm
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip_inter c (Finset.mem_filter.mp hc).2⟩
    · intro c hc
      have h := (Finset.mem_filter.mp hc).2
      have ht := hflip_trip c h
      have hsp := htrip_spec c h
      have hfst : (flip (flip c h) (hflip_inter c h)).1 = c.1 := by
        change (flip c h).1 * Equiv.swap (getTrip (flip c h) (hflip_inter c h)).2.1 (getTrip (flip c h) (hflip_inter c h)).2.2 = c.1
        rw [ht]
        change c.1 * Equiv.swap (getTrip c h).2.1 (getTrip c h).2.2 * Equiv.swap (getTrip c h).2.1 (getTrip c h).2.2 = c.1
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      refine config_ext hfst fun j => ?_
      have hne12 : (getTrip c h).2.1 ≠ (getTrip c h).2.2 := ne_of_lt hsp.2.1
      set m0 := (getTrip c h).1
      set j1 := (getTrip c h).2.1
      set j2 := (getTrip c h).2.2
      have hm_eq : (getTrip (flip c h) (hflip_inter c h)).1 = m0 := congrArg Prod.fst ht
      have hj1_eq : (getTrip (flip c h) (hflip_inter c h)).2.1 = j1 := congrArg (fun x => x.2.1) ht
      have hj2_eq : (getTrip (flip c h) (hflip_inter c h)).2.2 = j2 := congrArg (fun x => x.2.2) ht
      have hval_flip : ∀ (c' : Config r s t) (h' : isInter c') (j' : Fin s),
          ((flip c' h').2 j').1 =
            if j' = (getTrip c' h').2.1 then swapSuffix (getTrip c' h').1 (c'.2 (getTrip c' h').2.1).1 (c'.2 (getTrip c' h').2.2).1
            else if j' = (getTrip c' h').2.2 then swapSuffix (getTrip c' h').1 (c'.2 (getTrip c' h').2.2).1 (c'.2 (getTrip c' h').2.1).1
            else (c'.2 j').1 := by
        intro c' h' j'
        dsimp only [flip]; split_ifs <;> rfl
      rw [hval_flip _ _ j, hj1_eq, hj2_eq, hm_eq]
      by_cases hj1 : j = j1
      · subst hj1
        rw [if_pos rfl, hval_flip c h j1, hval_flip c h j2]
        rw [if_pos rfl, if_neg hne12.symm, if_pos rfl]
        exact swapSuffix_invol_left m0 (c.2 j1).1 (c.2 j2).1
      · by_cases hj2 : j = j2
        · subst hj2
          rw [if_neg hj1, if_pos rfl, hval_flip c h j2, hval_flip c h j1]
          rw [if_neg hne12.symm, if_pos rfl, if_pos rfl]
          exact swapSuffix_invol_left m0 (c.2 j2).1 (c.2 j1).1
        · rw [if_neg hj1, if_neg hj2, hval_flip c h j, if_neg hj1, if_neg hj2]
  rw [hinter_zero, zero_add]
  have hni_one : ∀ c : Config r s t, ¬ isInter c → c.1 = 1 := fun c hni =>
    strictMono_perm_eq_one c.1 fun j₁ j₂ hjl => by
      have hlt := xPos_strict_of_nonInter c hni hjl (r + t) le_rfl
      unfold xPos at hlt
      rw [eastCount_full, eastCount_full, (c.2 j₁).2.2, (c.2 j₂).2.2] at hlt
      have hk1 := (c.2 j₁).2.1
      have hk2 := (c.2 j₂).2.1
      exact show (c.1 j₁).1 < (c.1 j₂).1 by omega
  have hsum_one : ∑ c ∈ Finset.univ.filter (fun c : Config r s t => ¬ isInter c),
      ((Equiv.Perm.sign c.1 : ℤ) : ℚ) =
      ∑ _c ∈ Finset.univ.filter (fun c : Config r s t => ¬ isInter c), (1 : ℚ) :=
    Finset.sum_congr rfl fun c hc => by
      rw [hni_one c (Finset.mem_filter.mp hc).2]; simp
  rw [hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun c => ⟨fun j => ⟨(c.1.2 j).1, by
          have h1 : c.1.1 j = j := by
            have h := hni_one c.1 (Finset.mem_filter.mp c.2).2
            rw [h]; rfl
          have h2 := (c.1.2 j).2
          exact ⟨Nat.le_add_left _ _, h2.2.trans (by rw [h1])⟩⟩, fun hi =>
          (Finset.mem_filter.mp c.2).2 (by
            obtain ⟨m, hm, j₁, j₂, hlt, heq⟩ := hi
            exact ⟨m, hm, j₁, j₂, hlt, heq⟩)⟩
      invFun := fun P => ⟨⟨1, P.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2⟩⟩
      left_inv := fun c => Subtype.ext (config_ext (hni_one c.1 (Finset.mem_filter.mp c.2).2).symm fun _ => rfl)
      right_inv := fun _ => rfl }

/-! ### Part 5: Bijection to boxed plane partitions and main theorem -/

private lemma nonInter_iff_adj {r s t : ℕ} (P : ∀ j : Fin s, PathSet r t j.1 j.1) :
    (¬ isInter ⟨1, P⟩) ↔
      ∀ (j : ℕ) (hj : j + 1 < s) (m : ℕ), m ≤ r + t →
        eastCount (r + t) (P ⟨j + 1, hj⟩).1 m ≤ eastCount (r + t) (P ⟨j, by omega⟩).1 m := by
  constructor
  · intro hni j hj m hm
    have hlt := xPos_strict_of_nonInter ⟨1, P⟩ hni (j₁ := ⟨j, by omega⟩) (j₂ := ⟨j + 1, hj⟩)
      (by simp [Fin.lt_def]) m hm
    unfold xPos at hlt; dsimp only at hlt
    omega
  · intro hadj ⟨m, hm, j₁, j₂, hjl, heq⟩
    have hchain : ∀ (d : ℕ) (hd : j₁.1 + d < s),
        eastCount (r + t) (P ⟨j₁.1 + d, hd⟩).1 m ≤ eastCount (r + t) (P j₁).1 m := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact le_trans (hadj (j₁.1 + d) hd m hm) (ih (by omega))
    have hle := hchain (j₂.1 - j₁.1) (by omega)
    have hidx : (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin s) = j₂ := Fin.ext (by dsimp; omega)
    rw [hidx] at hle
    unfold xPos at heq; dsimp only at heq
    have : j₁.1 < j₂.1 := hjl
    omega

private lemma eastCount_orderEmb_iff {r t : ℕ} (A B : Finset (Fin (r + t)))
    (hA : A.card = r) (hB : B.card = r) :
    (∀ m ≤ r + t, eastCount (r + t) B m ≤ eastCount (r + t) A m) ↔
      ∀ i : Fin r, (A.orderEmbOfFin hA i).1 ≤ (B.orderEmbOfFin hB i).1 := by
  constructor
  · intro hle i
    let bi := (B.orderEmbOfFin hB i).1
    have hbi_lt : bi < r + t := (B.orderEmbOfFin hB i).2
    have hcB : i.1 + 1 ≤ eastCount (r + t) B (bi + 1) := by
      unfold eastCount
      have hsub : (Finset.univ.filter (fun k : Fin r => k ≤ i)).image (B.orderEmbOfFin hB) ⊆
          B.filter (fun x => x.1 < bi + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        refine ⟨B.orderEmbOfFin_mem hB k, ?_⟩
        have := (B.orderEmbOfFin hB).monotone hk
        have : (B.orderEmbOfFin hB k).1 ≤ bi := this
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (B.orderEmbOfFin hB).injective] at hc
      have hcard_le : (Finset.univ.filter (fun k : Fin r => k ≤ i)).card = i.1 + 1 := by
        have : Finset.univ.filter (fun k : Fin r => k ≤ i) = Finset.Iic i := by
          ext k; simp
        rw [this, Fin.card_Iic]
      omega
    have hcA : i.1 + 1 ≤ eastCount (r + t) A (bi + 1) := le_trans hcB (hle (bi + 1) (by omega))
    by_contra hgt; push Not at hgt
    have hsub : A.filter (fun x => x.1 < bi + 1) ⊆
        (Finset.univ.filter (fun k : Fin r => k < i)).image (A.orderEmbOfFin hA) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hmem : x ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin]; exact hx.1
      obtain ⟨k, rfl⟩ := hmem
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra hge; push Not at hge
      have := (A.orderEmbOfFin hA).monotone hge
      have : (A.orderEmbOfFin hA i).1 ≤ (A.orderEmbOfFin hA k).1 := this
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (A.orderEmbOfFin hA).injective] at hc
    have hcard_lt : (Finset.univ.filter (fun k : Fin r => k < i)).card = i.1 := by
      have : Finset.univ.filter (fun k : Fin r => k < i) = Finset.Iio i := by
        ext k; simp
      rw [this, Fin.card_Iio]
    unfold eastCount at hcA
    omega
  · intro hle m _
    unfold eastCount
    let idxA := Finset.univ.filter (fun k : Fin r => (A.orderEmbOfFin hA k).1 < m)
    let idxB := Finset.univ.filter (fun k : Fin r => (B.orderEmbOfFin hB k).1 < m)
    have hcard_eq : ∀ (S : Finset (Fin (r + t))) (hS : S.card = r),
        (S.filter (fun x => x.1 < m)).card =
        (Finset.univ.filter (fun k : Fin r => (S.orderEmbOfFin hS k).1 < m)).card := by
      intro S hS
      have : S.filter (fun x => x.1 < m) =
          (Finset.univ.filter (fun k : Fin r => (S.orderEmbOfFin hS k).1 < m)).image (S.orderEmbOfFin hS) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hx, hlt⟩
          have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨k, rfl⟩ := hmem
          exact ⟨k, hlt, rfl⟩
        · rintro ⟨k, hlt, rfl⟩
          exact ⟨S.orderEmbOfFin_mem hS k, hlt⟩
      rw [this, Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective]
    rw [hcard_eq A hA, hcard_eq B hB]
    exact Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_le_of_lt (hle k) hk

private lemma orderEmbOfFin_sub_ge {r t : ℕ} (S : Finset (Fin (r + t))) (hS : S.card = r)
    (i : Fin r) : i.1 ≤ (S.orderEmbOfFin hS i).1 ∧ (S.orderEmbOfFin hS i).1 ≤ i.1 + t := by
  constructor
  · have := i.2
    obtain ⟨iv, hiv⟩ := i
    induction iv with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := (S.orderEmbOfFin hS).strictMono (show (⟨k, by omega⟩ : Fin r) < ⟨k + 1, hiv⟩ by simp [Fin.lt_def])
      have h2 := ih (by omega)
      have : (S.orderEmbOfFin hS ⟨k, by omega⟩).1 < (S.orderEmbOfFin hS ⟨k + 1, hiv⟩).1 := h1
      dsimp only at h2 ⊢; omega
  · have haux : ∀ d (hd : i.1 + d < r), (S.orderEmbOfFin hS i).1 + d ≤ (S.orderEmbOfFin hS ⟨i.1 + d, hd⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := (S.orderEmbOfFin hS).strictMono
          (show (⟨i.1 + d, by omega⟩ : Fin r) < ⟨i.1 + (d + 1), hd⟩ by simp [Fin.lt_def])
        have : (S.orderEmbOfFin hS ⟨i.1 + d, by omega⟩).1 < (S.orderEmbOfFin hS ⟨i.1 + (d + 1), hd⟩).1 := h2
        omega
    have := haux (r - 1 - i.1) (by omega)
    have hlt := (S.orderEmbOfFin hS ⟨i.1 + (r - 1 - i.1), by omega⟩).2
    omega

private def nonInterEquivPP (r s t : ℕ) :
    {P : ∀ j : Fin s, PathSet r t j.1 j.1 // ¬ isInter ⟨1, P⟩} ≃
    {f : Fin r × Fin s → Fin (t + 1) //
      ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin s, i₁ ≤ i₂ → j₁ ≤ j₂ → f (i₂, j₂) ≤ f (i₁, j₁)} where
  toFun p :=
    let hcard : ∀ j : Fin s, (p.1 j).1.card = r := fun j => by
      have := (p.1 j).2.2; omega
    let g : Fin r × Fin s → Fin (t + 1) := fun ⟨i, j⟩ =>
      ⟨((p.1 j).1.orderEmbOfFin (hcard j) i).1 - i.1, by
        have := orderEmbOfFin_sub_ge (p.1 j).1 (hcard j) i; omega⟩
    ⟨fun ⟨i, j⟩ => g ⟨i.rev, j.rev⟩, by
      intro i₁ i₂ j₁ j₂ hi hj
      change (g ⟨i₂.rev, j₂.rev⟩).1 ≤ (g ⟨i₁.rev, j₁.rev⟩).1
      dsimp only [g]
      have hmono_i : i₂.rev ≤ i₁.rev := Fin.rev_le_rev.mpr hi
      have hmono_j : j₂.rev ≤ j₁.rev := Fin.rev_le_rev.mpr hj
      have hstep1 : ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev) i₂.rev).1 - i₂.rev.1 ≤
          ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev) i₁.rev).1 - i₁.rev.1 := by
        have haux : ∀ d (hd : i₂.rev.1 + d < r),
            ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev) i₂.rev).1 + d ≤
            ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev) ⟨i₂.rev.1 + d, hd⟩).1 := by
          intro d; induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev)).strictMono
              (show (⟨i₂.rev.1 + d, by omega⟩ : Fin r) < ⟨i₂.rev.1 + (d + 1), hd⟩ by simp [Fin.lt_def])
            have : ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev) ⟨i₂.rev.1 + d, by omega⟩).1 <
                ((p.1 j₂.rev).1.orderEmbOfFin (hcard j₂.rev) ⟨i₂.rev.1 + (d + 1), hd⟩).1 := h2
            omega
        have := haux (i₁.rev.1 - i₂.rev.1) (by omega)
        have hidx : (⟨i₂.rev.1 + (i₁.rev.1 - i₂.rev.1), by omega⟩ : Fin r) = i₁.rev := Fin.ext (by dsimp; omega)
        rw [hidx] at this
        have := orderEmbOfFin_sub_ge (p.1 j₂.rev).1 (hcard j₂.rev) i₂.rev
        omega
      have hadj := (nonInter_iff_adj p.1).mp p.2
      have hchain_j : ∀ (j₁' j₂' : Fin s), j₁' ≤ j₂' →
          ((p.1 j₁').1.orderEmbOfFin (hcard j₁') i₁.rev).1 ≤
          ((p.1 j₂').1.orderEmbOfFin (hcard j₂') i₁.rev).1 := by
        intro j₁' j₂' hle
        have haux : ∀ d (hd : j₁'.1 + d < s),
            ((p.1 j₁').1.orderEmbOfFin (hcard j₁') i₁.rev).1 ≤
            ((p.1 ⟨j₁'.1 + d, hd⟩).1.orderEmbOfFin (hcard _) i₁.rev).1 := by
          intro d; induction d with
          | zero => intro _; simp
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have h2 := (eastCount_orderEmb_iff _ _ (hcard ⟨j₁'.1 + d, by omega⟩)
              (hcard ⟨j₁'.1 + (d + 1), hd⟩)).mp (hadj (j₁'.1 + d) hd) i₁.rev
            exact le_trans h1 h2
        have := haux (j₂'.1 - j₁'.1) (by omega)
        have hidx : (⟨j₁'.1 + (j₂'.1 - j₁'.1), by omega⟩ : Fin s) = j₂' := Fin.ext (by dsimp; omega)
        rwa [hidx] at this
      have hstep2 := hchain_j j₂.rev j₁.rev hmono_j
      omega⟩
  invFun f :=
    let emb (j : Fin s) : Fin r ↪o Fin (r + t) :=
      OrderEmbedding.ofStrictMono
        (fun i => ⟨(f.1 ⟨i.rev, j.rev⟩).1 + i.1, by have := (f.1 ⟨i.rev, j.rev⟩).2; omega⟩)
        (fun i₁ i₂ hlt => by
          have hrev : i₂.rev ≤ i₁.rev := Fin.rev_le_rev.mpr (le_of_lt hlt)
          have hfeq := f.2 i₂.rev i₁.rev j.rev j.rev hrev le_rfl
          change (f.1 ⟨i₁.rev, j.rev⟩).1 + i₁.1 < (f.1 ⟨i₂.rev, j.rev⟩).1 + i₂.1
          have : (f.1 ⟨i₁.rev, j.rev⟩).1 ≤ (f.1 ⟨i₂.rev, j.rev⟩).1 := hfeq
          have : i₁.1 < i₂.1 := hlt
          omega)
    let P : ∀ j : Fin s, PathSet r t j.1 j.1 := fun j =>
      ⟨Finset.univ.map (emb j).toEmbedding, by omega, by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega⟩
    ⟨P, (nonInter_iff_adj P).mpr fun j hj => by
      have hcard : ∀ j' : Fin s, (P j').1.card = r := fun j' => by have := (P j').2.2; omega
      refine (eastCount_orderEmb_iff (P ⟨j, by omega⟩).1 (P ⟨j + 1, hj⟩).1 (hcard _) (hcard _)).mpr fun i => ?_
      have hemb_eq : ∀ (j' : Fin s), (P j').1.orderEmbOfFin (hcard j') = emb j' := fun j' =>
        (DFunLike.coe_injective (Finset.orderEmbOfFin_unique (hcard j') (fun k => by simp [P]) (emb j').strictMono)).symm
      rw [hemb_eq, hemb_eq]
      change (f.1 ⟨i.rev, (⟨j, by omega⟩ : Fin s).rev⟩).1 + i.1 ≤
        (f.1 ⟨i.rev, (⟨j + 1, hj⟩ : Fin s).rev⟩).1 + i.1
      have hrev : (⟨j + 1, hj⟩ : Fin s).rev ≤ (⟨j, by omega⟩ : Fin s).rev :=
        Fin.rev_le_rev.mpr (by simp [Fin.le_def])
      have hfeq := f.2 i.rev i.rev (⟨j + 1, hj⟩ : Fin s).rev (⟨j, by omega⟩ : Fin s).rev le_rfl hrev
      have : (f.1 ⟨i.rev, (⟨j, by omega⟩ : Fin s).rev⟩).1 ≤
          (f.1 ⟨i.rev, (⟨j + 1, hj⟩ : Fin s).rev⟩).1 := hfeq
      omega⟩
  left_inv p := by
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have hcard_all : ∀ j' : Fin s, (p.1 j').1.card = r := fun j' => by have := (p.1 j').2.2; omega
    have hcard : (p.1 j).1.card = r := hcard_all j
    have hej : ∀ (j' : Fin s) (i : Fin r), j' = j →
        ((p.1 j').1.orderEmbOfFin (hcard_all j') i).1 = ((p.1 j).1.orderEmbOfFin hcard i).1 :=
      fun j' i hj' => by subst hj'; rfl
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, OrderEmbedding.coe_ofStrictMono,
      Function.Embedding.coeFn_mk, Fin.rev_rev]
    constructor
    · rintro ⟨i, hi⟩
      have hge := (orderEmbOfFin_sub_ge (p.1 j).1 hcard i).1
      have hxeq : (p.1 j).1.orderEmbOfFin hcard i = x := Fin.ext (by
        have hv := congrArg Fin.val hi
        simp only [RelEmbedding.coe_toEmbedding, OrderEmbedding.coe_ofStrictMono] at hv
        have hrr := hej j.rev.rev i (Fin.rev_rev j)
        omega)
      rw [← hxeq]
      exact Finset.orderEmbOfFin_mem _ _ _
    · intro hx
      have hmem : x ∈ Set.range ((p.1 j).1.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, rfl⟩ := hmem
      refine ⟨i, Fin.ext ?_⟩
      have hge := (orderEmbOfFin_sub_ge (p.1 j).1 hcard i).1
      simp only [RelEmbedding.coe_toEmbedding, OrderEmbedding.coe_ofStrictMono]
      have hrr := hej j.rev.rev i (Fin.rev_rev j)
      omega
  right_inv f := by
    apply Subtype.ext
    funext ⟨i, j⟩
    apply Fin.ext
    let emb (j' : Fin s) : Fin r ↪o Fin (r + t) :=
      OrderEmbedding.ofStrictMono
        (fun k => ⟨(f.1 ⟨k.rev, j'.rev⟩).1 + k.1, by have := (f.1 ⟨k.rev, j'.rev⟩).2; omega⟩)
        (fun k₁ k₂ hlt => by
          have hrev : k₂.rev ≤ k₁.rev := Fin.rev_le_rev.mpr (le_of_lt hlt)
          have hfeq := f.2 k₂.rev k₁.rev j'.rev j'.rev hrev le_rfl
          change (f.1 ⟨k₁.rev, j'.rev⟩).1 + k₁.1 < (f.1 ⟨k₂.rev, j'.rev⟩).1 + k₂.1
          have : (f.1 ⟨k₁.rev, j'.rev⟩).1 ≤ (f.1 ⟨k₂.rev, j'.rev⟩).1 := hfeq
          have : k₁.1 < k₂.1 := hlt
          omega)
    have hcard : (Finset.univ.map (emb j.rev).toEmbedding).card = r := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hemb_eq : (Finset.univ.map (emb j.rev).toEmbedding).orderEmbOfFin hcard = emb j.rev :=
      (DFunLike.coe_injective (Finset.orderEmbOfFin_unique hcard (fun k => by simp) (emb j.rev).strictMono)).symm
    dsimp only
    rw [hemb_eq]
    simp [emb, Fin.rev_rev]


private lemma pp_card_eq_macMahon (r s t : ℕ) :
    ((Fintype.card {f : Fin r × Fin s → Fin (t + 1) //
      ∀ i₁ i₂ : Fin r, ∀ j₁ j₂ : Fin s, i₁ ≤ i₂ → j₁ ≤ j₂ → f (i₂, j₂) ≤ f (i₁, j₁)}) : ℚ) =
      macMahon r s t := by
  rw [← det_binomMat_eq_macMahon, det_binomMat_eq_card_nonInter]
  exact_mod_cast (Fintype.card_congr (nonInterEquivPP r s t)).symm

private lemma macMahon_telescope (n : ℕ) :
    macMahon (n + 1) (n + 1) n =
      ∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.range (n + 1),
        ((i : ℚ) + j + n + 1) / ((i : ℚ) + j + 1) := by
  unfold macMahon
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have htel : ∀ t : ℕ,
      ∏ k ∈ Finset.range t, ((i : ℚ) + j + k + 2) / ((i : ℚ) + j + k + 1) =
      ((i : ℚ) + j + t + 1) / ((i : ℚ) + j + 1) := by
    intro t
    induction t with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
      exact (div_self (by positivity)).symm
    | succ t ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      have h1 : (i : ℚ) + j + 1 ≠ 0 := by positivity
      have h2 : (i : ℚ) + j + t + 1 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
  exact htel n

private lemma monotoneCount_zero (n : ℕ) : monotoneCount 0 n = n + 1 := by
  unfold monotoneCount
  let e : {f : (Fin 0 → Fin (n + 1)) → Fin (n + 1) //
      ∀ x y, (∀ t : Fin 0, x t ≤ y t) → f x ≤ f y} ≃ Fin (n + 1) :=
    { toFun := fun f => f.1 Fin.elim0
      invFun := fun a => ⟨fun _ => a, fun _ _ _ => le_rfl⟩
      left_inv := fun f => by
        apply Subtype.ext; ext x
        have : x = Fin.elim0 := funext fun t => t.elim0
        rw [this]
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_mono_fin (n : ℕ) :
    ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
      (fun f => ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j)).card = (2 * n + 1).choose n := by
  -- Bijection with (n + 1)-element subsets of Fin (2 * n + 1): f ↦ {f(i) + i | i ∈ Fin (n + 1)}
  let S := (Finset.univ : Finset (Fin (2 * n + 1))).powersetCard (n + 1)
  have hcardS : S.card = (2 * n + 1).choose n := by
    rw [Finset.card_powersetCard, Finset.card_fin, ← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1),
      show 2 * n + 1 - (n + 1) = n by omega]
  rw [← hcardS]
  refine Finset.card_bij (fun f _ => Finset.univ.image fun i : Fin (n + 1) =>
      (⟨(f i).val + i.val, by omega⟩ : Fin (2 * n + 1))) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective]
    · exact Finset.card_fin (n + 1)
    · intro i j hij
      have hv : (f i).val + i.val = (f j).val + j.val := congrArg Fin.val hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hf.2 i j (le_of_lt hlt)
        have : (f i).val ≤ (f j).val := this
        have : i.val < j.val := hlt
        omega
      · have := hf.2 j i (le_of_lt hgt)
        have : (f j).val ≤ (f i).val := this
        have : j.val < i.val := hgt
        omega
  · intro f1 hf1 f2 hf2 heq
    rw [Finset.mem_filter] at hf1 hf2
    let e1 : Fin (n + 1) ↪o Fin (2 * n + 1) :=
      OrderEmbedding.ofStrictMono (fun i => ⟨(f1 i).val + i.val, by omega⟩) fun i j hlt => by
        change (f1 i).val + i.val < (f1 j).val + j.val
        have : (f1 i).val ≤ (f1 j).val := hf1.2 i j (le_of_lt hlt)
        have : i.val < j.val := hlt
        omega
    let e2 : Fin (n + 1) ↪o Fin (2 * n + 1) :=
      OrderEmbedding.ofStrictMono (fun i => ⟨(f2 i).val + i.val, by omega⟩) fun i j hlt => by
        change (f2 i).val + i.val < (f2 j).val + j.val
        have : (f2 i).val ≤ (f2 j).val := hf2.2 i j (le_of_lt hlt)
        have : i.val < j.val := hlt
        omega
    have hrange : ∀ x : Fin (2 * n + 1), (∃ a, e1 a = x) ↔ (∃ a, e2 a = x) := by
      intro x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      exact hx
    have hEqN : ∀ k : ℕ, ∀ hk : k < n + 1, e1 ⟨k, hk⟩ = e2 ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨j, hj⟩ := (hrange (e1 ⟨k, hk⟩)).mp ⟨⟨k, hk⟩, rfl⟩
          have hle : (⟨k, hk⟩ : Fin (n + 1)) ≤ j := by
            by_contra hnot; push_neg at hnot
            have hjlt : j.val < k := hnot
            have heqj := ih j.val hjlt j.isLt
            rw [show (⟨j.val, j.isLt⟩ : Fin (n + 1)) = j from rfl] at heqj
            rw [← heqj] at hj; exact ne_of_lt (e1.strictMono hnot) hj
          have hge : e2 ⟨k, hk⟩ ≤ e2 j := e2.monotone hle
          rw [hj] at hge; exact not_lt_of_ge hge hlt
        · obtain ⟨j, hj⟩ := (hrange (e2 ⟨k, hk⟩)).mpr ⟨⟨k, hk⟩, rfl⟩
          have hle : (⟨k, hk⟩ : Fin (n + 1)) ≤ j := by
            by_contra hnot; push_neg at hnot
            have hjlt : j.val < k := hnot
            have heqj := ih j.val hjlt j.isLt
            rw [show (⟨j.val, j.isLt⟩ : Fin (n + 1)) = j from rfl] at heqj
            rw [heqj] at hj; exact ne_of_lt (e2.strictMono hnot) hj
          have hge : e1 ⟨k, hk⟩ ≤ e1 j := e1.monotone hle
          rw [hj] at hge; exact not_lt_of_ge hge hgt
    funext i
    apply Fin.ext
    have hi : (f1 i).val + i.val = (f2 i).val + i.val := congrArg Fin.val (hEqN i.val i.isLt)
    omega
  · intro A hA
    rw [Finset.mem_powersetCard] at hA
    let e := A.orderEmbOfFin hA.2
    have hge : ∀ i : Fin (n + 1), i.val ≤ (e i).val := by
      intro i
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt : (e i.castSucc).val < (e i.succ).val := e.strictMono i.castSucc_lt_succ
        change i.val + 1 ≤ (e i.succ).val
        have : i.val ≤ (e i.castSucc).val := ih
        omega
    have hle : ∀ i : Fin (n + 1), (e i).val - i.val ≤ n := by
      intro i
      have hrem : ∀ k : ℕ, (hk : i.val + k ≤ n) → (e i).val + k ≤ (e ⟨i.val + k, by omega⟩).val := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have h1 := ihk (by omega)
          have h2 : (e ⟨i.val + k, by have := i.isLt; omega⟩).val < (e ⟨i.val + (k + 1), by omega⟩).val :=
            e.strictMono (by change i.val + k < i.val + (k + 1); omega)
          omega
      have := hrem (n - i.val) (by omega)
      have hlt2 := (e ⟨i.val + (n - i.val), by omega⟩).isLt
      omega
    let f : Fin (n + 1) → Fin (n + 1) := fun i => ⟨(e i).val - i.val, by have := hle i; omega⟩
    have hfmono : ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j := by
      intro i j hij
      change (e i).val - i.val ≤ (e j).val - j.val
      have hstep : ∀ k : ℕ, (hk : i.val + k ≤ j.val) → (e i).val + k ≤ (e ⟨i.val + k, by omega⟩).val := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          have h1 := ihk (by omega)
          have h2 : (e ⟨i.val + k, by have := i.isLt; omega⟩).val < (e ⟨i.val + (k + 1), by omega⟩).val :=
            e.strictMono (by change i.val + k < i.val + (k + 1); omega)
          omega
      have := hstep (j.val - i.val) (by omega)
      have hj' : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (n + 1)) = j := by ext; dsimp; omega
      rw [hj'] at this
      have := hge i
      omega
    refine ⟨f, ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hfmono⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hxf : ∀ i : Fin (n + 1), (⟨(f i).val + i.val, by omega⟩ : Fin (2 * n + 1)) = e i := by
        intro i; ext; change (e i).val - i.val + i.val = (e i).val; have := hge i; omega
      simp_rw [hxf]
      have hr : Set.range e = (A : Set (Fin (2 * n + 1))) := Finset.range_orderEmbOfFin A hA.2
      exact Set.ext_iff.mp hr x

private lemma monotoneCount_one (n : ℕ) : monotoneCount 1 n = (2 * n + 1).choose n := by
  unfold monotoneCount
  rw [← card_mono_fin n]
  let e : {f : (Fin 1 → Fin (n + 1)) → Fin (n + 1) //
      ∀ x y, (∀ t : Fin 1, x t ≤ y t) → f x ≤ f y} ≃
      {f : Fin (n + 1) → Fin (n + 1) // ∀ i j : Fin (n + 1), i ≤ j → f i ≤ f j} :=
    { toFun := fun f => ⟨fun a => f.1 (fun _ => a), fun i j hij => f.2 _ _ (fun _ => hij)⟩
      invFun := fun g => ⟨fun x => g.1 (x 0), fun x y hxy => g.2 (x 0) (y 0) (hxy 0)⟩
      left_inv := fun f => by
        apply Subtype.ext; ext x
        exact congrArg (fun y => (f.1 y).val) (funext fun t => by fin_cases t; rfl)
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

private lemma monotoneCount_two (n : ℕ) :
    (monotoneCount 2 n : ℚ) =
      ∏ i ∈ Finset.range (n + 1), ∏ j ∈ Finset.range (n + 1),
        ((i : ℚ) + j + n + 1) / ((i : ℚ) + j + 1) := by
  rw [← macMahon_telescope, ← pp_card_eq_macMahon]
  unfold monotoneCount
  have e : {f : (Fin 2 → Fin (n + 1)) → Fin (n + 1) //
      ∀ x y, (∀ t : Fin 2, x t ≤ y t) → f x ≤ f y} ≃
      {g : Fin (n + 1) × Fin (n + 1) → Fin (n + 1) //
        ∀ i₁ i₂ : Fin (n + 1), ∀ j₁ j₂ : Fin (n + 1),
          i₁ ≤ i₂ → j₁ ≤ j₂ → g (i₂, j₂) ≤ g (i₁, j₁)} :=
    { toFun := fun f => ⟨fun p => (f.1 (fun t => if t = 0 then p.1 else p.2)).rev,
        fun i₁ i₂ j₁ j₂ hi hj => by
          apply Fin.rev_le_rev.mpr
          apply f.2
          intro t; fin_cases t
          · simpa using hi
          · simpa using hj⟩
      invFun := fun g => ⟨fun x => (g.1 (x 0, x 1)).rev,
        fun x y hxy => by
          apply Fin.rev_le_rev.mpr
          exact g.2 (x 0) (y 0) (x 1) (y 1) (hxy 0) (hxy 1)⟩
      left_inv := fun f => by
        apply Subtype.ext; funext x
        simp only [Fin.rev_rev]
        exact congrArg (fun y : Fin 2 → Fin (n + 1) => f.1 y) (funext fun t => by fin_cases t <;> simp)
      right_inv := fun g => by
        apply Subtype.ext; funext ⟨i, j⟩
        simp }
  exact_mod_cast Fintype.card_congr e

private lemma monotoneCount_n_zero (k : ℕ) : monotoneCount k 0 = 1 := by
  unfold monotoneCount
  have : Unique {f : (Fin k → Fin 1) → Fin 1 // ∀ x y, (∀ t, x t ≤ y t) → f x ≤ f y} :=
    { default := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
      uniq := fun f => by apply Subtype.ext; funext x; exact Fin.eq_zero (f.1 x) }
  exact Fintype.card_unique

private lemma monotoneCount_n_one (k : ℕ) : monotoneCount k 1 = dedekind k := by
  unfold monotoneCount dedekind
  -- f(x) = 1 iff support(x) in upper set U; U ↦ minimal elements of U (antichain)
  let toSet : (Fin k → Fin 2) → Finset (Fin k) := fun x => Finset.univ.filter fun t => x t = 1
  let ofSet : Finset (Fin k) → (Fin k → Fin 2) := fun S t => if t ∈ S then 1 else 0
  have hts_os : ∀ S, toSet (ofSet S) = S := by
    intro S; ext t; simp [toSet, ofSet]
  have hos_ts : ∀ x, ofSet (toSet x) = x := by
    intro x; funext t
    change (if t ∈ toSet x then (1 : Fin 2) else 0) = x t
    simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize x t = b; fin_cases b <;> decide
  have hle_iff : ∀ x y : Fin k → Fin 2, (∀ t, x t ≤ y t) ↔ toSet x ⊆ toSet y := by
    intro x y
    constructor
    · intro h t ht
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have := h t
      generalize hx : x t = a at ht this; generalize hy : y t = b at this
      fin_cases a <;> fin_cases b <;> simp_all
    · intro h t
      by_cases hx : x t = 1
      · have hy : y t = 1 := by
          have ht : t ∈ toSet x := by simp [toSet, hx]
          simpa [toSet] using h ht
        rw [hx, hy]
      · generalize hx' : x t = a at hx ⊢
        fin_cases a
        · exact Fin.zero_le _
        · exact absurd rfl hx
  let toMin : {f : (Fin k → Fin 2) → Fin 2 // ∀ x y, (∀ t, x t ≤ y t) → f x ≤ f y} →
      {A : Finset (Finset (Fin k)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin k)))} :=
    fun f => ⟨Finset.univ.filter fun S => f.1 (ofSet S) = 1 ∧ ∀ T ⊂ S, f.1 (ofSet T) = 0, by
      intro S hS T hT hne hsub
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
      have hssub : S ⊂ T := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
      have := hT.2 S hssub
      rw [hS.1] at this; exact absurd this (by decide)⟩
  let ofAnti : {A : Finset (Finset (Fin k)) // IsAntichain (· ⊆ ·) (A : Set (Finset (Fin k)))} →
      {f : (Fin k → Fin 2) → Fin 2 // ∀ x y, (∀ t, x t ≤ y t) → f x ≤ f y} :=
    fun A => ⟨fun x => if ∃ S ∈ A.1, S ⊆ toSet x then 1 else 0, by
      intro x y hxy
      have hsub := (hle_iff x y).mp hxy
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; obtain ⟨S, hSA, hSx⟩ := h1; exact h2 ⟨S, hSA, hSx.trans hsub⟩
      · exact Fin.zero_le _
      · exact le_rfl⟩
  have hL : ∀ f, ofAnti (toMin f) = f := by
    intro f
    apply Subtype.ext; ext x
    dsimp only [ofAnti, toMin]
    split_ifs with h
    · obtain ⟨S, hS, hSx⟩ := h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hle : f.1 (ofSet S) ≤ f.1 x := f.2 _ _ ((hle_iff _ _).mpr (by rwa [hts_os]))
      rw [hS.1] at hle
      generalize hf : f.1 x = b at hle ⊢
      fin_cases b <;> simp_all
    · by_contra hne
      have h1 : f.1 x = 1 := by
        generalize hf : f.1 x = b at hne ⊢; fin_cases b <;> simp_all
      -- Pick a minimal subset S ⊆ toSet x with f(ofSet S) = 1
      let P : Finset (Finset (Fin k)) := Finset.univ.filter fun S => S ⊆ toSet x ∧ f.1 (ofSet S) = 1
      have hPne : P.Nonempty := ⟨toSet x, by simp [P, hos_ts, h1]⟩
      obtain ⟨S, hSP, hmin⟩ := Finset.exists_min_image P Finset.card hPne
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hSP
      apply h
      refine ⟨S, ?_, hSP.1⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hSP.2, fun T hTS => ?_⟩
      by_contra hTne
      have hT1 : f.1 (ofSet T) = 1 := by
        generalize hb : f.1 (ofSet T) = b at hTne ⊢; fin_cases b <;> simp_all
      have hTP : T ∈ P := by simp [P, hTS.subset.trans hSP.1, hT1]
      have hcle := hmin T hTP
      have hclt := Finset.card_lt_card hTS
      omega
  have hR : ∀ A, toMin (ofAnti A) = A := by
    intro A
    apply Subtype.ext; ext S
    simp only [toMin, ofAnti, Finset.mem_filter, Finset.mem_univ, true_and, hts_os]
    constructor
    · rintro ⟨h1, hmin⟩
      split_ifs at h1 with hex
      · obtain ⟨T, hTA, hTS⟩ := hex
        by_cases heq : T = S
        · rwa [← heq]
        · exfalso
          have hT0 := hmin T (ssubset_iff_subset_ne.mpr ⟨hTS, heq⟩)
          have hT1 : (if ∃ U ∈ A.1, U ⊆ T then (1 : Fin 2) else 0) = 1 := if_pos ⟨T, hTA, Finset.Subset.rfl⟩
          rw [hT1] at hT0; exact absurd hT0 (by decide)
      · exact absurd h1 (by decide)
    · intro hSA
      refine ⟨if_pos ⟨S, hSA, Finset.Subset.rfl⟩, fun T hTS => ?_⟩
      split_ifs with hex
      · obtain ⟨U, hUA, hUT⟩ := hex
        have hUS : U ⊆ S := hUT.trans hTS.subset
        have hne : U ≠ S := fun heq => hTS.not_subset (heq ▸ hUT)
        exact absurd hUS (A.2 hUA hSA hne)
      · rfl
  convert Fintype.card_congr ⟨toMin, ofAnti, hL, hR⟩

end OMA.P_mo_228220_c2

theorem OMA.solution : type_of% @OMA.S_mo_228220_c2.main :=
  ⟨OMA.P_mo_228220_c2.monotoneCount_zero,
   OMA.P_mo_228220_c2.monotoneCount_one,
   OMA.P_mo_228220_c2.card_mono_fin,
   OMA.P_mo_228220_c2.monotoneCount_two,
   OMA.P_mo_228220_c2.monotoneCount_n_zero,
   OMA.P_mo_228220_c2.monotoneCount_n_one⟩
