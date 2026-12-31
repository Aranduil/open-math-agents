import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a402155.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a402155.R1.H4.R1.H1.R1.H1.R1.H2.R1
-- Credit: @MonMothma1ABY
-- H1 := let A (u : ℤ × ℤ → ℕ) (x y : ℤ) : ℕ :=     (u (x,y+1)+3)/4 + (u (x-1,y)+2)/4 + (u (x,y-1)+1)/4 + u (x+1,y)/4   let M (k : ℕ) : ℕ := sInf {r : ℕ | ∃ u : ℤ × ℤ → ℕ,     ((∀ x : ℤ, u (x,0) = 0) ∧ u (0,1) = 4*k+1 ∧      ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ (0,1) → A u x y ≤ u (x,y)) ∧ A u 0 1 = r}   ∀ n k : ℕ, k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + M k

/- The clock threshold is due to Magicalliuning (Liuning Peng), following
   the stack counts and conservation argument of kamn (PR 188176).
   We work directly with the time-indexed states of A402155. -/
namespace RotorClock

open OMA.S_oeis_a402155
open Finset

abbrev Point := ℤ × ℤ

def src : Point := (0,1)

def p (t : ℕ) : Point := (st t).pos

def r (t : ℕ) : Point → ℕ := (st t).rot

def row (t : ℕ) (h : ℤ) : ℕ := Nat.count (fun i => (p i).2 = h) t

lemma st_next (t : ℕ) : st (t+1) = step (st t) := by
  simp only [st, Function.iterate_succ_apply']

lemma p_init : p 0 = src := rfl

lemma restart {t : ℕ} (ht : (p t).2 = 0) :
    p (t+1) = src ∧ r (t+1) = r t := by
  unfold p at ht
  simp [p, r, st_next, step, ht, src]

lemma move {t : ℕ} (ht : (p t).2 ≠ 0) :
    p (t+1) = p t + dir (r t (p t)) ∧
    r (t+1) = Function.update (r t) (p t) ((r t (p t) + 1) % 4) := by
  unfold p at ht
  simp [p, r, st_next, step, ht]

lemma row_next (t : ℕ) (h : ℤ) :
    row (t+1) h = row t h + if (p t).2 = h then 1 else 0 := by
  simp [row, Nat.count_succ]

lemma height_nonneg (t : ℕ) : 0 ≤ (p t).2 := by
  induction t with
  | zero => simp [p_init, src]
  | succ t ih =>
    by_cases ht : (p t).2 = 0
    · simp [(restart ht).1, src]
    rw [(move ht).1]
    simp only [Prod.snd_add, dir]
    split_ifs <;> simp only <;> omega

/- A finite sum of charges changes only at the current point. -/
def charge (F : Finset Point) (f : Point → ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ q ∈ F, f q (r t q)

lemma charge_init (F : Finset Point) (f : Point → ℕ → ℤ)
    (h : ∀ q, f q 0 = 0) : charge F f 0 = 0 := by
  exact sum_eq_zero fun q _ => h q

lemma charge_move {F : Finset Point} (f : Point → ℕ → ℤ)
    {t : ℕ} (hm : p t ∈ F) (ht : (p t).2 ≠ 0) :
    charge F f (t+1) = charge F f t +
      (f (p t) ((r t (p t)+1)%4) - f (p t) (r t (p t))) := by
  let v := p t
  let d := f v ((r t v + 1)%4) - f v (r t v)
  have he : (∑ q ∈ F, if q = v then d else 0) = d := by
    rw [sum_ite_eq', if_pos hm]
  unfold charge
  rw [(move ht).2]
  change _ = _ + d
  conv => rhs; rhs; rw [← he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : q = v
  · subst q
    simp [d, v]
  · have h' : q ≠ p t := h
    simp [h, h']

def liftCost (_ : Point) (n : ℕ) : ℤ :=
  if n%4 = 1 ∨ n%4 = 2 then 1 else 0

lemma lift_change (q : Point) (n : ℕ) :
    liftCost q ((n+1)%4) - liftCost q n = -(dir n).2 := by
  unfold liftCost dir
  split_ifs <;> simp only <;> omega

lemma height_balance (t : ℕ) (F : Finset Point) (hF : ∀ i < t, p i ∈ F) :
    (p t).2 + charge F liftCost t = ↑(row t 0) + 1 := by
  induction t with
  | zero =>
    rw [charge_init _ _ (fun q => by simp [liftCost])]
    simp [p_init, src, row]
  | succ t ih =>
    specialize ih (fun i hi => hF i (by omega))
    rw [row_next]
    by_cases ht : (p t).2 = 0
    · have h : charge F liftCost (t+1) = charge F liftCost t := by
        simp only [charge, (restart ht).2]
      rw [h, (restart ht).1, if_pos ht]
      change (1:ℤ) + _ = _
      omega
    · rw [charge_move _ (hF t (by omega)) ht, lift_change, (move ht).1, if_neg ht]
      simp only [Prod.snd_add]
      omega

lemma height_bound (t : ℕ) : (p t).2 ≤ ↑(row t 0) + 1 := by
  let F := (range t).image p
  have hF : ∀ i < t, p i ∈ F := fun i hi => mem_image_of_mem p (mem_range.mpr hi)
  have hs : 0 ≤ charge F liftCost t := by
    apply sum_nonneg
    intro q _
    unfold liftCost
    split <;> omega
  have := height_balance t F hF
  omega

/- Each south move pays for itself and the next three moves at its site.
   Unused credit is counted only on the row immediately above h. -/
def spare (h : ℤ) (q : Point) (n : ℕ) : ℤ :=
  if q.2 = h+1 then ↑((4 - n%4)%4) else 0

lemma spare_change (h : ℤ) (v : Point) (n : ℕ) :
    (if v.2 = h+1 then (1:ℤ) else 0) +
      (spare h v ((n+1)%4) - spare h v n) ≤
      4 * (if (v + dir n).2 = h then (1:ℤ) else 0) := by
  by_cases hv : v.2 = h+1
  · simp only [spare, hv, if_true, Prod.snd_add, dir]
    split_ifs <;> omega
  · simp only [spare, if_neg hv]
    split <;> omega

lemma row_account (t : ℕ) (h : ℤ) (hh : 0 ≤ h)
    (F : Finset Point) (hF : ∀ i < t, p i ∈ F) :
    ↑(row t (h+1)) + charge F (spare h) t ≤ (4:ℤ) * ↑(row (t+1) h) := by
  induction t with
  | zero =>
    rw [charge_init _ _ (fun q => by simp [spare])]
    have hz : row 0 (h+1) = 0 := by simp [row]
    rw [hz]
    omega
  | succ t ih =>
    specialize ih (fun i hi => hF i (by omega))
    rw [row_next t, row_next (t+1)]
    by_cases ht : (p t).2 = 0
    · have he : charge F (spare h) (t+1) = charge F (spare h) t := by
        simp only [charge, (restart ht).2]
      rw [he, if_neg (show (p t).2 ≠ h+1 by omega)]
      omega
    · rw [charge_move _ (hF t (by omega)) ht, (move ht).1]
      have hl := spare_change h (p t) (r t (p t))
      split_ifs at * <;> omega

lemma row_bound (t : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    row t (h+1) ≤ 4 * (row t h + 1) := by
  let F := (range t).image p
  have hF : ∀ i < t, p i ∈ F := fun i hi => mem_image_of_mem p (mem_range.mpr hi)
  have hs : 0 ≤ charge F (spare h) t := by
    apply sum_nonneg
    intro q _
    unfold spare
    split <;> omega
  have hu := row_account t h hh F hF
  rw [row_next t h] at hu
  split at hu <;> omega

def cap (b : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 => 4 * (cap b j + 1)

lemma row_cap {b t : ℕ} (hb : row t 0 ≤ b) (j : ℕ) :
    row t (j : ℤ) ≤ cap b j := by
  induction j with
  | zero => simpa [cap] using hb
  | succ j ih =>
    rw [Nat.cast_succ, cap]
    have := row_bound t j (by omega)
    omega

lemma all_rows {b : ℕ} (hb : ∀ t, row t 0 ≤ b) (t : ℕ) :
    ∑ j ∈ range (b+2), row t (j : ℤ) = t := by
  induction t with
  | zero => simp [row]
  | succ t ih =>
    simp only [row_next, sum_add_distrib, ih]
    have ht := height_bound t
    have hn := height_nonneg t
    have hb' := hb t
    let k := (p t).2.toNat
    have hk : k ∈ range (b+2) := mem_range.mpr (by unfold k; omega)
    have hs : (∑ j ∈ range (b+2), if (p t).2 = (j : ℤ) then 1 else 0) = (1:ℕ) := by
      rw [sum_eq_single_of_mem k hk]
      · rw [if_pos (by unfold k; omega)]
      · intro j _ hj
        rw [if_neg (by unfold k at hj; omega)]
    rw [hs]

lemma many_landings (b : ℕ) : ∃ t, b < row t 0 := by
  by_contra! hb
  let t := (∑ j ∈ range (b+2), cap b j) + 1
  have hh : (∑ j ∈ range (b+2), row t (j : ℤ)) ≤
      ∑ j ∈ range (b+2), cap b j :=
    sum_le_sum fun j _ => row_cap (hb t) j
  rw [all_rows hb] at hh
  exact Nat.not_succ_le_self _ hh

lemma c_inc (n : ℕ) : c (n+1) 0 = c n 0 + if a (n+1) = 0 then 1 else 0 := by
  simp only [c, Finset.card_filter]
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma c_mono {i j : ℕ} (h : i ≤ j) : c i 0 ≤ c j 0 := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [c_inc]; omega

lemma counted (t : ℕ) : c (row (t+1) 0) 0 =
    c (row t 0) 0 + if p t = (0,0) then 1 else 0 := by
  rw [row_next]
  by_cases ht : (p t).2 = 0
  · have nth : Nat.nth (fun i => (p i).2 = 0) (row t 0) = t :=
      Nat.nth_count (p := fun i => (p i).2 = 0) ht
    have ha : a (row t 0 + 1) = (p t).1 := by
      change (p (Nat.nth (fun i => (p i).2 = 0) (row t 0 + 1 - 1))).1 = _
      rw [Nat.add_sub_cancel, nth]
    rw [if_pos ht, c_inc, ha]
    simp [Prod.ext_iff, ht]
  · simp [ht, Prod.ext_iff]

/- U t counts departures before time t, omitting restarts. -/
def U : ℕ → Point → ℕ
  | 0, _ => 0
  | t+1, q => U t q + if (p t).2 ≠ 0 ∧ p t = q then 1 else 0

lemma U_restart {t : ℕ} (ht : (p t).2 = 0) : U (t+1) = U t := by
  funext v
  simp [U, ht]

lemma U_step {t : ℕ} (ht : (p t).2 ≠ 0) (v : Point) :
    U (t+1) v = U t v + if p t = v then 1 else 0 := by
  simp [U, ht]

lemma U_axis (t : ℕ) (x : ℤ) : U t (x,0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : ¬ ((p t).2 ≠ 0 ∧ p t = (x,0)) := by
      rintro ⟨ht, hv⟩
      exact ht (congrArg Prod.snd hv)
    rw [U, if_neg h, ih]

lemma arrow (t : ℕ) (v : Point) : r t v = U t v % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : (p t).2 = 0
    · rw [(restart ht).2, U_restart ht, ih]
    rw [(move ht).2, U_step ht]
    by_cases he : p t = v
    · subst v
      rw [Function.update_self, ih, if_pos rfl]
      omega
    · simp [he, Ne.symm he, ih]

lemma U_growth (t : ℕ) (v : Point) : U t v ≤ U (t+1) v := by
  rw [U]
  omega

def A (u : Point → ℕ) (x y : ℤ) : ℕ :=
  (u (x,y+1)+3)/4 + (u (x-1,y)+2)/4 + (u (x,y-1)+1)/4 + u (x+1,y)/4

lemma A_mono {u v : Point → ℕ} (h : ∀ q, u q ≤ v q) (x y : ℤ) :
    A u x y ≤ A v x y := by
  have h₀ := h (x,y+1)
  have h₁ := h (x-1,y)
  have h₂ := h (x,y-1)
  have h₃ := h (x+1,y)
  unfold A
  omega

lemma stack_step {t : ℕ} (ht : (p t).2 ≠ 0) (v : Point) (i : ℕ) (hi : i < 4) :
    (U (t+1) v + (3-i))/4 = (U t v + (3-i))/4 +
      if p t = v ∧ r t (p t) = i then 1 else 0 := by
  rw [U_step ht]
  by_cases he : p t = v
  · subst v
    rw [if_pos rfl, arrow]
    simp only [true_and]
    interval_cases i <;> norm_num <;> split <;> omega
  · simp [he]

lemma dir_sum (v : Point) (s : ℕ) (hs : s < 4) (x y : ℤ) :
    (if v = (x,y+1) ∧ s = 0 then 1 else 0) +
    (if v = (x-1,y) ∧ s = 1 then 1 else 0) +
    (if v = (x,y-1) ∧ s = 2 then 1 else 0) +
    (if v = (x+1,y) ∧ s = 3 then 1 else 0) =
    (if v + dir s = (x,y) then 1 else 0 : ℕ) := by
  interval_cases s <;> simp [dir, Prod.ext_iff] <;> split_ifs <;> omega

lemma A_move {t : ℕ} (ht : (p t).2 ≠ 0) (x y : ℤ) :
    A (U (t+1)) x y = A (U t) x y + if p (t+1) = (x,y) then 1 else 0 := by
  have h₀ := stack_step ht (x,y+1) 0 (by decide)
  have h₁ := stack_step ht (x-1,y) 1 (by decide)
  have h₂ := stack_step ht (x,y-1) 2 (by decide)
  have h₃ := stack_step ht (x+1,y) 3 (by decide)
  have hs : r t (p t) < 4 := by rw [arrow]; omega
  have hd := dir_sum (p t) _ hs x y
  rw [(move ht).1]
  unfold A
  norm_num at h₀ h₁ h₂ h₃
  omega

lemma balance (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    U t (x,y) + (if p t = (x,y) then 1 else 0) =
      A (U t) x y + (if (x,y) = src then row t 0 + 1 else 0) := by
  induction t with
  | zero =>
    by_cases h : (x,y) = src
    · simp [U, p_init, row, A, h]
    · simp [U, p_init, A, h, Ne.symm h]
  | succ t ih =>
    rw [row_next]
    by_cases ht : (p t).2 = 0
    · have he : p t ≠ (x,y) := by simp [Prod.ext_iff, ht]; omega
      rw [if_neg he] at ih
      rw [U_restart ht, (restart ht).1, if_pos ht]
      by_cases h : (x,y) = src
      · rw [if_pos h] at ih
        rw [if_pos h, if_pos h.symm]
        omega
      · rw [if_neg h] at ih
        rw [if_neg h, if_neg (Ne.symm h)]
        omega
    · rw [U_step ht, A_move ht, if_neg ht]
      simp only [Nat.add_zero]
      omega

lemma source_balance (t : ℕ) :
    U t src + (if p t = src then 1 else 0) = A (U t) 0 1 + (row t 0 + 1) := by
  have h := balance t 0 1 le_rfl
  unfold src at *
  split_ifs at * <;> first | omega | contradiction

lemma U_below (t : ℕ) (x y : ℤ) (hy : y ≤ 0) : U t (x,y) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn := height_nonneg t
    have h : ¬ ((p t).2 ≠ 0 ∧ p t = (x,y)) := by
      rw [Prod.ext_iff]
      simp only
      omega
    rw [U, if_neg h, ih]

lemma origin (t : ℕ) :
    c (row (t+1) 0) 0 = A (U t) 0 0 := by
  induction t with
  | zero =>
    rw [row_next 0]
    simp [row, p_init, src, c, U, A]
  | succ t ih =>
    rw [counted (t+1), ih]
    by_cases ht : (p t).2 = 0
    · simp [(restart ht).1, src, U_restart ht]
    · exact (A_move ht 0 0).symm

lemma zeros (t : ℕ) : c (row (t+1) 0) 0 = (U t src + 3)/4 := by
  rw [origin]
  simp [A, src, U_axis, U_below t 0 (-1) (by decide)]

def Good (k : ℕ) (u : Point → ℕ) : Prop :=
  (∀ x : ℤ, u (x,0) = 0) ∧ u src = 4*k+1 ∧
    ∀ x y : ℤ, 1 ≤ y → (x,y) ≠ src → A u x y ≤ u (x,y)

def values (k : ℕ) : Set ℕ :=
  {z | ∃ u : Point → ℕ, Good k u ∧ A u 0 1 = z}

noncomputable def M (k : ℕ) : ℕ := sInf (values k)

/- At a putative first excess departure, the earlier incoming count
   is already at most the proposed departure budget there. -/
lemma least {k : ℕ} {u : Point → ℕ} (hu : Good k u)
    (t : ℕ) (h : U t src ≤ 4*k+1) : ∀ v, U t v ≤ u v := by
  induction t with
  | zero => intro q; exact Nat.zero_le _
  | succ t ih =>
    specialize ih ((U_growth t src).trans h)
    rintro ⟨x,y⟩
    by_cases he : (x,y) = src
    · rw [he, hu.2.1]
      exact h
    by_cases ht : (p t).2 = 0
    · rw [U_restart ht]
      exact ih _
    rw [U_step ht]
    by_cases hv : p t = (x,y)
    · have hy : 1 ≤ y := by
        have hn := height_nonneg t
        rw [hv] at ht hn
        change y ≠ 0 at ht
        change 0 ≤ y at hn
        omega
      have ha := balance t x y hy
      rw [if_pos hv, if_neg he, Nat.add_zero] at ha
      rw [if_pos hv, ha]
      exact (A_mono ih x y).trans (hu.2.2 x y hy he)
    · rw [if_neg hv, Nat.add_zero]
      exact ih _

lemma optimal {k t : ℕ} (hs : U t src = 4*k+1) (h0 : (p t).2 = 0) :
    M k = A (U t) 0 1 := by
  have ht : Good k (U t) := by
    refine ⟨U_axis t, hs, ?_⟩
    intro x y hy he
    have hb := balance t x y hy
    rw [if_neg he, Nat.add_zero] at hb
    have hp : p t ≠ (x,y) := by simp [Prod.ext_iff, h0]; omega
    rw [if_neg hp] at hb
    omega
  have hm : A (U t) 0 1 ∈ values k := ⟨U t, ht, rfl⟩
  refine le_antisymm (Nat.sInf_le hm) ?_
  obtain ⟨u, hu, he⟩ := Nat.sInf_mem (show (values k).Nonempty from ⟨_, hm⟩)
  rw [show M k = A u 0 1 from he.symm]
  exact A_mono (least hu t hs.le) 0 1

lemma fires (k : ℕ) : ∃ t, U t src = 4*k ∧ p t = src := by
  obtain ⟨t, ht⟩ := many_landings (4*k)
  have hu : 4*k < U t src := by
    have h := source_balance t
    split at h <;> omega
  clear ht
  induction t with
  | zero => simp [U] at hu
  | succ t ih =>
    by_cases h : 4*k < U t src
    · exact ih h
    rw [U] at hu
    split at hu
    · rename_i he
      exact ⟨t, by omega, he.2⟩
    · omega

lemma at_zero {t k : ℕ} (hu : U t src = 4*k) (hp : p t = src) :
    p (t+1) = (0,0) ∧ U (t+1) src = 4*k+1 ∧ row (t+1) 0 = row t 0 := by
  have ht : (p t).2 ≠ 0 := by simp [hp, src]
  have hr : r t (p t) = 0 := by rw [arrow, hp, hu]; omega
  rw [(move ht).1, hr, U_step ht, if_pos hp, hu, row_next, if_neg ht, hp]
  norm_num [src, dir]

lemma threshold (n k : ℕ) : k+1 ≤ c n 0 ↔ 4*k+1 ≤ n + M k := by
  obtain ⟨t,hu,hp⟩ := fires k
  obtain ⟨hz,hf,hr⟩ := at_zero hu hp
  have h0 : (p (t+1)).2 = 0 := by rw [hz]
  have hn : p (t+1) ≠ src := by simp [hz, src]
  have hm := source_balance (t+1)
  rw [if_neg hn, hf, ← optimal hf h0, hr] at hm
  have before := zeros t
  rw [hr, hu] at before
  have after := zeros (t+1)
  rw [row_next (t+1), if_pos h0, hr, hf] at after
  by_cases h : n ≤ row t 0
  · have := c_mono h
    omega
  · have := c_mono (show row t 0 + 1 ≤ n by omega)
    omega

end RotorClock

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  exact RotorClock.threshold
