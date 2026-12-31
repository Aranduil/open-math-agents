import OMAReductions.R_oeis_a394957_R1_H2_R2

-- Reduction oeis-a394957.R1.H2.R2.H2.R2 of step oeis-a394957.R1.H2.R2.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a394957_R1_H2_R2_H2_R2


-- The product comparison, after cancelling factorials, is a comparison
-- of two binomial coefficients. The sign s handles both directions.
private theorem mirrorRatio (w x j : ℕ) (s : ℤ) (hw : j ≤ w) (hx : j < x)
    (hs : ∀ v : ℕ, v < j → 0 < s * ((x : ℤ)^2 - (2*w + x + (v : ℤ)*(v-1))))
    (hj : 0 < j) :
    0 < s * (((x : ℤ)-j) * ↑((w+x).choose j) - ((x : ℤ)+j) * ↑(w.choose j)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hi : 0 ≤ s * (((x : ℤ)-j) * ↑((w+x).choose j) - ((x : ℤ)+j) * ↑(w.choose j)) := by
      rcases Nat.eq_zero_or_pos j with hz | hp
      · simp [hz]
      · exact (ih (by omega) (by omega) (fun v hv => hs v (by omega)) hp).le
    have h₁ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (w+x) j)
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq w j)
    push_cast [Nat.cast_sub (show j ≤ w+x by omega), Nat.cast_sub (show j ≤ w by omega)] at h₁ h₂
    have hc : (0 : ℤ) < ↑(w.choose j) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hp := mul_pos (mul_pos (show (0 : ℤ) < x by omega) hc) (hs j (by omega))
    have hq := mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ x-j-1 by omega)
      (show (0 : ℤ) ≤ w+x-j by omega)) hi
    apply pos_of_mul_pos_right (a := ((j : ℤ)+1)*((x : ℤ)-j)) _
      (mul_nonneg (by omega) (by omega))
    push_cast
    calc
      0 < _ := add_pos_of_nonneg_of_pos hq hp
      _ = _ := by
        linear_combination -s * ((x : ℤ)-j) * ((x : ℤ)-j-1) * h₁ +
          s * ((x : ℤ)-j) * ((x : ℤ)+j+1) * h₂

private theorem mirrorDelta (n k : ℕ) (h : k ≤ n) :
    ((n : ℤ)+1) * (↑(n.choose (k+1)) - ↑(n.choose k) : ℤ) =
      ((n : ℤ)-2*k-1) * ↑((n+1).choose (k+1)) := by
  have h₁ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n (k+1))
  have h₂ := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n k)
  push_cast [Nat.cast_sub h] at h₁ h₂
  linear_combination h₁ - h₂

private theorem mirrorSigned (n k u x : ℕ) (s : ℤ) (hu : 0 < u) (hx : u < x)
    (hn : n = 2*k+1+u+x)
    (hs : ∀ v : ℕ, v < u → 0 < s * ((x : ℤ)^2 - ((n : ℤ)+u+1+(v : ℤ)*(v-1)))) :
    0 < s * ((↑(n.choose k) + ↑(n.choose (k+u+1)) : ℤ) -
      (↑(n.choose (k+1)) + ↑(n.choose (k+u)) : ℤ)) := by
  have hratio := mirrorRatio (k+u+1) x u s (by omega) hx (by
    rw [show 2*((k+u+1 : ℕ) : ℤ) + x = (n : ℤ)+u+1 by omega]
    exact hs) hu
  have hc := Nat.choose_mul (n := n+1) (k := k+u+1) (s := k+1) (by omega)
  have he : (k+u+1).choose (k+1) = (k+u+1).choose u := by
    rw [show k+u+1 = k+1+u by omega]
    exact Nat.choose_symm_add
  rw [he, show n+1-(k+1) = k+u+1+x by omega, show k+u+1-(k+1) = u by omega] at hc
  have hm := congrArg (Nat.cast : ℕ → ℤ) hc
  push_cast at hm
  have h₁ := mirrorDelta n k (by omega)
  have h₂ := mirrorDelta n (k+u) (by omega)
  rw [show (n : ℤ)-2*k-1 = (x : ℤ)+u by omega] at h₁
  rw [show (n : ℤ)-2*↑(k+u)-1 = (x : ℤ)-u by omega] at h₂
  have hp : (0 : ℤ) < ↑((n+1).choose (k+1)) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq : (0 : ℤ) < ↑((k+u+1).choose u) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply pos_of_mul_pos_right (a := ((n : ℤ)+1) * ↑((k+u+1).choose u)) _
    (mul_nonneg (by omega) hq.le)
  calc
    0 < _ := mul_pos hp hratio
    _ = _ := by
      linear_combination s * ↑((k+u+1).choose u) * h₁ - s * ↑((k+u+1).choose u) * h₂ -
        s * ((x : ℤ)-u) * hm

theorem mirrorStep (n k u x : ℕ) (hu : 0 < u) (hx : u < x) (hn : n = 2*k+1+u+x) :
    (x^2 < n+u+1 → n.choose (k+1) + n.choose (k+u) > n.choose k + n.choose (k+u+1)) ∧
    (n+u^2+2 < x^2 → n.choose (k+1) + n.choose (k+u) < n.choose k + n.choose (k+u+1)) := by
  constructor
  · intro hl
    have h := mirrorSigned n k u x (-1) hu hx hn (by
      intro v hv
      have hl' : (x : ℤ)^2 < (n : ℤ)+u+1 := by exact_mod_cast hl
      have hv' : (0 : ℤ) ≤ (v : ℤ)*(v-1) := by
        rcases Nat.eq_zero_or_pos v with h | h
        · simp [h]
        · exact mul_nonneg (by omega) (by omega)
      linarith only [hl', hv'])
    omega
  · intro hr
    have h := mirrorSigned n k u x 1 hu hx hn (by
      intro v hv
      have hr' : (n : ℤ)+(u : ℤ)^2+2 < (x : ℤ)^2 := by exact_mod_cast hr
      have hv' : (v : ℤ)*(v-1) ≤ ((u : ℤ)-1)*((u : ℤ)-1) :=
        (mul_le_mul_of_nonneg_left (show (v : ℤ)-1 ≤ v by omega) (by omega)).trans
          (mul_self_le_mul_self (by omega) (by omega))
      linarith only [hr', hv', show (0 : ℤ) < u by omega])
    omega

private theorem gapMassStep (n k : ℕ) (hk : 2*(k+1) ≤ n) :
    (n+1)*n.choose k + (n-2*k-1)*(n+1).choose (k+1) = (n+1)*n.choose (k+1) := by
  rw [Nat.add_one_mul_choose_eq n k, Nat.mul_comm (n-2*k-1), ← Nat.mul_add,
    show k+1+(n-2*k-1) = n+1-(k+1) by omega, Nat.mul_comm (n+1), Nat.choose_mul_succ_eq]

private theorem gapMassIncreasing {n i j : ℕ} (hij : i < j) (hj : 2*j ≤ n) :
    n.choose i < n.choose j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs : n.choose j < n.choose (j+1) := by
      have h := gapMassStep n j hj
      have hp := Nat.mul_pos (show 0 < n-2*j-1 by omega)
        (Nat.choose_pos (show j+1 ≤ n+1 by omega))
      apply (Nat.mul_lt_mul_left (show 0 < n+1 by omega)).mp
      omega
    rcases eq_or_lt_of_le (show i ≤ j by omega) with he | hlt
    · exact he.symm ▸ hs
    · exact lt_trans (ih hlt (by omega)) hs

private theorem gapMassMono {n i j : ℕ} (hij : i ≤ j) (hj : 2*j ≤ n) :
    n.choose i ≤ n.choose j := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (gapMassIncreasing h hj).le

-- The weight n-2*k-1 sums to a*(n-2*i-a) on [i,i+a).
private theorem gapMassSegment (n i a l u : ℕ) (hl : l ≤ i+1) (hu : i+a ≤ u)
    (hun : 2*u ≤ n) :
    (n+1)*n.choose i + a*(n-2*i-a)*(n+1).choose l ≤ (n+1)*n.choose (i+a) ∧
    (n+1)*n.choose (i+a) ≤ (n+1)*n.choose i + a*(n-2*i-a)*(n+1).choose u := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    have hs := gapMassStep n (i+a) (by omega)
    have hw : (a+1)*(n-2*i-(a+1)) = a*(n-2*i-a) + (n-2*(i+a)-1) := by
      rw [show n-2*i-a = n-2*(i+a)-1+a+1 by omega,
        show n-2*i-(a+1) = n-2*(i+a)-1+a by omega]
      ring
    have h₃ := Nat.mul_le_mul_left (n-2*(i+a)-1)
      (gapMassMono (n := n+1) (i := l) (j := i+a+1) (by omega) (by omega))
    have h₄ := Nat.mul_le_mul_left (n-2*(i+a)-1)
      (gapMassMono (n := n+1) (i := i+a+1) (j := u) (by omega) (by omega))
    simp only [← Nat.add_assoc i a 1, hw, Nat.add_mul (a*(n-2*i-a))]
    omega

-- In the increasing half of the row, n ≤ 2*(n+1-k) bounds each relative drop.
private theorem gapMassDropStep (n k : ℕ) (hk : 2*(k+1) ≤ n) :
    n*((n+1).choose (k+1) - (n+1).choose k) ≤ 2*(n-2*k)*(n+1).choose (k+1) := by
  have h : (n+1-k)*(n+1).choose k = (k+1)*(n+1).choose (k+1) := by
    rw [Nat.mul_comm (n+1-k), ← Nat.choose_mul_succ_eq, Nat.mul_comm _ (n+1),
      Nat.add_one_mul_choose_eq, Nat.mul_comm (k+1)]
  calc
    _ ≤ 2*(n+1-k)*((n+1).choose (k+1) - (n+1).choose k) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2*((n+1-k)*(n+1).choose (k+1) - (k+1)*(n+1).choose (k+1)) := by
      rw [Nat.mul_assoc, Nat.mul_sub_left_distrib (n+1-k), h]
    _ = _ := by
      rw [← Nat.mul_sub_right_distrib, show n+1-k-(k+1) = n-2*k by omega, Nat.mul_assoc]

private theorem gapMassDrop (n i d : ℕ) (hi : 2*(i+d) ≤ n) :
    n*((n+1).choose (i+d) - (n+1).choose i) ≤ 2*d*(n-2*i)*(n+1).choose (i+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hm := gapMassMono (n := n+1) (i := i) (j := i+d) (by omega) (by omega)
    have hs := gapMassMono (n := n+1) (i := i+d) (j := i+d+1) (by omega) (by omega)
    rw [← Nat.add_assoc i d 1]
    calc
      _ = n*((n+1).choose (i+d+1) - (n+1).choose (i+d)) +
          n*((n+1).choose (i+d) - (n+1).choose i) := by
        rw [← Nat.mul_add, Nat.sub_add_sub_cancel hs hm]
      _ ≤ 2*(n-2*(i+d))*(n+1).choose (i+d+1) + 2*d*(n-2*i)*(n+1).choose (i+d) :=
        Nat.add_le_add (gapMassDropStep n (i+d) (by omega)) (ih (by omega))
      _ ≤ 2*(n-2*i)*(n+1).choose (i+d+1) + 2*d*(n-2*i)*(n+1).choose (i+d+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega)))
          (Nat.mul_le_mul_left _ hs)
      _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem gapMass (n i d a c t : ℕ) (hn : 400 < n) (ha : 0 < a) (hc : 0 < c)
    (hac : a+c ≤ d) (ht : n = 2*(i+d)+t)
    (he : n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-c)) :
    c*(t+c) < a*(t+2*d-a) ∧ n*(a*(t+2*d-a) - c*(t+c)) ≤ 2*a*(t+2*d-a)*d*(t+2*d) := by
  have hl := gapMassSegment n i a i (i+a) (by omega) le_rfl (by omega)
  have hr := gapMassSegment n (i+d-c) c (i+d-c+1) (i+d) le_rfl (by omega) (by omega)
  rw [show n-2*i-a = t+2*d-a by omega] at hl
  rw [show n-2*(i+d-c)-c = t+c by omega, show i+d-c+c = i+d by omega] at hr
  have he' := congrArg (fun b : ℕ => (n+1)*b) he
  simp only [Nat.mul_add] at he'
  constructor
  · have hm := gapMassIncreasing (n := n+1) (i := i+a) (j := i+d-c+1) (by omega) (by omega)
    have hp : 0 < c*(t+c) := by positivity
    apply Nat.lt_of_mul_lt_mul_right (a := (n+1).choose (i+a))
    exact lt_of_lt_of_le ((Nat.mul_lt_mul_left hp).mpr hm) (by omega)
  · have h : a*(t+2*d-a)*(n+1).choose i ≤ c*(t+c)*(n+1).choose (i+d) := by omega
    have hd := gapMassDrop n i d (by omega)
    rw [show n-2*i = t+2*d by omega] at hd
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show i+d ≤ n+1 by omega))
    calc
      _ = n*(a*(t+2*d-a)*(n+1).choose (i+d) - c*(t+c)*(n+1).choose (i+d)) := by
        rw [Nat.mul_assoc n, Nat.mul_sub_right_distrib]
      _ ≤ n*(a*(t+2*d-a)*(n+1).choose (i+d) - a*(t+2*d-a)*(n+1).choose i) :=
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h _)
      _ = a*(t+2*d-a)*(n*((n+1).choose (i+d) - (n+1).choose i)) := by
        rw [← Nat.mul_sub_left_distrib, Nat.mul_left_comm n]
      _ ≤ a*(t+2*d-a)*(2*d*(t+2*d)*(n+1).choose (i+d)) := Nat.mul_le_mul_left _ hd
      _ = _ := by ring

-- Refine the comparison of increments suggested by @theopavlove (#1931674).
-- Pair the two blocks from the outside in. The coordinate x stays constant
-- and the distance u between paired increments decreases by two each time.
private theorem row_mono (n l r : ℕ) (hl : l ≤ r) (hr : r ≤ n / 2) :
    n.choose l ≤ n.choose r := by
  induction r, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem block_compare (n i d x m : ℕ) (hd : 2*m ≤ d) (hm : 0 < m)
    (hx : d ≤ x) (hn : n = 2*i+d+x) :
    (x^2 < n+(d-2*m)+2 → n.choose i + n.choose (i+d) < n.choose (i+m) + n.choose (i+d-m)) ∧
    (n+(d-1)^2+2 < x^2 → n.choose (i+m) + n.choose (i+d-m) < n.choose i + n.choose (i+d)) := by
  let f (k : ℕ) := n.choose (i+k) + n.choose (i+d-k)
  have step (k : ℕ) (hk : k < m) :
      (x^2 < n+(d-2*m)+2 → f k < f (k+1)) ∧
      (n+(d-1)^2+2 < x^2 → f (k+1) < f k) := by
    let u := d-2*k-1
    have hu : 0 < u := by dsimp [u]; omega
    have hu' : u < x := by dsimp [u]; omega
    have h := mirrorStep n (i+k) u x hu hu' (by dsimp [u]; omega)
    rw [show i+k+u+1 = i+d-k by dsimp [u]; omega,
        show i+k+u = i+d-(k+1) by dsimp [u]; omega, Nat.add_assoc i k 1] at h
    refine ⟨fun hlt => h.1 ?_, fun hgt => h.2 ?_⟩
    · dsimp [u]; omega
    · have := Nat.pow_le_pow_left (show u ≤ d-1 by dsimp [u]; omega) 2
      omega
  have aux (k : ℕ) (hk : k < m) :
      (x^2 < n+(d-2*m)+2 → f 0 < f (k+1)) ∧
      (n+(d-1)^2+2 < x^2 → f (k+1) < f 0) := by
    induction k with
    | zero => exact step 0 hk
    | succ k ih =>
      have b := ih (by omega)
      have s := step (k+1) hk
      exact ⟨fun h => (b.1 h).trans (s.1 h), fun h => (s.2 h).trans (b.2 h)⟩
  have b := aux (m-1) (by omega)
  rw [Nat.sub_add_cancel hm] at b
  simpa only [f, Nat.add_zero, Nat.sub_zero] using b

private theorem short_lower (n d a c t : ℕ) (hd : 7 ≤ d)
    (hac : a+c ≤ d) (h : a < c)
    (hm : c*(t+c) < a*(t+2*d-a))
    (hb : n*(a*(t+2*d-a)-c*(t+c)) ≤ 2*a*(t+2*d-a)*d*(t+2*d)) :
    t+2*d ≤ d^2 ∧ n ≤ d^6 := by
  have he : a*(t+2*d-a) + a*a = a*(t+2*d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hs : t+2*d ≤ d^2 := by
    have sq : 4*d*a ≤ d*d + 4*a*a := by nlinarith [sq_nonneg ((d:ℤ)-2*a)]
    have h1 : (a+1)*t ≤ c*t := Nat.mul_le_mul_right t h
    have h2 : a*a ≤ c*c := Nat.mul_le_mul h.le h.le
    have h3 : 4*d ≤ d*d := Nat.mul_le_mul_right d (by omega)
    nlinarith only [hm, he, sq, h1, h2, h3]
  refine ⟨hs, ?_⟩
  calc
    n ≤ n*(a*(t+2*d-a)-c*(t+c)) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := hb
    _ ≤ d*d^2*d*d^2 := Nat.mul_le_mul (Nat.mul_le_mul_right d
      (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans hs))) hs
    _ = d^6 := by ring

private theorem short_upper (n d a c t : ℕ) (hc : 0 < c) (hac : a+c ≤ d) (h : c < a)
    (hb : n*(a*(t+2*d-a)-c*(t+c)) ≤ 2*a*(t+2*d-a)*d*(t+2*d)) :
    n ≤ 2*a*d*(t+2*d-a) := by
  have he : a*(t+2*d-a) + a*a = a*(t+2*d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hmass : t+2*d ≤ a*(t+2*d-a)-c*(t+c) := by
    have hh : (c+1)*(t+2*d-a-(c+1)) ≤ a*(t+2*d-a-(c+1)) := Nat.mul_le_mul_right _ h
    have hsub : t+2*d-a-(c+1)+a+(c+1) = t+2*d := by omega
    have hk := congrArg (fun z => z * (c+1)) hsub
    have hl := congrArg (fun z => z * a) hsub
    have hm : (c+1)*(c+1) + c*c ≤ 2*d*c := by
      nlinarith [Nat.mul_le_mul_right c (show 2*c+1 ≤ d by omega)]
    apply Nat.le_sub_of_add_le
    nlinarith only [hh, hk, hl, hm, he]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t+2*d by omega)
  exact (Nat.mul_le_mul_left n hmass).trans (hb.trans_eq (by ring))


/-- The shorter lower gap. For fixed span this is a finite search. -/
def H1 : Prop := ∀ n i d a c t : ℕ, 400 < n → 7 ≤ d → 0 < a → a < c → a+c ≤ d →
  n = 2*(i+d)+t → n+1 < 3*(i+d) → t+2*d ≤ d^2 → n ≤ d^6 →
  (t+d)^2 ≤ n+(d-1)^2+2 → c*(t+c) < a*(t+2*d-a) →
  n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-c) →
  ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

/-- Equal gaps. The distance from a square is bounded in terms of the span alone. -/
def H2 : Prop := ∀ n i d a t : ℕ, 400 < n → 7 ≤ d → 0 < a → a+a ≤ d →
  n = 2*(i+d)+t → n+1 < 3*(i+d) →
  n+(d-2*a)+2 ≤ (t+d)^2 → (t+d)^2 ≤ n+(d-1)^2+2 →
  n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-a) →
  ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

/-- The shorter upper gap. For fixed gaps and span this stays away from the middle. -/
def H3 : Prop := ∀ n i d a c t : ℕ, 400 < n → 7 ≤ d → 0 < c → c < a → a+c ≤ d →
  n = 2*(i+d)+t → n+1 < 3*(i+d) → n ≤ 2*a*d*(t+2*d-a) →
  n+(d-2*c)+2 ≤ (t+d)^2 →
  n*(a*(t+2*d-a)-c*(t+c)) ≤ 2*a*(t+2*d-a)*d*(t+2*d) →
  n.choose i + n.choose (i+d) = n.choose (i+a) + n.choose (i+d-c) →
  ∃ z : ℕ, 4 ≤ z ∧ (n+4 = z^2 ∨ n+3 = z^2 ∨ n+2 = z^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a394957_R1_H2_R2.H2 := by
  intro h1 h2 h3 n i d a b hn ha hab hbd hj hj' hd he
  let c := d-b
  let t := n-2*(i+d)
  have hc : 0 < c := by dsimp [c]; omega
  have hac : a+c ≤ d := by dsimp [c]; omega
  have ht : n = 2*(i+d)+t := by dsimp [t]; omega
  rw [show i+b = i+d-c by dsimp [c]; omega] at he
  have low (h : c ≤ a) : n+(d-2*c)+2 ≤ (t+d)^2 := by
    by_contra! hh
    have hm := (block_compare n i d (t+d) c (by omega) hc (by omega) (by omega)).1 hh
    have hs := row_mono n (i+c) (i+a) (by omega) (by omega)
    omega
  have high (h : a ≤ c) : (t+d)^2 ≤ n+(d-1)^2+2 := by
    by_contra! hh
    have hm := (block_compare n i d (t+d) a (by omega) ha (by omega) (by omega)).2 hh
    have hs := row_mono n (i+d-c) (i+d-a) (by omega) (by omega)
    omega
  obtain ⟨hm, hb⟩ := gapMass n i d a c t hn ha hc hac ht he
  rcases lt_trichotomy a c with h | h | h
  · obtain ⟨hs, hr⟩ := short_lower n d a c t hd hac h hm hb
    exact h1 n i d a c t hn hd ha h hac ht hj' hs hr (high h.le) hm he
  · exact h2 n i d a t hn hd ha (by omega) ht hj' (by rw [h]; exact low h.ge)
      (high h.le) (by rw [h]; rwa [h] at he)
  · exact h3 n i d a c t hn hd hc h hac ht hj' (short_upper n d a c t hc hac h hb)
      (low h.le) hb he

end OMA.R_oeis_a394957_R1_H2_R2_H2_R2

