import OMAStatements.S_oeis_a279877_c2

-- Credit: @Hiphex
-- In the moving background, the disturbed diamond grows by one every two
-- stages. Its axis remains completely filled after the fourth stage.
namespace Rule213Dotty
open OMA.S_oeis_a279877_c2 Finset PowerSeries

def count4 (l r d u : Bool) : ℕ := l.toNat + r.toNat + d.toNat + u.toNat

def F (c l r d u : Bool) : Bool :=
  if c then decide (count4 l r d u ≠ 3) else l && r && d && u

def G (c l r d u : Bool) : Bool :=
  if c then l || r || d || u else decide (count4 l r d u = 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem f_rule (c l r d u : Bool) :
    (!(Nat.testBit 213 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)))) =
      F c l r d u := by
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem g_rule (c l r d u : Bool) :
    Nat.testBit 213 ((!c).toNat + 2 * ((!l).toNat + (!r).toNat + (!d).toNat + (!u).toNat)) =
      G c l r d u := by
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> decide

def E (k : ℕ) (x y : ℤ) := state (2*k) x y
def O (k : ℕ) (x y : ℤ) := !(state (2*k+1) x y)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem o_step (k : ℕ) (x y : ℤ) :
    O k x y = F (E k x y) (E k (x-1) y) (E k (x+1) y)
      (E k x (y-1)) (E k x (y+1)) := by
  unfold O E
  rw [state]
  unfold step
  exact f_rule _ _ _ _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem e_step (k : ℕ) (x y : ℤ) :
    E (k+1) x y = G (O k x y) (O k (x-1) y) (O k (x+1) y)
      (O k x (y-1)) (O k x (y+1)) := by
  unfold E
  rw [show 2*(k+1)=2*k+1+1 by omega, state]
  unfold step O
  simpa using g_rule (!(state (2*k+1) x y)) (!(state (2*k+1) (x-1) y))
    (!(state (2*k+1) (x+1) y)) (!(state (2*k+1) x (y-1))) (!(state (2*k+1) x (y+1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem refl_y (n : ℕ) (x y : ℤ) : state n x (-y) = state n x y := by
  induction n generalizing x y with
  | zero => simp [state]
  | succ n ih =>
    change step (state n) x (-y) = step (state n) x y
    unfold step
    rw [ih x y, ih (x-1) y, ih (x+1) y,
      show -y-1=-(y+1) by ring, show -y+1=-(y-1) by ring,
      ih x (y+1), ih x (y-1)]
    congr 1
    omega

def rad (x y : ℤ) : ℕ := x.natAbs + y.natAbs

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem outsideF (s : ℤ → ℤ → Bool) (k : ℕ)
    (h : ∀ x y, k < rad x y → s x y = false) :
    ∀ x y, k < rad x y →
      F (s x y) (s (x-1) y) (s (x+1) y) (s x (y-1)) (s x (y+1)) = false := by
  intro x y hr
  rw [h x y hr]
  by_cases hx : 0 ≤ x
  · rw [h (x+1) y (by unfold rad at *; omega)]
    simp [F]
  · rw [h (x-1) y (by unfold rad at *; omega)]
    simp [F]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem outsideG (s : ℤ → ℤ → Bool) (k : ℕ)
    (h : ∀ x y, k < rad x y → s x y = false) :
    ∀ x y, k+1 < rad x y →
      G (s x y) (s (x-1) y) (s (x+1) y) (s x (y-1)) (s x (y+1)) = false := by
  intro x y hr
  rw [h x y (by omega), h (x-1) y (by unfold rad at *; omega),
    h (x+1) y (by unfold rad at *; omega), h x (y-1) (by unfold rad at *; omega),
    h x (y+1) (by unfold rad at *; omega)]
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem suppE (k : ℕ) : ∀ x y, k < rad x y → E k x y = false := by
  induction k with
  | zero =>
    intro x y h
    unfold E rad at *
    simp [state]
    omega
  | succ k ih =>
    intro x y h
    rw [e_step]
    exact outsideG (O k) k (fun u v hv => by rw [o_step]; exact outsideF (E k) k ih u v hv) x y h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem suppO (k : ℕ) : ∀ x y, k < rad x y → O k x y = false := by
  intro x y h
  rw [o_step]
  exact outsideF (E k) k (suppE k) x y h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem fillO (k : ℕ) (hk : 2 ≤ k) (h : ∀ x : ℤ, x.natAbs ≤ k → E k x 0 = true) :
    ∀ x : ℤ, x.natAbs ≤ k → O k x 0 = true := by
  intro x hx
  rw [o_step, h x hx]
  by_cases hi : x.natAbs < k
  · rw [h (x-1) (by omega), h (x+1) (by omega)]
    have eq : E k x (0-1) = E k x (0+1) := by
      unfold E
      simpa using refl_y (2*k) x 1
    rw [eq]
    cases E k x (0+1) <;> decide
  · have hbound : x.natAbs = k := by omega
    rw [suppE k x (0-1) (by unfold rad; omega),
      suppE k x (0+1) (by unfold rad; omega)]
    by_cases hxpos : 0 ≤ x
    · rw [h (x-1) (by omega), suppE k (x+1) 0 (by unfold rad; omega)]
      decide
    · rw [h (x+1) (by omega), suppE k (x-1) 0 (by unfold rad; omega)]
      decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem fillNext (k : ℕ) (hk : 2 ≤ k) (h : ∀ x : ℤ, x.natAbs ≤ k → O k x 0 = true) :
    ∀ x : ℤ, x.natAbs ≤ k+1 → E (k+1) x 0 = true := by
  intro x hx
  rw [e_step]
  by_cases hi : x.natAbs ≤ k
  · rw [h x hi]
    by_cases hxpos : 0 < x
    · rw [h (x-1) (by omega)]
      simp [G]
    · rw [h (x+1) (by omega)]
      simp [G]
  · have hb : x.natAbs = k+1 := by omega
    rw [suppO k x 0 (by unfold rad; omega),
      suppO k x (0-1) (by unfold rad; omega),
      suppO k x (0+1) (by unfold rad; omega)]
    by_cases hxpos : 0 ≤ x
    · rw [h (x-1) (by omega), suppO k (x+1) 0 (by unfold rad; omega)]
      decide
    · rw [h (x+1) (by omega), suppO k (x-1) 0 (by unfold rad; omega)]
      decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem fillE (k : ℕ) (hk : 2 ≤ k) :
    ∀ x : ℤ, x.natAbs ≤ k → E k x 0 = true := by
  obtain ⟨m,rfl⟩ : ∃ m, k=m+2 := ⟨k-2,by omega⟩
  induction m with
  | zero =>
    intro x hx
    have h1 : -2 ≤ x := by omega
    have h2 : x ≤ 2 := by omega
    interval_cases x <;> decide +kernel
  | succ m ih =>
    have h := fillNext (m+2) (by omega) (fillO (m+2) (by omega) (ih (by omega)))
    simpa only [show (m+1)+2=m+2+1 by omega] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem axisE (k : ℕ) (hk : 2 ≤ k) (x : ℤ) :
    E k x 0 = decide (x.natAbs ≤ k) := by
  by_cases h : x.natAbs ≤ k
  · rw [fillE k hk x h, decide_eq_true h]
  · rw [suppE k x 0 (by unfold rad; omega), decide_eq_false h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem axisO (k : ℕ) (hk : 2 ≤ k) (x : ℤ) :
    O k x 0 = decide (x.natAbs ≤ k) := by
  by_cases h : x.natAbs ≤ k
  · rw [fillO k hk (fillE k hk) x h, decide_eq_true h]
  · rw [suppO k x 0 (by unfold rad; omega), decide_eq_false h]

def R (k : ℕ) : ℤ := ∑ i ∈ range k, (10 : ℤ)^i

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem Rstep (k : ℕ) : R (k+1) = R k + 10^k := Finset.sum_range_succ _ _

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem Rmul (k : ℕ) : 9 * R k = 10^k-1 := by
  induction k with
  | zero => norm_num [R]
  | succ k ih =>
    rw [Rstep,pow_succ]
    linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem sumA (n : ℕ) : (a n : ℤ) =
    ∑ i ∈ range (n+1), ((state n (-(i : ℤ)) 0).toNat : ℤ) * (10 : ℤ)^i := by
  unfold a
  push_cast
  rw [← Finset.sum_range_reflect (fun i => ((state n (-(i : ℤ)) 0).toNat : ℤ) * (10:ℤ)^i)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using Nat.le_of_lt_succ (mem_range.mp hi)
  have h : (i : ℤ) - n = -((n-i : ℕ) : ℤ) := by omega
  simpa only [Nat.add_sub_cancel, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem avalE (k : ℕ) (hk : 2 ≤ k) : (a (2*k) : ℤ) = R (k+1) := by
  rw [sumA]
  unfold R
  have hs : (range (2*k+1)).filter (fun i => i ≤ k) = range (k+1) := by
    ext i
    simp
    omega
  rw [← hs]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  change ((E k (-(i:ℤ)) 0).toNat : ℤ) * 10^i = _
  rw [axisE k hk]
  by_cases h : i ≤ k <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem avalO (k : ℕ) (hk : 2 ≤ k) : (a (2*k+1) : ℤ) = R (2*k+2) - R (k+1) := by
  rw [sumA]
  unfold R
  have hs : (range (2*k+2)).filter (fun i => i ≤ k) = range (k+1) := by
    ext i
    simp
    omega
  rw [← hs, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := axisO k hk (-(i:ℤ))
  unfold O at hh
  have ee : state (2*k+1) (-(i:ℤ)) 0 = !decide (i ≤ k) := by
    have hh2 := congrArg Bool.not hh
    simpa using hh2
  rw [ee]
  by_cases h : i ≤ k <;> simp [h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem even_formula (k : ℕ) (hk : 2 ≤ k) : 9*(a (2*k) : ℤ) = 10^(k+1)-1 := by
  rw [avalE k hk,Rmul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem odd_formula (k : ℕ) (hk : 2 ≤ k) : 9*(a (2*k+1) : ℤ) = 10^(2*k+2)-10^(k+1) := by
  rw [avalO k hk, mul_sub,Rmul,Rmul]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem rec_even (m : ℕ) :
    (a (2*(m+5)) : ℤ) = 111*a (2*(m+4)) - 1110*a (2*(m+3)) + 1000*a (2*(m+2)) := by
  have h0 := even_formula (m+5) (by omega)
  have h1 := even_formula (m+4) (by omega)
  have h2 := even_formula (m+3) (by omega)
  have h3 := even_formula (m+2) (by omega)
  simp only [show m+5+1=m+6 by omega, show m+4+1=m+5 by omega,
    show m+3+1=m+4 by omega, show m+2+1=m+3 by omega, pow_add] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem rec_odd (m : ℕ) :
    (a (2*(m+5)+1) : ℤ) = 111*a (2*(m+4)+1) - 1110*a (2*(m+3)+1) + 1000*a (2*(m+2)+1) := by
  have h0 := odd_formula (m+5) (by omega)
  have h1 := odd_formula (m+4) (by omega)
  have h2 := odd_formula (m+3) (by omega)
  have h3 := odd_formula (m+2) (by omega)
  rw [show 2*(m+5)+2=2*m+12 by omega, show m+5+1=m+6 by omega] at h0
  rw [show 2*(m+4)+2=2*m+10 by omega, show m+4+1=m+5 by omega] at h1
  rw [show 2*(m+3)+2=2*m+8 by omega, show m+3+1=m+4 by omega] at h2
  rw [show 2*(m+2)+2=2*m+6 by omega, show m+2+1=m+3 by omega] at h3
  simp only [pow_add] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av0 : (a 0 : ℤ) = 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av1 : (a 1 : ℤ) = 10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av2 : (a 2 : ℤ) = 10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av3 : (a 3 : ℤ) = 1100 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av4 : (a 4 : ℤ) = 111 := by
  have h := even_formula 2 (by decide)
  norm_num at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av5 : (a 5 : ℤ) = 111000 := by
  have h := odd_formula 2 (by decide)
  norm_num at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av6 : (a 6 : ℤ) = 1111 := by
  have h := even_formula 3 (by decide)
  norm_num at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av7 : (a 7 : ℤ) = 11110000 := by
  have h := odd_formula 3 (by decide)
  norm_num at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av8 : (a 8 : ℤ) = 11111 := by
  have h := even_formula 4 (by decide)
  norm_num at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem av9 : (a 9 : ℤ) = 1111100000 := by
  have h := odd_formula 4 (by decide)
  norm_num at h
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem rec_all (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 111*a (n-2) - 1110*a (n-4) + 1000*a (n-6) := by
  by_cases h : n=9
  · subst n
    norm_num [av9,av7,av5,av3]
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, n=2*(m+5) ∨ n=2*(m+5)+1 := ⟨(n-10)/2,by omega⟩
    rcases hm with rfl | rfl
    · rw [show 2*(m+5)-2=2*(m+4) by omega,show 2*(m+5)-4=2*(m+3) by omega,
        show 2*(m+5)-6=2*(m+2) by omega]
      exact rec_even m
    · rw [show 2*(m+5)+1-2=2*(m+4)+1 by omega,show 2*(m+5)+1-4=2*(m+3)+1 by omega,
        show 2*(m+5)+1-6=2*(m+2)+1 by omega]
      exact rec_odd m

def cf (n : ℕ) : Prop :=
    (a n : ℤ) - 111 * (if 2 ≤ n then (a (n-2) : ℤ) else 0)
    + 1110 * (if 4 ≤ n then (a (n-4) : ℤ) else 0)
    - 1000 * (if 6 ≤ n then (a (n-6) : ℤ) else 0) =
      (if n=0 then 1 else 0) + 10*(if n=1 then 1 else 0)
      -101*(if n=2 then 1 else 0) -10*(if n=3 then 1 else 0)
      +111*(if n=4 then 1 else 0) -1110*(if n=6 then 1 else 0)
      +1000*(if n=8 then 1 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem coeffs (n : ℕ) : cf n := by
  by_cases hn : n ≤ 8
  · interval_cases n <;> unfold cf <;> norm_num [av0,av1,av2,av3,av4,av5,av6,av7,av8]
  · unfold cf
    have h := rec_all n (by omega)
    rw [if_pos (show 2≤n by omega),if_pos (show 4≤n by omega),if_pos (show 6≤n by omega)]
    rw [if_neg (show n≠0 by omega),if_neg (show n≠1 by omega),if_neg (show n≠2 by omega),
      if_neg (show n≠3 by omega),if_neg (show n≠4 by omega),if_neg (show n≠6 by omega),if_neg (show n≠8 by omega)]
    linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 10 * X ^ 2)) =
      1 + 10 * X - 101 * X ^ 2 - 10 * X ^ 3 + 111 * X ^ 4 - 1110 * X ^ 6 + 1000 * X ^ 8 := by
  let S : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ))
  have hd : S * ((1-X)*(1+X)*(1-10*X)*(1+10*X)*(1-10*X^2)) =
      S - (111:ℕ) • (S*X^2) + (1110:ℕ) • (S*X^4) - (1000:ℕ) • (S*X^6) := by
    simp only [nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hp : (1+10*X-101*X^2-10*X^3+111*X^4-1110*X^6+1000*X^8 : ℤ⟦X⟧) =
      1+(10:ℕ)•X-(101:ℕ)•X^2-(10:ℕ)•X^3+(111:ℕ)•X^4-(1110:ℕ)•X^6+(1000:ℕ)•X^8 := by
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
  change S * _ = _
  rw [hd,hp]
  ext n
  have h := coeffs n
  unfold cf at h
  simp only [map_add,map_sub,map_nsmul]
  simp only [coeff_mul_X_pow',coeff_mk, coeff_one,coeff_X,coeff_X_pow,nsmul_eq_mul,Nat.cast_ofNat,S]
  linarith

end Rule213Dotty

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a279877_c2.main :=
  ⟨Rule213Dotty.rec_all, Rule213Dotty.gf⟩
