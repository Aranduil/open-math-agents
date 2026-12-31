import OMAReductions.R_oeis_a007063_R1_H1_R2_H1_R1_H1_R1

/-!
# Kimberling's expulsion array, rows 151 to 300

A certificate for all three entry positions per row. Each path reaches
the diagonal. We store v = 2*p+1, so a live step in row j sends v to
the absolute difference between 2*v and 4*j+3. At the diagonal this
gives 1, the encoding of zero. Once the original recurrence reaches zero,
the arithmetic continuation no longer matters.

Several successive pieces of the same path can be checked together.
Pack the entries at the start of the pieces in consecutive 34-bit fields.
The leading bit detects the direction of a subtraction. All shifts,
bounds and possible carries are justified below. A check equates the
end of each piece with the next entry, including the last endpoint.
-/

namespace Expulsion

def ones (n : Nat) := ((1 <<< (34*n)) - 1) / 17179869183
def laneStep (h d x : Nat) : Nat :=
  let v := Nat.sub (Nat.add h (Nat.mul 2 x)) d
  let top := Nat.land v h
  let mid := Nat.land v (Nat.sub top (Nat.shiftRight top 33))
  Nat.sub (Nat.add h (Nat.mul 2 mid)) v

def burst (h c a x : Nat) : Nat :=
  Nat.rec x (fun t v => laneStep h (Nat.add a (Nat.mul t c)) v) 32

def produce (h c a x : Nat) (blocks : Nat) : Nat :=
  Nat.rec x (fun t v => burst h c (Nat.add a (Nat.mul (Nat.mul 32 t) c)) v) blocks

def spread : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1,f => f 0 + 17179869184*spread n (fun i => f (i+1))

def digit (x i : ℕ) := x / 17179869184^i % 17179869184

private theorem step_digit (a b i : ℕ) (ha : a < 17179869184) :
    digit (a+17179869184*b) (i+1) = digit b i := by
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt ha, zero_add]

theorem spread_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    spread n f = spread n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [spread, spread, h 0 (by omega)]
    exact congrArg (fun z => g 0 + 17179869184*z) (ih fun i hi => h (i+1) (by omega))

theorem digit_spread {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 17179869184) (i : ℕ) (hi : i < n) :
    digit (spread n f) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [spread]
    cases i with
    | zero => simp [digit, Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      rw [step_digit _ _ _ (h 0 (by omega))]
      exact ih (f:=fun j => f (j+1)) (fun j hj => h (j+1) (by omega)) i (by omega)

theorem spread_add (n : ℕ) (f g : ℕ → ℕ) :
    spread n f + spread n g = spread n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [spread, spread, spread, ← ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem spread_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
    spread n f - spread n g = spread n (fun i => f i - g i) := by
  have he : spread n (fun i => f i - g i) + spread n g = spread n f := by
    rw [spread_add]
    exact spread_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem spread_mul (n : ℕ) (f : ℕ → ℕ) (c : ℕ) :
    c*spread n f = spread n (fun i => c*f i) := by
  induction n generalizing f with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread, spread, ← ih (fun i => f (i+1))]
    ring

theorem ones_val (n : ℕ) : ones n = spread n (fun _ => 1) := by
  have hx : (1:ℕ) <<< (34*n) = 17179869184^n := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]; rfl
  have hr : 17179869184^n = 1 + 17179869183 * spread n (fun _ => 1) := by
    clear hx
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih, spread]
      ring
  unfold ones
  rw [hx, hr, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

private theorem and_split (x y s t : ℕ) (hx : x < 17179869184) (hy : y < 17179869184) :
    ((x+17179869184*s) &&& (y+17179869184*t)) = (x &&& y)+17179869184*(s &&& t) := by
  have he (u v : ℕ) : (u &&& v) = ((u%17179869184) &&& (v%17179869184)) + 17179869184*((u/17179869184) &&& (v/17179869184)) := by
    have ha : (u &&& v) % 17179869184 = (u%17179869184) &&& (v%17179869184) :=
      Nat.and_mod_two_pow (n:=34)
    have hb : (u &&& v) / 17179869184 = (u/17179869184) &&& (v/17179869184) := by
      have hw := Nat.shiftRight_and_distrib (i:=34) (a:=u) (b:=v)
      simp only [Nat.shiftRight_eq_div_pow] at hw
      exact hw
    rw [← ha, ← hb, Nat.mod_add_div]
  rw [he, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_div_left _ _ (by decide),
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.div_eq_of_lt hx,
    Nat.div_eq_of_lt hy, zero_add, zero_add]

theorem spread_and {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < 17179869184)
    (hg : ∀ i < n, g i < 17179869184) :
    (spread n f &&& spread n g) = spread n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread, spread, spread, and_split _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (f:=fun j => f (j+1)) (g:=fun j => g (j+1))
      (fun j hj => hf (j+1) (by omega)) (fun j hj => hg (j+1) (by omega))]

private theorem spread_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 17179869184) :
    spread n f < 17179869184^n := by
  induction n generalizing f with
  | zero => simp [spread]
  | succ n ih =>
    have ht := ih (f:=fun k => f (k+1)) (fun k hk => hf (k+1) (by omega))
    have hh := hf 0 (by omega)
    rw [spread,pow_succ']
    omega

theorem spread_digits {x n : ℕ} (hx : x < 17179869184^n) : spread n (digit x) = x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm
  | succ n ih =>
    have ht : x/17179869184 < 17179869184^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← pow_succ])
    have he : (fun i => digit x (i+1)) = digit (x/17179869184) := by
      ext i
      simp only [digit,pow_succ',Nat.div_div_eq_div_mul]
    rw [spread,he,ih ht]
    simpa [digit] using Nat.mod_add_div x 17179869184


def gap (d v : ℕ) : ℕ := (2*v-d) + (d-2*v)

def iter (i x : ℕ) : ℕ → ℕ :=
  Nat.rec x (fun j v => gap (4*(i+j)+3) v)

theorem iter_succ (i x t : ℕ) :
    iter i x (t+1) = gap (4*(i+t)+3) (iter i x t) := rfl

theorem iter_add (i x a b : ℕ) :
    iter i x (a+b) = iter (i+a) (iter i x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, iter_succ, iter_succ, ih, Nat.add_assoc i]

theorem iter_bound {i x : ℕ} (h : x ≤ 4*i+3) (t : ℕ) :
    iter i x t ≤ 4*(i+t)+3 := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iter_succ]
    unfold gap
    omega

private theorem highbit {x : ℕ} (h : x < 17179869184) :
    x &&& 8589934592 = 8589934592 * (if 8589934592 ≤ x then 1 else 0) := by
  have hx : x.testBit 33 = decide (8589934592 ≤ x) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    norm_num
    omega
  have hw : 8589934592 = 2^(33:ℕ) := by decide
  split
  · rename_i hp
    simp only [mul_one, hw]
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases he : 33 = t
    · subst t
      simp [Nat.testBit_and,hx,hp]
    · have ht : Nat.testBit 8589934592 t = false := Nat.testBit_two_pow_of_ne he
      simp [Nat.testBit_and,ht]
  · rename_i hp
    simp only [mul_zero, hw]
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases he : 33 = t
    · subst t
      simp [Nat.testBit_and,hx,hp]
    · have ht : Nat.testBit 8589934592 t = false := Nat.testBit_two_pow_of_ne he
      simp [Nat.testBit_and,ht]

private theorem gate (d v : ℕ) (hd : d < 8589934592) (hv : v ≤ d) :
    let a := 8589934592 + 2*v - d
    let b := if 8589934592 ≤ a then 1 else 0
    8589934592 + 2*(a &&& (8589934592*b - b)) - a = gap d v := by
  dsimp only
  split
  · have hs : ∀ x : ℕ, x &&& 8589934591 = x % 8589934592 :=
      fun x => Nat.and_two_pow_sub_one_eq_mod x 33
    rw [mul_one, hs]
    unfold gap
    omega
  · simp only [mul_zero, Nat.sub_zero, Nat.and_zero, Nat.add_zero]
    unfold gap
    omega

theorem lane_ok {m : ℕ} {d x : ℕ → ℕ}
    (hd : ∀ j < m, d j < 8589934592) (hx : ∀ j < m, x j ≤ d j) :
    laneStep (8589934592*ones m) (spread m d) (spread m x) =
      spread m (fun j => gap (d j) (x j)) := by
  let a (j : ℕ) := 8589934592 + 2*x j - d j
  let b (j : ℕ) := if 8589934592 ≤ a j then 1 else 0
  have ha (j) (hj : j < m) : a j < 17179869184 := by
    dsimp [a]
    have := hd j hj
    have := hx j hj
    omega
  have h1 : 8589934592*ones m + 2*spread m x - spread m d = spread m a := by
    rw [ones_val,spread_mul,spread_mul,spread_add,spread_sub]
    · intro j hj
      have := hd j hj
      omega
  have h2 : (spread m a &&& (8589934592*ones m)) = 8589934592*spread m b := by
    rw [ones_val, spread_mul, spread_and ha (fun _ _ => by decide), spread_mul]
    exact spread_congr fun j hj => highbit (ha j hj)
  have h3 : (8589934592*spread m b) >>> 33 = spread m b := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 8589934592)
  have h4 (j) : b j ≤ 1 := by unfold b; split <;> omega
  change 8589934592 * ones m + 2 *
      ((8589934592*ones m + 2*spread m x - spread m d) &&&
        (((8589934592*ones m + 2*spread m x - spread m d) &&& (8589934592 * ones m)) -
        (((8589934592*ones m + 2*spread m x - spread m d) &&& (8589934592 * ones m)) >>> 33))) -
      (8589934592*ones m + 2*spread m x - spread m d) = _
  rw [h1, h2, h3, spread_mul, spread_sub (fun j _ => show b j ≤ 8589934592 * b j by omega),
    spread_and ha (fun j _ => by have := h4 j; omega),
    ones_val,spread_mul,spread_mul,spread_add,spread_sub]
  · exact spread_congr fun j hj => gate _ _ (hd j hj) (hx j hj)
  · intro j hj
    have hh := gate _ _ (hd j hj) (hx j hj)
    change 8589934592 + 2*(a j &&& (8589934592*b j - b j)) - a j = gap (d j) (x j) at hh
    have hp : a j > 8589934592 → 0 < gap (d j) (x j) := by
      unfold gap
      dsimp [a]
      omega
    omega

/-- A vector of entry rows, translated by a common number of steps. -/
def diag (i w j : ℕ) := 4*(i+w*j)+3

def march (m _i _w a x t : ℕ) : ℕ :=
  Nat.rec x (fun j v => laneStep (8589934592*ones m)
    (a + j * (4*ones m)) v) t

theorem march_eq {m i w x : ℕ}
    (hx : ∀ j < m, digit x j ≤ diag i w j)
    (hs : x < 17179869184^m) (t : ℕ) (ht : i+w*m+t ≤ 1000000000) :
    march m i w (spread m (diag i w)) x t =
      spread m (fun j => iter (i+w*j) (digit x j) t) := by
  induction t with
  | zero => exact (spread_digits hs).symm
  | succ t ih =>
    have h1 : spread m (diag i w) + t * (4*ones m) = spread m (fun j => 4*(i+w*j+t)+3) := by
      rw [ones_val,spread_mul,spread_mul,spread_add]
      apply spread_congr
      intro j _
      dsimp [diag]
      ring
    change laneStep _ (spread m (diag i w) + t * (4*ones m))
      (march m i w (spread m (diag i w)) x t) = _
    rw [ih (by omega), h1]
    apply lane_ok
    · intro j hj
      have := Nat.mul_le_mul_left w hj.le
      omega
    · intro j hj
      exact iter_bound (hx j hj) t

private theorem burst_eq (m i w a x k : ℕ) :
    burst (8589934592*ones m) (4*ones m) (a + k*(4*ones m)) (march m i w a x k) =
      march m i w a x (k+32) := by
  unfold burst
  suffices h : ∀ z : ℕ, Nat.rec (motive:=fun _ => ℕ) (march m i w a x k)
      (fun t v => laneStep (8589934592*ones m)
        (Nat.add (a+k*(4*ones m)) (Nat.mul t (4*ones m))) v) z =
        march m i w a x (k+z) from h 32
  intro z
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [← Nat.add_assoc k]
    change laneStep _ ((a+k*(4*ones m)) + z*(4*ones m)) _ =
      laneStep _ (a+(k+z)*(4*ones m)) (march m i w a x (k+z))
    rw [Nat.add_mul, ← Nat.add_assoc, ih]

theorem produce_eq (m i w a x z : ℕ) :
    produce (8589934592*ones m) (4*ones m) a x z = march m i w a x (32*z) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [Nat.mul_succ]
    change burst _ _ (a+(32*z)*(4*ones m))
      (produce (8589934592*ones m) (4*ones m) a x z) = _
    rw [ih, burst_eq]

def sweep (m i w x : ℕ) : ℕ :=
  let a := spread m (diag i w)
  let h := 8589934592*ones m
  let c := 4*ones m
  let y := produce h c a x (w/32)
  Nat.rec y (fun t v => laneStep h (Nat.add a (Nat.mul (Nat.add (32*(w/32)) t) c)) v) (w%32)

theorem sweep_eq (m i w x : ℕ) :
    sweep m i w x = march m i w (spread m (diag i w)) x w := by
  unfold sweep
  dsimp only
  rw [produce_eq m i w]
  have h (k z : ℕ) :
      Nat.rec (motive:=fun _ => ℕ) (march m i w (spread m (diag i w)) x k)
        (fun t v => laneStep (8589934592*ones m)
          (Nat.add (spread m (diag i w)) (Nat.mul (Nat.add k t) (4*ones m))) v) z =
      march m i w (spread m (diag i w)) x (k+z) := by
    induction z with
    | zero => rfl
    | succ z ih =>
      rw [← Nat.add_assoc k]
      exact congrArg (laneStep _ (spread m (diag i w)+(k+z)*(4*ones m))) ih
  exact (h _ _).trans (congrArg (march m i w (spread m (diag i w)) x) (by omega))

def every (P : ℕ → Bool) (m : ℕ) : Bool :=
  Nat.rec true (fun i b => b && P i) m

theorem every_true {P : ℕ → Bool} {m : ℕ} (h : every P m = true) :
    ∀ j < m, P j = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    change (every P m && P m) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h' | h'
    · exact h'.symm ▸ hb
    · exact ih ha j h'

private theorem digit_front (x v m j : ℕ) (hj : j < m) :
    digit (x+17179869184^m*v) j = digit x j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ m by omega)
  rw [hk, Nat.add_right_comm j 1 k, pow_succ, pow_add]
  have hh : 17179869184^j * 17179869184^k * 17179869184 * v =
      17179869184^j * (17179869184*(17179869184^k * v)) := by ring
  unfold digit
  rw [hh, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

private theorem digit_last (x v m : ℕ) (hx : x < 17179869184^m) (hv : v < 17179869184) :
    digit (x+17179869184^m*v) m = v := by
  unfold digit
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add,
    Nat.mod_eq_of_lt hv]

private theorem digit_next (a b i : ℕ) (ha : a < 17179869184) :
    digit (a+17179869184*b) (i+1) = digit b i := by
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt ha, zero_add]

def check (i u e v m w x : ℕ) : Bool :=
  decide (0 < m) && decide (e = i+m*w) && decide (e+w ≤ 1000000000) &&
  decide (x < 17179869184^m) && decide (v < 17179869184) && (x%17179869184 == u) &&
  every (fun j => decide (digit x j ≤ diag i w j)) m &&
  (x + 17179869184^m*v == x%17179869184 + 17179869184*sweep m i w x)

structure Segment (i u e v : ℕ) : Prop where
  le : i ≤ e
  eq : iter i u (e-i) = v

theorem cert {i u e v : ℕ} (m w x : ℕ) (h : check i u e v m w x = true) :
    Segment i u e v := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm,he⟩,hr⟩,hs⟩,hv⟩,hu⟩,hb⟩,hy⟩ := h
  have hx (j : ℕ) (hj : j < m) : digit x j ≤ diag i w j :=
    of_decide_eq_true (every_true hb j hj)
  rw [Nat.mul_comm m] at he
  have ha : i+w*m+w ≤ 1000000000 := by omega
  have hz (j : ℕ) (hj : j < m) : iter (i+w*j) (digit x j) w < 17179869184 := by
    have := Nat.mul_le_mul_left w hj.le
    have := iter_bound (hx j hj) w
    omega
  have run (j : ℕ) (hj : j ≤ m) :
      iter i u (w*j) = digit (x + 17179869184^m*v) j := by
    induction j with
    | zero =>
      rw [digit_front _ _ _ _ hm]
      simpa [digit,iter] using hu.symm
    | succ j ih =>
      have hj' : j < m := hj
      rw [Nat.mul_succ, iter_add, ih hj'.le, digit_front _ _ _ _ hj', hy,
        digit_next _ _ _ (Nat.mod_lt _ (by decide)), sweep_eq, march_eq hx hs _ ha,
        digit_spread hz j hj']
  refine ⟨by omega, ?_⟩
  rw [show e-i = w*m by omega, run m le_rfl, digit_last x v m hs hv]

theorem join {i u e v j z : ℕ} (a : Segment i u e v) (b : Segment e v j z) :
    Segment i u j z := by
  have h := a.le
  have h' := b.le
  refine ⟨by omega, ?_⟩
  rw [show j-i = (e-i)+(j-e) by omega, iter_add, a.eq, Nat.add_sub_of_le h, b.eq]

def Hit (i p : ℕ) : Prop := ∃ e ≤ 653494692, Segment i (2*p+1) e 1

def Covered (i : ℕ) : Prop :=
  Hit i (2*i-3) ∧ Hit i (2*i-2) ∧ Hit i (2*i-1)

def Span (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → Covered i

theorem single {a : ℕ} (h : Covered a) : Span a (a+1) := by
  intro i ha hb
  rwa [show i = a by omega]

theorem splice {a b c : ℕ} (l : Span a b) (r : Span b c) : Span a c := by
  intro i ha hc
  rcases Nat.lt_or_ge i b with h | h
  · exact l i ha h
  · exact r i h hc

theorem at_entry {i p : ℕ} (c : Covered i) (h₁ : p < 2*i) (h₂ : 2*i ≤ p+3) :
    Hit i p := by
  have hp : p = 2*i-3 ∨ p = 2*i-2 ∨ p = 2*i-1 := by omega
  rcases hp with rfl|rfl|rfl
  · exact c.1
  · exact c.2.1
  · exact c.2.2

def Follows (i : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ t, f (t+1) =
    if f t = 0 ∨ f t = i+t then 0
    else if f t < i+t then 2*(i+t-f t) else 2*(f t-(i+t))-1

theorem cleared {i p : ℕ} (h : Hit i p) {f : ℕ → ℕ} (hp : f 0 = p)
    (hf : Follows i f) :
    ∃ T, i+T ≤ 653494692 ∧ ∀ t ≥ T, f t = 0 := by
  have live (t : ℕ) : f t = 0 ∨ 2*f t+1 = iter i (2*p+1) t := by
    induction t with
    | zero => exact Or.inr (by rw [hp]; rfl)
    | succ t ih =>
      rw [hf,iter_succ]
      unfold gap
      split
      · exact Or.inl rfl
      · split <;> omega
  obtain ⟨e, he, a⟩ := h
  have hle := a.le
  have hx := live (e-i)
  rw [a.eq] at hx
  refine ⟨e-i,by omega,?_⟩
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => omega
  | succ t _ ih => simp [hf t,ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part151_3_0 : Segment 151 599 245 1 :=
  cert 1 94 0x257 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part151_2_0 : Segment 151 601 1427 1 :=
  cert 1 1276 0x259 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part151_1_0 : Segment 151 603 98455 373671 :=
  cert 6 16384 0x289ec00025b4100003be1c0001f6cf000004f3c0000025b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part151_1_1 : Segment 98455 373671 113571 1 :=
  cert 1 15116 0x5b3a7 (by decide +kernel)

theorem row151 : Covered 151 :=
  ⟨⟨245, by decide, part151_3_0⟩,
   ⟨1427, by decide, part151_2_0⟩,
   ⟨113571, by decide, (join part151_1_0 part151_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part152_3_0 : Segment 152 603 826 1 :=
  cert 1 674 0x25b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part152_2_0 : Segment 152 605 158 1 :=
  cert 1 6 0x25d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part152_1_0 : Segment 152 607 905 1 :=
  cert 1 753 0x25f (by decide +kernel)

theorem row152 : Covered 152 :=
  ⟨⟨826, by decide, part152_3_0⟩,
   ⟨158, by decide, part152_2_0⟩,
   ⟨905, by decide, part152_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part153_3_0 : Segment 153 607 49305 156403 :=
  cert 3 16384 0x4bb90000134840000025f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part153_3_1 : Segment 49305 156403 54483 1 :=
  cert 1 5178 0x262f3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part153_2_0 : Segment 153 609 392 1 :=
  cert 1 239 0x261 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part153_1_0 : Segment 153 611 299 1 :=
  cert 1 146 0x263 (by decide +kernel)

theorem row153 : Covered 153 :=
  ⟨⟨54483, by decide, (join part153_3_0 part153_3_1)⟩,
   ⟨392, by decide, part153_2_0⟩,
   ⟨299, by decide, part153_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part154_3_0 : Segment 154 611 2268 1 :=
  cert 1 2114 0x263 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part154_2_0 : Segment 154 613 506 1 :=
  cert 1 352 0x265 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part154_1_0 : Segment 154 615 295066 1073015 :=
  cert 18 16384 0x3f56dc000b859f0003250140001635100013de740009ebbb000107ca40006f9390000838240001ca17000100cac00020751000136a0c000083e50000ab9ac00006957000014bdc00000267 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part154_1_1 : Segment 295066 1073015 299242 1 :=
  cert 1 4176 0x105f77 (by decide +kernel)

theorem row154 : Covered 154 :=
  ⟨⟨2268, by decide, part154_3_0⟩,
   ⟨506, by decide, part154_2_0⟩,
   ⟨299242, by decide, (join part154_1_0 part154_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part155_3_0 : Segment 155 615 287 1 :=
  cert 1 132 0x267 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part155_2_0 : Segment 155 617 1082 1 :=
  cert 1 927 0x269 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part155_1_0 : Segment 155 619 409 1 :=
  cert 1 254 0x26b (by decide +kernel)

theorem row155 : Covered 155 :=
  ⟨⟨287, by decide, part155_3_0⟩,
   ⟨1082, by decide, part155_2_0⟩,
   ⟨409, by decide, part155_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part156_3_0 : Segment 156 619 784 1 :=
  cert 1 628 0x26b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part156_2_0 : Segment 156 621 2855 1 :=
  cert 1 2699 0x26d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part156_1_0 : Segment 156 623 2664 1 :=
  cert 1 2508 0x26f (by decide +kernel)

theorem row156 : Covered 156 :=
  ⟨⟨784, by decide, part156_3_0⟩,
   ⟨2855, by decide, part156_2_0⟩,
   ⟨2664, by decide, part156_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part157_3_0 : Segment 157 623 1466 1 :=
  cert 1 1309 0x26f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part157_2_0 : Segment 157 625 177 1 :=
  cert 1 20 0x271 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part157_1_0 : Segment 157 627 440 1 :=
  cert 1 283 0x273 (by decide +kernel)

theorem row157 : Covered 157 :=
  ⟨⟨1466, by decide, part157_3_0⟩,
   ⟨177, by decide, part157_2_0⟩,
   ⟨440, by decide, part157_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part158_3_0 : Segment 158 627 337 1 :=
  cert 1 179 0x273 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part158_2_0 : Segment 158 629 409758 542725 :=
  cert 25 16384 0x1797d10003cc8b400147c1d000373b84000865e9000443e74000266990003429a40001d96500027c0740002ebaf0001b46e400035a6b00001bd140008d9430001ce23c00068bbd0000b33f40004447d0000053440001564300000dc9c0000843900000fd0c00000275 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part158_2_1 : Segment 409758 542725 416276 1 :=
  cert 1 6518 0x84805 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part158_1_0 : Segment 158 631 9896 1 :=
  cert 1 9738 0x277 (by decide +kernel)

theorem row158 : Covered 158 :=
  ⟨⟨337, by decide, part158_3_0⟩,
   ⟨416276, by decide, (join part158_2_0 part158_2_1)⟩,
   ⟨9896, by decide, part158_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part159_3_0 : Segment 159 631 519 1 :=
  cert 1 360 0x277 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part159_2_0 : Segment 159 633 280 1 :=
  cert 1 121 0x279 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part159_1_0 : Segment 159 635 303 1 :=
  cert 1 144 0x27b (by decide +kernel)

theorem row159 : Covered 159 :=
  ⟨⟨519, by decide, part159_3_0⟩,
   ⟨280, by decide, part159_2_0⟩,
   ⟨303, by decide, part159_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part160_3_0 : Segment 160 635 232 1 :=
  cert 1 72 0x27b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part160_2_0 : Segment 160 637 9126 1 :=
  cert 1 8966 0x27d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part160_1_0 : Segment 160 639 393 1 :=
  cert 1 233 0x27f (by decide +kernel)

theorem row160 : Covered 160 :=
  ⟨⟨232, by decide, part160_3_0⟩,
   ⟨9126, by decide, part160_2_0⟩,
   ⟨393, by decide, part160_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part161_3_0 : Segment 161 639 262305 878353 :=
  cert 16 16384 0x39617c000d1e830002f734c0004a44b0001e64640002b695000168c0c0000a5770000388e40005d71b00006ca8c000026530000133fc0001458100003ad9c0000027f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part161_3_1 : Segment 262305 878353 270478 1 :=
  cert 1 8173 0xd6711 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part161_2_0 : Segment 161 641 517 1 :=
  cert 1 356 0x281 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part161_1_0 : Segment 161 643 1561 1 :=
  cert 1 1400 0x283 (by decide +kernel)

theorem row161 : Covered 161 :=
  ⟨⟨270478, by decide, (join part161_3_0 part161_3_1)⟩,
   ⟨517, by decide, part161_2_0⟩,
   ⟨1561, by decide, part161_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part162_3_0 : Segment 162 643 3551 1 :=
  cert 1 3389 0x283 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part162_2_0 : Segment 162 645 210 1 :=
  cert 1 48 0x285 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part162_1_0 : Segment 162 647 284 1 :=
  cert 1 122 0x287 (by decide +kernel)

theorem row162 : Covered 162 :=
  ⟨⟨3551, by decide, part162_3_0⟩,
   ⟨210, by decide, part162_2_0⟩,
   ⟨284, by decide, part162_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part163_3_0 : Segment 163 647 4231 1 :=
  cert 1 4068 0x287 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part163_2_0 : Segment 163 649 457 1 :=
  cert 1 294 0x289 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part163_1_0 : Segment 163 651 10008 1 :=
  cert 1 9845 0x28b (by decide +kernel)

theorem row163 : Covered 163 :=
  ⟨⟨4231, by decide, part163_3_0⟩,
   ⟨457, by decide, part163_2_0⟩,
   ⟨10008, by decide, part163_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part164_3_0 : Segment 164 651 2871 1 :=
  cert 1 2707 0x28b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part164_2_0 : Segment 164 653 629 1 :=
  cert 1 465 0x28d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part164_1_0 : Segment 164 655 686 1 :=
  cert 1 522 0x28f (by decide +kernel)

theorem row164 : Covered 164 :=
  ⟨⟨2871, by decide, part164_3_0⟩,
   ⟨629, by decide, part164_2_0⟩,
   ⟨686, by decide, part164_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part165_3_0 : Segment 165 655 2607 1 :=
  cert 1 2442 0x28f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part165_2_0 : Segment 165 657 350 1 :=
  cert 1 185 0x291 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part165_1_0 : Segment 165 659 566 1 :=
  cert 1 401 0x293 (by decide +kernel)

theorem row165 : Covered 165 :=
  ⟨⟨2607, by decide, part165_3_0⟩,
   ⟨350, by decide, part165_2_0⟩,
   ⟨566, by decide, part165_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part166_3_0 : Segment 166 659 278 1 :=
  cert 1 112 0x293 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part166_2_0 : Segment 166 661 356 1 :=
  cert 1 190 0x295 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part166_1_0 : Segment 166 663 750 1 :=
  cert 1 584 0x297 (by decide +kernel)

theorem row166 : Covered 166 :=
  ⟨⟨278, by decide, part166_3_0⟩,
   ⟨356, by decide, part166_2_0⟩,
   ⟨750, by decide, part166_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part167_3_0 : Segment 167 663 430 1 :=
  cert 1 263 0x297 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part167_2_0 : Segment 167 665 1796 1 :=
  cert 1 1629 0x299 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part167_1_0 : Segment 167 667 1881 1 :=
  cert 1 1714 0x29b (by decide +kernel)

theorem row167 : Covered 167 :=
  ⟨⟨430, by decide, part167_3_0⟩,
   ⟨1796, by decide, part167_2_0⟩,
   ⟨1881, by decide, part167_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_3_0 : Segment 168 667 11227 1 :=
  cert 1 11059 0x29b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_2_0 : Segment 168 669 1273 1 :=
  cert 1 1105 0x29d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_0 : Segment 168 671 12583080 48180149 :=
  cert 768 16384 0xbd2632401a6d5ab0070f5e9c00460f0100b23c1940261c15f006645a340257bcb3008a6f75c00d240e900916655402dea4d1007ddc7f4010327410007ba8ec021c946900539bca40287f119006917edc00715bbd0044f892c015c15ad00809708c00a69f5d005db5a24006ceeb300566029401c7408d007d5ae9c0093ed53002cc5f1400f5dec9002ef986400ee99fd00788237401d114b30004b1c44009e4e7300989bcf4009723f1002cb680c01e53e2b0057273f400d8c135009af717c0028a5b7009f34a8c0250d0df005116a5401e48ef1004bfb4bc00a8499700990701400ffabb900aaca69c0284bfdb008341ee401c6b7d9001bcc7f4015feffb0071327ec00cac7810082007ec012ff97d0007191cc00a4145100a40e154026d973d006fc415402af887100203688c01c65f2d000891bec00d20c3d00719bb5400f37fc5006b93b6c00bd0e3300608de74001ad303004c7bb1c01b79f13001347344023a3251005c0829c0177df37003ccbc240000d96700a083c5c028feecd0082a5874027daef10084706ec0206cd8500331a61401fcad6f0040bcf5c004b62ab00978a42c008a5bcf001d248b401bb421b0041a530c0032b605006728214023074f7006d69f9400bf5b8f00a41f58c0146e6c70006c996c00885ba5002d27f0c005241e3002e42c3402374a1900788013401e69527004cea3c4007e2b9300007fe5c00a029b30083d55c401b28bef005f2c8840238e2b700216cf3401543559008f19cfc01f8ef9500242e63c014423210056a6ffc00d2387b0067c792c025508a50000dd5cc018a47130048547bc00356f47007c2e1bc01c200490084c4a4401c42c050017683440125527b0018f872c024897f500789f4fc00f8d64300071f38c0212f37b004b6540c01eea73100039eb4400347b71008d1aafc01aa42090015ac164021cc6e7008d2de0c0082bb590033921bc005fa1230069879ac0184f3410015fc60c018e6f87008fe0d24010dc017003489d6c0041d0c500097255c0087125d002f7435401bba0af00898671400437adf0042008440174640b0077977140042af690003c2d5400f16edd00325bc1c01933705001e7285c00e9c8f70075000e4011cc7d30042251a401ab071f004d070f4000346a300804667400690b9500765b2940139bcb3003ee3a8c015c9a5f008d8110c01542f5500093b20401cbf7fb007f0864c0212b24500875c70c01b8ada700239674c014621ed0017545dc021f9f1f0084899fc01667e6b008623c6c01d650bb002e325e401cdab630040fcbdc01087e4700461e3f401a5bde1001ac837c0117680300489cc4c003485fd0064c660400f3d9670076e1f1c016a08910013c525400d5b815003887c0c0136ca6700386c12c00aa328f0011d77e40126a7a70004b21b400175301000ac1fe4016951170076046f4014816a100367fabc00ecb9eb00478ffa401b10c730002c1f4c00d694430054a001c010a1dcf006d83fe4014ceb3f0009b60f4014409630037fb09c01d58731001f3f87c0015813500467e27400354d6100687a8dc01afc7b50003de63c0186eadb0002ddc7c014b8dd900417021c00e92f5b006762394004939a9001cb2b4c0097af57004d10364001c71290029d335c001250e10077f8d74018ca70f0014712fc00dd2037001478fb4016b0d2d0077336a4016cd3c70055e73fc0019db410074506a400128495002e0144c007820e9000e2e55c005b87270059c4e44001f2bcb003556e3c018ad34900345ae3c0175c0c1002726af400f861630054b9b840017f2af005ee3544007eb2330065891cc019fdd1b003a8f0a4011aa00f00078accc007f20790030b868400f16ec500522999c00e9dba500194902c016bc8c10000ed8c40031c3eb001b95e44011b5b6100374c04400d86cd9006614f540110df090025d0dc40162a3bf0060424ac0071cf6b00367e71400d5434b0019cea5c003d0991002e6d5940166ab3f006288bdc00e0713f0016a31440016c24100248688c0184f4550010634ec011b4b2f00541a674015c1cb70047e0724015e17730042e42a4015534250061adb7c0152b9b90059069bc00901b93001297b2c01667fb100147145c010cc98d0002d709400e0a2b90028e0fec014aa697004bead8400c381230012554ac00b248870040a6974017f65910016607e400f324cd0027cccdc008cc56300355222400064bff0029d022c001b33b10041d886c017f4a53005875bec0070d8db0015ed08c00fb6b550009175a400caf7e30046d02440050cc57000fde8940023bb47005d848c4014d9bed0008922a40021a94b002bbabbc004fb46b00154a0740040a8a500589650400e299e30059a77cc00ab312f003c9898400a739130042368dc00b4b57500354930c00868a8500557efcc0122a8930027978f4012ce95f00530499c00f712c7003b635ec014cfb4f004ad3c34004d0f8500262c5340087ea0d00100f6ec00c6de2b0031babbc009c0f91000bfda5400aad11100498760401219f2300480ec640026b7fd0015ea70400e593dd000b262740000659300097d09400511703003a847340082edcd001e4d6540021e7950000cbd440144f535001942ff400532899003722d8c007bb30700143e26c0014b4fb001e2cf3401018b3f002bd33cc003070ab00263bcec001d1935000bdf11400b963f90006f9cfc011c454900467335c01091c87000446cac011dd4ed0005f28dc00e9ce3700274aacc01246dc1001cd17940028d5f500430a4440026594100198c07400d64fa10042e0f4400807e930013770fc005ccd15002254b0c0053aed30007328ac00ed6f15001725e5c00e90adb002a6ce5c0087303b003b67ddc006c395d0002b51a400858da300121bc040044987f00255123c009f71e9004405c74008ffcf70021146d40078c22d001dd70d400fa820b0007ef47c00902a87001a673e400bb5f030025c6be40098a553000fc059c00eb8077001b5e88c00bf9601001174a3c00903fef001613f6400eafd61001da5a64000652af00291758c0094c3bb0003ff55400c031e5003dffea4008e9f4f002a92ae400a32ac70031616740097d2eb002ade784001d1b43002ac555c007a3d0f000e1929400910df500044358c00320fd3002dc78ac00480eaf00073081400042a7b0014cace4005406e70030b02640032cc1b0030b8bbc006aa091000d94c6c0036331d00381a0340006c817001896b44003362c50002a64b4009d97390031e2204003c29ed000bcf69c002ecd5f0002fc65c00d29d47002a033e40056e4db002a4a73400c3ab0d00014cefc0030674b00306d00c00171805001ea07bc009c356100096135c0031dca30028e9fa40050fe6d0016d07cc00564c8900187d19c00af9f6f001c06da400a46bdf00167df1c00157c9d0028751d4005cb9d90019c106c0047c3fb000a0202400697c2300198663c0022b88f002da3f7400973be70026a7b2c004094cf002b4ff64000a17e3000c2186c0096ab79002258d3c0021100b001b0084400845b85002877c6c0063596d00192457c0096bf09001e083fc0003638700161e3e40019233f00054b0140073621900238cef40005b52f00151df9c00843c6d0025d2f9c0068a66b0022ee16400435dd1000c5b2ac00138b5d002052cc4006837ff0023b45ac000584670018a8064005a9a1f001b6bcd400206a1b000eb0b7c007247610018ed66c005f3adf00032d024003d41d700000d5cc004224b1001189814003d6595001ec527c0003c4a90009aee0c004e7adb00002d8f40075acf5000a8226c003a3057000ce35e4005d85e9001506e9c000227370010211dc00101ac9001d5439c00042d45000a9a9e4007292050001fee9c003cd78d00168b6c400093787000e0eeec0067bf050015695d4000a92110008910c40000840500197eaec00615175000a6804c001ed50300175cdec0041d0110013ef4e4003c8471000bd6c5c00514f6900085e4740012be970000d9ddc005b1e2b000164ce4002c1e030008cac340022582b00008a694002cf4f1000c5a0dc002f18f5000c26acc003e4b610012b11dc0013ed1900115175c00085cc9000458bfc00000bfb000cb5db4000a5df70004b4ebc002b13db00091fa94002722d1000fb1ad40025184700104d99c0023433d0009eda9c0011ea89000b3e97c0016f3b30000c95bc0020a09f0004d88cc00136d390006a72240002ab59000d02e0c00039eff0007d75440000329700032d504000cd0c900079a16c001a01d70007a109c000545a90002bf94c000117170006138fc00173e9b00080e8cc0026e2cb00026ae5c001360a900029495400233ec70000d7694001f392d000293e1c001c5a5f0004dbe7c001c270500033db340004e01900039ba8400147fc10001d7544000bc2ad000480594000f8bad00013dfcc00093e2b0000ad34c000136770003b27540007eed90000099740008826d00030db3400045ded0001ee24c0002d16f000048c8c0003939f0000b22740005478100007364c00033fdb0000637f40000031300002d4740000029f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_1 : Segment 12583080 48180149 25165992 74497049 :=
  cert 768 16384 0xb836a9400775b7b0128d859c05d47ca700858326401e60e3f0005f0f0c0364113700db1330403c1a3df000b702e4007ff4ad0034ddc4401bb6d3b000bac1e40137b8b3010164b14007b7f65000c7bb9c01818a15007ff4dcc02dac36700aa1c91c025eeab700cdac6ac00b85ce50047bfcf4023dca0100999f97c01140cff016147e44046b87a5000a3b324057b607500681f5f402599d1100347a68c0557873f00fcead8c000d8dc5014c573a4022d84f30162ce3c400343c9d00fc9349c00ef18c5010d13fbc0004868b00529ea0404226d3d00a544dec01dfb1a701077255c01602f3700e6c9f8c059e4d8b000b5f7f400ac587100f6bfe3c00dc432f00bd6c564015e3bab00d92e584057e33470076d225c00f16a27012c2a2d4022cfd3700a13276c055e6edf00e6632ac022697e3008236f9c0367778d002f4684400e9eeb10055bedb403695ca50083bd1a4026293870048ef7ac03e7426f004346a7c03c6df0100ff379d4041e1fd900cf860ac0071f4bf006dbfa14010ecfc30017aa22c00800e5d00a8a7f8401ad027b000ed2b3402544be1001926f6c03467c9f0104ccb140291c5e300e6a153c03e8be2b0047845ac01b65799011334814011e83f3002e6644c04cfa08d00ba6d0fc00d99c4f01264d80c03197381013711fbc01b3f56f000a9278404284d3b00d4e42c40332b7c3003f084cc042e002d0095a9404045f57d10094fd27c0101293500da53f3c021fe733004feeaa403e17d190042766ec0280ec9700faeca1c05236d1900508b8bc020361f9014dd40c40397d8b90026ac07c01f38cd30119d5aa4050b853900154cfa4004376af000e5294c01e265d300f0312d4019c46ff00b81904c01a7071b00c511eb4053305470029decbc010c850d00fab594c0371800b0077ec4fc02666787009b88d5c03f220d70095de00c030e481d0130310dc013e2625001a31f8400bde8e300c52862402105095001f66b9404f770c100566997c0122d8f100b0296b401289d8900363185c040bf02f00fe8c57404a2cb7d0021016240158737300b747a0c043024e70094102e4025d049b007276afc00da819b00572cccc011d848100ddf0854030018b10003588e4005e1f01001b3ef1c04a044e90003443ec03673d29006556df4015edfb3002391fe4049bbfcd000eabf0c043df76d006d8b9fc0279448f00a9d08c4018fcb630103619dc048d9af7011baa52c02867693007f13abc04e8a8bb00c3388d401d53e3300d8b4704041fdf990034c7d7c023229dd00ae9840400642e67012b0478404fe53b100b41c1dc01a2b4910095057ac04d6d4e9010c2fb7401091849005c366a4019a159f01291502c03e2ad410004b2a7402d6aee300848a70c03f077d1000b8b98c0139b7a10057a123c00943c7100330477c0008f733002c33924029fc8df00fddea5c00196e5300c0ee56c00c3c73f012830754020c206501178bac40321f65501245a8bc017f993b00c29b054038033a300aa2559c04d74a7700adbe45c0458600f00eb6671c04e048e30086c20dc02d41faf013907dec03ad146d00953f04c0350a0c3010a3fb9403e8218d00319f174020473970094d506c020bcebd013af79b404e8a4cb00be8b6fc0149bf3f00f31887c049c63ad000f3d7b404b3eaa10121f69d40371fa5d00c4792fc04ab6b5900c0891fc00d98a9f00d13d7240371b697003d0a70c04463fb30041499ac028a9a8b00882fc8c048df76500ea8eb7c00deb6df00a7191b40450c183012a4223c042d030500bfe50ac00be48ff011eeef6c047371c3007fd275401bab50100f1506ec03982539005cceda4036726f700332182401e399ed00bab9cd4004ebcbd009102e4c044d43810120129a403c0ec3100b0ad8b4037ff41900e3a132c0034b80100451cfbc03033a41006f462640053e7cd00a3f493402ccd2d70093e6814044e92410066d441400dd2abf00c647f440148526700ad5143c0401f61f00ae82a240003f30501039193403b910c9010a15f3c0338a34100763af4c03867c950096e59240087f26d0061611dc0222abdd0080e9b3401ea86510094aaee40398c7a30056ba38c01d0081b0029fa32401ad45870063a6204042a085f00319903403a7b7ed00a4658dc008a6c010076b64e4008aa841003f5a8d4014bc58d0100250a4048d2dcf004c1d85c010d16ed01060b71400292e6f01091b05403976adb0093ef1240232e1010018a702402ae1f6d00b3d6cb4016fd6910032d7bcc01fc79bf010793bcc034e468d011ccb7ec014138ff00e90d58402c4bc9500039fb0c017804f7002179f0400c3c6cd0081dcf2402b9db210116d84d4022bee8300b2928b400c813070094319fc004222b100f2d642c002b517100492e0ac00df62f500ef89c1c013b923b00b73944c024c1a170018fcf6c00432f3b0074801bc02b381b3009d2a2840083559f008d9c5dc001ec1f30028660140173b9590049dc8a4027fa8f10112e9cac0142a74d00ccbe1c401668b9f00a40738c016a0db30093cf5cc011aebd5007437cb400b770ff00eb156f403b25003009b6e9d40271e815000bc788401b57a470033843e400139ac700c868fdc032174af001d1bcb400872bd900d82b744038135d300f813c5400fb62090105d9104030c5f6d0017ca0ec01a5798d009a21aac018dae51002bfcde4036ce37500d5f9de400e5f331005b680fc010def0b001b3f17c02ab1b7f0044eead4016087cb0085564bc01dc1d3700952990403f9a91d00dda018403174e65008534d1c016381630059799f40076a84100eee024c021ec33500f7f5c840103602f0011ddf3c02f55a970038341140127bc0d00013cfa401cf9d85009aa91a400ec335b00af80c9401f51ecb00aaf3c2c01fdf2d7007b02fac01f00f3f0087e630c0120095900716e19c027258ed0030702640180a855000ca65b40172ff6700d17888c03cd52ed00e78f5740081e3f30065a472403bfbc39007fb326401cc8c19006aa464c02012ac500016ad1c02b5a17100d3f651c0036af4100835d69400f8de19001a859dc030609b90049ee21c0300c9ff00618b00c008812270093421040081473d00d14acfc01ef1bdd00492cb740336dbc5000b1fb5c02c01d3500cb12764008253c700a559e6c008605e300395849c03346cdf00bb5dd4c010ed8410041d6144002549db0075462e401139f390009cd014033d69b100a834bcc00033cc90095cd05c033ac7b50011c28dc02346bc30052a74fc0261a295006f12414025112d100209a9c403b06bc500792be5c003e7b6900be7316c0273c60b0093c6ffc0356c2b900e0980cc0364ee850031bc47c00681e6b00974d09c00a4e2cb00b571ccc0379e89f006aae72c01397dd300e0b5a0400844ee70076fb8840003f06700713d8dc0251e6b5005d91be401ebbdc700836dcd40237a7d300250296c00cdea790035368e40091186900772f43c01da4e4f000c5eb2c01bd8efb001fc7b7c0311bebf00520f94403a4d333005b510bc00b60bcd003ed023c0142d5e900b6e737c027b84e3001e20d3c00514be900c4a3d14006d9bab00269141c02b69f6900b26ba2c020e8aa90045f8804029b1c8d00113a71c02c76365009fc92dc00141ed1002a1e7bc009bfcb3005513c1400ec6db50000c86340273c0f300b49242c02e6dea3009cbdf9c01f5bbb7009818324002dd879001308654026b958b0048fd2bc003e2b630080f8c8402fc5dd7003f54dcc01cff68b00c9ecdbc017e3221009dbafd400ee3787001628e9c0280ec070054c858c00ff69e300cbae3c400eaa32500253e1ec018ca4350059a152c00fcb4a500528c5a4034be419000f78a7400b5093500a1052b402cf24d9004cb47b400f1fa79002e26f3c0215a1fd00d81a814035c8b6100105423401efd56b00a6240840267a89300132905c02f69db100031f9cc00202b270092d308c0235f5c9000952eec002339fb003bddd4c00bb28b1008313dd4028a1ffd00b57f4740165aae10067a84dc00c74be30011890ec032f34ab00a1e8e9c00b2353d0036392d40007054700b6d96b4016552b300866e5d401447259007bf6654029b9a87007174384018bd88f00b941ce400d877bf0047804a4008cd74f009a41e6c01145cdf00a8dd14c0217e37d009f0aec401c1d5010081469e401c91a2f00a9b3794025640af000058f4c00e54cfb00ceb11440242a12f00b41383c026986b1001c492440224333b0021896040256bb9500ab1371402efe74f001b3f784021ffdd700c7be38c00c26ff300850ea2c01ca4549001c17284008b9f710062e5b9401dedf35003ee011400694adf006532c1c015594e1009f9eb44024bc82d00b48e7dc02e9452d000a237ec018721eb008dac2fc00621dff00b98fa9c0091126b008f985e402fa30ab00a637f3401272de10063f00840250cff700aa51ad4001d1251005697a2402db3ac30094a4f44021fc1ab0055f8ccc01f9bb67000481ce40192aaeb002fc6d7c0167b179003fc31e40058c5090068a5294005719fb005591fdc01528a57005497cb402df2bb5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_2 : Segment 25165992 74497049 37748904 102287763 :=
  cert 768 16384 0x728cc6404dc51330204d253c05a17b2d02312320c01cda6e700fddc98c06cfa13500041a844048082a300ee8ef8c02029659004534864001e53e501117507c00ec24410011a382c07b0be0300a4988ac07f12823021350ec400f6e78b0163b538c0763c86900352c32404bddf4b010735e4c070a0b3f000681014065f59ad01732ff4402a45dfd00fb7921c04de537d01d0b155c06fb7f13020bb8d8c0645bf4500b53c314015b3e050196e67ac054f5d1301a70f45403e87495002bc6ea404776a1500e28d2f406ecb21b00aca9e840058973b02073111c05f5b59b013fd40dc068371b301b304bf400e7980f012b117bc06de22bd016c885b40847932f00215350c02929af70000d9e3c0672d9ad002d3cd5c040f927b0076bc1d4072225b10214a4edc026a159501958af1c0082a91d00ea44eac06a3290301d501d04008a24cf01530f02c06237fad0225a13540313bf330187bdc1404b90e85015448fb401b2c7430188cc26406708c890127711fc01f2a33f01e2ccd6c0021500b00b16f9bc010cd37501fe67ecc05682a3501286d2fc06100fb3020f198240363c027007875cec0600d583017eb267c05fd9dc9017e9518c05219ab3018c7b01407cb5f4d02054f3ec0181b69b0179eb854046d37170195bfe8c0509992f01217491c01b695bf0037f1454039d721700ed9e6640002bc6300e7de1ac02cb10a700175cb0c03df226300eb0ed0c018f7b35011fac554054e02010021b4cac034ba39d012580e7401a145830170db6cc07e1866101039bbb40499d74f0046aff2c053bc58500ecc4ec40525254b007fddb14007a86a301e18ed8c019b056b0072ea80405e2fb370024f278404c633690094ad6b406126685002e0248403878061010505ef400deeb6701a17d0940764010701cc4730c059300f500625066c026dc4cb004baf10c02d17b5101f6b0044034a5ce501ce35fe40660336d0192af51402594b730069664b400b241c701b009ef402e1537100e4601e405c72575018dc1a94006e68b301849810c05667c0701e6e53fc03a87d0301ccd0274004aaed3003e39a1403d8b61d00eb1930405212747019aceebc071aa1bb007fa37bc051884d100c38f23c0714cfbf0200f064c062321f100dcf276405f3955f0021f2d6c0311619f017475a64037a4b1d01bc76dbc019e7f0900687f7cc009de37f0206a73c4022be11500b821a7c07a504d701520aaa402cc051900d28e06c0659cc6d0030ad4e404a61e0b01663366c03a1738d0156ac7e4034a1cb501f9868a402b4a273011a7a75c0382958b00a81641401637f8f00b249fbc007b069f00ad4be8402dde79b0149042ac03468367004d72ddc005bf99100fb392dc0781939d00bee464400be29010051c8dc40764861f0065ea52c0288315101253cd0407c02e1f01655492403dfa3af0179ac60c04d735fb00d2b224c0367c27f002d047f40582581900d3c974c05eb286500f809db407f37ddf00e8e3b3c026323f70146f3794050fc447014c64fbc0049a2b100710d1a405400991012942bbc01bcf5df007193df402ed5387017e40afc06c9204b00197827c03b0f691007f17b34066bf007001721f84041981690118cd9c401835bdb0164ad224031ca97100a829c340282708501b7048b403859bc700affc774014949ab0136a2234049a772f004867d0406edacc301dca81b400dfe4db01e0bcd840390bc5901e29ed5405331ddb0192a6b8c003a947d01902a7b4025c9f0d004cb33440217550b0075eb2bc035c62b30006685d403dacab5018c6f58c04034cfd01e99df440702ff550034d321c000e88c101a1bef140403e96700255d404035eb785005a5438c0084481d005334fac01fd6113019226a3c0789dd1f01054de2c07b9794b01aa0543407924a150004925a40227101d006cec5fc0403cc0101e253c8c058b20490055c95cc03ab7db30148c1d7c02ab5d3b019f93c3c027b77890037aa4f4030d168900e57e94c0352d14f014763b0c05733a63013262ffc02e87c6d009a64a240340188f00f0d1434069b35e30147ba0dc03bef3af0071364bc0125ff3501d533f7c03b5a039013d2d67c015b76b7013be0d6c067c3c7300863758405753bf900503fd9c04ef6b7b01c92a3ec0099be730116e858c0684a08f0049400c4007de39d00a73775c00b95d6f018159a3c0563fbf100fd6f79c0014618f01843738402d06a4f015d6ab5c053fbc7501d70e89c053cb7dd000d6607c00ed980900e50b26c05aa552301d2b3ae401ffb80100dd7013c020bcad10103456bc0167a6fd005505ed404b6c64301cbfc1f40187e1f50177dcd9401d461e1008790e0405bd031501cd1c49c047009470061c0c8c06f51f5d004cea29400a41bbd003813c9c07227e850164ce8f40455f273016576e04043dd7f300b5137f4062ea5c30016a9dec0120a5d10050395b402379e4301342c91400cb0c1301acbe0d403b04fc3017e182c406afb97f010d14ac4041ff2b300e8eb04402edaa050131e5bbc01e0f44901999398c00983c7f015921c9c0185ce8f01acc3ec4023d590f00c0c974406ed8cc301c8bb54c0166c631014ad77e40212329b015d8260c06dfa0030059ba2bc04e84ef700254896c03b03d2d01af4cb2c06fc42df001ae50f4046f25370148bfd8c06c8217701965e3740346ec5900ba734140161b0d100fe9fa0c07123ca301567295402a55ac501549e6f4060179a3010b96c64004b595701c8b6f8c04466903007619c2c062664650003f03fc06a19e1100b047c5c04ee9b4b001c73ae40491e36f011ccad2c03ec1b3300632394c047996fd011bdc73402ac7b1f005541afc05833f3b00dc5e744019385ed00c1e6104061f815f00d78d184069c9a990038d04ac02987fdd006b86cfc034abbbf00564fc8c06b67c8900cd75824019733e5013377cac060392af01197c574051bc391016d3140c01ba13f70038c18c404c17a330095daf34069ebb9900f27f2ac05113433015a3da0401936c9501296879c041b18df00e1b6ea4035879fd00780e924045cbf67013120054024f362b00fbeb98401a35dd7019ddbd4400f38a4d00d87584400bec9790058e05a40266b24b00e5c86d401e3c25300d808e7c0466844701a53f9b4036acbe500bcfcfc406d17d49011e552bc02c913ef00dfe2cac062ec1c50033bc3c4020548ab018a490540117b6c1001e95a0c015b749300bad0954048ded0700a22bc0c05eb7871002e12f1406405d5500954a86c0438e9eb0098cc01401be152301a726dc4043c67eb00686fbdc008ce44b0143b34c400ac9e150162f13bc02804c65014cd8f7c01a0bf2900f228b5404602e2100196b2d4040385c3014d877d4042b0f1900d06ce54008dee3100cc8eafc0179ce9b0052aca7403b616a3015c6551400a594530040a060c05b6cca701417bee402618abb013f83d04039aa86f003decf5403666387008032274032005b901537b03406873ce500cd313dc006622410021678d40468415f01892b40c00c5f20d017175a8c05cf4e7101871a224000e15270063483a406a144f500959eaa4045461b700120bc240657f69d0033737ac03f347bb017aa169c067e11bf005137f1c006f4c370161db504033e5e2500ec25aec039a93f700b0805440526283b01154002403ac957d006fc3a4c0319546700780ef4402a9a7eb00d560504013255f900a99556c0221d2030049f3d040394067b0023a357c00e2fe0700e53dc5c045e7855010f8ea9c04c091d1007b2bac40424319d00593e3d402467c5b012c67bc403bf4b770012d1124067d7a1900ca2f37c03ede91300fd4a57c01bb14a1005cf85840076b3b101402980c010b29c501255bc540341c23f006b30ce4030c582b012ad333c05b62aff0040d84bc064149b700fe26b9c018194a3016aa919403ba2ca300f45b4dc044affe301041071c0365d3590067edbdc04635a2b013ce1ccc02e2a7190190f340c034da3d300c74791c0334c25f013ac9b7403e82fd901709e95c030577850189fd11401b054ed016b4ea5c06273959012a8258c02f64b210055afafc01cef8ff010a6baac01cd3d6d005b271fc025d42c300ab9cda40633464d01519252405112e270025fc8d404f5be3f014c5643401c70127000621c8c02c9862d018274d54054d53a90153aa6cc02d958e900a64cac40121708b008f3273c05bc5ae9010ba91fc02762b830107e7ad4019b99270016cc49c0137d84300ad5f94404721ee50122b483402e297d101179b834038e189f0185ae5840345777901566388c02ac26eb00ddbb39401ede3b300da8c2ac0370e54b01127cf5405e4b399013f3bf6c008f627b003e573440138514d00ba02e8c02445dcf00c65dbe40064c4270165b483c05ef572501717fa3c037feb05010a0692c05720c9100d16f84c02a668f70016a333c03314771001f9a574047f6da10076f0efc04f9089300cf2f2cc048072c90088772e4015e72f5004668304059ef37b015e6cc1404d8b88d003555be402247d8b0066f69a405fef6fd015d137b401b61ec7014f021d40470bc19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_3 : Segment 37748904 102287763 50331816 24160061 :=
  cert 768 16384 0x251c07e4009e7c59029776d240b013bab00e78ab3c035e05a9017f70a2405a34aaf01b7867f40bc49f3d0106b25cc04a55c7b02e25da34057cf857029eb46540635700d0036796a4080111d301906426c01252def01d13d74406b5af1901b0c2c8c0546ea090258e6b3c006378c5013d8e94402d52935022825b040ba3836f0286ccb6c00b25735019ccbe1c032bae9102a3a934c068a409902d67662c0ae87d43007342abc048abe8d0116c8bc40324741b0215fc0940bc4528b00bf719b405110d3700ff8e5e40987dd7900f18f154035539fb025072e140abb0c6d00ae55d8408fbd36701bfc198c0151d5490196267540a9380450175c89ec0a237e59024785c640ab3939b024b977e40830c00d02212df840a0d98d901dad3b0c02d7dbb301ebd7f4402e5270501a6ad09400fa7161022f957dc0a3b108b027969e84094639d102e8b0c0c0575ffbb0284f7db4081aeba70173cbd5c0361004701c6ea36c0a720ce301a24b01404ffcd6300234408c0364deab016922b04088f49ab007fee1cc0a20544502db9578405d2196d009161a4c01758c5d0093664ec05479de1024d4e78c0a45f65102d6c1f9408ca1db700e79a284079b1ccf01fbd8524009d0433019b850bc09b1bf5902b35710403e48431020da1edc0263e58302ba764dc01a9c98b00f02350c029ed9c1007d48b84027593ed020a0aafc003ac55b022258e54004bfce50043bbfcc05866d47009c13b1c0b47dcd301283d08c016a8a2d02086842c02d8a28d013b13f540296c049029b0a964052a8185001a5d4ac066706e50171d25a407429479025836594075a38bd010cc9a6c0507e861000816a0404202da50272a359c02d3eea700f1156ec084922bb00732ff54054287d5005f6c4540b4279510094dc8540375011b02a5a8e240696f19f0085a514407b286c1008decadc07014c6f02191bda4008717f9018062d2c00b8eeed004bf942c046250cb017d971a40450c4e501101a31c09984967004da161c0132c459002335c3c05878d2301232175c07bf94c700134ea7c0483d997004526244002f7b2900f8d66f400b2f4dd01d223f44080d73cb0298dc6b4093fc699002c297bc0b1e49cd021e3929c024a17b9002d826ac04a7d80f012026adc07c4cded02c63cc9c02fe166502612b9340aae20eb025ad7a040463746302ccdb35c01817a9902c0435ec0a10e52f016b8416c002a5d6502a0a2af409ca35cd00f4807cc0b1c4eb700c490f4406f4f6d100e10e20c0a2d345d025f0c3bc0024fd5f02347780c0089b54500dad956c0a5ad00f00fdee2e4055cc79f01022ae6404c1c15301f3cdaf400dcb18b00368f8dc0a0fb42b02a0658b403ff2a150080f186404bc9479023a141bc097dded300f63622c049958df024d888c402c58cb901d4e5444034e30bf0111498a401491f1900cfbaecc05dcbfe70213606bc0499d9c302925b1b403d3ec2902746e35c06d29439029e8b63c00b0944b01e6feb1c0304772b0149adcdc04a9abdf027e5b50406c6a0a501caf80e40ab59d9901bae435406f339cf00a90f75c0868f4770185c3c2403200eb1019a50c84093c7bab016a910ec004cb37b01dd4918c00ceeecb0170e7f0c09db8143003d68e54017042db00ec3f19c0ab01a6f00123656408815ded00d966c4c02e8d17f00c445f0c0abfbeb9020e0f6ac095b8f2500e16db8c071c5eb1029842a740877d27700a2de13c0801bb3701c4a456c0a99625f00a771ba40207e7d90160464340105b14b01fa2f84c01b9555301dea5114069ef373022ff80e4024650290123a473c053c0fa900537e4b4093a98b500c7ceb1c04f9f35900d88e4bc0878425302370e8cc0a1f3f21006792a5c0508b96100bc5bc5c069966d3018f6f4440930d24d003274bdc02e3b6870012e635c019d12bd00352fb3c0408e8d1001dd708c07fe475b02521368c09ca5f5d001f4099c06a71273021cb338c07914b0501b1b5efc075cd00d0121984ec02c26eeb00bdb62b402e0d8f70279f9404085709030202ec24407abc86100ac9b18c006b993d0017ca1fc0a3e58e301801bc9c091475f300741b074011f042301c8055840a0965a300ec6d84c019079cf019c35a7c02351b990029e36cc05754d7d01e498f8406a4ca0301184af6409b82da30255a02f4052b4f2f008069fd403ab0d3b00713c4dc07064e1f02075ad1c09ec35e90286095ec075f393900d98ada407561989023f03e9c0a60b32b00bb20e540748a1590137db99409afb82700bee725c05a683c300e5e17740042593d0243e561c08ddf5e70038943640511807d02682a7ec0a03f6b10265fe7f4076c481d00dbea5ac03dccc1501b9db70c0199a037015f1f6bc0900463d02833d884045c60610142ceb440a16dfd5019291fcc04b6a16901d6d3dec089b5bb5013578bd4080733ff012874d9c070a8b0d00b1bddec00c7f0af0003d905c0984b0e7020078b5c051592ef0283acb54015ef6cf00764feb40772ce370173da04c057184f90111eb84c0885629d0141974cc02e33dcb026ce6684054720a3019760e1c0841193d006cd54a40503ddf301e4b5254029325db008bca8c406e84dbf0197b85dc099343a701ba382fc002cfbb10223889c40464cf8701fc04d54031fb75b0101e71e4033021b50283660f4043769d901f03567403bb8b95025e0701c04675a4b0139d36140679e31d012d51f2c094b17eb0104940f408e8c3770287d2b2403edd609028833b4c0438630901d65a8240703a1f100077da8c010bc331008bd9fd40555d45900234879c05910cb1024ac7004089f9a650181c6c1c06cc507f0085888b40018d14101bb60afc04b87fa100dab0d1c050c072b007152d340431cfd101747995c07fe954f016996b2c0281ef110232f370c04029aad010b89364013162cb00a0045b4094403370015b81ac07fa1c8301fb2e61c0393d0310277013a4086377a70080f0ecc04cf84db01f6e257407f806cd005e4655c04218bdb00a3ebe2404ea5de50130217e405829c3b005c2a08c0882ed6f0054b9a440887c95101b2aacd404d4824f00892214c09a5f32100ebe2bbc06ab41e30195d7edc0168bf7f017ec459c0957a2bb0278224fc00749cb3023a94d7c01494f7900a82995c0176595302794078401541f9500d93aa94095b607f00c9a40ec07905355024106d5c0764b9ef0069042740682804d017ebbd2c04444f050093c1ccc0804a9a9009fabfb40164adb3016aa1cc408f5f4dd013e81ce40197c9d3007a9786c017546df017da19f40802e983021f852a401f1f3670069e1494012e864f0181d1dc4023b20b5016951f8c0961a5110099f195c0466adf102685d76c00f1cec500100416409627f1d0139f324c049fa5d700a874d5409185e39018d2740c0066e1bd01879a02406254991005d14abc00d19791024d72d5402a2e72b00bb2fadc00c6200300dab9cec098912610214a220c06011673004359ee405346cc701dd24634046746b70255cf53c093e0863008bcda7c09414e8502317af4c03838e17005e1b304059b602b01583c8ac03d73719011e47554097a6eaf01157aadc05c3f01b00db21e14021a9d6d01c15d64c01a01ea902311878c03c3f72100d3b8254089b07d7012dc7f0c04b161ed023cbd58c00c521d50007b7b9c00b5ad150186d8e4c03cdfcdb02363d7f405928b6f012d3a4ac062e9d1d0086a0154005f94f701e97b97c06bb637f002a6b33c04d800fd00a2cd5c408c95e0d00b7f759c055831270080c1cec00d840f901a3dec440275230300966494c018c808500ff2ceac03d53c3101a0962c403a7cf9b00386caac0383e09d0025ccca40636f9bf01dec7aec03e29e45012585584046f82a301efa2e1c009736110146bcbec0279907f00a0e67a406ed45130043a901c0237cd9f016636bdc07a2838700f2959dc0561edf700077ab2c029feb010075911cc008b3b71002e104640495ce6500391dbdc06c21c1701cb8edcc00f58fa700388bb1c04f7428d010b926240749017b01bdf17a402bbc23b0201b656c0507690901b32f1d40785bed101f1a60c403be81f9002e2bc7401cc77bb0186bd6440402d603023a0ac9c07a801b10175114cc0624726700b3174b404b8b3e1011e0bcf407dbfa8f012cde7cc071546a500ca506b40090176b00e4b4bd406bed85300c8fc99c07f80815000779b1404f8419f005ac571c011039af004882fe40414b0bb0203a0e1c026c0d2501aec568c00310113001ffb90c050ffd33000bed114060d985d00b2b77fc061d573701a09ac5403bd9e0101235a9a406f4d4a5011830b6403a64c070210398c408157bc901c1b5734086bdd850188276a4078740710106ae214063fab8700434634c010dfcd5012803d9402f8eb3f0162b5ebc0065632f02318e12408bce1bb00ca798e403a2111300c990bd40308696101d11a8cc05baac2300f9913c4052c01ef0014bc3bc08602369013c7be9403f10a0101236031c06da365f01e837114077bc27700a98c51c05d150e101e768a44065bfbeb013971b4404f1b639018798cc40618c993 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_4 : Segment 50331816 24160061 62914728 236729953 :=
  cert 768 16384 0xfc78e8c00e2d8150038b1e84012fac2900f97eddc052864ed005febf540ed2ce2701474990c0a4fd085011d87ff40914c0390296aafec09b57adb00f0db20408ba7139005166cf40d1df8dd023d781e40c945d7f03a6e89cc0b7d9f31033c571bc0d3acbb700e018eec0ea24b4902018b144049a0293027bd7aec02ef4a9d0176956340b4236f5028fb236409cfd05d0392e323401fe80310397033ac0639eff702e69a7e4098599350216a2cec0b01247b037839b8404b977f50021c676c03a7357103707f5540bd8ec3f0014a6794070f6be3032a0164c0c32f39101ec7831405c16cc50332909c4043cc3870058380f40a94404f01030854c06a2c617039f65e440189cd870093ecd34031ef14102cfe210c0a3ce6ef00e16ba8c07fa1f390222bfd540d0a205101a86320405cfb6e502a5c566c0b6229df0104393fc092d40fb03a3a49ec01d3bf830183b84fc0e5d0fcb012816b4402e1c8c902f4890a409cf7e79016cc880405c6404d01761ece406fc789301d4a7d7c0405d9bb02de52624086cdd250142a6dac01598361037f37fc40a60c6d500d3c57a408fccad70244a15540e10b7970222749340e83bcd300dd4c2a4020e6fc302e5dfbc40947e39503517f904050fb9590202a140c0bf628e9030e402bc0b274535033ecd5340b5aa41d02ee253b40cfe638b026ccecc408d35dc7012c91c5c0538e8a502b8d273407443f41035662f5c048935dd012bbdd440977ebdd02120694404c3c337007926e5403354a7b01beab48403269bc50061c0b340226c69101f22e30c0cc4eb550184f45bc0b1d847b02a2833ec0a2943970383397cc0349c8250397248940bf837a3001b5f364056e6e610203d85540843d4b901e75f21c0a19e70701fdb13940afb630b00c1eb78c06157861016d7984c05776d3d00ea8b8e408d0bafd0195a616c0815b2e10167b537c06d799490260869640d669a33030282e2c01304afd01fdaa47c0e3bb0a5019b252fc09b6474f027ee955c03d5924d023b92dcc0d5734570116fe5bc0cc32691001bbb21c05b0bab900e956eb403b3ea9f01347f68404f370c302794c43c09714ec9006c714dc02acb11901bfcf8b404420a49016d1312c0bbce1c30341a593c0a2705990127de86c081a387f01f3a0e5c0d35af3902d83e54c076dc36d027500b3406cfa6c701c3d0d0402dedb43005330224050f97bd022e1b6540c250d11035b5372403422f4f02590f27406f78433033514c940c6745fd032d5fc540a88c85300c41299c025559dd0038b5dcc017bc131007d46bdc09972fad032f8933407f6d8ed00ac9960c0df2003902a4ed05c0ba252190330f731c0d50101f0079f740c03be47f5030b27a5c003ad54b025b71f340742733d02bdcacb405bbddbf016cf62340b9ee10701b9d655c006417bf02f7527040986c27101b372e9c0dd44ce70069fd5b405ca9ab10264be3d40bd16565031627bec0246875b0034cae6c0597cb8d006f0031c01f897390145c90dc0d0e901301d6ba59409857cb9030f79ca409462f8501062aaf40441df0901eb22e3409b2ffa302bfc1a6c016edbbb02ee6dbc409999c0500b98086c0689803f000ee4a64091f0e9b00f6f81a40c2f30710180a6a6c02146683008bcb9640c0547e90274eb04400a454f502425fe1c0a9e091b0071873bc01f561bf00e70ebf40658505b0062fe60c0d148d2d0267d41240b13b2e70116ceacc0043e87102e10a87c089a71b101f9a8da402d654cb028c8d18c04a74293025cd4e0c0d840f41023381da4068d219b032cb71ec0c928a21025ee56640c9c687102da5c934061e1eb100ff2607c055874b101b7a382c06b393db006fd592406c335af01201921407f24c3f01e9f2f4c057471f300ad27454043a1d5b02c08d2cc069ae24b01d8df484057362ed023ac914c0668135702a7f789400f1b77f005dd6dc40953e31f01fdfd8540d7f87750238c016c024d3041003f967b40b607203002ace644019f162900e3493ec06377faf0115bcbbc035f2bff0293d6ae40b91db3302efc7e3c0d2b80fd01ae38d740b3adbcf01e396bec0b293b170358c31f406aa0d7d03432281c0c1869df027bb1d1c07beda0d02daaf1a404fd4dc302e0207b40a90650d01e31835c07c4ab4d02322373c0b0c112502523b1c406aa302b022df0d84085affdb032b281ac0bd83dbf00d34f4ac09478d0f030ad92c401fd263f01eab15e40a2665cf02cc1a6040d52c4ad033c0c4c404d27777025b28b84052760f700e093ab404f892f302a4ffda40a562a39001c2f09c02c3de0f028eb688c0b94fcf30088a5a9c0773b46701a41426c05521e0d005e2053c0427a973005ce4ab4075462b703036d83c0d2e6ab50235759fc01974ba702341c40c0170a84102fdf6a6c0307a04f032d3ab6403213bc702fff496c04b45cad0066aa66c0c788f4900a72b4ac064216f90159e17e402fbad970295d79f409f64afd00502a6dc08bdd2bf026e7be0c0800f45f024213d3406ec548702dfcfa5c0120ecbf02fa640a406cbd741018a90e840ae12e650247357ec079aeee502169fa2c03dbef9701b80854c0cfa154b02d238ab40a79018d0341dadac028b1717010d8b2440b2cb0c3019f6754c06cbcb01029600ea407ace7ff0179842bc0a440e1d00684bd3c08673373030b99b0405a9c293015be3f840cf1fda700f6a80b40c5c7e39013c209a40ac67c5f01ed1ecdc0b7522fd02532fbec07fe83e902f03e9cc08b2d62102a24d6840ab231bb030ed236c05fd618f01c1743e40cb627db0216dd9740a42836502e8927c408bb80a100ebb568c00f2c67d00ecbb3bc0695bc7902fc006e40197f83d00d36a8c40233b31500386279c025239c301fa16294002884ab00e2b7c94045351f70269039d4039f4073029c288f40b5771630330041940c4d250b0069117dc07689955032c47a9c0ab47f0b00c2e0fd40084b3c702035b95c07e0d0d9019559464087a8f610299b22240253891d02df9e6140173f40b00275ad14070d2acf0166b239c0ad8c22b027e3333c0af5710b0311d4b2c05ac067d01d15ea040a6b02450172889bc0033103b01b7f4b5407ac0255014d7ebb404431b2902ba1cbbc0237eebb02d58e5440269b8d10313e1d64060ed9bf01152f40400a8a49d00e36c32c077adb9901e0bc53c0425596b03072ca4c0b284d8f0318ccf4c0165d7f101ff89f140afe47b3029deb84c0abd336f003ac774c04d78c97009c9bfcc02d2ea6302df2c16409b0d9d1005d0b2f404a1aeef000c559d409ec3509026a0be5c01d8f4e501153e60c017e4ae70157cb8b4090c746b0282a4b240cb46d81027422c3c098c29330281b4f8c04659c630112459340897258f01e74829400005b7d019a7540400f49841031a0250c0932106902fb328bc067118ed01e24804402c8d3b902b6b2d340b5633b700f08cd34076a5b8b007a7ba640696c3e9012bd05cc0365def900fff62ac050a39c70131a204409ecd2fb03258582405e50cf70206bc0fc0ca02b4f0138d792403506c73003415864032d3e8902fc47b6401ba6c0b021aa1e340ad0b1a501cc7528c085ec88f02b7bd464009c645302457214c006ee7ef02a0dc44c08a25ef3019f0549404b12c390079ede84032e3f550000e559400b91aa90059b2c3c0318b071023c1c1bc0b10f0db02cd1509c026fcaff01e540f9c06e2ccfb02fa5066c04419ddd0189493f4092cbb6d00ac47aa407996a03008d84abc0b2aab5f00e8f36f4058d82b101b53bb2403b4e8c5030f9f53405387c8f02aa071dc0a6d5ff302a49f654062a864f02cb083440c22861700f2c1a2c0b7ee959027f0c5140130856d026488f94057594c5030209d5403ae3971005380a2c05abf26b01776431406dcbbf3006a1968c09a1f39d0236348640b73ee7b02611eb5c0aff38c5004352cec0688a1f300eb84f4400ca237b01be0b88c03902469022d1b504031cf8a50162d4a7c03c5465b02b7b57640913d86f005d58524088ae8ab0104ad00c07c344ad00c91ce8c0a00970502ba79efc047861e7013c27dec00e1a58f02f5d0e94019696ff028d128740b46f3db030989a3409419f8f00784636c0a74406d00bf93c8c09de3ddd00a1d577c0a30eb1301a951f8401407267021dec03c01954c3f0019318bc05c2a4c500cfbeb1c02762cef0132da3dc05083dff02ff5d7e400eeb9fd021133f94043846bf01509fa5c027010b70166f2efc07c79f55014cfd5e409bd466f0306f1e4402452ce701479423c016210510151470ec07370a9701d8e403c016be3db0178b43a40b876065021a6265409713c65022cd351c0674d7d1020e30994062c55b300ba19f0c0394b34f0012f5c940ac0aed90036d526402636ec900b50289c025df72301b6682340aa642d901e2b204406b1d01301ac8550c0414a1e702079173c0ac3906901b62c22c07a8a08d016b491140a972e3f02c4c152c0a720d9f01548124c0450c55f02191cd1c09f8671102d1079940580c7d901de1f52c0556ee75007c4460404b7622900ad0401c058e8ed1008f26dec0170a73d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_5 : Segment 62914728 236729953 75497640 3766943 :=
  cert 768 16384 0x427f41240517f68500c46f9140c56591b018c1c39c0ecc99cd037d0026410631a9f00b1407ac0097986d01a6b24dc0093259d000e47e0c071bd9a70008881940713135b0345fe3bc0347b16901ef1a1c410432d17034f5847c0dce579704008486c0db19e3701e37f23c02cd32a10417d24140bfcfbc90044d86040a24c9350256c55ac05c17ba900301835c0bdd833303e7f6c3c11b285fb01d6ca7240fb3cfc901b1316cc0001d0d30354b11e4073149b902a72d15c0fe205d700b2af62c021a63c1022c4ebf409ecb0fb00750e3bc0bd021df0419f673c0ee6b6cb006c7b91c0ee36bbd030f533e40a4eed5103bb5ad2c0d2a4f6104634ca7406b05b7d03249e92c093b705101cdc3eac10cebd2f00792a6140ff585ab03585028404bbc0930281063cc11b7e123003ec45b40cfc594b012186c9c04e380c303db674cc04b756f101bf4807407da185d03c00b18406119997017df8554019f8bc3031ab87ec021a83e103e3e2084061a3ca503e228e14111d3f2b0049ab7b40fbc164501a8766540559683101a84e01c0a12ac0101b7f6e6c0887a3f701518fbb404b24a8900066394c0614934f018329e8409009ec9005da48340a58608300cc0cbfc0b6b3557017e50c540b55452503c428f1c0ed5ae4b021a2afd40f805e2d03b710c7c0663ff330106d47ec081f117301edd1d440d3166cd002eeace40c7e60070086541ac0f317cd301fd753540f57b7ad008ef13440273907d01ec6fcac1148dc3903443d2b40ad5c0c700426355403a1433301d8f391c052e92e7024962f7c02d5990d029a1b954044f7c1303f19f1540fec26bf00fd249340a7ea97300156cb540286ed4703683bfbc098273e50040afd9c07f4a6a704437c3bc083e6a870332038f4033f77490198b54040a8c02bb019a6d02c00b2d247020cacd7c0ca6dc7d016f1d5740cfcc2890115d25cc02becac102e6a05e4070b26bf01c613f4400a4d1d50320334a408905d9702eef07b40d9b33ff00b92a90c0b4efa170384975ec029502d701b5b4b5c001f985d01a00e48c077944fb0434367ec076c50e102f645e7c0caada7d04283fc0c106101d5010c3d4140563ed4d035536c7c0b35b0a3021aad33c00f71e0d017a384140c4924d901ff48a9409fd0bb1030252d440b576b890095badbc0b7eb7430013b5c6c0d671a9703079fdd40fd75a0904034e344061f906b02632352c0da5e77500b38ec240d8bd3fd0273a6a9c0edf714f032b19c9c0877e4f503b56cdbc0c88a0c3037d05d940b5fc4190078ba42c0a049e2b02a5341140f6e55fb0138797cc060734b1008fc64bc034750bf004b56fec0ea08a010168287f406df23bb03c4b4314055789f902b34032c03308361013e52c2c022e843503b7d6d9c02f45f11019a54ce40f507ad103ca19644019cb3bd00fc822ac0fceb34904088944c05c5ece5040df6dec025fafa3041f264cc06bf34cf03ef36e2402af5677028113c540fa44dbf003849224035507a5005dc5c6c04c9ecf7008c998dc0bb806b30219c34dc01cd812b0417e34ec0d9c6e37027b7f41c0a0a488702fabcbbc07dc52f101a497b5c0429d9c502149d72c05e4a9f9039b77a4c05553ee703b6de2c40a4d55fb02021471c0befb9470250674640621fb0102033694402bcd82503c95b054093fe89701da7962409121b3d02236cb140d96dc8f02326f2ec07fc77070326b5c7c0299195701ff3d38c1087f27d019aea5940be44a01011101cbc0a0827150045aac7409f6df5d0141168140f61905903753a5ec0bb0b041037b4ccdc0b2d3441014822d841079d503029f811440d953cc503bf0f3141075d90503a0302440dd7c5ab0188195cc0a5c741902f40903c0fb6ac1d034a682740675c503023c0c39c06ddb3cf0386b4fa408fdb15f013d0a2d404f363410126fc9040aaef11502be0c7440323c51102f0928dc0f8fb30f00425eafc0eeca7f300718d4640826d411019fb483c0617ee8104079f9e407e08c4300f9a708c0e1986230050b020c0d0702c9034940cf40b0e2d1b034fe6c9403f3a74f014fdbca40c6ad6af01208e8f404c9de8700f91152c081913af02f05804c0bc0504d03aec504c07477dad01b77328c0c6f78b9003708de4028846b100516b6440d83a2d301224055c05b5ec8901b5590d40702a2ff02d7861fc03c77f4d03342b31401bb5071014b08ae40f7ac09f00316b0840863580702ed2c764025cadd903cc0cfd40d6c41d301fa9f0d4095bcfff00446f394040e79f3030d1a91401f2ee6900342e01c082e387101834843c02bfff2702032a0740a48178300ba1dfa4098279a70105f62bc0e0e6fe302a7045ac09b1b0bf00bd6cb7403f570f100b3f54e40f95410d01dc5d4a400a636ad0166e79a40bf480ff0362029d406f5abf301c537bf400bb9bc30074ec1140996165f0073516ec08ef552700998fc2c039ede170290c6424094628c901be252cc0df6396301c1f95340dd4da930114d4cdc0d6cffad032360dfc060aba8b040d6d3a405a40a2302a0ff3fc0039da2b0316fc6e40dad694702a1d74dc0088569f035f21b9c0eb76f8f0057557140f4a7f5902a3ad21c0e3227e702cd900dc0061cf7b00030361c00edd3c1006db90c4070c905903a0ff46405bdcea500aa2afcc063cd861020dbc8e4046adb1101f0789bc056cb37d01db9f1e40a4665810236ffc1c0aaecd8700f3a657406f1eef300b7d5a6c077b3717026c7c2a4057c29c101555dddc0a7ef8f902c89f2b4018ae8d702850b1cc05cce0bf0053b5ebc0c7fe9ef0125c805404e21b3101c72a6dc08bdddf3001b1c734016960bf01b8d6e6c07c6b2290121bf7b40185d10903c1e43ec0dd9b0b10324e4f8c015c671f005c4002c0a3e603d0252d90e40dfdd4330376b15ac0e40d3450166a37ec06e2121f02fdd384c0dbb2ce5020262e1c09930ee70007d1f5c0132d01900b239a9c0598349902c38c54c0725c9d7027b06b140de7860d01c40692c0e18126f02bf4d43c0c37603d01e6ee08402eb2771022db9a7400b087e30075c44140c3f3f4b0359e900c0e9e8535014f5e4440145281302de396240957aa6f02bb1d3d40d758eb7037b347bc0fc7f7150215fe76c0cf0c7db008292aa4063561a50330766040d3b5ea501b9ccd940fa6b61b02ca04adc0c0db483036d1b8340541ed610017f3fe4054877d903f82017c0ba0ab2f01a5a916c005540050134e33c400a4abc10236add7c032a3e990254588d40002fc2b00352b57400cba98702956f324037cc8d701859bc7c07d75d7d032f7899403b91fcd01660c41c008b60c902ad304fc0d8bbe0502cbb42dc0fc0f4270085370cc05ab993303764760404f538ad022684ea40c8ba037016a2d0fc00c503af0064a3b9409a4026501201a7440812454f01eece544059f5c35001e2af4c01ab46150026b377404c3c5c101a4fcd54026460ab0054a3ff40125a275016de78dc080d04b7008b3d3cc04acb4f900a413b9c02d0a18101f29be840c4bf76d0247430bc04e8d9c5017b41d9c0ca0376502b30126c0f161a05019ad5ba40cb41903030fdae74008b49ef01667f96c0b768be7028261f6c0caa866300b2ab8dc087d468f03c467ee406becf0900aa7db04074515b50017aa1040cb840290242c8e340720952100708e2340a8e1e850264c8dbc06d6e85902ecbb05c0ad9d77302c7e0ea407cc202503730746c0d1c133501a0c3b0c036662ed0074cb01403973a7903bc915ac0e7d2799028c8d594038461bd00dffa5d40d3682bb033b18ce40255a45f02b6279040ab5f99102c514e840edc2cbd00157142c0ca948cb03545fccc04dc550d03c8c316404975f5f029f7544c0e7a328501ca2bc0c01e805fd02c8c9ce4015cd2bb01fdf135c09cb75330033fe8cc0dcccadf01a96666c059e24e9004eaaa0404243e3101b8605540bf9b58d00cb982640cfb05a3028ad8f140230be7702c52134c0b4f8a0500be3253c01f70b090018fa7c409cce98702c8f07bc012513750256a3bfc05f434f700e8484d4066d95b302a5bfee40056cd31023e2370400297e550128cfe2c05693767033e0e6f405f82467034e2699c00c682ed0248bcf1c07eb956d01afe91340822338100a36bd1401fec21b009dbb1e40c7a98d100b208f7c0121d1e1025f744d4014da61100f25086405e2ff4d0123fd154068b1f470113a0bb40e900049024f37d6c00cd818901840b75c085dfa43000967fe40dcc4ae9034b8374c0c29d48b00b9ae06c02477b0103546e1bc090a43f7038bbf69c0a65af1102731d35c0c9ee50300cb246f400bb852102ca689dc0280c95b024aa0af407865f47008a405f404ca565f01a7861f406d5eff3036280ddc04225dd7001c33f6407f830a5022a37a7c0bc7690902bbc1884030279b902fe131040ba80db702d1ab3040e7adec302c970dbc0c6966f500ab568540915bb37005b400f4028e784b02737b2740b2e8f7d036408f74031f96a10234377640ce6d87102af7fc1c03fba08100c8e22b408398611016360e6c02c99c11035612a2c0e4307a302f6670ac0e1c3661 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_6 : Segment 75497640 3766943 88080552 24228917 :=
  cert 768 16384 0x337cdc6405209c4d0385eaf140166c6f301418beec09a2471f0414c4dcc1399192f0158b08340b1774b304931699c1283ba43033faf10c06f9e96d024f541b403d283c903e238db40f7bf5a101742c784074d7a3b024d0d61407bae575013174bdc0e5705ef00dc035dc11b41a3f045c2df140d65d7cb010eab2cc133d8b6f0202c5ea40afbb107005c04914113a489b04cfaf13413446093032f643c40cf0ac3304a19516402b74e2b047f83c540b70cbe10202bbbac0701b54902601b6cc09d878ad0519ea3a4028176d5019b205bc010965ab0371d4c2c138661b3003f059fc08f7f8d9038c4408c07fb2465019f6317c108d32e1039bb9624011e091902c430b5401b842c502dc4e4440b255a7b023d2ea24030cbd7302edbbe5c05bfbf8f022673f5412e403e90050d551407aa4381015c68364121113a9029ddceec0d2f69b701204f2140235ff3f00c63c57c13bb4f5701ace9d040c1d0f35005a06494136bc547016b5118404529c8f0015574740afe5e31028eb17a4131149d1016e6b66c0be9481d0494e31640efb5f1503b6a47dc02ccbdcb04bc035ac1008ef33021f333fc0309527902bf423940792da0304e0a7e640ead9c5702fa6503409bbfd2d0256f203c0601a0f702a2d124c116b14610302e9d34078ea93502b74e34c0051e7b90332d7e7c0d084e9903227d74404f46c2d00432adcc0e46aa0b04c8a15040473865503394fcb409a6ca8d040bb5a4c05b0cd6702199e7940ec0cac50271fe77c0179fc1f043cec5f4079b9fc503e2909541054f62f00190fe0c126053af01716cf34023b65110128dac8c054f8e75017fb9b240efc95c102f6a80840adfad2704cdbaa6c0d2ba11d0311b11341296ee5b037731d240eb2625502637182c0c07cf1902387d4a40be6843303d1a406403f1185302079c9840e30cbc304a6aeefc12ff3d9d03e84dc3c08fad8d9026c0c8f40e21b949029ccd55c0370111b009cf794c10598b7704e246a3c0f0513dd0117bf85c1173d187012c87b54035df83b032053aa40cefb2210119544bc142eed9d03dcf097c08c723a7023bc656c065ed6810167b2dc40f9237e70284a9dcc0ca440d70202bba4c0c982eff04ffb2f2c122976fb037849f7400b32d790112a68cc05a6e209044330b9c1380a095041373744091632ed01c9be89c11343399007d00cb4029ff80102bf6eddc00b241e704cadc594005283170201250bc0808183900d21dabc075eaa8702864aa14115c421700e0621a402ed45b303c5a4bf412bb5a4703792ab44034eac3b05083bedc04c3ae6104167481403188b4b0231b033c124ed9d7037af69dc0fc31b5903a9382bc08a52e3b0380a2f5c06ff2f6f0230720c40a74bfc701309e38412124639000caa284128619b10449c0a7c1163aff5038de749c08b16e490373a29140353e28104fac85d41138283b0448070a400fa88ef00a05ff6413338fff009989354121498570439cea9c05744bdb01a42e5c400e2237301cb5c7140a1e9607011e5f4840b3242e903f6760040f9efc7b03d3de56c04d7f293029c8911c07e5b9870472117cc040be83d0325beb5406417f0f0005683840d659ddb0156bcec412dcf00f00bb5fc6c08f5e5c701d43ec5400d06581020797f7c0d96737702789997c00f886e102906b27c0f29168700df4b9a40ecfe4cf03ddde9ac123598b700b8507440a23e3ff04ccb672c0d558329006b8dd3c0092291303b9280b410b62d5f0233f3fec104588f9027c70eec02b293ff0181bb5b40fb479d9001607d4c117eba6701e7c4bd40f6f15470478537cc00db588b031f706940748c86f0123defac04e38ee102c0a3c44069543f300da7b73c087f2b3f029ef406406c7d5e704cf9bcfc0f917c61046f08b7c056063c90315f464408fc8c37020fdf86412c374810007b6adc018e0b15022914af401872abb009c855340d5fe80902a4ed5440e1674190439c366409dff0b7025b763240e0b62cd042056d440a5fc7a902cc7ce2407bfbc0102fa44f8c0075c43900ecfbc84006a270b0414ef67413129c510116ccb0c0907da35044744c7c02aa33b7020aed9840fba176d0278ce0040be7c061008c4bc840f053d13047c0f57406df7fa10323efb7c1152976704ae2eb0c013cf781028316d740cddc7b30438edca40ab2dffb044003a9c0b5540b7015ba247c1380bef70216960f402073a2900296a9c40de68ed70188716340190be5b03b8cfbec03e7c14d030e08d1c01af9567044b465a40da9848b0214149740bee193302f8b02240300a4e50191d792c0a156d9f034dda80c0015d4f102555b7a4129eda4f0051e6d240049d8af04c8a80140a4fee930010bc16c0e45267900ec1223408dcbfdb014fcb49c0ef3636b039bae2840bf6d59d028739ad408557ecb01dc8329c02a7fb4d0006efbec0f8160b1045514c8c12f5876304c8476c40599287300d354ae40f17cf2703edb3e0c0d4fb00f032c2fb340ceae8af00c17982c0452297902313953c0b49ab1501d81f62c0ebfb933042bc088c08176f670103830640050723901275cfcc0a72273700778563c0809c18d03fdf12dc0aad2e930336981fc08b031bd013fba99c0d347b930061702bc0fb6f7430177d345c04c0f417034f8dac4096cea430034c612c03a8552d000fd224402da6fbb03047a96c01044c3f03a6163ac101f6a5703b020c041309d36903f0f21fc10dbb011006541354117739f9025c2925c033631bd014d62c2c12ec7cab03753efc40d09a23702f4e916410e199d90036f510c0f07878b02bc2187c040f20c702018b6cc0247a62501e60dcfc003252cd016a07d4c12debced03b74636c122d13cd0324d9ccc0847793d003f774940e4930d7035b296540938b1170290bc1b40cce654d018dfa384117e99b9042481bec0bb3da2303c7ed52c121739e9033302f9c0cb6dce3002cece84056c33a50337415c40a33f861041373d6c0c1adcd10466a86840ba4984300ba2738c071df4350281ca304022ec421012099ff40c66e01b01ea468d4054aa5e5025534ecc039b7eb30453993c405d1e9a30164a975c093c585f019f3257c078aed830402bda44062e4ffd03c43532c05d431bb0382d994410a6565702a1c5cb40579e2ad02df60bf4012ca677016849f441172a005047b6e2c41264eda9041e4d0c40ee011fd01b6b347411788f8b0055a0e6c080f778700803080c1109e3d903b5d3efc00e85b0b02dfc3fcc0e78c78d00792b3340d0c13fd034cebeac0c16572b03d1c7bcc128cee5704233361c12436c07025c883c40861ae7703f897aa410578cf3031cb241c0d05bf27031a54aac0e26f1d10276b9054058542c3008e0d12406452fed042e246fc051620a90320dd5f40261b74b01aac6c7c1198381b040bd9bec060b57e5016ece4b40a6b1213006d07d840ada4b8d022e4f3e40ba829b902374aebc07c597070181ccb4c110670cf025fd3b4c03373fe5011d000cc02b902a103e44607c09b3e3a90324d536c034a60ef037bb86bc0e260e6b00ba231a41154cb6902425c5140353725b0148c6f2c0ad5070503c84d15c0152480901e3ed7b40172fecd01c08ba840180106b04829daec092d5b4502aadf86401e92a8f003fa836409d2c2e1046d4c7540e27814f02ff1cae4104558c9038227414053c939b04a40e62c072274ad02dc39524072051fb00f79202c09b619a1033cf345c0cb8ce17038734ae40d4c130f049f4fc7c01ddfdc70224366fc116c366b00df4b42c037e7b0f02f9c487c12295aa902df947140db3cd9b0495b6b1c085d1fdb01481fac40f02674f0042dba740495810d0307b477c06f4a45d0342510040b5d3e1903ebd2eec068099ff045fe69140f227ce1037b27c140e4cd1fd044e7b2640ad95dd501b971dac019a5649030c58b640423c7350165844340b1e9c7103d0d15bc03503b4b00a7368b40aa75033009b6004c055b9ed7040c3131c04d9bc470457e3d8c0115211b0337641cc02f0690d01e07764404571c65008f777fc111c3c1b01a4cee840f4c53b3038e1c6940904999904142cadc04dc941502a378cfc049c956f03835d67c070684fd02b659d2c06b0748901bdff7fc111a4f91015c278f40265318503ed7520c0b7d755f03018873c0f1cfa6700e8a077c08c1cc9f011879ecc0ccd55f903868bd241010af4f01cd503ec046674670255cd5240ba1b10d036a8cd14040cdb2f0306cab34073124ab02d7bf524022d05cb023e0278410ce956f04182937c04a2a6dd019778044029ce7370260dc49c00746e6b011da0b5c11dd86eb018fbe75405975547019150cdc092e7f110048d4f5c0ff5133703151e46c0568bf2b03185345c065fe3b7028054fc40dd3df3b02c0bdc0c053e9705021ba47fc0a21236b00d5a762c0c7474830015109240d19764702b2835e404945bf1042b6f2a406ce1a8d0051dec2409900d4104256c0b40e0a481700be39a640c4e1f1b01d92ce3403bb6a75014f94e34094fec030071f137c026e8311047d8a33c0ea6f1df02f76fef40db26f7504555a4bc024a6a9b01c5f948c00397a9f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_7 : Segment 88080552 24228917 100663464 373300499 :=
  cert 768 16384 0x19a524c41428102105a15e4c40fad7b0f048752a1c0bdfc1e502756629c01695569041b59a8c16db99db0466f668c11fc559f009485b44060e2c6b00d370a7c07c7153b04a70b274043653d903ca5551413f05b3b026b0cf0c02354e4d00f0f36ec14f8a36b02ff4535c02bb189105977253c012525a103c02327c107fc6e301e650c2c05fd2e8d02600309c1464d77503a3a928c055ef53503839c84c1388eae1042459e440e76592504113a2040642e9c50213d2f840e702f8d02625ec0c1183328904537589c0d360f750166fde4c1324db71005604904113e0937043c8e5b41037acdb02f0990dc156b466f014d9dafc0baf10df04b73dd34093ec51102e84c5c40df8e2c7028ec753c11e6d5b300d957c5405ca0c2705143b3540f873e5701a8cc69c174f078703a42234c0471f633055de2cdc0d5f0f2700d70b75c0b782ce50250e067c08c17c19010220ad406be782b048d3e82c155895190228adc340d35c9e7023a4aa040f37ceb101fcfc5140ca2d7a50178efedc0bcdb94905815f80c02f6ffa3058a142ac1295255b01e603b2c06263bd304dbccbbc093784ab03228fc640a53bdf703a55c74413d71f8f023c25ce40599cf25004cf166c1517d6890570dca0c13fe6c3102d90a10c0a695ed700850785406f68f05002f492ec108701490540e301c07de5c8301884fd4c0a0132e501d24e14405dfbed504438fd4400e444ed041448fcc11a3a35504ff2406c016b48f302dfc3de4032353f101c538df40b49dd0704177e8e415b245bb0343da6ec0e44c2bd032c5dde40035149b033490f1c0cc269370246e98340211961b03a4c10ec04d1c0f905857edac0cc48f3f05a81d9c404698089041e3aa4c145ccb6304af6dd4400850adf032f51e3c0bda76cd05120691402df3d8b01c4e9e8405e1d6af04df849f40b9f86df024de5bfc0338273b03e07e7040f947e2d03dc8f64416a0bf93024fbbea4168c9a6f01d21dac40930773b025c149e411ac012702385970c0c33d0df03870546401800f31039f3bdcc120d7f05027b7958405985b85009a127cc010f3bdd03b0bb0bc07a8615103b891874145767d101f1564fc039eed15045300b8c03d0f12f00805bc1409a1a48b03ea3fc8409d9271103a0c0eac170aa9190536bf31406599ef30315d1fa40afea57f004310e7402006b29030e530240927deab0009e066c05f955bf035cddb140489923702074994c0a0f1847034d4802c00ae60df036840ba40a1872e1003073a2c059bc41d001bfa1340de4db8101bbffd1c0a6a4beb00a7310cc0732ce890427b1c9416a670290229587fc0c1e3363028a3017c0663963504cfe548c0482bcb3018aab8440479394302d12156c096252ab0181105bc03209031031336dac11df74b30026dfba41646a38b018a9220c0189a30902fca55f414924de90407637640856b72d0271961dc01d41d1f046e122fc12c1cc2f058252bfc09d0d47701a8ebc1404fa2bdb01168892c07b6771b03a1a27240fe403d703cdb0d9c034ccce3004403d9415fb44cb058f1671c029a193902c6ecabc14503d8d035af41341566ccf900a130fc4078f5ccb014b128340d07d7490187cb19c16aaf05700c2eb7ac0976129503fbd682414e4ea7f0433cfd6403845d87052e3baec0aae15bd03b9d025413c5af0702adf6e6c0d125f1d00026ce4415d8daad00fb927ac0ba2f5ab048ca56f4098f59e304e902ddc05539e8503e559ef407e8139700a64b31c1440c64d02489c6f41331c4ad0337b7124125644d904b2fd3041278ee8d007b7f5e410aae5bd04dabd40c0e49094d02e786a2c0e08fa53036c857fc0d57765704fea4ba4149e284d0584a05ec034e79a500f6350d403b844430216dc91c0ee00daf03536f6ec0ce67cf100204345c02fd39130331a34ec10b87f7100ffd88bc0514887f00104e84c06d3a2d101cbd015c0710a22d007505da40018bd5f00365eae413bf8d69002770dac14dd6589001b2050c141c5ff701352714c117c61ff0496b18ac0c76b7f102f474a2c0cf4d06101e3bab040d7dbd7b027add6e40b26095f02fe47994090913e104bc4403c0f49a81103309972c0d8a494103ec47dec04e07c3b015fb4dbc0a53e75303273d61c11fbe8cf055fe911c038b514b0264e5b9c14e8952f03e6dae740eaba13101e6ef5940d885abf0362349541422608d00e5474b40f30b67102c70efb40af05e950530a109c0075cb2b03ac8ea14057a9c050503b7d5c07a92ad9059b8e1ec13803539034c50dac047c9257015fb540c095d909b00ac5a9fc0796aa8501544d014084a1b5504e33fd6411eca3a90400577c4093118d900468930c10cf2c59027cbccb40350cbdd046a9d51c15b455e305956ec1c0ff8e3d904bd6a55c16132e75019d4a334138b68bd012838ee4010a55a50195b6eec115bb847016b6cfbc0d217ebf058a0eacc1625a4f30509eecdc0fd6bdc501628a5640530241704f3ddb1c06bd52f50500fb27c0a8c466b01742cd5c14515299005e0461c0a48bf17053507ccc05dd008700631171c0518b8390538be6d412684c350560a653c05cc3865039c5eaac0a3255170163e3dec09e3eabf01b0c7ca40f5952a30105afe7c14845b930085e1d5c158d0121045807b3c11842579010c6af4402bcfe8903bc6d71c0e166c270453543cc0c74d53104ffacb2c15faa7ed02a12bc5c1545023b03faf52d404a1a54903753faec091b405702c2a967c0d12929100dae262c143cd63b053357aac03536e990216b1904068ecff305726123401074b570183626e404c56f370520037440a7730e7036ff479c104d31d300340bd6c03a6a90103344e3b4016ed749007a7a9940dc0a61501cb2b27c01032bcf02f922d4c14713bf3036497b2c09626299010a3a74c092cf5e703e3bfa440b10ae710146e478c0e4aa4c1026436f840c5ec6b50111714340122734100dd7d254127bc41b01c926f4c0b933d8301fb23afc035705d304a63bad414d8488301703e5d4094ed42d04c2198b410daaa99001b8aacc0005ebdb03975a3740f745ebd0495043241141567903b77c8a4151bb0630414d78d41404f72304af12efc073e14fd0013046ec1525ee8502d81eff41053f70105631527c13ec4e73020411fc406e7743503c3c15ac0093d79104e31c62c13cd74db04b46994c0112f4c1042250a2c083e5561027eede640404f8ed0081d82240c567feb012c81cf41527f2170070890bc0938a045005d383fc12faeb390330838c402956f9b011f6befc037c22f902c8316fc062ebed104508462404d34cab020e18f4c10c7cfef00cfc66dc11640c7b00329ae1400f5ca65033ee107c0d6e747f026bd69b4090cd8b301654740c0575f1dd054422f1c148313f904257c63c0b7967c502fe0fbc400a2fb91052b2fd1414a50239006c4a76405a0b153047d3334c00f3c6e5017eb293c02be5bf103144a814006526510342fb6d412dca15f011e567ac0ed0226305429143c114b48950174941a405d2356104f49e2dc00046c1f005dc1f84042df41f004ac9c0c0814765b006b7a73c0252e423012c7151409fa89b7038cb43840f83e995036884bec0597ac950146678ec10755e7d026a448ec0741f21d005efbe8c02ec8d9d0290c67cc07aa6bef00307fb1414b1c79f01a5145fc0bf1a001033157df40015bedd0354c35740bc8f29504f3d0f4404759f8b02958efa4088f173b002b66e1c09b20e670325c0f3c0e5530f302575750404382dc301845379c0d39041f02e6291640829382b047115c0c07df9fb90188f33e40f1e4ecb009cf83a40137ce53007bbd2040d5e7b2d0192b8ff40064e3b3007fbda2c115b09d10004cbbe403efb51b00dc8e2040e346b950306035bc133abe2b031ec334c0a55b51903aef665c032f1ee7017a8224403e004870353924cc0d095f610311eca4c0ff8fa610333c8c4c049422e103f4b52ac0c4ef38b00746b1bc150dcea502dc0b8d415173d1501a1d02dc04679487002c9333c0a8d8a4f010b427d40aedc63501a5d56640aa7c39f02020b2ec0f4e5b3d0165c75ac11416513031a765041081e12d03ee985e40c24513d050fb1c940a8ca401035821774113632ff00f1e44641430f2d9048a508b4104b6ac101d43715400b8acf7035a1eb3414fc0f4d035918984079c46f9045b47f740afadc91027771f0410ebb95b001f9843400e833670488afa1c11fd8675005fd3644018708b702215e47400ab397d045ec93ac038eed03019db23a41259c49b02785548413bb63e7045d672ec0ad241d303ae63a6c06346eab015d4b9340a28d3f30519fe53c012c8bbb034be55d409d865d304cad6e0c146a99e903015992c1059d44d048d07504046dc2b3012e307240dbcd0f903a314fbc09ed119b0070859bc0bff3e950538e818c03fc9f6704c519dec048bd0a902339ef040d4173e1020a7bae411a48bc704504a90c14fc250302769758c019358bd04c41b4d40659610f022a3da740047f77f0308e972414423dd10229b582c14b0f14b00ab1401c1454db2f00e29c6f40b804b5f0225dd4b40171b435 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_8 : Segment 100663464 373300499 113246376 73368621 :=
  cert 768 16384 0x3fbd89d4047dda7502c0fae1409ddc799051faff0c153aaf2d035b00e0c14dd491d01824ae140e71474101348a1541965749902129f83c147ea641029cc62f40e9aefd70419ed1cc02a533ff021ce453c07f372cd046a5afa40504568f05be171bc0a12936d011676ba407a2e5a901a7b9ffc18ed41c902f08ad740970e0110547c359c0b442f5b0339dcd7c1a6699f100b63a024066bb0cf00e269a640412b6e1008a8c4f405c5bd9500b7e77b413a41d5f0067681c40a12d6ff052533a9415d16071055adc9ec09d0cba305b3a44ec17b30997036ab4e84143289ab046f539e41a2eaf11052e8d7e401f04d77040c6c2d406b5423102d7b8f141a669d9f03b18790419fa984b064bc15a406f4b5bf01ec38edc0c13d939067d345140f6f773f05a9ffe1c1a56612905d638904130a5e8f021386a1c0e475617041ca52d40fb5485102621b43404fee8bd02aa2babc111d83850081d11b418f6907902c9f75e404a7ebd304fddbf641720f26d063e8dd5c06eeb7390425ca894164e16ed02a244ae40e1180cf033283d2c16696e190525d00b4111e0e1500370ad1c10df4009031ff069c079bf2e905034544c107789d101c6172dc1462a7d7012ad2a7c18a2de8100dc62a14022154af01fb55c7416962c11047584a7c00640959027b40524037a5d6305a20ccf41a85378704d7321dc0599f9eb03505a044138acfbd026d82a24082243c9015de8a340ce80c5901d603bc4155cff6504dc8315c0a0bc3bf03c41e344126b3d7701689711408f7202d05e1751ec0e12e95d05d628dfc0b867a31027cbb2b404f8c5830226c88841076fe27060853e340de7524300ba4720416ce3ce703106c8fc0a990a590079d8be401812af3055d2ee8418e84fc5045056de418374e5f00734c69c1138f0cd02a3f62340b24ef5f04c10a92419e00b2d010908fbc0f1a7ef904d49be3c167dd4eb036790dac01227c2f0381d33d416e769e903c8fb97400bab12d036a0800c15aeba2901a40ff4c16e61b5505319bb6c0477887301bf2d334119e355d0173150f4198568b3016a4ea540da0f7df004de1dac123d5ebf0249b914c16ed17f504baf2c34175f0de7055b8474c04af27d10544481c4100eae5b047d7608406d0fe1704da74854157c7e3500a18609c193d42b30627059540c07c5910374c9694136409f504f0e39a410d1193b01e30ffec01c342b303f93f10c07070399010d8332c136e804304eb423fc176ffadd011cf07ec16aae85b011716c6c0bd3c115016bde9cc0e9b754d043fbd81c0c5d6ea501aabf88c1928379d0196520b419d881a3031a66abc1582a253005607c3c13d0c42d021211c4c076ad781007a2d0ec030e0b0304c9c7904147b176b02806d4bc079ea7d30038720a410b13aed032fa77ec134c78bf046f15a1c0942adb1065e8f964130856bf0318db3a40192aed30031c3b940925bff900370a10408c39375008aa9bfc12b1af7704103ecb41182d59704a25cee401a2690705dff27a403019b870497a1ec40d8cf7f705fffc3d402d64b7d028b0b5541584657b043681e9c11ce48a701c67ead4095ad51b003546124182811010043cdfbc0b9fa2e1059d643cc15d1f87301c3329e409e1899900129ab9419abb37d0001f96b4064553b305daf8924054f10e502169fa2c0d0d886f045b64654028d3f4500466493c013709d303d0d73540a5eee19054041c9c15340f89009ab529c0eca7ed703e8fd3d414d15241010a7fca40866941504e00149c16c17f6900321adb410606dbf0428b143c14b254e1045128a0c065030d704e17211c017b45410124fe1dc08dc9e1703b88fe4c0e9d071904540eda40ffa11770648e9f8405439835041c4575414ed1e49055c689e405b99c1705e423d0c01026fe503e892fdc0f7544cb0379b5dc417c606db06011e6fc08afd6e504e650fe40f30269d02de595040d1f164d03066b1b418839bb90161eaaa40f77a5ad052186edc0bc83ded0398cba5c09504be9005639d6c12e9b9710007d9b041662ff4304539e27c14a48c4505098e28c06a4e49f039378a34196cffcb012d8167403d8056d0573864240ab4f99300088e1c411df9813007d3a01c05e0b3830439985e41369b859005fff3d4167521e1048e0a0e41606551d02d561d1c15ccb73b055776aec13433a6d05ab5ce9c00c02401035f1956c0d5b0657065968bec0c5ca29903e0683ec17b8cf2b0319690c4159a372103bfe6bbc08e9570f036ce153c0b26e499024f165b4175bd7370189905ec015c8f8700f2137ac0440932502b3623dc05e500bf032d545b414fddb3902e6e27a408212e0f0038ea47c06757c2304c5f20840682adab0374e436c193b3ffb010e876640b28e5a102ac2c1640e5f5121052fb50ac087e7fe903ff7708401b517cd03e7992fc09ec3edd009379c0400b3080b013e921cc0a961ee50418de70c105ebdc904929f87c11674a6f06072bf7c0f64b86b00b4a55a400f4cc6d012210c4c0e884d1702feab87c09796b8b00aae629c0f3aa2e706320b394161793ef05f4f74ac14baab950233a679c0345d34f03227279c0f86abcb00b366c9c0be29bab0592c852c17de382b014771fe402cc4c73038af5f94101099c903c1ed9bc13f9778505c0b48f41415da9b04c29e914114d66b904e7630cc0d483dcf0138b9e341540266302247edbc06a254bd05a373d140862a9fd02c854abc1247147f01512cbbc08e8ffbf01c507cbc0be1820705c40d1c4085f164700717c7ac0167b77304e3aa26418d1f4a1034d3fee404634d2f01563e27405c82fc505c852d140e3108090107bf08c037eeef1004aa0efc07f57db5004607f4412bc580301e59dadc05489ead05a49085408940b91010cf423414e02551043e35c440719dec50106f381c07e8dfa305754a51c0dc771b7016de162409e0a5c303957b0cc0d56e637044580b2407b88145044efe4740f606c07017c86614141e10cd03604af5c04f3ad17033b7474c0053a56102f8b30740fbbb8e3044e42ba414e90a2f008b705841347dcd70365740fc09fc27b70377735b413eb73df042c7f4ec13dcd469012a5a0b410092f0d05a469e5c0d038615026109894157db575013cb7d540a3641a5022ba519405514633049e0297417efe9b300e25320c0e52c96501a479b8404afbe1d00119ff9c16bc3c3102e4cc32c0f2b807105366099c155f8a8102c190f7c0a05e49b039945c7c0a96a7bf05a6c94341892182101603253c0535d74503a6419e41413b1a70291f20ac16ad8af505dabbdd4064e4a8502f1c8a6c175420710223e9634147b3cad018b64bf4116c92b7032ff1654154c14830400ec25415b0b4f70352d0f340b0fba6b04b5f2fb40f78704b03938b24400f68d7f0412d7cac187f73c702ac1b114005b9a6302818315405310b9101c0bb0fc15bf65ff04fc949bc04bfd62d018fc3514173d4d2b013aad69410195513017aec09c1660dee701aae09cc09502de100cac0a8c1368bb2f00d1cc36c16fae97503d3997d4056728df00941c96c0f5fc775030dfbddc0f53db8101d77081405cf474305d8473940d75cb850440baff40824a3b90206b4e1c09808c4104bf6061c0d27345903d4e276411b5779b03439d1f4031f15550140ccc34031ff8b7038288d441298439f0215e4f8418797567044eabf9c0ecb734f001e43f14018c0917001132fac01196d2b02f36fdf417cfdd4d051aca00401141459032a20f3c1158dcf904020fcc4035223fd02e35784411f0cd41007c73e8c15cfcfd501d901c14110fff5301c6de1fc05f4bd6302f58d9740b21dc9100e5cfc7412aef2d505f8938bc104fc4d100d48cdac0b0f8313049bb9bf410cbfeb705d7297040e0bb7a101cd5529c00490d7301c0ce674037a726d00dab9ccc030727650551b243409d8a1ad03584d06c04c78be7047f0144c17bfc5cf0190a5f2c139e7dd103a10710c08a69fd7031a6a824005b1bcd0291d31b40be0017d00998d2f40b7582cd01c9ed68401df3f770557344340cecd857015d9247c041146df00a3b718410010cd70406a7f240f9e728303313da240dd2b7fd0473b695c0cf8a77700d7847ac0c5b024100fd4d5941559c04b00bdfe08c167780f102ce6b6cc096abf390332e880c1072939904f007594041f0cdb0281974940a90acc704994db5401d7a7cf04ab1beb404bd880903186c04c061765af057a22c040d38994d050e62e8c0d9c234705edacbec0d1b325104c7f91dc15188c950122f49d40a4c29930160094640d29d39f03923a72c023dfd71045c1a47c04be594500dea0a5c09adc6650602104340a9d920d013380c1c15b26c1705dee7b7c1192945305f37ce5c0948cdad0176acb6c128b7ca502b9a272c0ac5297b0005b050c084a4f930011eebfc0e8f6e7901dbbdfdc02ef53b7049d8d9ec010d4689021f820e411049ea1031b0b6040ddf69ed0440f64ac106229d3045699c14148f43f90553eea5412caaa11020bb759c0beca07b0176e54540af26bd502e9141a40900a7f3007e5bac40b44e59d03a03084c1751f5e100dfb68f416401d13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_9 : Segment 113246376 73368621 118849704 84031929 :=
  cert 342 16384 0x518490ec11c2f7190701decf41007803904c0bc09c06017585060ffe3ec0a78540902a9f7fb419f375d301bf20e5418688283064501bf414bc788103b9a0fa41990600d01a5068fc10425cd90160d5ca400fc52a5036649fcc1a9840c1034478e0c15bf90ed048ba74cc19df426f0237dcc141a46b2af06d289aac067d172f046856bac06b74e1f040e8bd941133dd69069d7fe4c1b04e471042f44c841283eec502788a9dc0c2d93ef029cb4a141879ad8701badb2ac06612e7f0379a30fc0c64af2703bf2503c0dbd89a703b76ccd41c1f79a906e2e86940fa17f4d0163ea0fc022ad7bf00b4ddfcc0575a3f106f47f94c036cb6cf0656e13fc16739eeb015995a7c005de73503214a2ec1aaebe370656fdb340d06c249027ceff440d9c5371054e2fc6c1157a8d9049ab3fcc08a611f501de87e4c068c468b06b75fd740639834f04665330c04e7bd4304c6ea21c078e467302f03e53c0b9a2587048045cb40907e41904f04bb7c026dc26d060c0be2c066b9da706f83252c02a7f2d10261ebb1c093e70d90149d4c1403863c8503ce82c6c0df6a7f905f6430e40fdae3f301026b2840bff6929031db35e416f3c94f014703cd414b61731009a756ac18a35cfb05b3051dc07d9e43905e7e577c08e3bf3505dd316b40961233b03d03518c189f5849036c78cd40b29e2df0345c4734040889c504f96190c0adaeaa500ae535341130aad9058415784073af9f306171edbc1694c881056a81e64031d7b0703ecf1a940f49cf19064f959ec1855c86b067c52b84077ae84106992706c00f933510570fa5cc145c1c7d0316dd50c1ae2363101574789409ff232f04109ef4c17b9858f01f52431408d04c47001e06cdc078eb28505ca27164015435f501d5fc17c1a3666f5024db5ec41064cd45053635c2c0a0b56cf03ae619741621eb7102aaa37c405e4daa902cc74a4c0be7ec0d045cac2340a1fc2d902106b42c1a7083c5002c4ad54092de6a5012f1d99c06711367008bd9844165bb27d04749f07c0ec71f2506e52f814012229db06b770d5412b4b843011b3048c03711aa9025629d740416613d01cf1bbd4065c544b052dffd240beb62fb03d2a91f40a1dded905b873ccc0b85c51d01204162c0125500506c38bc441540b0e901dc8916411b188ff024f71d2c0c6e295d006f5ed0403a1ac0702c7c4e64140d2fc7067d8664416901a9503434c9cc0a06aa8305e0dd184042faadd04355d86404d3fc3f06c0a01ec1a8e2ddd00a22857c146db24d0322ebe44192b3a1b049b6a2c41684ddbb05194132c031c9a6d025267b840a8de3df01eb9d17c0699517f035dc285416e45e3f02b74525c11ad2e1103803961c01c63609047958eec178814d7059488c9c0afcc67903db3176402b6dc2b05eb3bae40ade492b00111e16419435477037ccb9f40fe21c6300104d95c0149bb3300654952c15cee90b06b50d4340446ef0900230d6ac04cb78cf01c080e3400d8dedf05003cd8401349609009378f0c15d3b7b701171e54c09213ae905e26187c041b1bd3011d6ac9c1aa27b0f0314b3ff40bfe877d0073905cc17e6bcbf009264a8c11469f6f0518be27c09c8aded0442e1e5410fa759d00b824f641522783f02c88bd0c0d31a3d90341e6ac411ee04dd01cf0b13c15493fbf052ae46440df309cd05b1afcec10c8b1770268037040706b2590652f1b1417621c27050a27f4410ba9033015219b2406c24e3b020a53554164fd1ef004fd786c1853bbd3031f89ad4110521a902ad862cc0bbc2ced02f1cf48413497f530201df81417746abd06917f7741708593d056ef1bac00575a0d00ef062a40af11d2b010634be40b4ced7300d26ccdc1867b16f049015524150f582f030435d8c0753110d04ef54bb417e992b90478bd7fc05363e7701099a5fc0303e315069d2d46c1a884539041ea2b5c1aef37b5054d19c540193e24903380e82c038b859304a7dfae41a1f6dbd0543cc99402b2f8df06483b2b4018ba70f028258f3401f9b7330604b2854045f842d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part168_1_10 : Segment 118849704 84031929 118850523 1 :=
  cert 1 819 0x50239b9 (by decide +kernel)

theorem row168 : Covered 168 :=
  ⟨⟨11227, by decide, part168_3_0⟩,
   ⟨1273, by decide, part168_2_0⟩,
   ⟨118850523, by decide, (join (join (join part168_1_0 part168_1_1) (join part168_1_2 (join part168_1_3 part168_1_4))) (join (join part168_1_5 (join part168_1_6 part168_1_7)) (join part168_1_8 (join part168_1_9 part168_1_10))))⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part169_3_0 : Segment 169 671 1689 1 :=
  cert 1 1520 0x29f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part169_2_0 : Segment 169 673 775 1 :=
  cert 1 606 0x2a1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part169_1_0 : Segment 169 675 331 1 :=
  cert 1 162 0x2a3 (by decide +kernel)

theorem row169 : Covered 169 :=
  ⟨⟨1689, by decide, part169_3_0⟩,
   ⟨775, by decide, part169_2_0⟩,
   ⟨331, by decide, part169_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part170_3_0 : Segment 170 675 333 1 :=
  cert 1 163 0x2a3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part170_2_0 : Segment 170 677 307 1 :=
  cert 1 137 0x2a5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part170_1_0 : Segment 170 679 4735 1 :=
  cert 1 4565 0x2a7 (by decide +kernel)

theorem row170 : Covered 170 :=
  ⟨⟨333, by decide, part170_3_0⟩,
   ⟨307, by decide, part170_2_0⟩,
   ⟨4735, by decide, part170_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part171_3_0 : Segment 171 679 183 1 :=
  cert 1 12 0x2a7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part171_2_0 : Segment 171 681 291 1 :=
  cert 1 120 0x2a9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part171_1_0 : Segment 171 683 49323 11113 :=
  cert 3 16384 0x7439000015fbc000002ab (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part171_1_1 : Segment 49323 11113 51106 1 :=
  cert 1 1783 0x2b69 (by decide +kernel)

theorem row171 : Covered 171 :=
  ⟨⟨183, by decide, part171_3_0⟩,
   ⟨291, by decide, part171_2_0⟩,
   ⟨51106, by decide, (join part171_1_0 part171_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part172_3_0 : Segment 172 683 421 1 :=
  cert 1 249 0x2ab (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part172_2_0 : Segment 172 685 9070 1 :=
  cert 1 8898 0x2ad (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part172_1_0 : Segment 172 687 187 1 :=
  cert 1 15 0x2af (by decide +kernel)

theorem row172 : Covered 172 :=
  ⟨⟨421, by decide, part172_3_0⟩,
   ⟨9070, by decide, part172_2_0⟩,
   ⟨187, by decide, part172_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part173_3_0 : Segment 173 687 2201 1 :=
  cert 1 2028 0x2af (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part173_2_0 : Segment 173 689 631 1 :=
  cert 1 458 0x2b1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part173_1_0 : Segment 173 691 293 1 :=
  cert 1 120 0x2b3 (by decide +kernel)

theorem row173 : Covered 173 :=
  ⟨⟨2201, by decide, part173_3_0⟩,
   ⟨631, by decide, part173_2_0⟩,
   ⟨293, by decide, part173_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part174_3_0 : Segment 174 691 266 1 :=
  cert 1 92 0x2b3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part174_2_0 : Segment 174 693 197 1 :=
  cert 1 23 0x2b5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part174_1_0 : Segment 174 695 461 1 :=
  cert 1 287 0x2b7 (by decide +kernel)

theorem row174 : Covered 174 :=
  ⟨⟨266, by decide, part174_3_0⟩,
   ⟨197, by decide, part174_2_0⟩,
   ⟨461, by decide, part174_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part175_3_0 : Segment 175 695 188 1 :=
  cert 1 13 0x2b7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part175_2_0 : Segment 175 697 249 1 :=
  cert 1 74 0x2b9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part175_1_0 : Segment 175 699 888 1 :=
  cert 1 713 0x2bb (by decide +kernel)

theorem row175 : Covered 175 :=
  ⟨⟨188, by decide, part175_3_0⟩,
   ⟨249, by decide, part175_2_0⟩,
   ⟨888, by decide, part175_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part176_3_0 : Segment 176 699 438 1 :=
  cert 1 262 0x2bb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part176_2_0 : Segment 176 701 1746 1 :=
  cert 1 1570 0x2bd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part176_1_0 : Segment 176 703 381 1 :=
  cert 1 205 0x2bf (by decide +kernel)

theorem row176 : Covered 176 :=
  ⟨⟨438, by decide, part176_3_0⟩,
   ⟨1746, by decide, part176_2_0⟩,
   ⟨381, by decide, part176_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part177_3_0 : Segment 177 703 793 1 :=
  cert 1 616 0x2bf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part177_2_0 : Segment 177 705 196 1 :=
  cert 1 19 0x2c1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part177_1_0 : Segment 177 707 114865 234439 :=
  cert 7 16384 0x1f745000054f0400014365000024814000129e700003975c000002c3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part177_1_1 : Segment 114865 234439 118184 1 :=
  cert 1 3319 0x393c7 (by decide +kernel)

theorem row177 : Covered 177 :=
  ⟨⟨793, by decide, part177_3_0⟩,
   ⟨196, by decide, part177_2_0⟩,
   ⟨118184, by decide, (join part177_1_0 part177_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part178_3_0 : Segment 178 707 208 1 :=
  cert 1 30 0x2c3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part178_2_0 : Segment 178 709 3511 1 :=
  cert 1 3333 0x2c5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part178_1_0 : Segment 178 711 6547 1 :=
  cert 1 6369 0x2c7 (by decide +kernel)

theorem row178 : Covered 178 :=
  ⟨⟨208, by decide, part178_3_0⟩,
   ⟨3511, by decide, part178_2_0⟩,
   ⟨6547, by decide, part178_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part179_3_0 : Segment 179 711 8602 1 :=
  cert 1 8423 0x2c7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part179_2_0 : Segment 179 713 202 1 :=
  cert 1 23 0x2c9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part179_1_0 : Segment 179 715 234 1 :=
  cert 1 55 0x2cb (by decide +kernel)

theorem row179 : Covered 179 :=
  ⟨⟨8602, by decide, part179_3_0⟩,
   ⟨202, by decide, part179_2_0⟩,
   ⟨234, by decide, part179_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part180_3_0 : Segment 180 715 406 1 :=
  cert 1 226 0x2cb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part180_2_0 : Segment 180 717 1204 1 :=
  cert 1 1024 0x2cd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part180_1_0 : Segment 180 719 16564 23925 :=
  cert 1 16384 0x2cf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part180_1_1 : Segment 16564 23925 19308 1 :=
  cert 1 2744 0x5d75 (by decide +kernel)

theorem row180 : Covered 180 :=
  ⟨⟨406, by decide, part180_3_0⟩,
   ⟨1204, by decide, part180_2_0⟩,
   ⟨19308, by decide, (join part180_1_0 part180_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part181_3_0 : Segment 181 719 213173 476549 :=
  cert 13 16384 0x8ef3d00021ab1c0005436d0000db51c00051b8b0000b8cbc0000d7f50000b62e40001b6e300007c86c0000a54f00000b874000002cf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part181_3_1 : Segment 213173 476549 220573 1 :=
  cert 1 7400 0x74585 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part181_2_0 : Segment 181 721 263 1 :=
  cert 1 82 0x2d1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part181_1_0 : Segment 181 723 899 1 :=
  cert 1 718 0x2d3 (by decide +kernel)

theorem row181 : Covered 181 :=
  ⟨⟨220573, by decide, (join part181_3_0 part181_3_1)⟩,
   ⟨263, by decide, part181_2_0⟩,
   ⟨899, by decide, part181_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part182_3_0 : Segment 182 723 273 1 :=
  cert 1 91 0x2d3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part182_2_0 : Segment 182 725 206 1 :=
  cert 1 24 0x2d5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part182_1_0 : Segment 182 727 16566 60921 :=
  cert 1 16384 0x2d7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part182_1_1 : Segment 16566 60921 32134 1 :=
  cert 1 15568 0xedf9 (by decide +kernel)

theorem row182 : Covered 182 :=
  ⟨⟨273, by decide, part182_3_0⟩,
   ⟨206, by decide, part182_2_0⟩,
   ⟨32134, by decide, (join part182_1_0 part182_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part183_3_0 : Segment 183 727 131255 178495 :=
  cert 8 16384 0xc94d400049a4f0000ff98c0001fd9700008992400000e27000033894000002d7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part183_3_1 : Segment 131255 178495 138066 1 :=
  cert 1 6811 0x2b93f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part183_2_0 : Segment 183 729 2454 1 :=
  cert 1 2271 0x2d9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part183_1_0 : Segment 183 731 5772 1 :=
  cert 1 5589 0x2db (by decide +kernel)

theorem row183 : Covered 183 :=
  ⟨⟨138066, by decide, (join part183_3_0 part183_3_1)⟩,
   ⟨2454, by decide, part183_2_0⟩,
   ⟨5772, by decide, part183_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part184_3_0 : Segment 184 731 190 1 :=
  cert 1 6 0x2db (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part184_2_0 : Segment 184 733 309 1 :=
  cert 1 125 0x2dd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part184_1_0 : Segment 184 735 4842 1 :=
  cert 1 4658 0x2df (by decide +kernel)

theorem row184 : Covered 184 :=
  ⟨⟨190, by decide, part184_3_0⟩,
   ⟨309, by decide, part184_2_0⟩,
   ⟨4842, by decide, part184_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part185_3_0 : Segment 185 735 262 1 :=
  cert 1 77 0x2df (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part185_2_0 : Segment 185 737 1278137 4549339 :=
  cert 78 16384 0x65312c003617a7000d8c88c004613070009e29bc0019076b000f32b14001806ef000ff153c000f8b89000bf6d1c0019c7f70002c58740030eac7000ec76ac000e4c9b0008501dc002d3ef700079298c002f52290005dec04000737630004d8e5c00001ffb0005fdd940019b117000790f2c0013309d000b4d28c00299eb50006582040009177d0004e00240017ba670009eccec0008269b00014798c001332df0004103fc00158bbd0000b1a9c000ced9d00000dfac000dd0e500031e91c001a1cc30002a2f340019a32b0005915e40010a15d0001b0234000e3df50000a330c000237450000ccc24000ee9050002ec7740005934100005b96c000f59790000ec2540003d78b0003a720c0001685d0001cf01c0006db9f000084f8c000324c90001d678400024d890000d1fe4000463770000dcd3400024f470000b9a440001aceb00003d3b4000002e1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part185_2_1 : Segment 1278137 4549339 1292006 1 :=
  cert 1 13869 0x456adb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part185_1_0 : Segment 185 739 226 1 :=
  cert 1 41 0x2e3 (by decide +kernel)

theorem row185 : Covered 185 :=
  ⟨⟨262, by decide, part185_3_0⟩,
   ⟨1292006, by decide, (join part185_2_0 part185_2_1)⟩,
   ⟨226, by decide, part185_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part186_3_0 : Segment 186 739 484 1 :=
  cert 1 298 0x2e3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part186_2_0 : Segment 186 741 1164 1 :=
  cert 1 978 0x2e5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part186_1_0 : Segment 186 743 32954 18807 :=
  cert 2 16384 0x2ebb4000002e7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part186_1_1 : Segment 32954 18807 37117 1 :=
  cert 1 4163 0x4977 (by decide +kernel)

theorem row186 : Covered 186 :=
  ⟨⟨484, by decide, part186_3_0⟩,
   ⟨1164, by decide, part186_2_0⟩,
   ⟨37117, by decide, (join part186_1_0 part186_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part187_3_0 : Segment 187 743 907 1 :=
  cert 1 720 0x2e7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part187_2_0 : Segment 187 745 4820 1 :=
  cert 1 4633 0x2e9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part187_1_0 : Segment 187 747 427 1 :=
  cert 1 240 0x2eb (by decide +kernel)

theorem row187 : Covered 187 :=
  ⟨⟨907, by decide, part187_3_0⟩,
   ⟨4820, by decide, part187_2_0⟩,
   ⟨427, by decide, part187_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part188_3_0 : Segment 188 747 737 1 :=
  cert 1 549 0x2eb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part188_2_0 : Segment 188 749 542 1 :=
  cert 1 354 0x2ed (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part188_1_0 : Segment 188 751 471 1 :=
  cert 1 283 0x2ef (by decide +kernel)

theorem row188 : Covered 188 :=
  ⟨⟨737, by decide, part188_3_0⟩,
   ⟨542, by decide, part188_2_0⟩,
   ⟨471, by decide, part188_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part189_3_0 : Segment 189 751 256 1 :=
  cert 1 67 0x2ef (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part189_2_0 : Segment 189 753 294 1 :=
  cert 1 105 0x2f1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part189_1_0 : Segment 189 755 222 1 :=
  cert 1 33 0x2f3 (by decide +kernel)

theorem row189 : Covered 189 :=
  ⟨⟨256, by decide, part189_3_0⟩,
   ⟨294, by decide, part189_2_0⟩,
   ⟨222, by decide, part189_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part190_3_0 : Segment 190 755 8168 1 :=
  cert 1 7978 0x2f3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part190_2_0 : Segment 190 757 6540 1 :=
  cert 1 6350 0x2f5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part190_1_0 : Segment 190 759 2805 1 :=
  cert 1 2615 0x2f7 (by decide +kernel)

theorem row190 : Covered 190 :=
  ⟨⟨8168, by decide, part190_3_0⟩,
   ⟨6540, by decide, part190_2_0⟩,
   ⟨2805, by decide, part190_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part191_3_0 : Segment 191 759 16575 51103 :=
  cert 1 16384 0x2f7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part191_3_1 : Segment 16575 51103 25574 1 :=
  cert 1 8999 0xc79f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part191_2_0 : Segment 191 761 2641 1 :=
  cert 1 2450 0x2f9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part191_1_0 : Segment 191 763 360639 56933 :=
  cert 22 16384 0x14f11400064e6300012f1dc000e088f00038dc8c00076eb30000d8ac4000cd25500008093400028f8b0000014d40009a4370000cf30c0003200d00005283c00012de7000081194000400250000611540001d93100001d834000002fb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part191_1_1 : Segment 360639 56933 367067 1 :=
  cert 1 6428 0xde65 (by decide +kernel)

theorem row191 : Covered 191 :=
  ⟨⟨25574, by decide, (join part191_3_0 part191_3_1)⟩,
   ⟨2641, by decide, part191_2_0⟩,
   ⟨367067, by decide, (join part191_1_0 part191_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part192_3_0 : Segment 192 763 466 1 :=
  cert 1 274 0x2fb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part192_2_0 : Segment 192 765 16389 1 :=
  cert 1 16197 0x2fd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part192_1_0 : Segment 192 767 246 1 :=
  cert 1 54 0x2ff (by decide +kernel)

theorem row192 : Covered 192 :=
  ⟨⟨466, by decide, part192_3_0⟩,
   ⟨16389, by decide, part192_2_0⟩,
   ⟨246, by decide, part192_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part193_3_0 : Segment 193 767 1030 1 :=
  cert 1 837 0x2ff (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part193_2_0 : Segment 193 769 14432 1 :=
  cert 1 14239 0x301 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part193_1_0 : Segment 193 771 550 1 :=
  cert 1 357 0x303 (by decide +kernel)

theorem row193 : Covered 193 :=
  ⟨⟨1030, by decide, part193_3_0⟩,
   ⟨14432, by decide, part193_2_0⟩,
   ⟨550, by decide, part193_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part194_3_0 : Segment 194 771 2435 1 :=
  cert 1 2241 0x303 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part194_2_0 : Segment 194 773 723 1 :=
  cert 1 529 0x305 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part194_1_0 : Segment 194 775 400 1 :=
  cert 1 206 0x307 (by decide +kernel)

theorem row194 : Covered 194 :=
  ⟨⟨2435, by decide, part194_3_0⟩,
   ⟨723, by decide, part194_2_0⟩,
   ⟨400, by decide, part194_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part195_3_0 : Segment 195 775 468 1 :=
  cert 1 273 0x307 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part195_2_0 : Segment 195 777 16579 7611 :=
  cert 1 16384 0x309 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part195_2_1 : Segment 16579 7611 20292 1 :=
  cert 1 3713 0x1dbb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part195_1_0 : Segment 195 779 8076 1 :=
  cert 1 7881 0x30b (by decide +kernel)

theorem row195 : Covered 195 :=
  ⟨⟨468, by decide, part195_3_0⟩,
   ⟨20292, by decide, (join part195_2_0 part195_2_1)⟩,
   ⟨8076, by decide, part195_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part196_3_0 : Segment 196 779 5237 1 :=
  cert 1 5041 0x30b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part196_2_0 : Segment 196 781 1898 1 :=
  cert 1 1702 0x30d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part196_1_0 : Segment 196 783 251 1 :=
  cert 1 55 0x30f (by decide +kernel)

theorem row196 : Covered 196 :=
  ⟨⟨5237, by decide, part196_3_0⟩,
   ⟨1898, by decide, part196_2_0⟩,
   ⟨251, by decide, part196_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part197_3_0 : Segment 197 783 219 1 :=
  cert 1 22 0x30f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part197_2_0 : Segment 197 785 267 1 :=
  cert 1 70 0x311 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part197_1_0 : Segment 197 787 1227 1 :=
  cert 1 1030 0x313 (by decide +kernel)

theorem row197 : Covered 197 :=
  ⟨⟨219, by decide, part197_3_0⟩,
   ⟨267, by decide, part197_2_0⟩,
   ⟨1227, by decide, part197_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part198_3_0 : Segment 198 787 305 1 :=
  cert 1 107 0x313 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part198_2_0 : Segment 198 789 239 1 :=
  cert 1 41 0x315 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part198_1_0 : Segment 198 791 365 1 :=
  cert 1 167 0x317 (by decide +kernel)

theorem row198 : Covered 198 :=
  ⟨⟨305, by decide, part198_3_0⟩,
   ⟨239, by decide, part198_2_0⟩,
   ⟨365, by decide, part198_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part199_3_0 : Segment 199 791 625 1 :=
  cert 1 426 0x317 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part199_2_0 : Segment 199 793 10925 1 :=
  cert 1 10726 0x319 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part199_1_0 : Segment 199 795 353 1 :=
  cert 1 154 0x31b (by decide +kernel)

theorem row199 : Covered 199 :=
  ⟨⟨625, by decide, part199_3_0⟩,
   ⟨10925, by decide, part199_2_0⟩,
   ⟨353, by decide, part199_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part200_3_0 : Segment 200 795 286 1 :=
  cert 1 86 0x31b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part200_2_0 : Segment 200 797 455 1 :=
  cert 1 255 0x31d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part200_1_0 : Segment 200 799 3981 1 :=
  cert 1 3781 0x31f (by decide +kernel)

theorem row200 : Covered 200 :=
  ⟨⟨286, by decide, part200_3_0⟩,
   ⟨455, by decide, part200_2_0⟩,
   ⟨3981, by decide, part200_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part201_3_0 : Segment 201 799 419 1 :=
  cert 1 218 0x31f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part201_2_0 : Segment 201 801 328 1 :=
  cert 1 127 0x321 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part201_1_0 : Segment 201 803 3198 1 :=
  cert 1 2997 0x323 (by decide +kernel)

theorem row201 : Covered 201 :=
  ⟨⟨419, by decide, part201_3_0⟩,
   ⟨328, by decide, part201_2_0⟩,
   ⟨3198, by decide, part201_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part202_3_0 : Segment 202 803 6945 1 :=
  cert 1 6743 0x323 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part202_2_0 : Segment 202 805 449 1 :=
  cert 1 247 0x325 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part202_1_0 : Segment 202 807 282 1 :=
  cert 1 80 0x327 (by decide +kernel)

theorem row202 : Covered 202 :=
  ⟨⟨6945, by decide, part202_3_0⟩,
   ⟨449, by decide, part202_2_0⟩,
   ⟨282, by decide, part202_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part203_3_0 : Segment 203 807 300 1 :=
  cert 1 97 0x327 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part203_2_0 : Segment 203 809 14650 1 :=
  cert 1 14447 0x329 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part203_1_0 : Segment 203 811 228 1 :=
  cert 1 25 0x32b (by decide +kernel)

theorem row203 : Covered 203 :=
  ⟨⟨300, by decide, part203_3_0⟩,
   ⟨14650, by decide, part203_2_0⟩,
   ⟨228, by decide, part203_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part204_3_0 : Segment 204 811 369 1 :=
  cert 1 165 0x32b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part204_2_0 : Segment 204 813 229 1 :=
  cert 1 25 0x32d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part204_1_0 : Segment 204 815 2196 1 :=
  cert 1 1992 0x32f (by decide +kernel)

theorem row204 : Covered 204 :=
  ⟨⟨369, by decide, part204_3_0⟩,
   ⟨229, by decide, part204_2_0⟩,
   ⟨2196, by decide, part204_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part205_3_0 : Segment 205 815 2161 1 :=
  cert 1 1956 0x32f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part205_2_0 : Segment 205 817 213 1 :=
  cert 1 8 0x331 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part205_1_0 : Segment 205 819 98509 334137 :=
  cert 6 16384 0x11085c0002645300001724400005cf7000033c4400000333 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part205_1_1 : Segment 98509 334137 107845 1 :=
  cert 1 9336 0x51939 (by decide +kernel)

theorem row205 : Covered 205 :=
  ⟨⟨2161, by decide, part205_3_0⟩,
   ⟨213, by decide, part205_2_0⟩,
   ⟨107845, by decide, (join part205_1_0 part205_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part206_3_0 : Segment 206 819 4221 1 :=
  cert 1 4015 0x333 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part206_2_0 : Segment 206 821 1559 1 :=
  cert 1 1353 0x335 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part206_1_0 : Segment 206 823 2800 1 :=
  cert 1 2594 0x337 (by decide +kernel)

theorem row206 : Covered 206 :=
  ⟨⟨4221, by decide, part206_3_0⟩,
   ⟨1559, by decide, part206_2_0⟩,
   ⟨2800, by decide, part206_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part207_3_0 : Segment 207 823 448 1 :=
  cert 1 241 0x337 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part207_2_0 : Segment 207 825 241 1 :=
  cert 1 34 0x339 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part207_1_0 : Segment 207 827 11440 1 :=
  cert 1 11233 0x33b (by decide +kernel)

theorem row207 : Covered 207 :=
  ⟨⟨448, by decide, part207_3_0⟩,
   ⟨241, by decide, part207_2_0⟩,
   ⟨11440, by decide, part207_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part208_3_0 : Segment 208 827 380 1 :=
  cert 1 172 0x33b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part208_2_0 : Segment 208 829 398 1 :=
  cert 1 190 0x33d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part208_1_0 : Segment 208 831 364 1 :=
  cert 1 156 0x33f (by decide +kernel)

theorem row208 : Covered 208 :=
  ⟨⟨380, by decide, part208_3_0⟩,
   ⟨398, by decide, part208_2_0⟩,
   ⟨364, by decide, part208_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part209_3_0 : Segment 209 831 250 1 :=
  cert 1 41 0x33f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part209_2_0 : Segment 209 833 496 1 :=
  cert 1 287 0x341 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part209_1_0 : Segment 209 835 298 1 :=
  cert 1 89 0x343 (by decide +kernel)

theorem row209 : Covered 209 :=
  ⟨⟨250, by decide, part209_3_0⟩,
   ⟨496, by decide, part209_2_0⟩,
   ⟨298, by decide, part209_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part210_3_0 : Segment 210 835 636 1 :=
  cert 1 426 0x343 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part210_2_0 : Segment 210 837 329 1 :=
  cert 1 119 0x345 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part210_1_0 : Segment 210 839 14890 1 :=
  cert 1 14680 0x347 (by decide +kernel)

theorem row210 : Covered 210 :=
  ⟨⟨636, by decide, part210_3_0⟩,
   ⟨329, by decide, part210_2_0⟩,
   ⟨14890, by decide, part210_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part211_3_0 : Segment 211 839 220 1 :=
  cert 1 9 0x347 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part211_2_0 : Segment 211 841 114899 318581 :=
  cert 7 16384 0x46e5500009e7f40000a4e3000051cd4000162c900002776c00000349 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part211_2_1 : Segment 114899 318581 129273 1 :=
  cert 1 14374 0x4dc75 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part211_1_0 : Segment 211 843 2006 1 :=
  cert 1 1795 0x34b (by decide +kernel)

theorem row211 : Covered 211 :=
  ⟨⟨220, by decide, part211_3_0⟩,
   ⟨129273, by decide, (join part211_2_0 part211_2_1)⟩,
   ⟨2006, by decide, part211_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part212_3_0 : Segment 212 843 295 1 :=
  cert 1 83 0x34b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part212_2_0 : Segment 212 845 804 1 :=
  cert 1 592 0x34d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part212_1_0 : Segment 212 847 271 1 :=
  cert 1 59 0x34f (by decide +kernel)

theorem row212 : Covered 212 :=
  ⟨⟨295, by decide, part212_3_0⟩,
   ⟨804, by decide, part212_2_0⟩,
   ⟨271, by decide, part212_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part213_3_0 : Segment 213 847 8698 1 :=
  cert 1 8485 0x34f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part213_2_0 : Segment 213 849 3164 1 :=
  cert 1 2951 0x351 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part213_1_0 : Segment 213 851 230 1 :=
  cert 1 17 0x353 (by decide +kernel)

theorem row213 : Covered 213 :=
  ⟨⟨8698, by decide, part213_3_0⟩,
   ⟨3164, by decide, part213_2_0⟩,
   ⟨230, by decide, part213_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part214_3_0 : Segment 214 851 781 1 :=
  cert 1 567 0x353 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part214_2_0 : Segment 214 853 1258 1 :=
  cert 1 1044 0x355 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part214_1_0 : Segment 214 855 2410 1 :=
  cert 1 2196 0x357 (by decide +kernel)

theorem row214 : Covered 214 :=
  ⟨⟨781, by decide, part214_3_0⟩,
   ⟨1258, by decide, part214_2_0⟩,
   ⟨2410, by decide, part214_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part215_3_0 : Segment 215 855 1972 1 :=
  cert 1 1757 0x357 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part215_2_0 : Segment 215 857 2172 1 :=
  cert 1 1957 0x359 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part215_1_0 : Segment 215 859 403 1 :=
  cert 1 188 0x35b (by decide +kernel)

theorem row215 : Covered 215 :=
  ⟨⟨1972, by decide, part215_3_0⟩,
   ⟨2172, by decide, part215_2_0⟩,
   ⟨403, by decide, part215_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part216_3_0 : Segment 216 859 65752 97753 :=
  cert 4 16384 0x669440000590d000001afc0000035b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part216_3_1 : Segment 65752 97753 74332 1 :=
  cert 1 8580 0x17dd9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part216_2_0 : Segment 216 861 196824 425687 :=
  cert 12 16384 0x2b0644000657e900000cc8400045dc10000286f40004b01500005cfbc00028ac700004781c0000d0370000130fc0000035d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part216_2_1 : Segment 196824 425687 199172 1 :=
  cert 1 2348 0x67ed7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part216_1_0 : Segment 216 863 5112024 13771965 :=
  cert 312 16384 0x35d22540031b561002ade0dc00f6c7ff003bb5dbc00ad67f100453ff5400d059cb0043da22c0060b4e30017ff08400ae6fab004496c840066d8cd00322decc00e49e1b00184146c00f6a5b30018034e400afd5330017af95400d07cf1002c951fc00b800570021e8094009ff69900248713400a3a03d000f3c7440100df4f0019411340072efc7002e17d1c00590af700274258400d79707002fb0ed4007297330015b9ae4000abdcb00354cc7c0043f8cb0033f372400289d250020f91bc00f884b10025295cc00fd7f41002c203240063de6f0034271ac0035beef0028cb68c00610eb1002029f7c0000e9b70017dcefc009e69c500212f3e400a1a1df003b15d24005fb16d0009549440014aac700128353c000bcbf1003714aec00ce04f9000d01cfc00ba5eaf001dc5f8400d4776d00264d414001f7c07002a97e6c0000a2c900271261c00a22da1001e6579c00006a390004ed6bc00c3e265002bd9e6400c5586f0003046e400b09da1002341a44005bed43001d441ec005151bf00170d9c4003ae85d0015f0c94008be317001846db4003c8f4d002cd32640064089b0000e5e0c0056b0c9002cff79400279d8900068a43c001747e7000becdcc00543a21001f009e4007837370031da74c004c780b00129d7b4001a8699000e6d1fc005a93750020ab1f4000c08d7000f981e4005a1bfd0019f53cc007ff20d0007b38fc00af43c70012c2ea40018d5ed0020f9bf400160319001160db400172e5f001e2999c00617b7f001d159bc009c449f00251ec74007d48ef0010ee534006a905f00071423c006e209b00154dbcc008af65b000271d0c0011e8bf0026a998c0020217700112d6ec00455def0020a5fd4004d6439000137c8c0091009b0000394dc00366441002271e44007ec0bb00165c954007e33bb00069e5a400337bbd00037eb140024f8e10012b8b34007f3c8b000a1e18c005939430024712d4004c8b29000fed4f4002540f100207329c0074f70300086753c001048e7000e99e7400290449001f0fdb4001b43df001e00844001643a90004105a4005db3d9000315334006f382f0015f82040027f62b00133ba240060855b0015457840049d9670009b117400656f57001cf8bdc005473f9001a3b0bc002a27e900090b45c0012c2990018f859c0043b6e1000a187cc000ae999000ac7444005003290001c24040018904d00010a004000206e100053901c005c6a130005c94940046af8b000ab9c24004d96f50000a93dc002f2c91000a4a78c001de58f000cad26c0002695d001117c24001d18150002eed0400295f4f001049014003fdb110001d82e40026bc510010759a40049d5270006df84c00504bff0008fa41c0003bd7d00122fc8400200b1f0008e757c0039a4fd00054244c00312277000a0c0b40012b16900057652c000ba65f0010be2fc0036654f000e7328c00060e0b0001b751c0024a4a1000d5dedc002616eb00038e1bc003b834f0004cd60c000241d500052f61c00089b3300019340400177461000899294000f352d00072ff6c001ca2e100062368c0007bfc300057493400139bd700059abfc000bad270003d1d740016f28f000782c7c001dd51b00051092c000377630004dab1c002188fb0005e24640021d853000321f04001189150001c447c001385bb0005be1dc0001d43f00044fdf4001270710001945c40009de4700045754c0007fd9300021d80c000854b30000f544c00004e510001e698c000d2f3900031e1d4000cc3cb0000e7424000a325100016a96c0004c89900022ccbc0001ad7700010030c0002eac50000373fc0003491f0000b5c6c00005c5f00001c0b40000035f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part216_1_1 : Segment 5112024 13771965 5118891 1 :=
  cert 1 6867 0xd224bd (by decide +kernel)

theorem row216 : Covered 216 :=
  ⟨⟨74332, by decide, (join part216_3_0 part216_3_1)⟩,
   ⟨199172, by decide, (join part216_2_0 part216_2_1)⟩,
   ⟨5118891, by decide, (join part216_1_0 part216_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part217_3_0 : Segment 217 863 15408 1 :=
  cert 1 15191 0x35f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part217_2_0 : Segment 217 865 720 1 :=
  cert 1 503 0x361 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part217_1_0 : Segment 217 867 459 1 :=
  cert 1 242 0x363 (by decide +kernel)

theorem row217 : Covered 217 :=
  ⟨⟨15408, by decide, part217_3_0⟩,
   ⟨720, by decide, part217_2_0⟩,
   ⟨459, by decide, part217_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part218_3_0 : Segment 218 867 1674 1 :=
  cert 1 1456 0x363 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part218_2_0 : Segment 218 869 8032 1 :=
  cert 1 7814 0x365 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part218_1_0 : Segment 218 871 606426 1232709 :=
  cert 37 16384 0x8dd7d0003f504c0018e3850000b4e44001d256d00029397400121f810003048ec000ada5b0005513fc00122e230002719b40005d83f0002027f4000572430002f11bc000ba12900020ec5c0006d79b00012ad74000cd04b0000fcdf40005650d0002e6974000b99cf0002958cc00033a3f00017eaec0003b1fd0000e824400002a250000cf1f400020dc30000161f40001c27d0000286f400000367 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part218_1_1 : Segment 606426 1232709 618815 1 :=
  cert 1 12389 0x12cf45 (by decide +kernel)

theorem row218 : Covered 218 :=
  ⟨⟨1674, by decide, part218_3_0⟩,
   ⟨8032, by decide, part218_2_0⟩,
   ⟨618815, by decide, (join part218_1_0 part218_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part219_3_0 : Segment 219 871 11403 1 :=
  cert 1 11184 0x367 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part219_2_0 : Segment 219 873 1733 1 :=
  cert 1 1514 0x369 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part219_1_0 : Segment 219 875 3606 1 :=
  cert 1 3387 0x36b (by decide +kernel)

theorem row219 : Covered 219 :=
  ⟨⟨11403, by decide, part219_3_0⟩,
   ⟨1733, by decide, part219_2_0⟩,
   ⟨3606, by decide, part219_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part220_3_0 : Segment 220 875 332 1 :=
  cert 1 112 0x36b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part220_2_0 : Segment 220 877 551 1 :=
  cert 1 331 0x36d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part220_1_0 : Segment 220 879 13865 1 :=
  cert 1 13645 0x36f (by decide +kernel)

theorem row220 : Covered 220 :=
  ⟨⟨332, by decide, part220_3_0⟩,
   ⟨551, by decide, part220_2_0⟩,
   ⟨13865, by decide, part220_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part221_3_0 : Segment 221 879 260 1 :=
  cert 1 39 0x36f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part221_2_0 : Segment 221 881 394 1 :=
  cert 1 173 0x371 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part221_1_0 : Segment 221 883 2124 1 :=
  cert 1 1903 0x373 (by decide +kernel)

theorem row221 : Covered 221 :=
  ⟨⟨260, by decide, part221_3_0⟩,
   ⟨394, by decide, part221_2_0⟩,
   ⟨2124, by decide, part221_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part222_3_0 : Segment 222 883 820 1 :=
  cert 1 598 0x373 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part222_2_0 : Segment 222 885 242 1 :=
  cert 1 20 0x375 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part222_1_0 : Segment 222 887 410 1 :=
  cert 1 188 0x377 (by decide +kernel)

theorem row222 : Covered 222 :=
  ⟨⟨820, by decide, part222_3_0⟩,
   ⟨242, by decide, part222_2_0⟩,
   ⟨410, by decide, part222_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part223_3_0 : Segment 223 887 336 1 :=
  cert 1 113 0x377 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part223_2_0 : Segment 223 889 522 1 :=
  cert 1 299 0x379 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part223_1_0 : Segment 223 891 8086 1 :=
  cert 1 7863 0x37b (by decide +kernel)

theorem row223 : Covered 223 :=
  ⟨⟨336, by decide, part223_3_0⟩,
   ⟨522, by decide, part223_2_0⟩,
   ⟨8086, by decide, part223_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_3_0 : Segment 224 891 1092 1 :=
  cert 1 868 0x37b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_0 : Segment 224 893 12583136 34155915 :=
  cert 768 16384 0x932e82402924eb1002d99c0c027d2ae90011bcce40152ba2b003ca763402c7488b00b3fc9d40280ac350014d398c0126cc55006c2295402a6c3550017816f40217ff8d00163b7dc02b1ddb30087d878c012deb31008785594024e62c900498bbe40228741d00a487974023545470022a8dcc004aeb670067e00bc014eb3a900864d48c007d347d0051e280c01885989002a29bec019bd8dd007b984840125855f00172f62c021294ff00693b2fc02b39be100a4dde1c0266384d0074d56cc01a6c777009571d0402cefc730073d20340008852d00696c67402027bc7006768cac01c62b6b0081d13dc0168a70b00969385401d5c345005701d4c01bcbfd50049a897c01f6f17100330da84000af7eb00045cdac0041fcdb00182a38c01ff97b3007575cdc00e1ad1d004a52ed4013636dd004b91ddc0285b965002d3c33c0155eca90062b42cc02180cef005fe45ec000b08d7007feb91c026cfdf900540d3240207212300934ca04013eeef1005e2133c0013f5550038ed6ec015f85ff0032fe14c00c7a34f007a4c2b401be8d8b004106294025948fb009b2effc003805e300474030400ff3f69006dbbaa400ff6ff700545bbb402400cb1007d27be40147972f007446ff400e32ecf005cbf26400dd0c91001b05574018507d700357c4d401ea6cf300611b0a40151679b0011f4044024ae34d00965fa7c0134eeaf0021e98940061ea7900375dfdc020a257900114653c016209610002ec444025739ab0068a2aec00c936330021a229400cf278b00528da240240cb35009d8504c020a60c9001318edc002119470050b57f401aa3b110034728ac000c3ac30094c0af401bb0d4100450db3400b27709004800bcc01f25be100948a01c00da872100587d0440113a95700206c46c019a96cd006eec78c008ed51f00952e20400693001005e5a03c00ae552500258961c0180132b008958e5400b80d89005ebcf94019dc96300129331c00223011008103ecc01edeaf90022e436c01a7342700859c29c0139cff50055914dc0248cfe7004fe8d4c02190abf003321b3c022c5ef50048691e40130426300717d83c00c334ed009093734021df60900458765401aea3d9008918aec01aef4f90079fafd402130985001053ae401d01f750082946c402012de10012b43bc012f59490078c14a40101c56d003a75834021df8890063a2554000698ed001f229c40030a9eb0089007c40035673d0060fd5d4020fa62700321e414003e246f00203f52401be29c500498050401672e270060e8ab400276f59000e9ba24002c2a810079e939c01be75a90075edf14003987c50019749ac01215891002a82dbc010f4f21008113a340024c1b1000682c3401842737004c35c9401c72eef000bda7c402112add002e3220c00c46c970082d0a14001583170023c01ec004ce187000e990ec01fb4031003490a64018693a100582426c00fd7a730048d3bfc01369b7b002c2381c01786cfb001cd0bdc01f412d100424584400f4a2550040cfe940164123d000b930bc003c2f510061209d40025461d00074152401b68ee3000249ffc00d122bf00106d5740058b0b7003ae559c0119876b005e7dfdc01ee9b71005c9292401a8f5fd006e370f4004b757b0065b7124001e89890025780f400b5395d0003c431400919bf5002850e5c017eaa13004c8271401770661002f54a64011024a9003a04e0400cd42b3003213c1c01085477001711e7401bdc1c5004b46acc006176b300566079400e5f837006b41bdc013777090071ecd8c0070803d002fbee5400155ab9005a0d3940172662b002ee85e4001f540f00526047400a7a83500644bc340156a791005d8d06c0124976d00689882c000bfd21002034574018d4055000b369ec00a2ffc7005616dbc00ebb677005801be4003e5dab0023e4424011c46e7001d74554005ba16b0013e8524001a6a71004ffdb7c00d12479004285dd40161b973004cdc84400453dd5001d3613c009fd2b300166851c0065d06d00653b41400282d850051a8d3c0167b367004d5c92400f65e3900444318c015341e10022ea00c016bf94500395e9940181cad500310ed8c005529b700637112400f19e43002f3febc00d5141b0056cc664006a9c0300305e58c0069bdab002769f24013618bf0042f3f5c01387c4d00146224c011bed7d00015bbbc00a596bb002916e040085a79700516a21c008ddfe1000f9397400a24619004e2bcbc00a622bd00428b4b400e0f01b004203194009c28c9002234fb40053a50900153be4c017d732f00581ad8c0042330f0035c2534002b0117001fa8cb400314ceb00128089c0135fcbb002bb179c00c55351002fbf4fc00039aed0002d1bb400762981000e5d604005f6aa30039a12c400e08725003774584009fd7f1004cd4be400517e530042efd7401172d69001a423ec00e86f2b000ba6e5c0122890900095e0a40047154d00249880c0012509b00120b5a40075bb3b002e85f64011a068700422ecbc0087e1c1002c5e1cc0151a54b0050978f4011bd59300487848400964ca1004acdce401476f5300179be6c00a4aeff0020feefc00d993b9004a10eb400b9a90b0007029ac00a3e61d00428dcdc012c6c730015f027400c919410042791cc00a0d8bf003d82e5400588e93000a2f83c013cfdd3002bb164c00dbf989004ddf72c00cdfd3100289f2f4009776c900249dcb40099d4570040fb76c01107f4300189bce400528a3d002ed3b640064ad91000d3a47c004431cd0001e610c00e7638100042d60c003c4d1300248b9640112551b003ae74540054885f000d5d85c006a66ef001771d1400a59b1d0012ce57c009e71fd000f73c6c0067ddcd003293a54008f1d63002f453ec0033f99b0008053b400eb40250020b32240065f1990037f3974004d1fcf003aa0a1c00a542ff000353fbc006742ef0000958bc00e5ec5d0002c9cfc00f8694f001770fb4007bad35001469f04001cff1d00281605c006d5ffd0032bda9c00ee5e1f002082fbc00a7efdf000a34174001b860d0010cab240080930d003c72cfc002d9ae3000a416c400c97c31002298704000f7cef0038773bc0020ae7f000e5beac00bd98e30019a2a3c0010209b002893e2c009336390034268a40023abb50024bde1c00511d510033409e400283ab30027f586c00451fd1000fc0324000b3751001f4228c00942143002456624003d8097000733bcc008828190002167a4009c2cc9001807d4c00552d750008dbc3c007eeaed0031ddc7c00897de1002c24604003de32b000b0f8240011990900026ce4400b42dcd0015ea93400ad29590013cc28c003aab8b001f17b94002f04270009ff824000864210003b5ccc003a73370027a10b400aa20a3002097b9c0040c4dd0027bccfc00bcee390014d9f9c004297170006ea97c002736330017b2d740006492b0005bbb64009c048700247477c00832eeb0010ae494003822d10006914fc00aaed2100035f334006a7d5500137c4cc009dab8f002b4823c00574247000369ccc0027509100162a1a40023e4d100109f8bc003b739500227214c004610e700264a1c40023cc3f0003eb80c0040ece1001d1f4d4002cea7700178579c007442b30007bb0d4004bdf750010b6674007214130021d7ddc00614a47001cd70d40033f987000d01154002a491f0013fd01c003d436300046528c0007fe7d000f4e2cc004ee069001d8f3140011af930015bd8340042bed70003389140073c951001af11cc007c2151001ae797c001bf6c700044693c001783130007b846c007cf605001c16c9c00583e4d001b8d7c40012141500003706c006d5b270019a6ecc0052e697001b52c2c002c4743000ac5d2c0051d88700100db1c0052869d0016e0b34004b901f0004d6774000ec55300171399c000fb2690009588c400138d8d000c82abc003fbd8d0012373d4000e3afd00066367c001fe8030003c7c54005e942500017f14c000483f1000dab6ec00121c0f000ce625c0058d7030012eae8c001cfdb30005368dc00174e4d0010b40bc0011ddff000fa71ec00376201000b0d53c001d744d0004d54ac0035dac7000d84124000ab8eb000ff43bc0049321100070ac64002f1ca1000fd10a4002e73ab00094cf3c000e08f70005777cc003f2e9f000305744003e502f000c272ac003b36d70002297a4002f67a5000f3d8540007a3db0006bf16400001a2b000075ce4002a50870007a1c0c002ff6eb0007c03cc0007e3bf0005d4bec0018e0370000d645400085df70006c2a04002402f70008eb1fc0025fced000000d14002497dd000184cd40009489700047bcb4000874e70002115a4000f1603000519a9c000361ed00054aa54000a050f000197ebc00065eeb00046af8c000f3cff00065d78c0003e93f0005b28940017360f00057ec5c0004b2df000006f24000a99030002442fc0003816f0000693a400068695000081d8c0008f7b3000227f34000b535500005ccdc0009be7900008415400039e1d0001305dc0005a43100006f8240001196f00006792c000125330000378bc0000037d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_1 : Segment 12583136 34155915 25166048 96905761 :=
  cert 768 16384 0x16ab1f1c049536bb00da5c55405e7efeb014d769e40563f1bb0107e1444047fa9e900edfe46c017c59510000063cc006a8b950025c51dc0095922f016b7a7ac00aa5d7b004e4719c010d54cd007cd1c5405d25aa700c20636c037d990300a70ff0c05c63d3100e1d03cc0350422d004c7b4b404394f7f008a5f5440533082d0041c0e5c05d9ebc701159dc7402cb7b1f01406bddc0214298500f5479840109bbc5013fd98840407669300ac4507401b415a90012c227c0468325900f50ed6c02e4212500b333d3c04d3ff57010e5eb4402bdc9c100865838c0596b1bf0157cb5340107f4070011c93240575e2a90003e1d34036557bf01151a95c051ecc810055d83d4000bbf9700a01d5cc04e248c301336201404351c07010fad17c048b67b9007093d5c009303ed0168df6bc0189cc7901123852c017c351900d1ac73c01548eb300d3c637c05531c1100d216d24016a3d8700570c17c030a978d011f888340217da2f00efbddcc019b00090103bf18c03f150c100a7a442402ba91390168181d4045c409500ff58f44015291ad01178f60405856fbd008f83444033d0a3501354f824044efc3f003db07bc04e12ced00a7e4cbc025bb33500daba9bc05064f9300984b7dc0062f9b900eb58794053b998f013e193bc032eddcf013fd247c04e6655100b427d440281107f002016ad4040a378f009effdb40387e699004a289ec0036d4c9010e9fb2c0240c8690048c336c01622a0901456e10c00cd8d4d014e0f61c0299d68d001fc830c01fa80e500251d9d405364f3f0118af754031fd9ad00df389cc0415fe6500b74dffc02f2cf7b00f0c225c01c1d53f01093419c020239e30128f2ae4013a730b002ae34ec00886b4d006b7506c03becaef00456147c031345c500668eae40483496700f253fdc01c0ebd30148515f403db3d71003b7c7240320212b009c78f7402d6b575009d27dcc040f497300512ae7402c0452b00d4778cc02d12e150022b0a34050b91bf00d20a63c00a7070b00033107404156dc700c21a68c048e4923010507b8404290f19002023bb40322ef9100c4a20740140595500fb0f57c015d308501386361c00e1d6d500ef05c3c04d0e1fd007a3a6c4016655cf00d0b74f403c99d9500ad2577404b9f1e70048c2fd401071095000ffb9a402b0263701297eb7c039b7e8b00890c9e40196d72d00cca046c04d81c8500e98a2fc03021d9b01228b28400685e6500161048c0436c73900e639ae4049af835002629e54009349cd007efa69403cbea01001ca214400b66f4300f05736c01982b7700abdada403c01e8300b5496e402bd2f670070e1bf40181778300eaba8cc04b0544900e51ff7c0281ef5b0112cc2fc032db2bd009a0d80c01fdf2cf00d65077402a2eedf00427d90c029f2e1d01263889c01150a39004748154015286210141a967c001fad7b01018b6c4006f309900766026404a491ad0033d1f2401859217013b0daa40143932100c0afb640382b1cb012ea3e4c04e4f14f002e12c8c0394370500c0914ac02254b4b0130aae8c00fde69500d25aab402311847007c0a0f4004db95900e248dec040b2d49009add8fc02021f730136c69bc04897557002589edc003e362b00ce433fc010ec14100346599c04c9d07f00b1f5564013964ff00b8126fc0321a11d008f4302401c7aec1011c05c5c036233730040ef5f4040485a5002f5977c038b826b00d5e1b54038ab667002323f4c01fb0add006a1adbc0398153d00775e20c0258e3810097d1ca403818e0f001ee2c0c01fecd9f00f40c2cc00424b7b00f619c940444e8f101322b05c01b8b54d011be001400a1578b01064041400dfe08501052fbcc00c5846700196086c00218aad01281b16c018a41a300239e5b40426180b00b2b37bc0057cb8f0040f2cac0206bd930128bfcb400cc0c8100efefa1c047c7ba300d66eff4042099cf00bdce3fc036570f9002d729cc0307bec700abdc61401a930d500ede3ae4003e176b00519be7c01292b43000de53740003a39b007391c14028e8929005c3790403585c2f0117c522c00ec6f250117071fc00c99825008e4363401b47939008f37cdc00988f5100836603c0087a92f00b33822c018c11a100166e1bc01caa84101056875402a51e6b000ef28840159bc5b003789c4c00cd2b3b00e918d5c01017a310059f271402e5297d003b0532402542e5100668494403aeefd100aaa4214027d180d00c49afb4036f58fd0048265dc0065eadf011ca78e4033f36030110618f403b387170084391840347edfd00b8d313400429db901011e254030cc56d006d3583400dd428300ad5fb640448c99500ecf264c0289bfc1010af226c013a4c7d01141608c00b0b88900833f224021596c90026d570c0450af9f000d5952402ae87ab0037e2afc044eef77003282ecc03c97d55006eef7bc026b87e100e437f4400c0cb6900561e5040151fbb30087a00140251ae3b00bb5f49c01f1e049007afd04c03b158cb00aafb84402104ccd0014f2b1c026e404700bd4fd3c0452e581002805bec00f02e5b009e4c6bc04405eed004de541c0298175900593942c043305d90004bfdec03ce4553002e56f0c010cf33f0005ce6ac00d44f4301108671c02894ab700e8bec94007d288f0107245340428818d0076a6b1c005f9b350018c03e400a03681008d51ef4038b2bb300e53412401a4434d00eb1dfec007867d700322b94403cfe9b3006890b6402fac8f900bd68a4402ec1109008d39d3403b7d60f00b2ecb44009aac8900bc9d09c00872c8d0091137bc03905f8b003602f8c0133a2ef009fb22a402d2dd510099721ac02c1618300160e63c00b709a1004363e2c03a7f01b00c37b93c03d510670071a2734005f2b8b0091adcdc017a297b00a5e9e64007fe9bb002be9d3c03d5c08900295630400ae099700e3f87c402a6b9630067df2a40269820900ea7c7ec0095037d0050241f402b69bdb00e91b49c00dbe5cd008d1ad1c01ddef3f00d45aa5401ae98d30061829bc02ef94ef003355acc017743dd000a9ab0c007538f500f80f76c00b82c99003aab4cc03a9136f00098f8cc003c922700eadb10c0132ae110076b512c0113b46300b8e73f4014d14550093ca6fc0369e5810019ba2a4013eae2d0005e632c03988c65007c4ce3c00762d7300138488401d642c500dfa160c01c3e10300e62a82400b942e100295cb7400f5e1cf00af77f04014fb4c3005f7799402f73b41007dbf1f400919e29005b7702c00e18261002b4f0740074c18300364ee940286694500ec939dc0220c06d006d3a20c01e3d243008d1ed340354ff79009ca67a401223d55000c5eccc00c3ccd300de5708401b1216900cfab6cc03150e9700686b8bc0138f6270005e1e9c01d6ba4300a9be38c00c878dd00bb8ab7c0053b6d7001ea41140306794d00649a4fc01f6643d00d47059402f546950013e391402b40faf008bdd034030123cd006eaa0d40227b17f000a626cc0219ac9b0008c824c00889d7f008db258c00ffe937001db14cc00417d5900e58ee7c011dc74f008b9192c038c7c71003f0f62c015cf79100e4bd43400adf6b300d6a757c013ff20900905e23402a5c2830005f44040371190900c992fa402ffdce3001d1835400c6f1c50036572e402a29f71000ccd16c0367e3af00b11821c01fd1491001a684f4014d25b300877a6bc00bdcd45002e9ef54025662cd00bb65fa4017bf3af006e0026c001c991d00cd1465c01d66e8f001793344003dfd87002f0a08c031fae130068aed140023e559001629fe4000a53d300a5a339c023a9e95002786c340214a0b700328acbc0133d2f300c59a2d40018d4bf006172d1c00e07b23004cc4c64002736e1005e6ba5c002f50f500cc5cbd400761469007d47ebc01a17625002403aa4032a680d0048d97e40280d1a1009457c2c02d1ee09001ac2704031736d10096ba7fc029dd335007b171140358ad8b005604f1c01649fff0089c475c00e6807f00a093c7400ff735f0036416a40309c8b900aea4c5c0333b43700d4a00640077fbbd00af5a4f4023b7cd50000b0d5c003a2ccb00a236dec003bccd70078631e400adbd3f0048ed76401a7396b00cee4ff402b84f4300792f2fc01ae5d7700acfd9d4027ac25700959a9bc0249f7a300351048c0295f20100b766b0400957e190088da0ac0197263700b4424c4025475a700a7304c401b73a5700946552c033210730099093ec01f1c89d0046776ac02714ebd004d3062c00e92eed0048d694402ddebf1006c592e400ecb4f3003709afc00d8806b00ad67c4c02aff713002baef4c00da28a7009bdac94018ea0bb00371381c01f1d9670034f632c01da956b003e8fa9c0256483d004e6083c017b74a3008626c5c019816a900b50b7240280c77100139e0ec02fa79a5003e8a1640081b5c700aff3c84028f679f007ed75ac00aeefe7004fd9f7c0158e9df0087bdfcc01d0b81d004b3283c02ee3e8b00afb6f8c0099e253004c9fe340276b7750077bcb0c0191bec1000d9cb0c02491c15002150104016ab11b006091a3402092d8b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_2 : Segment 25166048 96905761 37748960 14670511 :=
  cert 768 16384 0x100a146c0013206f019645b14004180dd0237fd21401901859017eea064086ad83d002ea48cc03053897019f7457c07b5b87900c975b140006d0e5023301374017d2685005e50234074263730048fade405d0476d01b2c47d402018f6b018085c2c0887dbd301f92148404667f5d0165d3644079c9d83017e91ed402495dc5001d2f8940421738901536246c02e8647300ae0bd84015129ed01477571c02e8de990178ce7840184af9f01534fdac08c5a17501c2e8dfc0335af6301256eddc065d393f005e73edc049abae700cfecb9c0223cd9700a4faba404dc3b7100ce11cbc02999aaf001780bd40057bfa900d49e3e40699addb01add115c00faa09700ce0e2b404ddb46d01b59362c05be25a50173501340635b08501eab944c0011426b02103b744007b993701b4df1cc06fbcaeb002b180dc041f6579011892de402023ea70145bcdd4005b9543015908434057e21d50178e0da40174733100904791404ba26750147b102c03e848bf006e1309403d7f6bb016ec987c0691c25b0145b5b34072f28f90212955cc0714f3f300124f20c00fb01dd01dc71e9c02ddafab01c8044a40383d493019a6d09c07ac845100ad5fdbc074b2b3300efcc4a400c058e9011b2bb8407c18a9f01f4ce47407e4a4d100c5af48c063cfd27021aa2bc404a3beaf0024a077c02199e710038fe434003c4b57005a433940544becd00631cf140246ed2100b4b43f40349c9cb0013f810407b0390b0088d580c007f6167006b562bc03592185004f8329c06417fd101aba37140595a2590107a591c06274d69010ed26bc008f212100d9b17340332a5d10042fbbf401b6f8ed013e1ff84052790c5016e2cb8c05cdd2c700f47752407365ee9013db5a3404b2b2d901fcbf79c0690b4490033973d40441457100abeff54044af62d01cb2334402764c8d00219f13c06c74f7700c2ee9c4055b45a700292aafc066845f30152dee9c05e5152f0022c4de404ee2ce5009bcf77407490a3100856599406669375011b97e7400d3617901fcacb2c004aa6a900fdfbea40456562f020128c8c0779cfb701c9c618c06008c1900c75306c02199fc3011f2704c02fe6fc1013f2b36c0652932501ccb647401aee3ef0057a1eb4063fe49f01f42f7140092a3130209ebd24025ba91b01ea7b3ac00b765d900966447402095b03012e3709c05e65579000c513440693def70043159440766ed3d0174d1d4c04907d4902017805403f5823300d48e54405f915bd015682864076e3bfb01a246b5c05a1fe4f0058af02405e2716f00bc5ceb407d0fb4d01c83b06c0804bff500552eecc055e08890035b604c07e593e30046a094c0108301f01478a20c019c770501041dde40331da01002e0aa1c0543dabd00080e3ec0747264301d49e96c0000f99901b2094c40779c7cd00d26fbf40279aee1007991cc404aee39f00f792364045a9fbb01ff5317c0284790502006e40c02dd9cab006faa5840048fbd3009eb4e1c074ec0ed00fdd12fc0440b17f0182c822c04c4953b009d862e4044fb5e901af2b36c0518a9e501514fa04069e474d00d07a74400f027c501fc4a1ec0344eebf0067aa08c05f634f501ec3d43403fcbd1500ebae89404361fd900739c07403af5c21000b1a9a4060ff6dd000456e1400e0fff50123323f40592346d00f1acf6c006c630100dfed05c02e0752d01eecd17401169d5300377c7fc029d736d0086cb194052641d900b25db6c027e1b3300a794d8c009000cb00d80f2a406570e4f00c91818c07a0bb8900a54e0ec067f8b210183fd474021f34f900a7dc86407a750bb010bf692c076175e900a32a41405ef006f0063e57cc0745e5d9017f4345c02b64feb009bf2cec0518a885018a1a77c00ccbfeb017f5248404f5a15d01cd467bc05c6579300059977c073b3575018291bac0153f70b00ceee14c0313e1dd0198a959c07948f590177b748c011ac8c30031dda3c0401cdd3013b0c3ec02d452710096b673405af159d005a6ff0402bd3c650190c065c0252afe500707613c0533676500ed85f2c02f9af8f00c22661406d6c10100b7cfefc05f9d3cf00d4ad9bc03a6c5070010bd4ac031a1f6b00658404c01032391007c6c3d400c8fd610152b161405d7a1f30186b2fbc001a1a9301b09e69c061a3e5500365ff8c05a66985017ef7d640122e97101d6510b406772b8300927e324028f20450158b1bcc052cc0230153f436c00099a8900f3fb1cc06c90f8d01a1b4dd401970b23007720a8c03dbc7f500607865404d9db390095d8bf4010d33a5010a8fadc011554e300b99a97c043c995700fc1c1240220045b01000238c06d86b7101a821fe4025d7ec70025d8b4406ab00e700f3ccfdc04c0a2a301c7de53c06e70f93003b0c3c4042d12af00796467405f2e703016d965240037f8ad01c2bf76c0021a83100a3046740458913d00daeef3c045192f100eafa4740212c2af01c1f31540253d543006a76ce40657e99301cd1142c0454e74b00c3a4f8c0441ac7f01a42d08406fa0fa3006c3ccdc015016bd0036926ac03619ce901c81b7fc069b5fff00c13b99405d20f2901a4f83340397becb019bf537c024b3f0700e52ebd4022cbb490061d17ac0048b80b0131c135401b85ec10152cbbc4073e434701bc1c894017a0a0b01390b36403cec9530087e02ec03785481007489acc01e671b7017a5b04403b6d8fd01b4bc92c050fb51700949421c00a8986b018f32a1c0099dc490130ed99c01106f39014af4de406168c9100743241402db350b00dd8832405d6087301b54eec4003b771b0128b9b5402da5ab3018d56eac0593270700ae91f0401ab6d6b019f56bf4030afecb01a5c0d440476b5350178edf0c0508a64d00dbf6f9c03f8a2cb003234be40141bb2100e061bfc010a701f00cdda54c020d851700d0dc0ec067d148f0138d9a6c0606b7af00bcc00440686b78f01929972403335efd01273e8cc03a3e7d301300089405017b790093be5540573adc1001cba67c0509498500537e774027bf9310113534e4013a3c6f00109ec1c029aac0300f6af4fc00b8ac25019ecdcd40445a5e100450621c02139b2100cb32b2405a3bedf001e6ebfc00324b8b0158712540651e64500bd4e6fc05acf3c500fba0e940493e3bf00ec64be405f0ffe900df6bbac0319036d011b3e65406d2895f005bba38400a35d45004af847c06ba1e5701b5524d402c17ac5004d227340664a01b018a5274c0226d5a70055ea50400b9252b0195be3e403cc2ba700d6bc6f40009beeb0140361e404597bf5001d8749c050da4c3016cb1c2c00bf4e5700548f59c0176fe7f00c7084cc007c01c10160f55e4057489630048e5ba406c7fa3b004c3540c06c7ff3d0136db1b403d623e3015e6aac402fc70e700d1293240059f255019bfa52c0302c34301233ca0401492ecf00c89f4dc025eee49003ece2b401c4a13100b4f0dfc02c698ed00cae009c02c5e00d004ef8c5401f36f5d00460e424001c1acf0006d518c0039a2030156d6e5c041dc4cf008b6608c03251873005babddc05a9c585010464674055e5b03014cdfebc0612e16700589bc24004839470094e817c0493e0810011038a4048ec1eb00f835b0c03212f59002c5f40c022dff5100f2ba2ac0437c35500fb0f72405a3dfd100d67856c03a8cdfb0051083ec01f1557301661c54c067d53b70151f6f54042f226d006a44c040362d869019f0ad9405934e290095736f4055d0a0f003a47d34027f9391013ce56d401e48e0901793ac7c047aafa7002b9174c0033af0300f9032f4008630b900c71be34053f0ca70104da6d402516cf9013614b6c0434849900b96b35c0093ca0b00b03367c01e0e6c50003d076c0534dd1700873118c00393627002880f4c00f684c100299b8dc01a926db0192f6d7c060d308500dde40dc047de5ab01676966c03d0555d017d226040576969d012d93974036ee03900edd376c003cc0cb00320c904005068b300dfe9b5c00d207a500ca6f76c006d5b5b004e245740554b8650094ae02c02ad6a2b0108510b401b8bf8900ffc597c05dda46b002f69b0403c38c9b011008d8c04544eff00d650fbc00d680a3017e3dc64005498bf002a28f14023c0e7300f8c6d1403d3b54b0118a69e401d4afe3016b9919405f1957d00c596a2c055589bb00e361b7c0469e90500f2270740025e27300cf900d403ee2f05002105e8c01e69d9d006e80ef40356b10f009c9b8b404eabdaf008f682ac01b3509f00e7cb77c01497d3700fca66fc00330ab70150ac8cc00f85895008b906bc03c5528b0120c76b402ee8f7900f3a964400935ebb003b5a36405e9859b002b739ec04c510f9010f9f6dc047f78b700bb6ea6c000f155700363a2ac0229302100ae8a33c00ac15490164b3f1c059befbd007da9e74060eaebd00f275dc4046ceaf10133bf33c02d6d84300164acac034a39bd007e0682402379bcd003ba3cec04fc5cd700887532c00f8f33b014a0728405598201013b985f40270a2b1012144b6c01816997002b2e444005e1dcd01760681400b57be7014e7c95405c6aa21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_3 : Segment 37748960 14670511 50331872 44451477 :=
  cert 768 16384 0x2ce6e4bc09a741f701912c4ec0758bdf10265ca96c0aa6bb21014210a5c0b1380b302a4d5eac02ac1e0500490a034086885f500d81d74c088343f500a8190d40b4fa16b0213dc8040bc2d85702025738c0381a42f004c1549c08049579014bfcb4404c5ed09003f363bc00a6350d02ad6c51407532959021bae8cc087ca2b300e0a3c8406deeb210173dc2dc00a2c4fd01126ebf4056e5335019d164bc0783bf7b01a097e9c0646292700af6f84c0a60042500037d90404717051000fe8a5c02333e030031f9bd4024c9c8b01830c20401b1297300167e32403b13ae500f6b3a340450a4e30239de1c4036034070276d678407be33a7020eb4a8c03725c370118ba43c07facfe30291690ec04407477017adb5d40a5b0b5302c0ae20c020195bd0028a9e44059ce1f9012e7df7402483ae10175ffacc05ad1f6d00ae7388406d291e902e8589e4096fbebb013380e0c08eba72102a1df90406d51c8102ced22b4061a93bb016de687c008749f301032fa8c02a4078501026439c063ae58502bc37e8407ae80df0080fa19c051cc6a902e319b9c068f02ed010bb2a540a5413d50081a91d404503d9501d1b50140a0dfba50111299ac093b52a101c45e23c096b4e5100a220cc401bd77090099f9fd404cf269d012fce75405b0b84301c1532f407e58ad301ea7078c0b3f748101d6a2efc09ea98870090c38f40ab117f9002778eec03ccf16500a5e343408c82a43010335d3c0ac53003012ec01ac0573c5110236ed1bc0b7a998d00d58cf2c0a47d4e301246853c09a03499011f9b9b4072dc94b0264b7c34082d2453015766a1c0ac57f430152e4ffc011f8b1f0284c707c01a7a857006af6fd401e5a033028ac236c00606e8b0108592cc03925acf02a4cb07402e5ce8700dfe49ec00290f9d01c52d2c407d0e4b9015e193b40432de2301ebf421c01718c8f016a245ac01df9bd70043f93240a93381500a1cf0840473380f010ee924c095a6fc701444e29c03ea264d006ab40ac02133a67025ef479c09eb5f4900a169c44012e80db01800b3bc07602fa50068cd67c00653f8b00bd01c74032ed6fd004ca7dfc0229c10f016f2b504099ebafd02331126406c65a0b01ec471ec083a35470088b24a4075963cf025d7e324020fe46301b8ee16408a137610182e005406893359011755c2c05a1f33d011abe69409394f2300696f7ec02e2f2d5020d1db640137f0590001afa0409a486170093a82540536c323027715c1c0a5ef3dd006007ac401436537021f3f1240ac7652b01da655fc0599274b00548735c04629da901f5cc55409958fed008db770409b44c5702a488bd40a424423017577bf408583b25027800a5c0ae093330250326740594944f0251b32fc064780a10015b7fe4002dc01b02a832bcc02f33087018aeb724030d998f020fff29c0462e91f00be5a164075fba9102980934c01b50b1f002d63d7c0072525d00b4fb9c400d7d5a5001088edc06d8a4450222c5d54076fbaab0128a0d540958fcc3020c46dfc04e8894f0227bb34403d6189101b2388cc0313835101ca8ed8405cd6abb019bde6ec0a75cd89004b6d0d4018171d7025ea8004001ec7670000de4ac008ade9500815553c026b933b026dca5bc0a1450c1029054e5c0a6f55770210cf57c066259b9012fdaa8400942c290137db49c07e0caf10049dba740670cd8b00e62908c071fb8d1025a07ffc06ea99a1026621bcc060843e1009266634014229d1010720f8c037d6cdd02a3e9d1c06b3225b0089e742c06044c1502aae4f04065c32c701c85302c015c918b01ded52ec0605b5d500349a57c079929ed02a2f4eec081bf04102299c0f40a4e24650069d54f4030a773d0229aa484047af7170139e3d9c00d353e50055099e408b7d01900133050c004e56f70079916ec0059dfef01d96b7a400485023026e2a3f403f9ec3b01cd7572c0433237300e16fc6c086f2bb900ef0c59408a43fe9002308db40a6d9b8f004d63cbc019a72750262c4c6c0a21a04900c9ebbe400ec7b7f009adde9402430ea900a9cedd407a7e04d00b7c7f4c0636b079011b220a407edbfc302847552409bca7790174a6844092f1e0500e6c240405187e6900500b234076fc82d022fa65fc0931a59702064a85c052b67830099e607c020d870101590d93408c1ecb3003691a44003fb19b025e622cc08d714070115aeb7400c535e5012a11974061be85f004ad99a4058c0a750141cdfd407efd8c10284841bc07ca381500dcd17a400dc8b8f02219da0402e2945f01971af8c068e716300899a0140407f80901fddaabc0a0115d30048aef340272ea4f0118840b4092744e70270194f4099857c301b2a5fbc02bfc63300e377efc00fbae29025351d5406da2d2d023ba99cc0978b099011b3464c0a509de902931e9d409a8087501e0b44d40650d00701623fe84050bd28301c26413404c11cbd0177e63dc02c247a10212ef88c08aa054701f8ee354015ddf830272e15d4021f58d5005788b4401f28e1701321b194034ecab5011b051bc01c06b8b007262fcc002209d7019a61a9c0365b73d0286a6694084d4a7502494f34401b586bb00efe9ccc01f4e50f000271dec0208ff2b009305d3c042aa44d01dd0babc08f5929901541314c00a5f8830015edf0c05ef22fb00b605ae40341909d00d9707840232ad8b0271890f4040d89dd00761df1c02564b59020e1d7fc056d616500cc40eac087ff54b00bf7c7cc028d4ba301c408e4403cb34fd0191d783c0347d1cb008bb423407b6f7770017e836403a86eb90271310840374f90101180acfc029001c300b851c7405709f0d011db6f9401f85c690149fd17c0279a43102687937c086d5d6b01ef29474054c501301edbe794071f597d0166dbbdc0047fcab017def63c04c18d9501da57e64082ca7970161d2c4c021f0909001630b6c0902b36f0144c18640520ec750239a32cc09a2b4cd017be69240539dadd0100e281c0523233901d7c9d5400f655a70042764dc029e0021012a62ec4015d75c9017f73aec019cc03501a464f4c0481618900549b6ac02f8349b01f5d6b9402a9cfd900b52bc8407866c13020a8cdbc032e575100605e6fc052d3143019d1373c02cbd87900dbe88ec06320bb900783747c04a9ab390173278ec03e1800d00d3c986405e0fa8101a40a3140460b4a90159b3f4c06940fdd01d934ac40244b44d00db4a344030d10f300b32edcc03edd0d102368c82c0135fe8700762882c0549e4430010437d4087b845301e020b8401e1aba100a66b0cc08f250d700c0452ac0969a57100027c99402bf70d70009543b402c384b90179b6ea40382098301b8d44540991f13301f15800401fa12ef01ec7e334029e3d330038bcf2c0372484d01736fa34001865c1009df23d4025be2c1011a5dd7c06a7075d01ea8f08400aae53d0213a796407f120ad00220d2f40071733700a68023406660ffb00f6e6dbc02e33e65001edc66c0332e64b01933ef9407f9e97d0151608dc0143e795020d9bc2401e13c3700848151403ffa259000ce4b9400dd39450162fb63c00d75e4101627b8c4036477e7005c6cfdc01edc7e10142c779402c65885002f1c62c0485ea03020f5f23406630d6301ffc16cc0628fac701ba355e4005e70e300fa118ec03d0471100083a18c04a74fd700017c91c069f867701ca5603c0452a015012b4b2640173acc901a53655404df5055016207fac03506d1b009afb7bc01aff9070196915f403b95ef101c44011c051870ef003f03724085cc365018c3b0bc008ab73f0193064ec052771290075f5ed40440566501734bf4c07ce0bdd009817dc404697be700f45d9d4019f610300ffa13cc036382d3011a6fba4077b86d30169c221c049ea963003f4314c06b0ae2b00fcdde7406c7311101877658c014f2a89015add10408902a5d0100d7b1408ef17f50161ce9b407e8b86f01df8364c07fecb9d0170b241408d9d211019aba8e4011ed96100f5e9dac016a26610156e40ac07366f75015c95e1c04ea2c5f0104bf95403c93cf90253cdfec046305df01dea4dac0192827b013d4cc2c0713e405012769c4c0929c2ad020ddfe640232c87300ae6744c01f9102501e210264054dee8f00ed7a21c03b611430176dc7bc075312210134dc60c033c89d3021e2469c05d2e7ad01a687ccc041e0c4701b062cd40405a833019493fec01ccb705022ba4d6401c6be0d0047e240400b2d803006a09e3400dc9405018c9b62405adfa050229a519c06e86ded018e0a0dc072f1a4302214b6640383a2ed00592de9c085987f3022427b5408f508a301abb9aa408691d05017b4cc0c0098d10d00b4ce46c04175c79023bbacdc077ecc33009a4fd2c044014e10091bb364043de25f015123dfc0476d27900f6075ac05a3139d0163bcc2c050e85e701e48a68400f72c2f0057d112c072761d700e8288440327a537008c7214c080f1ded00fec31140426311701970019c05a75acb00a48a1c4027b9ba3003443f5404c6272100c3fa4440298e11b023f5f08408789af301192dee402f5f8af00b65e92400dfdaaf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_4 : Segment 50331872 44451477 62914784 127528841 :=
  cert 768 16384 0x39eee57c07fd904900b241f340b2ab237038b5254c0e080391024e0b9740d7a44e90008f0644015ea257026ec2e8404a86ed903325d74402f62f0b024db6ea405ad804f015dfd22c0e55233100bd48ac40324e40b016ae8cc405ed7c4702f911c840d4f33110327d2aa40ce863f501c02fb4c0db9031f01b2c10b40187ca690016544ac0342d9fb01236b67c09223d4502b46ea1c0bcf6ad7039f36c640c82641501bd5139400d30c5100ca53eb407f747a7017c7c1ac05d5efdb02ef7b39c03573dcf0254a5b4c01ecfb05008d2b3540dd0a9b101499d55409e357cd003c9fa7c09ac927d00d45748c0958b9cd0197da9ec0818432101a992d9c00ccaed900195395c0bba1ed90043d291c062e89a30252247e401f38621038d904dc073817f300e2c4e04007d221901b0a3bcc075c5e5502c6a615c09f881470332fa09c0d433a91005fde65c0c3ab5490331eeba40ba4f69700a807b6c07e0b08900e19907c08d897db004ef62e407032b930340fb09c0135d61b0249e912c00a556cf0018f40340ca7581302d5df9fc06521b73021c25e5c06ce10fb0114b4b1401566f630309a77d405b74b4f0228b7e7408803f57003b308c406f244b7022e44d9c0282928903356b1040c1fdcff03536de1c0a9dd363008c7f1cc0ae2d90100c69b89c050ec9f500f0c354409fb44e1018659acc00424bd102b2fa5e409c9a0130020cf5ac0d967025035481cbc02f407f502a30736c075994430024327ec04f183ad0008412c40300023b01335e2b4001d232f00a59375401ba196d018abb7c4016ace3f01b3c23a403a99e4d031061b0c04016cf90007280740792b17901078111c0e42adbd008356a5401f79c9102a63b07c08cf9d7d00468e5440a1f96a50354ea8f409a6298f028a887f40566538d022023ebc0b9cd369035f4740c0104bfcd007aa565c0474aa35020530e9c0b42a799025d1be240a57805d0128356bc02b4d35702a666b1c03e3c975036a73cb4030855d500be3433c0caba44d01e83ee540731e705029a67644067f26e302549cb6c08182ddb00999fb340649fa6d010f35ae40a716e6b00782aa640cfaac930374654b40ab6974d0082763fc0097d1510008a789405029a350248a4a54051c7de302736ed8c034cf741014bc3ce4022983a903618f48c06639b9f00cfe1cd405bc8395013895bfc0bcc9d9502e51970403463c1f02336e15408ececf300c9bad6c0be5e069016ab2d140a7cd60f029f60a040a05ec17003b4e5c400c756a702371dfec07a2f3610375664e40343a747034b9acb4052b344300f08fdfc0380d26f00b45849c0afecc3102d2c816c04a8f1ff005707bcc0c3cbd330045e97a4007487090261db08c0311f90501a9a78240d4b21150081b1c0406bde215013e0af440143bf95014d491ac0d0cedaf0242177840a067061009874a2c04b175dd0172c9d1c02129221023d453340b4c6eb101a9b2b9c03d40f5f02e06dabc0dd2da0d0136ac66c0d3c78e5035206ffc0080cb010119a30440186b233011853ab4016ebfd5030f6f23c09c7ace302359e13c06a9c1830201571ec0d60486701ff50dcc0c8f021f009600bdc0ccb37ed0373c04d40dbac4d5004e99bf4001a12a5005272324065d189701a6b3164082eefdb01411b65408c668f501ee583940228249b0246dff24031ff87703297805c033b7eeb01cf8b8840c4b5ddf01045c9b40483d63f01ae0175405c7aaf50123becec0219e83b020fe6ea4053517a30302a02340cc579530147496d40700f77f020cda0dc0b26da33012a47ff404021a0b01cec25f40bbf24fd0194be2d40b0da0ad021473ec4087841c301870f86c00dc0dad00541d4bc0a1821eb02414daec03f3e43f011b5ae740ce785a30368dc0d4097dd21102c9fe8f40c59584f028fc1d7406cf53e7008224b6405cbcf7501544160c006e22910314f38f404fb391d01fbf93b40c757d2301d2676e40ab8a0a9030b2872401dbc86d0037c6e740acc2a8f010ca84ac0543798101b61cd440d6b780100a75852c0c85e467023ece8b40d1e8259025399f4c0a6298fb02a04a5a404aeba6f0106b542c01cc5cab01c4e2a64055d8d9300767d3f40af5bf590158394340a662ed70167d321403e20ebd0163bed3403a542e102961a25c005c4d890251466f407f6b00b029a288140210d187032097984055b9fef00af4674c02568613010f2b48408a71e5f00a18dba408cf330302332a5440ad2120b0309da2dc039198e900142cd1c0b729c63011ef38340342de4302bbcdeec04ab8ffb008d25114038f72a901063ba0405cd26ad011b7960c06dec4f502a4c36f40a5047a5022de24ec07130ddb0018d5b8408fd7a49014812cec0c7730650122028c409206e390203957fc0993c5bf0182cecf408a8c7a902b098d04067d4d9b027287434039053c10306577bc0726e07d0282bdbbc0a75492b003c4a9e40c87aefb02270b70c0a279b43018c4ff9403b81c250040709ac00a67b0301da479d40051f125006f08cd4082d50ed00e36420c040d5403005c8a0cc0a380add00a34a1bc0a6ddbbd0193c23040921ac190213c440c06c92ce500a21af3c05a381bb01392bb3c0a987cad019caaf24053a043d03166d2bc043b682503096f93c02e410b1006d97abc02b0235300b6d69c401bba95d01d170be40235ba11014218354064a4ea3021db40e40a3f68830186f3f6407bd03f502ec49854090e236f0168427fc0353e60d00c76f71409f206c102de4b1dc015a4d3b0281137d40087eba501521a254081c1fd303218785c0a865721030000bec07ff3d3900d8f1f4405d6e47900fed8d8c0bc0807301fa05eb4016daba9033fad77c0977e7e10211c3ee409b2a58d03224a8ec069aed550111e40b400cca79b01be98764095fd989021c3978402ded961018d82d8c05dba2f1028ab76bc04a2f8fd019f193e40771b5db0320986340bdac547013920fcc0aeb4589021343ffc0c04dc4f018be2cfc0c9a4b2b030e8314c0592c47d0266c802c05222c6d00717d22c0921f96d010692e4c0805fa7102827e9b4025609910071d1b440c4ba39d0180e72940aff6aed01b9a59440327e23902f623e7c066d9677016c6d84c0acf1bcb0242152840905a87900d2ace4403ca65950127d293c062cb6e502eca175408cd8e35028229b8c072cb62501463c14c0503314301e02e6d407d117f502c4d69640399376901abf373400f417a3014ccce8c02f251d5011959d2c05b70aeb02f667b5409fc3dab02ee6d22403cc453f00fe05d940a0c112502434787c00ef7b3300149138404593cff0295057940009b8f901d78e03c08379a3f0312025dc0285df15005cc014c06be4c4f0293f868c00daaf77013dcd0f402af8c1f002151a740ade545d01a7a342c0bd4ed050192757f40bbd46e90205283a40363084d00e255654065b8b19030da878c023bdb5d00f01d66c02fed7af01a1090540255727d017da728c00206c7502cd75b240685b6df0158199e401a6c1b1001b4c1dc0c035a970193ef2d40bd20a7f00975f7440321ac130293ab3f40b9e9909023df301405316a7101a336d1c0953eaef012b7340c0b26a64501e7299240672f4b101c67fb0c04fbb58b02a5bd43406ab6dc1003b3cb6c08bc9ce3021d7f20408922169014561cd4035e7ae90078f006c05e651c7007c1ef84058b598301e3c37f406689e870298375c4039e655b00925caec03ccf917017ea7a5401a2809d023e7c7d409303f3b005bf680401863f0b015a57b4402da0fed02f6bbd9c046cee4b026053f1403670dfb01fd9e0e40a041ea1010c8202c068b3eb301dffab4c08e2c7e301a0dbc4c08b9429f00e46851c0900d6a501ce64adc0924caab00530c01c08fd137501d44c6bc07e70fff0311b9efc035ac7e101dd6dfa4006d779701775b8d402ab386f0025362b4093b377f0137e66bc0614cf43009ce04fc04507ba700c47d9840adfc68900efea77406f62c9f0310ea614043b551b02f56e5440c49665302ddf4d8c01335bc702971f8a400c27c8500e5ae4740755e5930293f009c095e0d5701c3df89c0aa618c702301552c014290e500fb11dfc0a354a7702106bc7c03154cd101d6645940376661101ea492bc0155ee8d011188adc00d28c3d01d69503c032915d700139aee406dbf547008608e3408a3214500b28835c098ebfe50196a1e7c0c3a9d19004d646ec09ed42ed02180b564072ded3102ec682cc00bd3c6f01402c084005036af00887d6a40679716f0284301fc0bb324d701fd9132c07fdebed02dc8c9d40c0fd745003aa3d1c0aaa244f016507ae4028b337500158189c0b5cf67b0256442fc0a1a6ed9021402cbc0aa52619015e10c040807edaf009aaf0e4002aa8fd0249d6cb403c14ee70116f667c05b60c4501b7b85c40566ebe9024bfdd8c02dec5d300327f4b401d0128702bd70cdc03b1ec0700e68f42c02de6f79025db377c0521bcf100dd673640641c0b302823e91c011542a50210fa8bc01dc25dd00868540409b58c8f00fd60834098018cb0270c5934059f1d1302d2a9d4c02a64695 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_5 : Segment 62914784 127528841 75497696 159140275 :=
  cert 768 16384 0x2fbd4ef40b13daa10227d2fe400db7bbd02774e11c00e03e930141fcbf40279199d0405d693c078bd25f017d3168410a549a301ee6db8c0675bd4f03c692cf40336972f019cdcaec0833c6850398f2274044f01db01daf885c0f0db73f03dab21dc01af6ffd029e4b0440c3cefd503dbb431c11ac98590215a8c6c0c937ec9047221b4c00a1ca13010dbbf9c0cc823610446ab1ec0b0f4ca50257d320c0706fbeb01e8862340d63147703a43c9440ecff1bb018395d6c014c8f31025e874040d66eff903118028c07e227710047c400c00f2b4810173703cc0120552301a3643dc05e4133302ba946c40dda47f9030a3b91410bf39bf015ab0e140daf967504517b82403834efd04176f30403672a750248091cc02e786ad020da71640927ae1f03890edf40849c9590310ef18c08a18821009195e0c0dbbfdd3015cfa2cc06b12e75043c6d5fc0f32651f03be4132c032363a90018e95340c59d9db025cf55e40303de270129ed09c0f6dc04900cdc9d3c012f26c100882b94c098d0d99035bcf0a40020a0a300d9d0384072a3d55022e7fe0c0c795f3d0012120ac038f70350426dcd9c0a60932b0184c55b401b1976d0020fc2b40f2b535501537895c056e69cd023a546440c1029cb034053d940f4fca3d027c6d86406c50143010ff047c0e84c9f3016715cbc01f6157300f468d840aab2eeb0019fd7a4012e71db028e6f75c0e9c1541011960e840cb7ebeb020c263040423c96902255f054019fc9ff032ec235410d553ad00c369dac03c2e693002cb88840afac9910350c901402c130bf00125a4740361a7b3026c8aecc085a213301351e5a40819ed9901569897c06543f1700777e5a401c7d6b102f81f3740588eb5b01c1c19ac1007324f04280badc0b8688ed017240b2c03d951890132636a4041b13f50403f846402f47f53032a29fbc02e03159033484f6407fc10dd024e87b8c048143b900cb05dec10858c5701e802f6c010c294d00bff51ec07cc528d03fb5df8c072f909702822b4a4038e6d91036e03e9c007a4c110437384540d09865103594080c0d1c92db01fa448cc098a95fd039b624ec10fb6f3f02461690c0b32af150345d18f40a22626300f9dcf6c0c6178bd02b9e6a54107f274104362576403a2d5a50072984ac03af2361000f95c340b30678f002ef557c0119cbbb02622804c003992c700254662c0c97613103498316c0130d62f0387a2b34101fcb0101f3716440b6c2ff5041719a440c3f7a67031bfb89407fd13d501b32a75c01a9fb1903caf54f4072a1805043fbb6bc007d04bf01f29bbac0cc7191b01dcbb60c0b595fb10308a005c0a6f8c5f01647d26400bce5010318733ec10db6ea3019d2a5c40abe715303a8aaaac0da28ca3011aed25c0f4a466f00a629e340c586edb031b916b410f41ff5004008a3c092c974b001c7203c0a2b9a87001f095440c947049024afc63c0e86a28102bca9e34080edb1d01511f7d4002738910279dc62c001023c303c32a1040f2dd5230087737940e85d4af029aced240e5366f901427025c0d9007870314597c40a78846500e5fa31c04651c39023e66eb407d5e6bb0037f73440a40129d0264d2744079e50330108cb804053fd3170307a852c0a264d8d00ad8edc4086c646500dd110040f21ead9005c0ff140dd0efb901ef0c97c0d51d68f01811c8940709bce70329da43409d6d9330227ea94407eabde10012aeb0c0118643100792d00c06ae86f102c21f79c06c7c3e7029f8c9840ee2d99704067829408fbc22104341cbb4042d53cd01adcafd403ddf30b013b04de4047d11e90173e02b4042f57cf01f5fe7340201ee1f0415daa5c0370f5530025c028410c5fc5501dd1903c0b71b06d01e26984402a392fd00cb7351c05d4150301dae5d5c0915b5b9011236d5c01099b4f019cf6a84054e171903ae3339c0ac0dbd702bf049f40eb6646b027a68c84048c8043038eab98401e3525f02b644cec0e82200b034ff0474037c28b3034a6499c0510dc0100af6b38c0ce7947d040be61fc02c90b4700a5b243400ddb85f01b6ef6d40a4636e702c0cfea40a16872303c49326c0a8521490048c07c4052692c1039802efc0d8fc75d027bf2ce40b790089020d17b0c07b5e53b02f433f8c00c3a65303c3076dc0e4a770301ee8a86402ebe859019acb12c10821b4904227b10c00a10fe3022711f240266774b01c7df39c06a1807f007909a540eb1d2ed0242e133c0a3b05b902e96bfc4080348b10170aa60c0670dfeb02b841b2c05f8b29d00eed8eec0ec6ace10092bf0240d0acab702f648f04027f2637022910bb4050767c903a7827c40731f8d9005c0a5940e6d5a3b02ce7246409c0e79d036c77d8405f3955d022516c6c051d62a503aec9a1c016dc17f020b0ea9401d5a6bb028057fa40807afc901f0911d4007289dd026dc483c08b4a177036c7b0bc053735f500ab3c69407590d9b03a4fed840b4419bf03110eb8400010c3d006777e8409c7d86b0095f0aec0b57a9c301daaf1b4004837cb00fb2ae74026083b7004634d740902c14d03994e2bc047ea0ad034206c840004cceb03de43fa40a10a90101454f7040402d0d90372412cc1018bf8702f9dacec0b87108302e780d2c04b708a101cbf183c0560e541036b2dc4c0a06be27035b0d86c0859235f0382a277404a4194103ba559d406e7dda1016ebc47c0702dfc10070f62ec0b8fb3b10157268c4013bd4c902fd1612400b3fb4700321cd3c06dd9df90049d6ffc083d608d00e1bafa401d9e0fd019795bac09378a8700cc7d5bc07bd330b003b9acbc0e5d944902da4531c0c0f08f903d998ebc032c5b3501d3c3304016c792d000b2bb0c06ff968303237e7c40a9787f3017964d34096174e70266d272c07b9bc6f02383644c06db973302ec401bc08b8867f03b1e659c07c461df0071f4c04084d77590166617d402d29c15029eccf840c84440501720424c034a9175025164ee40bd0357501da39a3c022f4f590076bafe40a2203bf00e098614088b4d4b031ec5dcc0ad091d303bb6d51c08a2fb4f005f2908c0913e50903c77b9740bd3ff2d02d11b4dc0191b439011e8360c07212c2d005f29dac05a7effb02012a3340860b3eb0388e78ac0eabf2f700e4da90408b5c5270385aa06c0f0d8b0500b8c03740132229b03ebfa5640c9cfedb0231232cc07dbd8e103bd4c51c0c6e663700d761d7405f1576d01689f0cc0f1943eb033732b240428860b030cd6e940d23c8a101d54d2c4023fdfa70327a3d9c01063c75027435f3c0059e11f01c2eb59c04b6181b01b5902540fb51c5d03b9616d40be4e1e70276f2b3c0668b69501fbf742c0a4c9c07011898cec087089c90246da58409f91c3502719814c053943f1032c61c34056b82070335eeff408f7b45901f75f04405d2182f03e2212040d2f18c500d637e3401c768df0322708fc0ef55435013792e3c0bdf842700194e65408148a1f02dabc50c0975b1b501e6f0e7409b23f1f01b3af3a40863229700a7249540b71a8e703812efac010be2550347856b40181588d012eedb8c0f3a2697001e264e407fa5387000b2a7ec0f3f0da100a2d1d040488abfb01d4873940f4120e701ce8e35405b174a100ea12c6c00b3275f019ce0a4c039e4359033a45f1406fa9c25014922db402939515015ed0bdc07523967016e43f1c0ef53cbf02f0d9c3c00f1daa7034b4078c0542d48f03298c1e40b24ad4300599d08c0d4c061503b2df3d400708aaf0149b39fc0d6e4921036803b7c0d6ba9a703285fc140ef5707b02c42a6ec082980c500008586c055fdc5d0129f928406030bcf00070003c088a721501b122c440dfdd61f037f29ef403ba7cd10017f587405f96faf0056f588c0bf592fb002bc80240251f869030f54bf40a12bcc701493868c05ecb02f0093c36dc0cddd04b02b42c0e40158730b02b02586c07e4175103b7056240c6e42e90167811a4092e6dcb0308ed8940bbfea8f02e836f9405613f95022841ecc0977d35700b47694404c926e30121ec3f4095172c30209a908c0885e8d70357eba940e74f49703bd6148c040df2c302025b96c0be2c33f020aac22c067360e50366b24fc0b3c05e3018eeb1040bb0e0f5020f1a314056602570309be7b40459901f00b4fe0d40e10432f012dd7abc09244ecd020e9189c0ebd96c902c27fcdc0981971502bd22efc00b02755009fd49dc07829c7302777d4fc08bbf8f7005bd006c0939c2d9035636d2c0f2ecb9d00576ba9c0a6f2ac902c7adcac021b72f50266ce41c02730e530041eb60c00c9bf55014340c2c09a1eaa303af1cdf40655cdf702c01253c08406de102be3b7140667ddd10317f673400c7e6f103ad25f8c0e205ba700ea49ccc035c6845013822a340cadbec5000e546ac0f004759032bff80c0a22e5bb01daa36bc022bd61f03ab23fcc0d023c4d037f260240179b3b50045c06fc01d001cf02c81608c0ee9342700c7657cc0e22b13302de5d18c029cef030031760ac098cab930347d04740b82a309018c43f140041ffa500fe69ec4021730170171296cc0799ef89 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_6 : Segment 75497696 159140275 88080608 288369093 :=
  cert 768 16384 0x10e1020c00f25c3d0213b078407fa633f011eb7f740dab680b0212c32640d74cf6900dcba4a40a4141af0137b71b410316a3905333c9d40414d82f02e0f856c10c9c8b50420b1e8c0364ec7d01873b0bc0fca1e4f00a36e54413cd2f6b03f5062040e8a17a3013a16d9c0eac7f0b000d96cdc136ba9d102aea8334056389b701b4d7084086f3fe904a9a06940325995903db1ebe41125f563004e13afc0639ef47002f37c8c01c6042f02cc56f940f07366b019debafc04e73d1304e0bf15414a4946d0109f27dc0ab7294f0070b7f640b98d683051b8439c10d3e69901a249afc0322db43023bcd25c01c74ce904fca2a5c06236ed700c7f801c048db7490305347640615e0cd01808310406b0bd1503fa201c40bd028ef01e7371ec0e4ade6b049b0151405eae57d008e0e874057c8a4b02986408c04856bbb03f297c2c0bb52f5f012eba2540cf6b5c50507aadd40c690ebf01b8fce2c0a566fb302c1cbb6c11f991d1037223cec0ed877110009f71b403b750b9022eb7d340c18349b03c46c0e4069e3d3900d0a57dc0e2b64a7051c25dd40c62ab8b011bf1b8405a73af703be66324041dfbe302971bb6412627f5d03bb1fa0410c9684d052019e740b54798301f84b59c09b2525704c3de80c04c190a700462f4c4092f13bf0307dab440fa283ad02a1db9a402cd9b870239648240019fef103f03a3a40e01153f02bc7849c0403c8ff050c2f5e40109faa102c520eec07c7bb29045dd1584056be36102930416c0457f7050396d97cc0736ab7700ac5a46c12e8a62f04b55e8b4057473f7041d67ee406e42917004996bc40dd983e30330d118409a6172d019705cc400f3a997035acf2cc01469141034652064145b4b810262f05ec0d0e33750248534cc07e8b2a7043e3ef7c08d3373902fa7393409e2a1b90200a62bc02ed2c1b036e93d44115400030285764c41309ffc104f7e23541014e0f9036c9c4c400c1dc870506165ac1220500902128675407a64d89006032ccc0efd65db04869882c1048494304f68abb40b71bb2301567801c00c811b10341e54640170260f047e0028c0da465b903d610954089b1b9f0110fb424075ea03504279a5640c50c82d04f75b1040f477879049eae54c023b053b029f1d98c00cd9c9d049568e3c08a66a0502aba036c002b383d00e60b85c100c3ac901eaeeb64073f5cfb01958f14c0d2920450399796cc0c138d7b0278a062c0e5bbb890369b18bc0a5d955304aa323cc04265f7d0061bf1cc10a995190421bb61c06b0387d002b80b84130ccd8f004ef9d1406380185045c902940c1de1b900e06cda40558fbdb014116ea4017a164100afa7cec027a30cb0339de3841099db730465103c4118172e70237cee640cd7573b0327e540c0505c5c5024f44fa4112255450442a0f3c0c06449f026b7723413c81cf303635ce8c106d4dd901d743fac0cd898a1028dcf4a401af47d70373485dc01c40fbd04f491edc0b00535101f8ac3ec0a5cf2c104a64e74400075def0236c186c05e556b304cfd95f4012697fb02f1df13412b7577b012d4572c0e84b40704c93c04403c0ed6300f4693440356253901b37c4cc03c2790f025dcb79c119bd9b1006e2fa540369f07101be72c94111570b702ddd892c03ca89b90003de89c10ab7953003e10d8c0e8aff0700e1a1afc0936bad5048bfa5040e4ed025041efbfdc04461aeb032ee525412f738a904d819b8c0cee568f020092d2c01eba30701235082400211bc1028bd363c0d5af2b501c5e2bcc00901f1700d25a0f412e5d803041b348d4099936a5009114fc405ddc17902d28cae407d1301f006e1ce6405254f4100a9957840eca983301f1fffec0c97b56500e4d746c12bc59eb03f1e49440cb3cd1b00db3213c035cec4101797213c063bf0f30488570c40ca2fa9b04a01a1cc055977c3045ce3c34055043ad013cd5d140ea0590d00852bbb41186d1ab03bc3b5040d3201150038583c4116ee49901b4190bc085368d5000c827c40aad721d03dcf8a9c01bc61dd041075c8413079445023509f3c0c0ad46901643c964119597c500009fe8412a127d3000aaec6c069ad71902d225d94105dcaaf01d33cae412f504950204cc8ec06cfa421016ac829403ebcd8502035785c069876e3021e2e87c02610acd00eee5a9c0821c05f049b0ca9c097d77930098161b40cf153ad00b22fba413444b5702931b23c0dca1e2301edfe75c00a03db50492428ec0a87eb7b028e216bc0403c59902fea495412de6cad03b38d83c063d0e3502b778d0c027877630483fcbac0b50d88301c6438540ad3723b016dd9f640f8d638103b2eb9140df20681030d0c08c073f5abf03afadffc0ab3febb02c7d335c07a8252d02b99493403b375d9043fe7cbc038c3c8b0258b536c0215dfed02e6a716c0ab5e30d03022520c0b67d33b00c72ba4c10fd608f0322777440ea1d5070237dc3e407128e6f037db97540956fc01046d7cbdc111a3a350097c468c11d3ced50318f39f404f5960f04775b37c0bce2bd70371224cc0952cf5101977c9b4019f35dd032236a4c04992e210388a45440dba823b0269b2adc03df912301a33734c0481328500991975c0949041700349589c0d8f11cd025593f0c0b56070d00b05f32c07e4d97102095710403aafcc503ce87fe4009aec5301af96cc40d9b3edf02bd6326c00d2f6db018e297440c2a24eb02faacf240544566d02fc2e2ac0ebf2a2b0209736d408ea44bf044f775240ed9a37704ca821ac04b364b50207acc5410bfa4fd0447dba1c03f7268b04147735c00bdb3d90322e8b641275b9bd01f8b393c07d19477008c92764065c6aeb00ce2c2340be329b70351c6c9c1272b62d0232ac6c40957222b0493dd4ec07c2776d00a9b28fc00ea569500aa5441c0ff4ff1102d45c9d40ce27e3f01b23aafc0bdef3350178cd88404c392ab02d41075409b8c09d03e4df8a40b3d9537017bdeb9410fff95302aa43004018edb49034f1f4ec117c2e290480dc5140201cf0f03e7926d4092c295b0300d6d840eafe8e901da7b1d40597a87f021d8f06c032a279b02cae10f40d7f89e50370ee3dc018365c9018a8c8c4063d98c7000e29b9c0de9f2e502f96939c06b3727d03b7208840359b8d70412fdf5406775b490010131d40953e0b101aa15b5c056b3ac101613900406d1bb1b04805ba64088c9661003c77a6c07ebdcbb02aa86abc0f862b750323bfb3c1008d0050362e15540fff07a5048449c340f5c9ed502e2ada9c0dd34c9b0039287a40d49876103ff55f04060cb3f902363ca140c345e8301d68a144041069e70313134b40cd00405030f86ccc05ca88a303e76dfd4005bd60903c44039c00191a89044ef02ec0307550301bea31ac0a5d6ffd0452065b40abe213b04a01ab640aaab75b03b267c74007ac4e104037ef2c07123199048fad4041136b85b02d04bda409cb67a70349cfb5412a1902f036fd5e6c08592b61046190cbc0087429b02b6f661407e7917503aa160fc0964201d019ae0a3c0755192f0291ebc2c0f62266b03a0faa040fb46c2b03a3c89fc05a53231020245ad4089310ab03a9e86840b5001eb0075f80ec057b979b0240e6c7c0e25d9f7023c29a6c0942a10502f0d4414032f46e502d5d8a8c128ddcc101ef73ef403aec7fb01e03ef7c0485a40903982236405d8c72500bbbf1f40d4ae82901a8ddf1c0f13fbb10427482ac04a5526903bd166fc01f3c81902857d3cc09e1735b040a09d04005f014101b82a2040e4ccab70319edafc10f530c30308723340ec7f1bb01f3f06ac0d2103fd0045a276403391b8f022609b7c05ee74e50044841fc05a2ca3d03c7442ac1061b8e50343cebb40724a973037c4b26c0a09ad45036f13cdc090e345701c507bdc07f7f61f010edee5c06e1202301d46670c0be27e91049862d2c0e3f5ee501d2f3c8c0cd175e302a600c7c0d65d9cb02b758d5c0eecd039007502fa40cd1b57701a54f74c0f944ff3012cf312c102ef2430236cf7740262e803007e96dac10c1222301c83f1a40ab8be0b0415741cc01db5d0f00073ba84075c5c97033bd37bc1041520b02d2f7c5c0f7875c101f7de6bc121dc30f044d1b3240c14bd1101311cd840be1a0a101e1a2c9c0cec0d5b02703521406f7e38500009252c0a6b68ed03a5fd9240b6e9247010b70c2404396a3b0411dd31c0095157f042a5295c0e8b30350100643d41161c14b0040a16a406ddd03f035e0770c071727c5008195a740202292b000c21eec061d31e7019bab264084d60a1017744ec40ce2d42904206886c0292630901ebe377c0f4dae07034a1281c063c403d01dd6897c0658b91300a00bafc01c7484701d6baa840277f789043b3610c118933f5031244ab40091217501b96c514036be269037fcd60402d1a009036ff723405a3441b03e74f2440cad12ab01d687a940c0885cd01742316c030123290182ecbbc11285163019e54cb41135c6cf0045bff440f67b89d0319505740933fa4502c02c0040303733701bce15e4067c928900115723c05ea402d02bed83cc0cd5af010362e6d44097c49b3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_7 : Segment 88080608 288369093 100663520 384773449 :=
  cert 768 16384 0x16982144134fe9c5020b5cc1408d8baa9036d9527c0b790661016f5888414adf0810308ee85c08ba791b03b25dd5417bcf5eb01044bf9c0633b1f3034ab21ac073bfd9d00caa64a403e15ab505d4e8cac05fdb3a3038d04bbc0fc8980b0594b67dc104069f303dc2b50c033dd0a10223aff6c00507cd3046d5fa0400479681034222aa4125b28fd009bf8d6414f4b3a304d21d08410390b5f01318c2fc15f5bae702ec2b0b412a91c3b04ff216ac0005afe3035d6488403c0213d02ba213dc05145e6d01cbc8b0c1253ff61056374e4412c779230494c5524047d715f00c60826c0f901c6d029a00ef40a3a4e5b00d0a37c411100df5016e3f90c0b0bed29001280eec0dbae9eb00045b65c0d24313102afc8c44088df4c903a6c674c0c85bfd50420f20f408e0e4e705403d794107134d501c91379c077fc95100579dbdc0218e46104920701c04eb62f90446aeb4c08e69741041ddac74130d4b0b0250d8dcc156ca70901f85a6940bd9880502c78d6dc01951f1f0314f58cc09a04dd1036e8818406154d0d012e0b44c058eb06f051ddef6c143af3870306bc1940b8a44e10397cd0c405ba6aa70151c722407e64f2701b79b6e4097eaa6d0291295e40d2ad19d0393175ec09c127370549e105c08ea75c504ac742941422aebf027a5495403c4654f03ec46e9c01db554102660cad405ebf25105bb729b4111d7559011ec0c3408ddd18902362d3dc0d486b8f0021b9c24161298cb0187b542c0d82d35504a0c189c0afa29e903a945b5c02613d31015fc8fdc17729bcf0005a1cc411a3e5c10213ef784031808330595106dc0e20125305147c2d40099f2450486561a4003ab96503281d9e40bb347c704a95c8ac1269b89b058827694168734e10021f450c143ddce5002a6437402482367059774e4404479ce70084bac0411a77da7036d4937415efe0b30580dfd1c088a11bb03ee5b65c14fbfe990470cac5412124fcd0096195fc12983fab049eaa4041501f46300a1a96dc1237198501830e5a4035618f50374cbefc1658b7c70487f01ac11bdd51101b2316440921c2cf0365dbd4c16ea3347016550ecc05dae85d05938a56c12d0eaa500ab23f2c04663bcb059b06eb4069e7a410331151540bc2ee01041c8bd0c0c47b1290045be56c0f4240150227690a409bcbd1303a2d4eac142ee8c7005029d9c004b92df03a161e6411e19225015bea9740ad7865501fc2946c064342dd04b64b88c0f36e667052df17f400f507b10238283541333f07b0392b16dc0789d64d04511b71c003bf4c703a0c28d40cbf5bd90380fc49c072978f10190984141572872d03f5ae4540d05796f01457721c0d242479016454e6c0475f2510134532140186ca450172d497c059b69d7012c80c4c06da192700d118924140dd23902e3068ac12e269d7030ddf6f412f8d547025084f54059ad41503d851d0c16f8933505724019c15c833050207dd26c0a34dd73008dfe64c01bf48130131639240086de5301c46ac84135efb41021397834045108ef03639d3540078111f0427acb9c0126265f020745014002179ff0501c0a6c127923c700b1140bc12fd4e69003485f24064f59c3047c6ba340669d03d04bb043bc0bf99e25040f0dfa41335754303813acdc14592d350563dff6c0277b2e50462dc2ac0cbf65cb059be07b403ea4bd9025c1024c0d5302e701bc88a640fbce8fd02149468409a65c8d026e20efc13b3f3d1030b0af6c0890230104f514b3410882f9f010c2705c0c8b84af016c8d85c0b08777b0073f19f414e3d52302c07150c0f7e36b30075ea2dc08ebb981015feb88c0885f0b30413519140d9e120f0368da14c13f8e32704e4760d4036b86c503aedb51c0f9bf5f30444b2a940d38eb710448e4e5c081501b101609ce3412e9bf4d03934cc9c157f28f104f5f3b040de020ad05979add4130537f905481d14c11c5ef0f017d437940bf45b6b030d9282c1676f78903422575c0c21db11029b41e1c00c6f211037b8060c017ebc6f00b3c79e4076fa6a904497bc6415ef28c501f5f1ec41625921700ef515ac1695eb99026a0a48400cd350301ee7ee340644194500786e474010cbb5d0223e789415c26f65006637f6408544fc7006118a8c047453bb0419afd3c157beb5d01111297403845db502d67694400c4177b059858cb4040548cd051dc18bc09df874105603df1c000cbd4103657bddc02af8e370165a31240d49f2f901d8946c404513909040dd248406ce59dd04a26205c1467ccf5052b065dc06f01cfd02d3e52340c4f54ff03308015414933d1b03baecdec12091d5f03e2f1594098b6ad1002ab3bb403acb74903a35225c0df7e97504f02bfe40439473300f5f9aa41422d8ab011ed88bc06d1be93054489564147bb09b04768333407a41d8b0499216040832c11f00c6ee49c10f945c100d787e8c0556bda10249eb7bc0aaca6e30498b7adc04a6ac2b046d685cc07bf99eb022f5909c13c2d4c50535b322c11a1c4f901fb40fac14a9e56300e62f7dc11423c450536eb3cc11ae50e305082322c080ea837044ddf75404ed7e710543f1d0c022ba63903cc2f42c0f36537704a9dce7c120998270236331740b06c7bf00682a364162a7043018c1c27c04102b2b05453441c12aaf0c1045bb474c15409cd1031b0a024113b6aad036d1df1c1074f5f501c650bc405cb35d700cd1467c05cbe57d05092934c0bb0c9b703c7f5dac16308d69003a63d241177a77904da014ec0627461d034fb0c6c14337bab0371d738c05a5aac50571e3b8c10942243020aa536c121e77e702eff554c00c15951010f3f7ac00cb81fd048835e4c0a8851ab00e56cfa414b111db027e9045c0da09d4d002ef5dfc1117239104d86282c15f4da7f0246cd14c0b2a3acd0239dea2409999d4500415d15c08e4ba2f046c74dbc1057d3550005ae68c00c2a8df01aefac5c1329760b0438ee3bc12b96dfb00e372dfc141f6bd504dd9a15c05a5b5c700aa9377c09f91db501ca1a18c0e1c1c2301957209c0e20bdef03dce9db40b42fff702a9276840f53c9b3024a292f40f22f75d055652d6c0087f9c7001296964040481ad04e33429410f871a90309f85fc0566061902ebbce5c08039577053f349640b3c74390446606cc10632ae30247847540692d641034ed36dc03b3a3ef00149eafc00a8eb8703521a1bc1072d0a903f36cc5c11e6689100244a5e408acbbc500d534af40e552911014b91bf40d7c70eb0378cce64125defa1050ecd1d40a96abd7040f5d6bc0ef464fb0244154fc0c068c6901b18edc4065df1eb045dabefc11dcad27022b06d5403e77ca9004b8677410d2ecf503bbfc66c0bda74c302b3b72bc1552b9b902fe5bb1c131739610182a31cc09b4596f0318e71ec05d3813d005c610dc03a34f6f004f9d8140a17f95701626c5ac07c66eed017ced1a401c2438704a55afcc0162ed770424ec304083961d703a4b5c940d5c862d0354d73e4083b306b046d565dc0d244c1b054420b7c110191e70483a0bac0d7bdfe700c3b4a0c09cf7541038fe1b84062fdcfd00ff74674144aafcd0308da4a4159ff569035141f3411adbf09018374d7400ea059b035bf08e4137861930062cb11c05b3a469009d2d08406c1738b0464895740b2c9703014d87ff408c7e49b02ad8e7d4017f7f9d0140ec8ac0243f00b01835554c0f519bf1023647f840bdd4999036f52a0c1315cd1300aa6ea3409406e2304d2f750c142fd59b053f2ff041145203304097cc5c03434c6101c89334401de32ad02e2ac90415205b2304e3edfc40290f3d704916df3408813fd30357d9d940bc7dc4301363e9740975fe5f03380a24405d4d2d50450799e414152739029e57d0c02cfe0d1045d8b7bc1208842d0058ed04c1461adf7031f5d6840d5349cb01242dd741553f9d102a0d679c0544efad03224cab40f72af91043861ffc15620d3702762c5240b5b129d0388774740bd9c62504308d1b40a975ffb0423d216c0f6ea483054403c1407b8448502b0a3dd4054a34f50174d108c09106b4b046c09dec0773d03f049fca4840b29ffdd03b76a52408dab377005d8b52c1200b67b04e7f07d40b1008ed02ca301141112ff6100fcd387c009d41410015c6e6c08c34d5f02b5b0d240b3d13c1001653b9c0dac9b5101a09b78c08ad7bff02603c2dc093ff345046d713ec08d6d05101c674db412d82c6304e5d5d5c13da6fb7005c4361400518f7100fe0cd640f94d8f9013741aa40ca0eba7018068f440a7c83730024b394c13dbb919031ef973c12e639d90324760f40a0998df02f877afc00e4765900ba250dc04afa5bf00f6e4fb4063e7b4f02a491d3c08eef7e501ceebbbc0ba4ec7503800546401890c9103dfa3c3c0fec6ded026bc7e2404de775900c7ddd341094a05301cdef16c06b7da2702fe913d4079683ed025565a440eac84d502b8788ac0c7cef7f012d3521c0b615885038af37040e7b7e550415c3db40efd0aa503b40ddcc0565627b02ac45eec0919738d02c174d94087053fb0006516840451cad70430d2af40d583ff90021fe1c4113029c5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_8 : Segment 100663520 384773449 113246432 442889859 :=
  cert 768 16384 0x2967b324051e4807059690634018328fb00e0dcedc0e766f7d04c9d155403a7829302d809284019cd08301a32819c0c36088b05641ef4c0beeb201040f94cdc1987563f0412eff7c088b9a0f061e5217c18f8a823061eac42401c06bab04981b0cc058c4a2b05c5d343c09110ad7049832d2c0b77eb370628e3ad4078fd5db057d5e68c0fe6cbbd068629224087e85510559b3f5403ca8d690530efa540badbd41060069c1410b5a6e90353032cc0dd1f04104c884e4c0f16e8f500e80ebd40105984703e1ff11c05c0944101b8480a4098b208d01b39a14c07532c9d018e1d3340ac417e105d6b8abc1191d9b100a0424dc1980fb210301a01ec1513e2b301af23fcc0c7977e3054377bcc1268441b003f93f1c0210ca8b033443b840626435b061d4aabc00c206a90664f471416c09965066891afc0b438cdd04363fe5c109fcd2305bf1125c19eba9cd0662c167c0e9b5905044a591740fc259c5007b9d074051ad25f01541595c14f068df0654967d40e01859101b7bd4240215029100ef60ffc1101ff3301b46f0ec15f953c3028f949bc091a48bf0013d59cc0c181eb103e1a904c0c07eea705c5666e404bfa7d303da24784191962030376fddac0f8b524903aec241c056d4113035ff245c0a4feabd01189c62c1a42ecad02f7334f40b4c321703d58178405d792590398fcfe41622385b042a12cd40ef61de7055da97dc19c0c62d01803a4a40e43bc09003d26ecc07d79a75012f56b440e697f9b027ac256c15a49a4d0071b8534018c612b028be8aa414365dc7023b087c4040175cf064fc3dec15891025026d5b91407e297f704d4e86fc12d24e8501145213406f53b7905a2fc5540b92fc6f01eac40f4017acb9b05c972984142d11a90262199ec12c0ad5f0149ea8e40f0da13704cbaf99c05dd698305f6e3d140100b5e902382bdfc125192d90308884d412481cbd06960f1b419f699eb04d5d851402f9b4b3009a6e264014b5f2502850b56c101deeaf040fd39d401fe60c502a5ce554118f2d3d04d694d84142e159503d6be6d4053524dd0137b1df41452e5e505dc283ec0345f1450399595a409f586e501e9e33cc02a6a46505d7e5c04102d7dc50355fecf41213b163066203a240783b0e90273c101c0c17971700afd8ac4059ef5c9038100ffc080e8bf300337800c1618487f02447a52402402fe10274cef7c0a445da505fc9e1e40bfcb39b038a72acc0b2294a50150153e41a1155b105584d1741188888704579f9c403af97ab04183f5e418bb5acf003d15ebc022f4235007e262f407240993052ef6954110c8463019a3767c0824c18b05737986c125eac3b01ccc337c0a903a190039d909c170d8f5b039123fa413f84d9900719ec8c068e546d01857487c02adc4ab026d88b5c114fd1ab0460cf68409b65a43059cecaf4134e5c33067a5c414185d1e630383ec9ac014867df058c6f83414a2a2e50203b44e413cd68b704210ef3c03cb2edf04d676b1404265b590300301a40e629afb02bb2d8b40f98700d050f11204060e921d0156bbfdc18811e9b05d4aab9c16823b750114aedec16c5218104e0aef3c0aa6f0d705cbb434c018f5a87013f0c6a41332a3b70209319c4070c33c1061c2477c07a88b870388064a4196a971504bf13a4c175a8f0d00d5c0b8c056923e300c5462441528091704a8692e403d0cc69035b1ce1c0f7c41d705cf177b4089af54d010feee2c0bb7649303dbab9540706105f04d2749ac156b091b05b4333340cbfe98504e6fd874059dd0870588b01cc08565e9301f006b6409f508fb00bb4867c09aab83704066d24401c4193d05618318415125d57016a7382c0f1c9891053b1cc440c17a61905000a634109e201d0117d4cec12cacb9d00cad865c0254e7490277bc294144d4e89024de13fc067009bf00c037de416d410990382d4d4c0cdea96905ba75dec0bae20a50601741a41268f4c301485ef740e78d0eb06153ccc400f626c903288cb14093f22e501e6a765c095db34f05d60979c00fd152300a1c9ae403e4562f0257102240f9271f701f8759dc1778670102cee84fc109110bb0048f126c147539a5040fcd1fc056f95d5011e73c1413667cdf03fd8f4340199496b00f7962cc0a8c48e103a9a704417aa0e07040dbb0fc1058db590558bd09c065bfa7500d96eae404cd79850006ebeb402ddab29064477bb40f16e079057668b8c1829dcd30175b6f14092714bb0022991e41088aa4902d31fba40956a8b7012afd35c1717ef7b017636a14145618c701568b6cc0a176beb05e33b08c1266115505cd370541212555704e1d62ec03eeea45052fdac7c14275e19035837c8c064dcc6f014027344013dc3ad01656484c1303c191061bbb70c121600550406596940ee2e0dd03145f06415ef9f1b0020ef41c0e804d5b01edf4a5405fc36bf057ea7aac026761a9020aaf8a4131e8d6d04c763f1c0981663502346a5fc051cd0e303a076644112dbd3104a292c5c164a3c730001f245c1147fa43011e0408402f8471302a33f50403b88d5700b2b51bc0121f82505050e4dc163f343b030da8ad401bb414d00b90196418c8d8ff028c042d4039f3c3905c8a58840dcaca2304211b4ec019139f50427cb08c0b5a464d013f97d8417ddfc6d031a45ef4136ae7c105c272a7c0ddbd0e90140152240fab66ab00cb365ac16234e6505611c2540ccc90c104b4d66640488605103218ae4c0fca31c1009af7cec0daefec703ec09a6401ac959d056aeeed40c27935904fffe5b4111b460500194838c0e8f97dd02944abb413882493050fc8abc0f7ff5030260f0b7c181c625703f98459c088b5b6f02bc60d4c126efb8905f0a2d1c0f86e6310362588540eacc9750534532a40bd4bc0104ac0de741315d371030896104128d7cf10534953a408d32b2b001ce21bc0aee677f02ec7d54c139d624f0182deef40341ce110135b421410d54da30458b319c140c53e702ad3b2e40c08300b054f599840de578f50106d4e3c1192363300d56123c029041d3045c4f04402e05b5b0397159a40fc7c8bd012c563d40e661d5f008f5f97c0cccda5d00eb5f41c139c9659001142c5c13056cc30638b01fc0fae7e3305d4310f4178c231103df4398c061116c902f40d8a402fad4bb02ae5a42c007201750285aaa540da22bdb059a36304126907cf0265cf27c10e74d9b02791872c0300e897028154c6c12179733006ecd7e412386bed0457337f41503387703789878415575b91017f0b1dc049b06230239c33cc05f6d53104026228c12e55ccb0252009f402e97909016160eec10e5ec2d01263b46c18132bb9019a1156c119f4911022b9f92415fef8f5053c6eebc1708fc1f053aa1234063de47b04ee601841296249f059de06241174758b002b2cfa4111fabd3038910bc4034d93fb04ce45024108eace900c53cab403c5d659054f535ac11c92dcd016c8c06c05da1a6704f91b06c092257d305806753c13c0379503130680408e6a815027a7c50c13d52a2d0432f9fbc13b3e87d062a50fc410f9c8af050fdbe4403d2f72903f7128fc11499b63053a29934068621e5001df65ac0c4e1249022ee0be4003cb3d300dce2fdc07cd84d703693dda401ed3e39040ce9a24183a495901e9cd17c0a2d3b7f05eb5ca240e6bf089035090a94069a0951010fff4cc0fc93277001f0788c0a3f4ee102ca613b40aad8337003775144109de4ef03448bd440996eeed026e520a40c3762af02c6a9b7408789ee303126a3a4080cd541048a1b18c00df34ef01a9bfbcc16177cd70236447740141233705e7cfb141836bc1903df07b54180e7771057f4a8c41092f9010582c086c14078d9b04ef2c71412e25ccb05841c7bc07752a9703a6741ac157c25930194d297c00ad34f505afa868c106215610162d8b34168eb9fd0350621f401a71dbf03808197417057abd00a8913ac14fd84db019a51f0c078f0d2b00ef1a1741320e2410602de7fc16b8e39d03fcfbef41745f8d1052a1535c07c5e7fb0090b6c940f6a4f8503e71a9440d94e4f1043ab007413aff577009818eb407979a59019dc665c0225c6430164c6394151fe49103973608c0f970515021a98a341203147501096119c0ed796d500cbf26840b2bb4710162248ac10de93fb0503a1c7406ca6707019bc890c11d233bb00d6d9cac155d357f0545c4a8c110cbca50601bda4400b657a102eb8ba0c1810ae570498223240ad7529501148826c0538bf7f0098971041015208b020e0f7bc14effc6700032211c065330f900b43b7cc13fba17904f31595410429cfd05bd06a1c0e628d6d036e29c440c300c71003201eec0a49c8150337a3d6c16537c9103e0e9fac0ceb7f5702c7e214c05cdb5e1002d9b67401b9703903109946410e1e49305ea4593c09255a4d02f98b7bc105815b5005c21c1c10722a7305e33713c08d2751d0130639dc17dffa45028962b74137fdf0502d6b43540dc9f6ab0027465c40317362f05aef0b3c09cfb76b017fd702407e8c1f7055ad57fc17f7029701321e41c03154d75040a3d9040e83c3cd014209e2c16ef2d49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_9 : Segment 113246432 442889859 125829344 193601573 :=
  cert 768 16384 0x6af4bfbc1215a06b02d6cae9c0c6a329102f4c64dc1c82750f0478f7aac0ed0deab02de7287c15bb3a8504c175154193bf2c7017b377a40b71079d00080d35407dbbb6b05e0b8dac17987f75046e525ac13414113010978dbc19dacfab00106645c16c7e769058ecad4409adcc3f051f5e5fc0122d225047c0c0540f96c8cf045b2444404849b8702ccc85fc1bb4f39f025c4a46410145247045827d7c12aa2e3b064728a5c153b749d034fe728c119debab0701f7f7c05b3ee6b04e1a208411aea99d05426e9f411d30741024ddc5dc1d5c8ed701b7567e40b8ce5db068cdf16c179815a906a98cc9c126e111302b58103404fdeb6705104c3fc17357375068a5a3c40f69591f025fb5fb40dafe20504963510c03da07f304feef9641118817d06052a29c065d8deb0390abacc05f1cc41067de33fc198e0b6b00ff94d1c142d230d04ade750c0d72f16d039e167ac16361c87054984bec0448e49f0654d66540bbb55b905dd59c840637d9c30259e023c05ebe073008d53ed405fb577b01f7d8024037cb171000b5982c1d06afe50340f98bc03763911009afa17c1a37214f063e903fc044545a905f7763340a24328501889c9540fdf042b03a6680ac065692a700e8a00440d838b5304a65a35407dfe5c70426220fc0423da39066f11e8c0e1c4de104476ea04068c0a4905a5e30dc1116406104c15ae24103e170d062849e04014d61cf032ac3374071d7c6f0722b4d7c09e7148d06bc8291c1c16188706e06195417dd5109000393bac0304033100e640e4c130b634b06c735adc0028e30d056632c0c14a2253d03911357c086373df04ca4d5dc17f83de1026a63bac1d37a5b7057b50a9418322749015640ecc0c0bc04d062704324071bbeb9026095144057bfff904db257bc05e05ad903cb7f4fc19b14dd3054f7e9a4175d6f61004ba3a1c1b570277074a3d46c1407f5cb070f97d6c0aad560d01784a90c0bd82cd9058b42fec05e9cd3905388179c193c90df03e97098c1641abd701dad50cc17f1870b06d654acc09cd24030240aadcc17ca0f890675001441a679c0b0286768cc169b6fef02d52bd2415a7a4f3016ed9b94141200f10690142940f12d8a50244d582409a6fe8d018ddd70c03dc046f00b4585d40e86c81504226d33408f956c700b644dc41d028be9068a953d40b0be2d70053b144c14fab7df0040266a4176c19730610a684411904dc1037db1fbc081d82cf03b177f741afc8b2f0687aa8bc1226be3902fc8579c1872841106892dc84168013e504a3a1fe40998d8670036de4f40664891f01150f35c06c1df850124d29f40a940ea302c20400406015b4500608c07c10423813027099cc4118a19370536a5c7c13b2eb8d03af96f9c05c3c2af02f1825d4104d9a8902c6b63140c41f5f703fca13340d50133f01f59ef8c107c1de3061a0d91c12e206c100e4065ac1c6edc870427de4bc19e9031502b9b67d401dd6ffb01b870aec1b0d781b013e7b22410bd8ca702f094ee41bc90d8d047c57134149a1ca9062857d1c0f00243b04d0e26ac1c8db973053e760ec10b63d8f0020eca6402c058410357d5af401cad79700fdca6ac09221aad0229ac0cc17c56c03047641fe402619c5f04edcb8940ced1edd02c70f13c0ffee3d706cea213c1836e1ed034d1808c12b080b70489bec1c106e7b2b002d9a43c018109e101473309417d776d90065ac7441792357301844f1f406217805004b38314071a7f43022b71d24014bde8b05f275cfc12641823062fbd2cc1301574d0110b77341a1bd50101615623c0ccb59db0173e696c06791f890425fed641273133f0077d5dd407f2fddd05dd2355c0f0e3e0d029ab2f5c11ae364500bc46c7c0b8c68f30192120941b4a90e306014ceb41c01ada9055019c7406a0db0b04be930940a83b0c3037814e6415bc11df02c36b2fc0c9b74f503e5f7044055e94b5034c08cd413e586cf06a8728bc05d4cfcb00cc133cc188f2fc104154284400b078ad02db05a7411cb39c906132ef04110a864304ce0053c0dde232d06010604416828b1306dc92d0c1692475b050a6f06418bfd9fb01725260c11e2c15900add7c5c1023b74f02208a4a40905fb3702c3326340e3a1b75016aa55f40275789701d06f5841aa9fc6902840bafc04d2976b01816f33c059c8fdb02b2adc4403e94b8306ba3e9540571a3c3046c5750c0558af930585de19c1159654706970c9ac07e63e91019dee3341508ba9b03abbd9f4022d5ca505c8f1af40b5ce3bf001f6dec4164d947d01bda2e9c0370156506ff42e0417bce10106f27601c167ff87501a90d6a4071682d902c40b34c1933bd89056cbe8a40715fac105dc884a408346a2f00098471409ac3f8f01f127afc04688adf03bfe02ec0c4b01a302174360c108aaee500a64806417942f150062a075c16c61c4104b360a94030043f701cad5f240ee9ec270406c29940ce030eb012ea57b407c7ff3b04d1e0d641c3dc0f70034eaa841039bbd302bd4889c1909867b0595c786c14115a5b04a3ac9cc10b8735101afd97341b0b8aed00fda6be40e02259904fd1f3c4152db67101912c7cc0f6a060f06f58b4f413e82ad30420e0efc0fc4601305cca9dc41661d2df00614efec191315c500b6ba4fc197985650515c2024054abf0b0011e61ac087ee375041f08194029bd7af031ceec6c0727de6703f6d170c01923097004d446fc095190a70410b053c0de560a9022efca0c11b50445000bb514c0d602dd7001bf1b8403295d43064e4311c03a3471701d9ffe34180638b101e527dd4015ecbc9022b8d7440d95d2eb0578d446c13aa90a106319b7e40a0e40e7023bc8c040f2dcfa70182d84740175464306f373f9c03ecc04d01237536c1143e13b047a80f5c0446cd7506a62c46c182db09b02054486c0fad78d903fb516e40971ba5900ebf95e418c2d3db02e9b230c065d460f06a12f5541a3b21d100770a684029f65090536556dc15e8ae1300a342bd4143d5d570287d77c41270b61305e46e59c14e9b4f906400476404519e7702b51d8b40a5313ef0612785640184a7ab008ea541c1b9a55ab040bff2c412510d7706afe011c0854fb3302dd10ccc0f8eb67100b4bf75c1b4310f100ad2a9ec129a007d032519d5408b200390180cb96c02be791b00e46e0e408f4cbcf028f4788414aa729d014fb93b40ba90f2f02fc48b4c035889d304115429406d49efb00e63450c10978e0d032f562041945fae905fab96ac10ccce090682211b41977d27d01a4059dc006c9bfb0349a253c11a230ff05338fdfc0fba5adf04a23482416eeb1e90290f673c0f2754ad039b7a96c12875f09054bb25b40035db69044467aac0eb2d0fd014ee2f4c149104ed06d63b0a40a0e60df0580368fc04e85c63049974d0c064e338d022aa4f4c03d4c13f03a4cf18c091b163d014bf10140cacaa8b02b0fcc841a09d23f00dbaacac12f07d4b01efc96a406250feb0568418cc1828f3b704d49960c0bdf2599029a8b8ac16ff50150465c78ec19c1a947014e186ac12d74f790141995941182901306231293c18ad734303c8d46d41a668bd701a2714ac1140c85b03313922c00709dcb0146afa3c0b3cc9f7041e597f413cceaa102cbb7b940c72fe8303222523c10e0a5f10597ff7440eb05a2501ecf7a8c1085a13d04476882400b856ef00b56507c12623907033f2668c1ab8e0e903b50074c19d1157f00908065c19292cb3031b1e3640398aabb03d8dd9bc015f54510604803441641302b01cc7c1941419f423023d47fb40f6d5113043c67bec0ea0078f06b025c64182cf7db019195e6c183120a70163ebcfc14ae6a65022a150f413d8fcb90250791a41a4a652704d6496e40f4d43df0138cc78411d0c93d061a811d4065ec58b06892e1040e4630d105f20faac124dfe7b057e7054404a22ac10263a1a1c1768bd6105de14cb418b3deab04bfad1840755fcd10067f1b240f2d0d7d064110ee407e29f77056ca32cc0d8eeb6506812cc7c0faa15e10698403ec0cec110102888bd740b8583fd06a65b38c15b0e6a3019521c7417b2386f034c2a2740eb0e859042feb10c0f68938303c692e4c14c72d59018589c4412515d8305384c59405d5fc4703048e0940bb9fd910080dce7c1725022702a8e006409ca109b05b62b63c0d6e5ddf028f4e0f40b9a9f97052c69ff41a70f4ed01aea4704142ac92f04dd2b5c403f6d1fd053d7931c19576fcd04a62c4040992ab4d059a6560c06bf7a2d00391c3a4011a94cd0368669d412079fe303ef7a50c025cdf3b02c994a4c168258ed0280c7cac079552cf04cec07c408c7cd5f04c245e3c03db9007032db7cfc11078cb70265e868c080c0487029e73bcc0f8a9b83036aed7fc19e47bc302cfaa35c15c5286d0615225240cf9e6b706b871bf4154374af0203f84cc0c533df104bdbadfc11e9df2b03f8c7fdc1166978500a17176407287289014647f441504d96304d3df1b40938454f0630570ac16792f1d051e9a86c08666c910366f90b41500730b00b33edf417664469063aa39b407fe22090100c8c041a65f683 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_10 : Segment 125829344 193601573 138412256 533729621 :=
  cert 768 16384 0x7509b94c0ae4f67307fa52e7417937c750361d156c01f7f343064cc61cc20db608d0649958ac00fe9a8303596f88c0eaf47b5076e655e41d09180d06486f0540f48bd0f036282cb41b5c531303cf72874099aea07023ac347c0c55191d036cc062c1d80568506821b26c1386835b05a69f324201cd5c707e4cd8740703bced005e494540af6e9e1006c71ec405c7a2250681541641678a17507b5e0b9c05e3900501581475c18aa7435036bea30c021a155d0397625bc0ca13d11080809f5410b9d50f00b361ef40000c7ed0075430f4157ed4d503dd55e441e58283f05c77d6e417026d9305e444b2c0b91d42b0359fffec12a0a6ef034c9a8941d2951dd030ebef54090c0473077a0e1d40726fa7b080efb6b402a9c3d500f04b83406b8364304c5c8224070d5695021eabf3c02e8cc7302a2f179c0c4615db02d7145741403179107501d1441f948d1900aada594054b2e29068be351c14d1d0e70376d4d6c133cc07d0574f85c40e5517510490b0dbc089f886b05aca3bb40b85d50706500b004104694ff07d60555407e358af00863cabc200a6f9901a2d3d0c1351b747037ea5acc045175d504f55428407885dbd048ef93e4197c662100853f06418815e7106a8af6440178464f067ecc89403948ea1059950c8c01547a2d0434b001c1cbfcfd904a58a57c1e6c61e301319337c0d93a9e50042f24940338dd5d05f284b940fef4061066ccff9c0d649d250688e630415634ea305bfb8f0c0c4444d5080f2f53c1e0da93f070f383bc0e9a654906d9f2e4415de667103760097405cb92e5020a025c41d399f9d02068d3540578592d060c555440ae22d0f059857e9c01ef03c30357fcf5c02b1857b00493616c1d70807f058f0e6c406eef12301a5365ec195f286501d53d0ec1e697e1d025409464078d8bd702e7037e414612a390632175941258ec2d05ce81734199740b70636c1edc104b31bd00feaeb84051acba70288a919c0e6cd16504ed0af2411a2489f036ad18d40ce8f00300d0dadb417bf7d5b063834344105c899d04fe77fa40163c5c90037ea98401d63b1d0070ef19c1e16010106110ea0c0faf0acb07b77877c0a88f28506f0dfe341e40208705b4e0ad40ba5d41d03be0e2f401700baf01fb25c6419b96687074e5dd040b08d86b031cc86b401cda44903cd8a0dc15a2938102c57203c06fd47e305dbe834c19889bb701d64b2340dcf3d8305d276c0c0f9a6cb90366d5dec1511fa8f021d75f1c0e64417f0790b39c41dae852504408bf3c03bb764904465667c19f7c927064d5da340badcdd1045e1640417b5465105d00fb541aea910b07b626c041a715e6300e533ec407a146f903bd56a0c1e2630f903995185c17ddfd9b019aba32c12c8c879029e4a9ac178680a1060d9552c03ec674102ad944340167d65303aef083c07238a0d0760484cc07defb0107636db740ed256350015c7ff409995f570488ba4c413400a3b0167c6eac0dcd9b530638d692c19f7dccb069038c0c10327eb10776e4dac0079383d07e4a7ca40ce12e3b0697df21c1edcbafb048491a9410a9764b067daa2640297da5f035fc2cf413f9607705405625c14f2b7a301e4e79bc10e3fb3504ca43d2411fb131300c8a15641240afe3059aed7bc0550db35019ce5f8c0cd60acb06ffd7f3c0f5d38a903aa070241228a60f07d21112c03a9bd8f031585ad41c2747c50446314e400a26fe706a8d3e7c04725005024c2ab4c0bdafc770211f552409bb49a1009e09e4c1456f1b903487273415121cd7017023cf40ee031d7077416edc04aaa56f009e55fc4186f80f10442e29040dff104300b6b398409d6672502cb34c0c1fc56c1f0066083c4038108f104848ef6406f25fb505b9d7dbc03da091707ece18bc0c325d2505b1e5734107d4cbb00035059c1db229ed042561fe419511aa706272e4840a3d8faf03deb1aa41565f97d05250333c1271d2ff006d46d0c011a734102fd42d8c0ae255db01e375fa40e5e07770113c5e9c04b35c7d01a4c397c1d885d03016917b540af33909074b815e41d3048cd000b99ff41d3f7e3502765bbdc15442bb5030217af40bbe649305bcc0ae40ad99ce7072ee5c3c1a47cec705f4f8f7402c44ae3044afa7ec10734e1b04bf82e7c0f089939025607e2c1cd736a305d2b67940928360902fc808e407509a8905e161614188ffa7704dc59b7c1661fa7f04892838c0921c9e307826a3140db8783d0132569fc0f983caf02d4e24cc1476208502bf4f234153faa5105b3433440d2cdcf5047ebc87c129e11fb05b7a54fc19d439bd06a0bbe241e96513707c9e32341bc8fbe5017be82ec1a5585a700b4525341a4c48b107382c4241216d1a105fa730fc1582c05105ee1158c197f567702c651d6c16e8513d0114193541ca65acf0186ff2c4155dc1e90041a515c1e7cb40d03f6e67540269bc1f01ef5026c1e3424c301cf736ac013b1dfb01b832b741a8fe2f506e7bfae40e74b621035d0a14c00a18e2501a9d4de41a27bf4703c8c9bec1246a26905b54b28c0f38f04d03d05a11410aaf96307c612bd411269ad5069d7096c06aa692100145be4400a522b10011b33cc0e857fcf069c0585c046600bf06bfd6bcc19cac215000a270bc0b51cf73009e1e09415d1f4db0657eeca41d85d80906d02e5bc062d026f070b5f7b41467b0270132a9d3407a15df5048d0511c0dfb99fd03c1cf0c40698b3e3046a78314064e29eb038a7eb540f2747370654acc7c0cfa4125069f6803c02ac4ea3061cc150c0676591b021fe541c04f8346d0250f6ddc052e76f302fdc76cc0b06d291059bae51c12ec952d02d6a6bac0d90378b00c7fd4841c0d36b300f14d8440b2242e105849cdc40eafeca503de7807c0809614504bfa0d041a2c9dc705f1ef58c0f3614fb054a2860403aec7fd0449876bc1a131f3b0259af1bc06efe1710550b9b3c0a3c88cd03ec8df5c13235995055c0c9cc0336062f03ae6c954083acbcb073ae6d54154fe0e7059454e0c04183b5b025b6255c1dd54bbb06edefe7c18396afb0244e18a4030c3111053280ac40893b32906bd9e8540bd11aeb01436b78409e96607077af5a041095c4ad011d7754c0bac3e970341a98541caf8bef018a752f409a86c85004aebce415587af5019e21ac418f5525f002a6d18c1c63239907a4cb90c179b835900feddf9c00d56d3f02d27f144130faa91047f340ec0c7abfd7040aaecc41285cde9033b4cc641d77970903ab902b40cc1193f010fcad84123dbb4b05aa0436c0336697b02f7c8ee414d4c27304bbbec140acdf16f010848f440555f35100208edc40144060b079b9d2dc12c76c2506e40aea41030893d0510870e414bd617f02c1aa35c08155e49079f55de41afa183d06697b20c1c641ea300aa7306c0e47cb6d00d6de75412ba596904680a2ac0fc803e9014dbe5e41e6f216107916a0940bd37a19012b4573406dfabff05eb9413c0c93f32100c93be7c1bce0a8706fd04aa405958ffd070be75ec1a9f699d071dbda8c0fc54969025716e4400e2f0a10083e29240ee020bf01380aa1c19c36e0f021f1b63c17a6d897056b6c10400ce559b04a49dd1c00852f15026149b9413215dc904afd1ba41c8b989103d07d31c0f0cb04900d638ca40f493e3d0444240bc02fd13a3055a7ab0c0978135304f8f12640b739eb903055a4f41ba20f3d06db398240eda20a7077ed5ae407fcac6f031c5fc1416e840f9046b1b8f40b295cfd03730556c05639bf3071bc05ec1a99a77d054764f94008949690383b178c18123cd3078b74b94137655bb04a4942340c0f75650734ced2c19a2360d01f95a67c050708f103be9714c1ca9a78702ca900bc0e1900990493be2641d540ae7068c5e8e41297d051016b2e74402136707043e4dd84083bf8e5034b457d414d06a4900b6dd85414493da100ff78dac077727dd0105a527416c2cf4501703152c166bf2cf0188f33ac089e0cd106c3ca30402e442e704412855c1b71aa83013293474004a3c0302acab5f41266af67061f607cc0322193d077dea3bc15918cef06681ffa40c4e196b04f5ea0b4194b2ff3022becb3c119c6c170426dc314018b9ccf04200e9e4034771fb066b9714c010b6b3b0271b186c108e8a23062d63b8c09041c4304ad80b2c0e26bde500a6e1d8c0af9932d063ea7194049713e700fc5a3840afa7cdd04b150ee4028858e7075f8e6441369dde70467eef5409e2238d0329282b40b22674902fc7f27c0839773100836c0a40d41cf3f0414acde40effc9d70032f1a44107bd4f905fd1a7fc14db8afd0700a303402869a5d0579ff304124518170014fcc140f9117b102bc7bddc0338b19f0532b957c0f16736702f14bd6c0d9476ad004edbc440d81db11030c4378c03beb12d010746ec40cd5f8030561785f401b0ce410507e97341d658b17071d6cbfc18d1cc3505c0df89c0d333e7f077803a040af0172105652367400ddc9390101ef51c169e169301a3efb5400f038b104629452c00e576f30181b3a5c06fe0dcf008897e2c086126e901e3e6e0c1c5c38b503718b1240b8a2025 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_11 : Segment 138412256 533729621 150995168 603909497 :=
  cert 768 16384 0x35d52e640f3bf225064ab0c8c1a076bbb014c861841df4e3b904fe45a9404bb00f702a729edc08087d2507785b73c1c64b1c706f5efe3c23abc649072dd618c1305a75703894512400acbccf08f7937fc0e1aaa3d040d005ec1a6faffb0871f7e841ced965503101b70c2170934700633ad0c216c84f5077a65a2c0567a7e301abca6540bfa1eb10295ba77c19496a2305b9b3484224c52490617bdd1c127a9ae708c14da340e4c8d1100bb3d5641b154cbf04eaa3ba4033cc4ef0235da61c161bebed02c49fa1c1812e84f06ba5feb405d6ec8f06216badc0db1e39507cb1dec411096cc10809b48d4163cdaeb07de64a54041f8da1077059a6c057a620f013c286f41edbced1025bd6af40a7595610191a4c241784f11d0403d043411899b210144bf56412cda52702cbbc95c07a6cecd00a497e340830e467057a6ab1415a7d1cb0621388341cba1f7104bf4069c0d537a69022ff5ec40bfaadbd04662e0a408d555b3031d7571c0b7b67e908e6985542237e0bf043ab03f4171e2f5f02b91403c09b55b6307c906ab4170de519056237aec06fa8773044173afc20b43fcb0805ee6f4073d869b021764ef406667c4d07bfb89141d90372b01fd6a3cc0d38a247088bc8d741b94a5f101d7d27ec18ce5ceb06d8c05cc13da80b70233ac72420e7b4050024779e4206377e706101043c00098a39038e466a4012d68e30852dafdc0f65a42f06fbb0e8c1be4f40708ca81b0c0ebf0dd103501919c22d1d07907032ccbc06b4ff9b02db2219c223355f5056e820b40b41c1cb0630f3dcc11fe3f7906d41c8741aafd4c30472b8a5408d64ccf007c7771c0f6ce2970141a8bec160800b303dedcdfc11319a1906933e09c1334f47307fcff3d41f23337701943f88c0eaad48302517f81c178aa567048ce63a40818255305c1b9204026f44bf0460dd534036c63d10501b931416bf45e504ffe2b7c11f2234d05c16465c0687c50706c817f541014aa6906d0c7a540d72c341051b7755c082e7d7300317a064226c7be706f60eb3c0c6d5e97024359d0c1d29218b037818a8c185d68bf012f8ee4420052b9500e62b8dc1d5cd8b70181f9c0c130909d307de6ee340d94916b049b00c141d78cac10757d69d409451f890335f782c1757f30704ca97e3c101f177503feb0c7c01a9ce7f0312f9f641256b1530884ed8c40960f8fb04fd6e0d400a597570332b94dc048d16e30032a89940a4e094305e051e2420dab661055aa6b0c053f7f9b060dd61941e1a150104679d0241faafb75026aa2eec0fa4fe71060eb215c188313a108566ee3410d3f7b304aa5e124197edeff034d35f140a68b18f02860cb8c14ce531900168acec0c5ceba50589a958c041734b9021ef32ec1802facd00684c5dc0e04adc5021c5204c1038873101ae8020c1991561306574ec2c166c123b0496994c407d619110475f88742069764707aeebe6c1fdab45501d7aaf4c1b1a4403002e2ecfc22bdc56102afa4ab4174952a50524056340dec61c705eae4d641bbe9eaf069d07b9c225cf9ff068e8a3cc0826faf10876505c412ce53a50092e0dfc209e6be30053ca9bc118206e9013ae98ec18dc98e906c90336c1bbf4ba303d90f6241cdc691d080ccd5fc111e836b0126c5a2401f248b102aec9d540ec841d30409050ec19de4f6102dba78ec0bd36a5f05b5089641bdc40e50253f67e417120b170001355fc1fda7eed0253d21c41f2b087704c56843c01f9bda30325b25f40aaa90450779113f41815ad2d07a071a2c0836602b04ec85e6406cb357903d9fec040c9733ab025ba4e7416197701061dc746c1696a59d073df648c0574ae4b00ba269f41ac494f70470c4c9c097b52e901783c20410aa96b502fd024a4191de7930025731ec21446f7d049ca51d41ce1d5e1064b88da404fe5701042916f541bdf773300b0361341ffeb45d004db1c6c14a4da6b014e8335c0077d54101b5bde7c1151b7a1079a6df84116302950713142d41d6596f50812e2e641d0f58b503430ef0c0930c987053fc2a24036adb51057f21644116a18770738d4b24045ca6f902fec275c0af7e22507a4e7c7c1cab364d07da9e89c14324d5f021861b1c1671d14b01c2d5ddc10bd86db03b3a59e4073d3fd90779894dc1f81a40705669a96c20a345550576da4bc12cc68c704b0cc5d412b5d33905be808b4216a585f055a10e340d093957044fc21ec1a78986d01d17a3ec198912710202440a41969223f00a34cd0413b1580705115a904042806530373a81040c8675c9009cd7a74055f7385038d66bc4060a772306c5239cc09ff525f088111aa41fad995b0463f51bc1cbcbdb306f639d1c0509c6df01723590409e0067900f8823340c14dc9701ea5ff34053c3b8d061edc2c405f8ea630479a42bc1dfc789f0465f535c06a5c78f068caca4c0ae26b250087fafe41c83ec6d04162dc0c13f74a6b05ebea2d41357ed0d0546ba39c16f87f2d0392774f41c8fb35905d5460d413a82dab044298cec058977af025cb1dcc0259dc35033dafbc40368c11308283a48c09a9e381044e3bbf403aad48503bb25c140cacc9fd0841a4eb409b99ad101cb0714401e88c7303e54efbc20926cd501cee480c0248419f0722eabec1470ba890348473a4149a0339071ff087c1cece249087d8187c04d016ed00ab120840702d4c106255999c0b6ea44700d6f4014171d9261087269b0405f83893084ba24940d27eccf06a71ed2417343257050a0986c0d28d0630430e97f41024e62701fc6e64c21d8a255072fcd7440009933302933f03c215229cb0647dab6c09a0940904c2dc30c0d11011f0153e2d74212c32bd0002cb09408e1866d07cfb5fbc0ae18693057615f240c45a86303cdc996c1ae4b7bf02268d674026004910389a58fc21d47f5300c898edc212ce8e301c04ddec0908b2c5019f67c4415cf0159031d74d54116c2151051c5fe3412efd38700b61d4241c51b2f303495ecf41eb3060b037aa11ec00e46ec705fc99cf4035920c90775ab64c049ec6ef030fa5b0c1ddde1430836f20f4131313d501d63888407aa36130225b281409cfe47106dac02441d6aa2c105a0f461c20797bab07eb538fc20535c53043ea90dc00efb8e706b1c6e0c01f9e1cb07e1d586c1a99696f020d9ed240a666107065cf54dc04ad9b6301c48ae14169c64e105969566417db8adb059c9e57c1f259ff9037cb315c063cf61303bf1257c057dfb730815da0440b1bd0af01de9d3ac11dcf1950126e3dac0911d923049ae99941677e1f10310ad4a41a27892f02b19ac1408ee1d69006e9692421200e2900fd96cdc09df86a70268dbadc044a9af9067e29c0418a59b3b04f555d7c194a1db501444a82c0e536223046b7bb641e0284ef03ffc07340846b65106224b5041655f4af069c16f940379586f0779bcda40705634f0814f0744158b5ea50576f448c055eda0f05808a5442185578b02e90e9840236b29504d5e19041a2753030847d092402eaf20f035293284175c84ad013be7da415b97113003615df41787895d06bc38134209d9d8704019dfac00ec42a301dba5f84027de833066e3cb2415b52ceb06dfb7484046ac79301494f27412eb8115065571de41281329904fe1d9f419b621f10376ae5141d6be6e9084ceca1c02f55e3b055392e14157a3d7d06e9307241e7311cb0777663dc1128564702a858f840129613302aa1ac340b892f690519b14940244b86502f5209ac0e9cd35d0308e2d6420005c150536b99e415e7fef505541427c1da90887057b5e98406eb7ed1068a2af6411d5ca7907a74da740d4ed6d90565634ac176024b706fce013404e1a92b055e28d0c16039d050706b2f441cf1391d04aea258c1eb4a91d057f33b2c181ece930509271ac057390e30248cc60c06d0130f02208180c0cdcdf0b00b96c76c145f38d9082c3585c1cfb825b04af1481c20f655db04ab74fa417d0eff707db4b4dc009c777903f8b093414aa8c6f0692b20b4094fa9d70330e3c140310f74f07110f9bc1f7025ed0460f0b6c078f76e1014f7f00420cae58b020069ea4034b705b00fd0d53c1c253ec505ec029ec1169c4fd0168700940f1941f9049c17a9c1de0713507945ab441a8bb6470683076540f284aab072c8277c0908780f0617212ac1002725d071913d1c1843634d0018eed541b409f55054913acc1c54c94f06927b8f41ca745fd03b85b22c10e2a78d00e7addd40bcad2df00c83dd7c103a33d707bb9f50417b510410173418f41487f66f02bd1b9d41337ca7b03299806418d71f2f031e804c41bfe23f101558dae409df55db05da70b7c00b9a93d058b92f640912c4d906d76467c115f211500bf9cea4033272f503e533aac116bb4d3046321b7c1f93e88507414b79c1c6b6e3d00697f4ac0b399d19023508f1411fe717b06498151c0a50d9f9039bd5a24167f11b70776d750c1cfc59070299a41041fe685210134627ac0cd39789006133a6412784a3b06a9d95c405c8d46b00d6edddc1f5d0ba30777806dc091dac6102bed4bf40e5b4391011d5432c1e7d79ff0076d37241fd01155 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_12 : Segment 150995168 603909497 163578080 377063293 :=
  cert 768 16384 0x766b62f426432cf107c1edd0c1e5389e101dcd398426f960ab05d53fdbc23713b2505538b6e40fe6048b08e4d58d40898646108b6c6e6c14b0179104adafb14213a42d3079769904045944ff02d9bdf34100fa94f00ce7012417c6f2ff05d94beac004da7c701303ed0c18b3d3cd01c577c0414604a8504facf6dc254dff6f069fd55dc1daadcb903793f01400eeb0050303f433c2667929102ad5d8e40ca65e53077f3b514214fad030973b089c2139f37b0748843842551235b03bb7cf241d24f76d0284c9b141957aeb905230f66c003a9595057660ec41617f3ed015437dc4235b64cd039df6b1426878ee704725a39c034fb083097bf25fc13eb6f6302ea1e3241a292db900067d4fc25ad68870626338b4009ea43501b40e38c11fee57300830311411d03c77037fde5fc0980813d03520aadc1248fbdb01d8176fc058f8d4908f81d5f40b2d3457035f867ec15bc85250234e41fc1d9b621f06089d5cc1a7cd1050346a8c6c0816c8bf09573474c02bf02a503678398c0be742f1075015e540107e6370989af3c41be0c7dd0408d658c2688731b06db614e425d26d23024820d340ff39e5b0486e5c2420ee224b06b2fb3fc08dc430b05b7c40141060c95300bf16e340bd6650d044501c34113a940500a06715406c5fb0708118018402aabe47076360c1c2687b08903b0c625c15ce822105db37c64049c1405066d777cc035a694500330b1cc020f3a8301de855e422cb9ceb04607d87c2422619d0780259040d6f001506fa1a9bc11f4bf9f080460d241433f0c3072421afc1e1cbf1f099a9cb441505cb790350027140d330a950354c4fec0c10eaab06c932cec1aa097a3053f7f1e4009543670531b1aec04fd1d8706ad3ffac1fac8cbb02646557c20f09edf048842eb417f5e92104c843f1c18734e6b08922a61c071ac78102fac66240b538b8508428cdcc0e1f52b70016a021c030b0fb105abb9814201be40f0400fefd404390fd5050704a34062622d106341745c1392b8bf0597a01cc1ca495c9087d810c407fc0d1b070986f740f3e04af0527ef7940e2afaa902f2e42cc09a8fc3f05121586c1a2cea6108798fed425de1adb07ed48b5c0100bc7f04fbf9d0c021ed531085d915cc1df39145067a8f63421d881f500de051f40d1ab825001a0409c0d721f330120cfca40e0daddf080697d240056967308692488c0838104b026873ae424a39d47096cdbb2407a0be07080f6476c0e1f1da70455e208c16cd3cbd0675e672c04cf2b9d00271a5bc1169911f09519bff404ea041702ba941c409820439013a259e4038e044f089e6284417a30e3b06fc0bb34045ed3fd0867f61b4190775a105aef244c02167d4b08015d74c2135cbe108db8fb44021efc370162381640cb90d8900979973c2574b81303fe7fe54249dd5a502f3474ec1d569e910900bbf840f1b231700488bf9c11cf84a303580675c0e83f7bd090b34fec13692ad30792443ac11761a6f050814d541e6a2a8708055272400e852750929db25c0d96ab5702d0e35540c82dbc5090cfeae40e7d2ad50951c271c1c7aded704b03eebc2119b17703e367c7c1516470903fce75a41028cf4b052072f4c190e8cdf08fbc2dcc1141e2e101633190c0623c67905dacc4b40e526883024104c3400da277706b3999140eab912505cfff4b40b5688fb05d9a076c234c60050763aebbc1e80b139011d3a69c0c5be30f07382c91c0dc3083707fef013403d425fd0009a70942256b91f04d53fc8c178cc2a702cd79dc4117cf021012a318040dc2234505a993c5420e5bfd302d1a0e0c0f49aec7007f7d1fc1ed98a0f02b1927640737ec47027d2ee4c1d7df949091c65c440d946e330781539a40359dc1705b70b17c0c5397b3052b3a3041719bc6f09684cc541ecd310d040b1eacc0892585909562618404de965f02c04832c2185c3e70430122fc0467dff503ac9d184065f0b2101d4d06b419297f350667f371c10a2dd1b023b57714070e17fd029b04bd42012405b05dc22efc0bdf21cf00d4acc4c15c2bfd3010a0a1840b3c61b50237586e40fcc282102600a5dc231a178906c19c8cc1daeb6630297cd8d41d4cbc2306ecb80bc05436c65010fc2114090eb409031b3704408e229f102cc38d9c2450bce5004f3868c1a0d2cb304ff787c41e2c5611068338b640312f9af04a2d47e4076b264f046287e0c1d923c7d02699e35c1999bed705f40104409dd4a0301c20fc3414e5059d00aa1d46c09fb7f4d07c17108c14b6c763050d248d4138b45570506e58a40a46b7df00b7d049c09cd688f0211b14d405c57db9049b211840c73abe508ab965b41bd5607505752b57422d4fe4501abc45b41b467e4b093bfb54408293877004b5cfec0ff3d77300daef724152a1eff01d1edc240630a063013006ee41df9846500e7f663c1eb8f799084615a641bc4e0b300f6d88bc11e1af1d03ec47c1c12c8949906314c55c1ff007c107d9f7eb413bed1b10310de26c19fccc8903a0d92641ae1927905f04e22c03f9d01108db1049c13ec5ddd048185b7c02a1956d079dacbac15ac17b30771accbc0c54b0eb0848741cc1d7340d9001ded0440fd67b6704f9a6a9c042b8ecd03a01a5bc1b3c205301093d57c0c8b2f350390c522c1c318a5f07dfa103c21a0c9530836f8ee412344dc10078f5a5c0d6a5b8f050ad1d1c012f50d50280a5c6c09c392c501e0f8dbc1d6249e906c31ce841f2e66a706d6da5ac078dd08303be09d5422400d3f0620cf5ec162f115b0566e404423d0f0350261ce1f419865785046aef07c04170d430474b5b5413e6255b01c0cf18c12391a650666bd0a40100445f00ecea14c18e18415047faccfc0b83c4fd04a19bb4c04adfba508cf49dac21c5b64904a153f041183085503b7d0344082fef8b04d4a634c179efee90599f5e6c00f98f8b06bd51f5c0345be9d03a1f41bc0ad8920b034c8f7940f8d4c6d088fc143c12c406fd061a7fdfc05c1480d07f6fac7c0c9cef9705067c4141705322b05955282416d1d9a7031f172f41d8519b5043ee0c7417ee4f7d070cc167c121a671b08a832d440f35147f00fe0b86c0904a70b06c75785412823abf08e1f8de41e9c192d08be3223408019e0103eca386421045ee100a3b766c22e106b104cbf2a5c11cfe48304864b9bc0e6cafff03962b7b40f665c1906083f1dc1f8a09290402e236c1035a75305ef0fb4c1268d3ed01f0268fc1fc8a39b04dc4eebc00e1f3b10829fbe4c1383dccd07442f554178b556f01eafeb3c0827e729025dbb8f40e31d9b708add78d4199435510137fe33c1f5569370525f08e423a876c3059a9c89c03ffcda3024d822dc0dbf048f015af50ec16a2a14101be042442426e85d01ee3d9f40c819f990659b20ac1d4d2d91089efd8f40ed089ef0604e79540e67f15502f71092c1ec2a06100a929984000dea9103423573c18f5fae3054f3d36c031b7ddb015c3abac11bc9b070684e7ad41e60278900296f55c1ec5d99f05b06b2b40bb9e5c106042166c21956a9d0484d58cc0e35315300a56689409e6086b024516fa4150d5ea70721a17e40209567f080df771c23dc93990609c595c030677e7081fd40ec07dc51fb0175c1f6413cb42e50118f1ba405dabf6702401d70c17c201d70820d73dc0868217700d92759c07eeaae9043cc85c416ccba2301b237214037c5a37082e14bfc13f99e4f04889ac0c00516db9002b7e2f4199597b908322037c2307b51f015b9365c023d7525044e7911c0114640b009a4ee5c241e8b25084ba1b2c0f84d83902db4135c0ef2c67500a93c24c07b50c4705fd7f944041b77dd07b221e74093cf2f308d2abe14050898ed06b0d730c02ea2f3508523e2ec1a593315028ab517c1db20b83074a67584147aa8df01b053dc40352a2af06344949c15643dd9088832bec13f93f330142512840a28769d02e9fde240312c57d029be1dd400164051020ebc1f42022c4f108fa2b0f418f2cab30067135a41df1b469004f4ec6c1354fdb9087edc22417fe075f06bbb960c1c32097504beb067411ce5a4101eeff59c22b6527103b116b9c0e9d4e6302b3a5a4c118e39e9063abebdc13ef0a5b01081310c08e29f5308260674401b762cd04756c75c1c77a8c307eae50941275a01f084b85cec1388fc5508c110f7c1cc2468f08c68f7e42017cc2d00e74246409e83fbf05df04e841d9b8a1b026bb1f3c1787d06302c87bf6c16f9cffd0432e69c411f0750d064eb7d7c12dc55190076f040c0c5158df0561aedcc11c7d9c502441caec132facc50152d1efc0a8475f507aa0e29c0749a60506b112a240746018100a21198c18c47b8303dd6eea4196804b708bb137241335e09d089486a2401b7d79f022bf2814102059b508c3fbc8419e6481b072f35f9c0eeaa9d100663a25c0d98dcad0532d99640dde78db0102331ac13c50eeb08858e25c1280720101380a49c01244e410411ef0340df1750b05e30702c11d3c6c7056bf5fe41669168304c5b107c00096ca9089a939e41490a60f052e7551401b9eb9f01101972c181cdd1f08be9367c23feed79 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_13 : Segment 163578080 377063293 176160992 280507669 :=
  cert 768 16384 0x66d3cad41ea04b3f07086688c13f57aad07131ee1c10a807790470f7bac12bad94109349e0840a86d4c50181758f41f38ae5d0661ddac42390190d02644e6fc072b9b5d09bf1d4bc11187cfb082499c3412ff368b082b0c4ec17a3b1f3011093fd4169be4ad01173f75c07212b4d04cb044b4090871a700eaae7bc0cc73651099e824fc1335f77b0a2f61c7404d172330a3cfaf4c20a2924b07bdce3841c6852db01d44d95c15702d8302ab96d44107b0787093c8a8f4185447c1099ca5d3c0f5131af01a1e811c2132c0a5054d0934c1c00e3f30347eb2cc182a359b040863e3c277677970093e0ccc15b3a9190227cdd8c073e9aa5011c1c2440a4e6adf0191ab8a4230e6d930876219340bef9fcb070bc43040b976bc308df51264156e011702a869bcc09098429094e5b5dc00d05e9f03eb3239c10069105025a05e141c93ea090312b5de40fa1471f07a6e0724140cd3b308b3a9b4c00ec807d02c339a24187effe102fd6d9d413104c9f05fe1a05c085c219f04a623c040de486cf08aceb2440442a55307ba53294180c25ef0251976f411ef46d108f375f04147a4465073ffe63c0134cf23007fdb314128d7fcd00f26192c2012f38d066527cb417f607cb02553d2ec078cf44b04640be6c0fa3201b087a6d6240df517a904a1de2e41460e45f02c75306c296d18cd037c6a78c1343632b03da401e4289eb8a10586993c423a8a6d101f62c4e411c3d49107c7c01e4062360b3086c3342c2461db57012b87eac005c971101781d98c26c93721086d55cd41d299f7708f7a55d4185a99bd09a94021c03e5537f09cd1beec22c12d6f02f8031041b7493ff06cf6757403577cbb096f933540d861009019f3e70c06d7828502e1e29bc251d63fd007ffc6841f86f7a7027816f6c25d8ef010310b02a403090611063e5beec250702d1075b386f419d8cbf901d7c181412df87e703fdbb82c10943db506466eb040e60c24f088616af4175bdb5b06db2af141c2fdff70604eab2c26ea47db022c6bb74207ec769014d7de4419cde5f103e32f5e41f238c5b0104d9f4422806fef04c049e7c03de0d7d09281b96412b93aa7004fd02e41fbc38f50200bd18c038ca8d501a691a64209cf023079ff4f0401e50887059a2cd9c0171e127099c385e423f77747088012564133c230908ab4d10419a67b09056cc7f4401b9d78b0916409141c4ad0490a3608674275c3cd309d9288dc1c49161d05fd10174254530db09476bfac0910f5ef09fc24b94288bce7d011a5ccec22a9649500ef2e7a40fc0ef79016a3bc5c0a29b9a507b2e916c062663d903aa0c7b401d39a2905313969c02b59c25094778924007db77b0263ab6540129a6a50a1d6398c0cd6c9950209eaad41d86b56b080ea05ac143a6d75068aa9d5c01ca29b5026c796a427472c9506a4b65bc05ab460103128aa8c1200cebf0a062f594148a94d5097f17d8c10aefddd0a150910c266c2eeb00336c83406c61015081207794096725eb033b8dfa419725b6d03e8a15ac0f42159500fe5af1c0016d8e9038be57bc1fb4b377053aa0d0c2828836b03d32d9140020bc3505ce2719c08a5e6010197f3a1c1707ae070045cd98c0edbf47d032492abc14902f03084c629fc09adfbe303bf216240a3e915b06bcaee7c1622e6f9081d2525406ce4ab9093ee05d42039470b01606796c011d89150559f5704132c93d102323215c0c8dbacd0311baf8c1fb5ae1f07e675d841fdcff1d093774e1c1a33e307083e3f0ec1a0861b30102e3a1c0770c07b04a29e59c073c093300ed8956403fce7eb031741f8c272bbd7b0140bb1340b4a92fd0958f928408515b43068741be403a5544106290291c026c9c1705ba9782c270e0e2704e090be417d62b81047bd11cc22bd41af02444da941525e8df02332d40c240bc0cf031e0e0ac1ec05a0f02b9a70c41fc7aa5d043cca50403568ce7058f8846c2233255d08f3fe6241c11805b0774905b401b6d74b0209b73ac1ce94a6503ed842940ee47ab100f1d74b4240528b7056053f54040db1bb04f7459a41fb12deb09c6809ac1487086107bf362741e6a399b09f0ff5a411d39fbf03e03c22c0a29a94908516c5a41e3a7d7f06e93748c14a9167708d5e805426b396a1016612d841d97c64507e6dc0d41a30e4fb07f04951c155dc67b07e69b60c123c6ab1084835c241340380901f6f1454091b8d61038a5feb403be64ed0250da1b41a5cf99900e66d1d422031d01065e33a04093ac9a9050b85aa4257e49d909215c5441be7ea6d042b3895c071d1d5b0432df8e4110fbc0f073c42eac13ee11c70356d957c02e010d10259a6fe404068819082fe0e941ae6182304a9f1f6c0683b12f04737af141b8cee1d084ad54a40e6eb715058193964242b8089056b2ebec251a4721031b0ff84269702e9012a0e2c424ea180303c4372cc277026e106f15d3a42373cec7095fef71c21aebb490340ab294003e01e906f7803940a232b790085c218c0e8f3ec907cd1424425c50af308e28451c0996e88d007d627dc1c65f193019f78d8c088d132708299b62c0d3c26970413212f408d4b70704802290c0e3eb4bd03b75a98406c677d7037d2e8ac0d1910cb0702494ec04afb0950973ef52c244407f300ac6237c06f08c5d05795c6cc2637091f0758dec840b27d603043c01c0c100539d9072c26d941b54bea70402be7cc0604ceed04572d4bc1c12668500b4e8c0c1f8fabff0281c651c1bd12afd02b7e572416e6669304a4754ac1887a1d702b82c04423e1af23059a4d4f407940fef06d4aaa84038f79f709215773c1ccb34c10517b3fcc055c42b107c5de9ec020c00db02e3a960409ae2ffb054a02f1c00b9b77f07b896b3427491cf309f269794075f75a10772641a4027e541d0722f48c40e5849fd09e32878c162703550827cf61c1072a8090393a8894060a5a610956cedfc1dbae58506d6050f40d6c42df090897dac2080a1f3067b067840efc86e5000186a541ca6e1cb03b3aeb041eb50c8704fa5bb44259f2f29046c91c34125f090908eb0bc840627fa11094dc2cec109bd181069cf50dc229ef55305496012c01b894d5088b0bf041545cf1f0560f17941b37734b05aecc61c11f13f4f01ea2444c00e2747504312124401dd588d02d80571c0d98c97900433676406fee6d50667cba6c240c1647007453dd420185f6908085f1f4002103eb0327c6a0c1644340704bd228640d84a97307a4923cc1d1ef8050204f6a5405e345cd06ed534f40f87e89b06f4bfcfc153ecb7305c65c68c0c1218dd01ae237342245ec7906380f9441c4bcd290216b63640271475502fe74fa410d5ded10990b5e3401bf6cc704ffae0cc1d6617ed077dac64411510ae3095d09f5422f3ea37075bca234066c0ee103e4758dc19ccd5d1077030a3c028621570186f49dc1e17678703537180406227db9018a969c41d290bed00faf33441a815f41000b78c441d2f6f6901f80c1cc25eac777038c5a1b425f3b267032c781ac1951401b03a373bdc0241ca530379ed3dc0191f39306873eb6c15dc8443026b6ee54083b008704c870c0c18f08fcb0645e3a84145eb67908b3b03dc053dfbf9001d3003c0bb3ac77043f56a0c191c27ab0683798242630d69f05d4d778c0c2b5945011eb538c1e9acc0309ad6a96c03b54533087ad894c0e72ed0500af1c5b415b26c090020fad1426a43c49001f8742413bfca7d050b72e841f08334704d380cac2573bbff0869abdf41b269077038630ec41296037307f7cddfc02dae2570870fcaec1b6bb3cb02560f7cc027405bb098d0ee6c0f586a2902c10db4c0691b6ef09afdbd3c0e08f4c901db2a5241efdc1e907b1a1ffc2697b645026b2d3ac0f26eca109a7cbca4197903b506b59dad4146fd9ad053e979ac0730e7b104c0fcdfc069accfb04d8f433c22117b55082a7c3e40d3aaf23065f1bc8c256e92750841bb8842025713309937158404bd20d7020c0a89c1a5164ed047ade7841a9399fb001e9f2c40e55cc690309afbc40e99e0b90618c017c1590965f0094a50c40b523ebb08352ce5c011bd41902b41fffc24dbc1a5020a211cc19e263ff03dfd70e426e2a91908aa20b6401e28eaf0877bc45c0290a28300dfa595c000e7a9b05179f3cc0699eb4f0341905342391c68301087be6c08006407075f83fb40136751d016df05e40b5bd33d01a61417c0e2da49b0521e62a4083d20b1023a6a884065dad3f033e0f9541008a1c3037435f8c109c48650445a635c22f9c533036cc3c6c038a658d06ec7d58422cc5b2d07affb274080ea197079ec97e422e02bb102551b4bc1bcc249d047b4a304158e309f03b29e2a4222dab39013cc8b6c1c5f63a50596e0f6c0ffcc90709b716c5c0ccf62c5055b1e6dc01f5141707dee578c1fa1cc5b053ecb4640d7219e1085b3d6cc2402f469036c68a9c09e3753f0406f0da41cc3d1fb02b22521c1ce4483103b56ecf4097073290394970b40a909ec109b831d9419ca0229075a269f40df64137044dc46ec18739145018e4705c207deb93070707f8c0ba9d98f069545f9c1679877d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_14 : Segment 176160992 280507669 188743904 333949581 :=
  cert 768 16384 0xf475bd42696776b04ce07b1c07e6ec7d02edfdda421fa5407052c9d4042672457b06132247c0336e413021a365f4184fdf35039b602642c16d7f107637e3542078dc2502c36f4740f65f8bf07c0366cc0a4484d7059c53fc4095887b903dd280e409f8adcb0946406cc12aa4bcd0a0d0eeac295e4caf0576d4a341bbf21a50004ef69c0ef55aed0253350e409f19a370a438d0fc2b6810b70075e708c2a36eacb0002b1bbc0ac332bd00acd8d0c228242330037f569c2872274302df1fea42ba732610ad44f61c290a2b170b188bde40a16556b0046e2a6c04d9bba9077ab308c08ff1adb009a5a6240136585903443678401c85b4103b126e9417e8d31b004de1d4c170578fd08464b0bc1e96759d06a04e494063306f70368b21bc0aa69367081ded5e41d8dfeef0001457f4106b9f0d006e987ec013c99270633c85241e52946d0042068dc2563949d0175dec3c198490d50456e4af40cbb4de1044fce9541c92e6e9095719d0404e1b645072b73b6c073220a304b7e47542446b4f9071f05f7424e5073f05db02e2c2b1145db0239d83dc02fce53d0b1a7263c0d13410f03576d3341a3167a307f2877442a67194707eb41eac0f3fc6e7013df0ab4189e82e101bb958dc0f73e6a10060363dc25656bfb0b219c4e40323b01107cd00d3c06dca7c102ba772cc18d0701b06d715dbc1aa2f96300732e6ec0b7e3a2909340f7742abff1c5062e81edc1f18b3410032c21b408c172a1095ba466c19a9d7fd00376cf340255927b02a4bc0140046920b07f36d15415d8135f053f2d01c1f38afc3049ae53440ddbda61045397fa40b999367041b9caf4136a200b0968e651c0176fcd3027369c340a33f83b0610b217c1456b52502c9bc37c1f9167350647b546c0ff644090a174fb8c02d200a70a74bb134004a051900e34576421ebf3110a3e81c040cdbb677082e3353c0a067065097e280c414154a2308715007c028d211707d5433d40f0c68fd01c4fe4842c395e2104cd3e9fc2b17379106a3cb8941299a42d016df4d341213f4f304bae077c26c29fc909a06a9cc0ff779b909e809824230e30a701cb92df40daf6851006335d142778956b03926217c1139739f07b998cc41ad6227d05beeb4bc17d944e700dd0062c0035ea0b07c17023c1e85cd8d04c74fc1c1be1b8010ad3995bc0ff7e8a90a81a70dc1328ab9502fd54f140e8dbe7909521971422c616bd09b007bac1138870f009390204249daca5018e2a2fc29e4d7f707f5544ec0616efd109238c85427d49c6b01cb7bedc27a337290643e440c089bd9cb093c546cc1ad5ffab04bb9f9d40cb30a5d08be09cbc2af0e0a50886fb14c173c3db908aca24b410df259508054cccc0074465f01233c72c229aff370aca901240dd6adcf01a5632040bebbf69062656bfc0511049d06dd89e840df4e0af05456e51c0a93e1a1097d30f0415089b2d01dfbe70403d486350121c73642ae5cd5d03af519742876645f03026d16c016bca530588c86d40ac45b6d0a07e2dd413e5168d088e25a1c1bb7d23506a3c401410d33b7d0383c930420f7d72b07db44e14110c072f02fb7eab41bb6376d078beaf0c1d1a7fdd0a21b9a9420257ded02e0294d4058682b30a178bd2c04c9f2e705afb288421e3e5a501dcb4a24041bf57d096d7422c0a9b199f095d8c8441d37a00d037752a7c0f88cd3709af2744423e3ab430492b049c0ab0c49b03fddc89c2af654b708ca231a408be72cb01fadb4ec1fdd768d06b357104128857f90121d1a7c1bb7bbe301306a52c0b64f5eb02e5238540e61785309a2d8184243ab77503615584415d3979b07fd56b7410daf4e108e9194b405ffd2030a5a8325406a84e2104dd46c0c1b5ac6a10a4d1e1f40f77fc730171aebd41977878d001d68f140c18df8b02800a1940193ec2f013d9ad541d83c361030a97efc1f274eaf058436cdc0958362b095a240ec29c6eed10a4263b240622571504660eacc0b412bdd045c8bdcc1573da19010b93aec2244adad08932c39c12ac901708c3bbea40a6f68cb0a27d4f1416ce175f005ce273400a37f3b0429271fc2226a41b0931be17429ec69ab0a3a10aec2341c21f02891d83428297a8b0138746ac00e65ecd02cf164b41d7f677d051a265d42373cc71099c96f9c13a57c810065d69e4225cc5070881300d4013d712d022f5a8441946db71012d72f8c04ea64c10413e466c0962fa450ad2b5acc2764b81504e8efa5c1b64c4f7076e3dfa4200ab28301744b1fc192b26d7041e36f8420299613022b3a0841e00cd1f0a941762c0235d7230271200fc20cf7d69047bb67b411992999015be8a0c292885d703341c39c171f6fc705b5b4b14271d4d7508cea1554132d943b03afd84fc14f1ca9f0a0daa28c0c30bbeb00353af140869368b029fb8f7c28f66399090dfcc9c02a0cd4d0a4a0bdac23b00a1f06bdd1aa41104ff7307275cc342514b67308f901a2c17cd7d430071dc2b42b4180bb07d8f49a4069479530a8de5f2c2adc489b05c4d76a426b4ae1d04ee8e4cc09e30b0b06e35901c0ba7ec810a5c08d740df43e9503dc9a6040c20f95702612c55c06a6ba7b07bc6c464234d0d1b0a3ad0ccc130241ad0374d9bd427cb599705cb572b40475572f07f2ec3e40707854909bb4f73408b3c9ef089b5890c06b1bac90090d47e42630eb9f06f9c06741a52a09d048fc031c1d26e8b70002f761418f59d4d077f9723c0acb6d91000fac7dc2858ca530a2c140dc10a893d9039764d4422f1760f00283152405c5475d03d117c3c083fc0d30211b6bbc0fb6aad501fdc2fc4251138e3062df65ac07ea2ad90abe2a5cc08e9931d078d93454164dc31b07e5546ec27e665ad066d0bed42391fe7108857854c185e7b4501e63f15c02c1e9ef06f43e0841f4b7873013c5200c0900e2e5001096d84269df1cf0693c942c208882170527a66a42992e4790178fb3a41cbc2ba101d795f7412d0bd6d02d29661c05e1827502968e10414eaa8f302198450c00cbe8b5088d1a38426161211033891ed4047dcfa9066f7347407db793d09b1d090c2389df710841d144c09f1b3a30627a096c2334edd3045126adc28aa97c10a6ad22241ff9e2390a64377dc07d5944307ffc63ec0483758505640ec640df75a0309ec3eb141312f42503879f85c038e8ea10330afeb40cdfdb0d0331f94cc267d6a5109cca5dfc06901e2109ca1bc7c2865a29d03ab395a40113e59907d2e4b5411de4d0701c323fdc0627b965040188b541383c0c109eb6abcc14a0c6dd05da5305414261b2102a1202a417792a9b0a569e7840500bf370443c225c13557b0f00e18a114248d0bab004cbb42408fbe1cb0845ff7fc0100e59706d11996c181f116d004da705c1f28f05b0795e3d9c28adc0f900ab6d3b40d173d0504ee8b68c024fcb9b05213b51c1a03edbd0837a6f5c1a463fa30422952bc1ae5935500d432ee410df643d05dce805408d6f6e3005a8867c1deeba7708495865c04c3fa6f000ae254c207dbc0905847e6c40a9742f5030cae0341b45ab7308dfc0bdc2aa1f1f103306221402dd70c70a47e1b9424c5c70b05c748cb4189e57ad0a4e14d5c054bdef702073e9d41a701ad1041f2bb4c1a9e437f021b0ba741404210f0552fe74c2692776500fcca324151c921900f405dcc1f4661d303994e68c2091995906f8e001c01e261af0484bc4a41b0c818f0618bd2dc1822f6070a018403c26113d5709bcb90541148fc0702eac08bc1a9d4b09081eb5d8c1c1b3dc1032c906540cba66930328694e40c0dc6c1060a1f84406a9e20105a815cb41837d7a502f3499f4279dafa101cad1a4c23a96bf107e320354242c00d1069a4f43c180ad345072bdf5441220ef15059b00bfc0dd1f12d0940c9f2c0ec905f107aed04ec2a4e37af03bafb4dc1b01995d0777e8ef403c5f7750a8cc297416d10e6f02232959c031e8425070d08d140f45c38d097ffa5842a3d7a95077dc302c0b25930d0414dcd7412b6847305f1c6eec15d732c1022e5a04420709a35004bfc7cc02c53b7f033887b2400d229c9036fb33a41bde7d0d06365075c023344bd04d2750841a10a4b909dfed14c1e1a4069085e8831c05898de70333cbbfc063b9f53045cbe5bc04461285082618a14078284430a0d3b7640db45dc3003d4e6fc29364557060d23c3c0a6f09490020863ec0d75c551091ea8b841a3d5603003564f0c203e5fd5093b302740322624d0598bae84107f9c1f09d8873dc225ddea7059f95fbc1a2650e1067ec75cc190ee0ab0394deadc1556b03b0946d5ccc1051665f08086936422a0f95905afe047414acab4707ad1bd3c1632e5b50297ba3ac01e449d90685a71ac2410f7a30421c49b40af03cb905ec7ab1c255d860906f47eadc0be20ef7022d6dadc0bd6b1ff076dd7184208ec7f30168248cc1cd34895092c419ec1af2aac5059edbebc0da7370f053d3f89413ac21d30672dcb841c4f897b0114b30ac0be195210a46fdebc13d5a35d01d15044c1f17b1f9005df35e40417febb00d32615c1118520b05eb2660c18dcfe5b0234a373c10b83515 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_15 : Segment 188743904 333949581 201326816 341966453 :=
  cert 768 16384 0x55faabc0a36bae506fd96d442c210b9500df1f7ac0aa82c5f040e1d7dc11bd33d900fca4184159a5d4900a9b0d942228d87b0774bd27c07ce1c8b0310364d4231a3b6b05e26aebc2f1b469706c585afc24d384a9082d7b8ec03ef536702dee844410ec490b0b46175040f13815f037d1901428ac954f035cc0cc42a5f4f8701d0355840fea46810a79bfba40cf77d1b02521a48410c2f40304983a9042b26dacf079f2f17404d50dbf045f4ca1c2e408c970870481a42dbaa543077c6551c10acf411070dae40c22b38b9301bf38d140fc92d450a32293d4054e625d0a5c8e0e42834094b08328c2f423ce13d50a9c0b89c1d4d4b3701784becc05e793e908f1c8d5c0f3f6e2101efb21ac1a440a8106155b3041bb7efaf039b9a95c1dcf5e47056ba5754201b783f00d81ae3c0ea0d3510b085986c13261483020526284129878a10992e95a41cae3f6f04f988f54046b6eb10b7e3ff7418edabeb01368ffdc08344a4f06d8ca11418596da5096b7b05c0e44718907a4d54bc05d31d550037997f419d150ff09edcf22c2c874eb10742c7a942d06a01300350bd541989efe9043651aa412cfcfd7072fbc9842666a7750653a40740a149d0904d967df4084784b302786fa5c0427548b00f7b061c20b74aad05283d29401836fb903b6628242b631177040a987dc2ee6f96d0b3c474a40b645e470083b6a6c072bcf5703410ac8c108a23d50a024022c1740db5704327495c2be2c30f07565495425de086f001cc4dd426bc447504aa4ba9406c409ab02e4c3154167bba9305da168dc0ba6c96f0289ab2cc1ad68ccb0996fc7a40603305309ed184440ae7282d003b5b0ec2e3f9e0906bef650c1b4def77009c45c0c01cd311b00b0bdf9c0b2f485103a9a10f408cbe62d05b9eb8241bb428ff03a11738c04face2501aeab24424ee2ceb03ffe2744143d9e410b63135d40da8449702c1cacfc20302595029a72a2c2344e6ef02cf3d9942b8084a50807f0c64165196a309006e094259658a504328ad042ec35afb06c1a4e9c24b50a3909015fab41fcf0b9b07d58580420915bed0b4f2f22c1a68e4f30653fb04c1d79b9cd05967664424ed465904deb564c24b8629d0348a11bc207270af04f70625c164acf2900ce6962409a608350b34230ac2bb3732904333868c06a15fb909dab6bc408ce82dd0a98c657425b5426f0a063fc841f5d05a502744d944092a78e30a1ec254c2c6b52250570f5a6c18e178d500011919c2601bbbf04d5f7e1423aa397b0a8b4f2042511a21b07f11b1ac03fcae6b062b0754c200498a507ffd92ec075f32fd0304243d41f6cff57012782c040753ca0907872dd8c14e6d81100c0fe24c0955072303cebdee42643fbf30252ab8b4257d75d30117826a4093029ad038a695342c12610d04ac721ac054fed09019be4bc41b1dc68509ee9d184222f413f0541dfca402a4c61708d61484c2b45d72109cef3b1408c76e4b02bd72e1c0822226d00c043c54150d9be107057c7b41038ed5505071ea1c146615710387df7e4186625dd06c6bf51c2d4658290702a663c027d804f0231064fc2ca6f69b05901536c1f64191904fdeb7740a76c0050479343d40628e2b90427d9a240d5f0f9505c2f8cb41525e377099fa9c7c2a65d3d9029aca61c0a1e5d6701b774fc417d0ec5702d636e7c2c2a19790a3534bbc088ebabf081d313dc07eca35305f58f4840091fb89050f002f41ebecd730900963dc1f34a1db0091bfae40bafc21f08f8731b4136743fd0598f363c102c9e93009cdec1c020f411902a94c76c1e94401900e83040c0463879304ad451042e6ce3050145b0fdc0fbba1df0565193342783b9d305e5943dc166f549b0b4bf348c0ebd817d0719c78241f84dc1902aa28aec0a533f77094f52e54062bee3105d701eb40e1606a90745c517424a4b405039dd147c13d8c8190169101ec0c8ad6b70481b251c08f82a1502dd0edac1e62ab590a60ca9cc050c9a4f036cf65bc2e1e22610645ff72c260f046b04c5e893412eec91708320117c227f29370a2becd8c0e5794d104789c4f410b3b93d09e63728c1e1de9c7000d1549c1558f8170b69b57ac1e20222f0a0392c4c0a2b3e6707868a3fc15db11d700381e17c2aa4a5670035486c41e7f02df042f5520418950b310553ce7d401624c21076441fb42855bf5f07131a4dc0697b743032d905d40c5a66130a0a1e6e417c3a437063e9a384204b902304c62894c21daf25108543453c0ad3468b0056198140c8e284d048eaf9fc2ccbb1f30a24d9c54253be44503aaf06c423c31f8d00df1b5ec23cd83a90a3746abc0193b6b303785b5ec0dd332db0111530f41fe907e3015e8c7bc03f5d92b06ae60bb406cad8d5007c6965c0d473db5089ad99bc0b76f40f06596437c118b098708470fcfc1b1e504707a6508140996dc130378dda34271603f509b420f84020596a907bfcb3dc0748057706d6b02a40b7601cf06345e2a410c36edd052c8dffc2bbd23cf053ca1b842c523fc7093e1b9c40ee94e290a84af03c071f39050939bf5142bff10a3087e1abc42652226f03b21bffc04c39dc90059972fc1d493acd00e1f9ebc19a6ad9106d4e3844211e1a7b01131640c255c58fb0353bedfc2101bcdb019bf0c940a3df271014236bfc295b66b9074451bf42c43747705eb647442d2489550b455ac14224cfe350331eb15c0daaa967058f81d740777c14b072797bcc08933f370294ae7a41106f8130a9295ea406707b7b05867fcac26fde3fd04ee82bd40d1778050a35c7cdc26c98f550a2c1be9c1692c43b042ab4d9c0ddee3270471e189c2a69cb1508804c2e40485ca3d03693b0741c1a52db00093037427e85a67072322d9407c22d4700d65beec0b4081bb04bf427bc1946248d0b3c357f429c44ab90509bb734116c73c30a9ed5d842797903902e2cd8cc27fb0d0500f9a94cc17754aaf099ce854419b45b7b088ec590c09b195e50b413f7e41160ea4f083bba3c41ae8192300eb6f57c1188795900418af540042e12d00b02b9bc173716230725e6aac14ad87e905b68e79c026e4369068e2c92c058ef5ab017d851e421cd7e27020bd226c2bad3065024ec696c2b952fa9091889674250f246308fe29c9c25bdc5b50623983ac2b1f92c703f12dcac0d01e0d50b2f189dc28071f510135e5c3412286bd301591babc1333d72d0977134440122a61104397e49c1ddb4cf50b43fd2cc027687b308c2db814112f22bd068998c7427ac98b10afb205cc1110bb310501a3e141c039ac509c265fd41405dd6b0a7e8fdac292df01f02b06fa8c286120a70924ed8fc28ba28390370f46740d3a031b005c490941740658b00d0ca184191f37710189ac8040caab12b04462bc7c1534b0a90077678d416bac94b0a2311edc0b0f8bbf03a2ce57420c014e506094a0a41e90dfb1051bb677c2683f0150306023fc2164fa2f027319e5413bcc39f0707eb70c118cabf70a1ecdcc40ed943cd01dd201dc16a6d4090210415bc26d7666b0a1dbdd6c0ef1d4330a22ba664058ead510aec2e3741549e4d70110713e420c0cad1015d207a4262e3c950910ae89421c8280d010d3ef4c227dc4a70630b79bc12f7a6e3090e643bc21a04b9d07d153dbc1b28f17f06a5cf58c0754cbbf05f4d90240a6cac21065cb0ab415be5e6f0802f71bc25ab769f054bbd044072962c5069a03a240e5a7a9b09d24abc40fa65f890a801f31411dbbb4b021a34cf42cfec68108afe4434219e03950245606fc1726ca4f00d15fe8c0e168c87093b6e24c18a039db034824e74175b050f00bcb93b42024b2070a740c7dc1f6e08c7086a7f1dc044687b1090538c1c15a365d9082a2d99412f83e2900fc521e41104848d08e1622dc069d0c370937a382c1fbbbb9d07c008bdc1d146e8b02ffc18241871f10b071cc92a4271deead02e2055cc13df1f130a02258cc140c4faf0704b649c0db2271d0928197742336cbb70296dc4242d526bc902ec5700c11a417750332a3a7c13aef5e1043d63cac0c2b710f05b16e89418a116e701a23b0840320907b007cbcd7c1f309c7f00422e2c41ffb08290627dccd41acfe6df09a51c5341cca18bd08d0955f4228be8c7082d755a408e2410107092006c234a4a1b034f1193c1e92244d01cfe6ba423dccbf30141b679c15abaf3b06a684efc04da7fd905dd4e4242077560b059c15c642727fef70a707b75c1131f30d08e51aa840d304ac3039e2a7141d86c3650abc0cd440ba8ecb9030270ebc045d7d070903c36fc276a6da708527e424200f8d870a71c786c16376ed109945f85c00308569080d63cc40944d3d1073fb44fc01467f8f08cb4d80416ef4b6b05de24054237e2faf08cfeca4c2b336627002d9aa5427b34fb70746169542923761f049ed5974144029db09906b32c0355c89d0429381041ab2d4cf023b090942cf0b9a107e6f7c6c07fa9a8103e685cbc0c8eca21058e74c1c09759431051062e6406e169f1043780c641f22f6ed0685b9e4c04a480b102cf65f0c2918b98d0243c9194186e48910a5222ca42669f8cd00af82c2c13e7aa8d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_16 : Segment 201326816 341966453 213909728 266297895 :=
  cert 768 16384 0x143510ac3104156b008c43134181ca82908669b0e404d107570529a24fc17d1a5ef09133f5a40985e1e903e37466c214304b10afaac3842fb59d3d0a193a69c0eebc60d0c02729e402740cf3022de73ec1910fe3106588739c2bd9a76b0853167642e317cdd0aa325e842a5e35fb05aba579c2136ed5709104bdec096a912b08396f88430346ea905acf2464223abf5500459e134064041c502c9d01c40074a84f02e28a43410feeb2d0bb64edcc02ca2b0301ed2418c259a34cd067c10c240987f291035c2d04c0e1bcdcd00bc8031c1af3874d0630fd51431e56acf065c5684c08112773022eacdb423bba0ed06964eda424720e8305953f0442d819bf70b5e6f2241bf827810adcb4dd40939e057060227fe417d96d9f0453edb1c095e5ef107a4cd2342ce4797702d5d6e540e6b24f709ebb4c0405aa92650b2faa51405732b3f0305a150c06eb1af709eaa73d402b0ca2f0c1cc609c31102915066e17d5c2294235701752e4f418ed4eb90891ca79c25cf61f5003e204ac05210c870569801fc14356d0905fb1861c08ce5c8f07f09a8ec0eddab1908415ebe417b25457020b32e8c19f97a07007b7798c065285c503f3a2bd42e98d8ab09f67197c0fcdc67303ca59b6c2993be8106916c57412df011f009d83e0c0e45a56505a0dae142d9759190798d08ac2f72961b05bcd1b8c19e6f8d10a3b5271c22c8e6c9046193e2c26ff5ec30941657441e7d0e8500f13205c05cb7ea3065b5380c0cc5c05f023c0123c03308ceb0255016b41204cf7708ee1dc4c1d29b9470a77a968c267c8eb70aa4ba7ec09bbf6b304700aea41ff0af11049e11aec2d55b5db003a79ddc04d18c130b4b0cf9c229ae3130c51c5acc31328adf097a0eae42671670b0a50053d4127d76b90be01110411782f6b0c83ed5841526c40f05aeefa9c302a0499058532f440034c0e709af96f9402bb82150779e21240c82fc490b64331f41edaeb7b08f50ce2404bcd1b10b08eb11c097bf27301de89ffc24d2cdbd0a687a23428326a9d038fa6984319f8f110aef9e19c0fb9110d029a0cd1c2a16f43301ef2243c1fc7084b09ff91474270fdf9101a7cb02c311602b70514175bc2246bbc30aaef62e42f07f8130c108c35c11e3dbc90619491441246b1cb04b8f291c1f8604bb039e58eb41c2706e103ec8d2f412083583046f6232c303e49b9099ce8cdc12f9116701ec36c3c0bd77a870b0ee092417d9164306d5244d4307ff6e1038e9432c15fda5c302ae5d77c1babaeed09147507c24a4ebc10a4f60c8c0e1eb543053bc870411551ea102790d0742c95205506058602c23314ce50426558c42d2498210b43bb0cc0b0de509055d9c504225e1b5303b1a0ec42445820d06e2ec24c1b0b2797098ee810c2f17b0f30461b275429c6bc890992a88f408580115031b180ec0e1dc0fb06118f07c3113de0306314ec7c205093d907571e54419edd697058c79bd42af319650a0fb040c0042153900764d4041b0bd2030a04d5b0c09a16b7f0791ee5cc2be2545d08753948426b81ac105a5993a4004b42b100d3501d40e9631d300b231a3c2798289b09e79334423226a3303ba2cf4418cb850f0be96875c1c66e9b105b49b9fc24ee11470297aae7416ec3efb0536b785c27483fcf0b73fb3fc2e9e1e3109ecc5c1c22f376b10128eba9415a9b3870b30e77ec16ecb42505233ee64265882670872466840d3a892700d3907ec09f64d4107abd42e40321f62f039200d44263c443701ae64a2c12b44a9f0c6932dcc152aa0dd0175e922c001dd4d108c4a25d41ada5745021c70b2c090e85b909306ee8c016cbe35001be4c2c25f5517b02ab76a3c1bb2728306c52480c0b9d41b702e6affb4242606130971e15e4031e64ad0bf85b06c04e1d7a70845dfdec28edb113051de4fec025af0970c4e48a441fab9fdd05510e77410493c3309228570c2ad767fb064fd79fc2b8c20a30b70a6f342f63b1410250b8ad41bce341f08614b6a413822cff03e3135fc0ff82a7b06144511c0abc2a990b3746094169c3f37059caf71c23f1c8af08d0ed2f412cb2cc105e51f6e40cbc4ea1069a84f341f7176d907c19f90c1f7dde9f008bdc8bc1f8080c3014a9084c1ac7166f03d31b00c27eddc950aae45d6c31730d1f0bea03d040bfb9703043171d1c1cc4bb5305838cab41518175500eedc4542de28b0900fc9039407f99957084000bf40d9841f5042938cec1c29121506f095e9c1ba40de70935b127c130fe0e90b224ad343077803102472b6ac1887e1eb05d7126ec15f0e49b0540a921413f4ca3f0c50d35bc2aadb3a7035c9425c24fa4e7308bd296dc02fe0fa3033b69cfc1bcd0cad031b4a70c0821d119049a306b426fbdfa10b713b92c037da9a3071ee3eec23a0058f00e1d4d9421f64eaf03bd01c9417787d0d03d1b369c0ef4e331029a428d42456000301860258c192157c90a5403cc402635bd5084c402bc0ed9b6930009b5e9c1598c2e3032fd6fac10d3237b06eec5c6c031ba38d026c77f8c3150ef29078bbd754142d9a110294c24140177d61f0c0558d2405263c5b082f46a342518ec4d08c0f461c2ccf1be500d580f64097712230af6c5c8411cf272b0867d47b40b88aeed0547c575c1687c3a50a1b9d9042351f2850a8032eac008d4c8907aaa82141713d21904e5da01c04f3733f05d56997c2105c20f06b865b6c1057a4f902fa102c4116e08830a12f9ffc028a5e270216d2e9406b7dad3088cc4f04208557b5002ad9c440110963f072614c1c29fc5c8d05b25f1141e74145d053236a141092e5e304d81b6f40a3ff61908c86688c0e5e3b310a9cd71ac20c2ac7300602cb7c0a7a613506fd3bcdc08dd9759030b338242f2387010a087127c30489fbb06664e39c0852f9e905dd8a67415a85c89092c4b9c4092fa36b0a825576422a8d057022e687cc011c860b017bc6c64228e325704f2a8a1c2be89d570a652378410c907f101be7a0341ecfe24d06c2b5e34057d393d015c4d1cc27ecb0df05dc2247c18f06d290a8443e842c3b84530576499242a2fc5cb02e233d640bb00141077b4738c07c6ed810b9ac954c09b0b33903180509c1f95883305c2fdb741460b98f09cc6243c1277f69b001629fb415d1e08f02402abdc048f11fd06e72729417f02bad04f953f940cef627308d63f9b4308682d700779106c063191f50b3b6b154164bfe99015a879240de3c4150bd2fcf24259add0308ec6e55c046094db053fc7b0c244aa1e904faf2c140c7f8c350b3f425c40bc3ca3b033c07bcc1ba0434b01c3e1ab41931a6dd01870350c0120122701f67a1241c8c94ef06f8bd27c0b50c333024d3539c00bc8a2500edaaab429ad95250afa5e66c0fc3717b07f63b59408e3130d071beaa242e7ac0e70aa9d411415dc342d0a54c34dc27d7b765020fdc2ec1e2a067106881561c2ead2aff035673ffc12454ba9029ccb1d4146686ff02da75d9c187a432d031a8ba2421f82f030a168dd6c04d332390241622ec03b0ea49079a8031407a6c347069b70f841a0e4f130301a37e41d34ec3d0c041539c0c82da4900cb627442a2c7a73092806794065276db0a41bf5a4041840e3000bd9e940f5fc23f0c0a47d3c14843beb046119d841ff227a3070e054b408549f5b09af9168c092eb96f0068ce7a41d88f039070ee7254121b19410743f5e642439bbef0b35b47b41e16f3fd04801853419cb9d2d07f23a90c10acab1100ab0360c1f464cf708e9f27942810f85b024697e740081ed1904604f42c1a995413093351ec4090e348d043b7dc841ddd6265050bddd64156e3bad0224662f421908c6b0ac6735ac0df4297b01d9992ac09b464bb0146402fc2cee92e7045a1179c1a6e713707a7ef8842dc8860902bb0f26c0f24c029016a83aa41243f603050b9ee9c10e3ebbf0a594db0401e5e3fd02ec52e0408650c9b091f8bcac1e3afb79072dc531c2678fb730add537141da25a770339f00fc23051da10b9cccc6c271c2727059ceabdc20756e970aab4abbc234a8d3f0433be364124fbff90a842866c08afb711063da9a7c013179670b834792c0c826d6902edb017c13133f3d0b40ed2942e21df430325102ec2d4e9e7f0994c794409cfe8bf0390c65b4021452a90551cc0cc1d9d651101799f61c21c7cfbb0aa4788940b19a5fb00e7af46c10a37e7b031f9f0a409a191ad0615a54ac1ebe7d75072f7a8a4045bd0f10b32137ec1e8a93b105eabcabc045311e7014b5c1cc2764e88507e8cdbdc02ac8439093b5d8f401cc1eb9069611a241b802de7042e0160c2ecb9c6505e98536c2dd7ee7506a3168740195e36f0290cfc9c191b54a704895b6941079b9a308bec55a40bb5691706d7162a4107a670701692f38c17b4efd50224edd6405c1b623088c91fb41d9a2e6101a325124247843ff0a63e915415ac435302262739c0b6d3d53061612ea40da66a13038eff0242109b6c303ae4ec1c11062c4d0ad47276409ef13ab0206fee4c1f63b5c50af13235c0bff22ed09b25acbc27fdb83702304116c1f6d5adf022cde3cc2769db050369b06141461fe75 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_17 : Segment 213909728 266297895 226492640 526924865 :=
  cert 768 16384 0x21459b5c2d180025045dc05b432824aa70b08122e41f4fc4ad018ebbbdc328c1d490671beec422aa19f50c837873c1cfb3b170c95ae12435a9973b09de6789c229f683700332abcc0ea1cc970321fea3c20fcf6d303ba70dc40f7f89c5001bd3dcc13a78f650ae93f5840e7ab73103133ae9c05aec2ab027f842ac08e484910b565fac41a5273eb0cd216d942e1be69506264cdc407e327030468b1e0c1d023b4300d6c0f5c317909bb064f662340e749e2102dcf9bdc0a28a8eb0879d6efc210afebf0245a50ec0ff5284d0700a68f41c5b285b06bb2b8cc010274cd08b233f141b16520f0764763ac1d206f6506ffd803c08d8a2d3062699e7429b2b52905b643c5428dcb19305c32ab942edfe62d0c6272014034c1e8505d894a4c1fb11caf0ca9ba48c221f0fc9067c912ac01884cd701275b74c075fbbc30a42acdf41e2bcc2f02ef68b0c29c58f19045baae9415ec65f509539b384335a657f0bd1d10ec325a8ad30005162bc020052a9055bfc8ec230ef5290a62fa89c01fb4b9d087ff82ac0d9126d70b793659c2134922707928654c2f2402e3064c172b41ee34e8904f5a685c0c6415e501787e74c2df3ac6d0927b129c29e7c51105a5811ec0c05e29307c8e6234261583970d00fc7f4316496c700ff09714153d762f06d3639440e204ac307cc84e7c06f28ddf039ea7a7422a91b41087124aac3105353d08327937c198d4a450c16ef4dc2dadbf3b09de263041936e7b301ea6bff42be5977509095918c0c7c603d033e199f426b0177506c357c1c1670d07f08e9ceb6c2ed721f505b5d74e431003f9f0124995040b9b6ebb05c8fc74c0c6963ab0ce3298c409d14fef01d2a628424f3b4510c925c36c34012b5b0a967b1ec08d4eb470c4610c5c28b1dfbd0391a30941fc43a5905c3c32543201b05507fd3e81c09f871eb0767fe73c249ff91b08672678c1288116f0c1a56e9c33693d2f0bd3f2a840f272c450c3eef4cc19ef8a35063b0189c2202cf5f0acbde82c0fa5e34903136ed4c05013f570003f2a0c17e15f0b089f5c03c0c1fdcc706cb20a8c3416143b07ba7b7fc131a9c97039ba554c28d6d0af00a0d6cdc32c4c9eb03d96822401dd74fd09e53cfac1bac319d02b5d10d4168e33b101c4b59fc2ef7a781054e1361c00ad08cb08a2019442180f1f509ceb9e042d5bdcd9023c0b4e413b49e710c07fcb2c0dabd62d09474b8fc14ed53e709083f8841c61b9330a58d5bcc05aaf2dd003ff96bc016e61e3057f160940802298900a30814c27c68b5103105c6ec13acb931009d2cea42290b98b0600b9d6c11c9b37f066ad1b8c3112ee2b06fb2a11409e82b6b00b5f8adc162a726d0a45d074419d6d8ef06c1804ac129c36fd09e539aac1f4f9d9f04c8081b4333e0953098c96a0c1c988a1502d521edc0b19086d02bc6078c2414d317068df6694335552170160ee6241897b9110ad199024304f6f0706af3ab742cc3f0ad085a562d4034b4e770bb22fa6431f0aa7b0358b82ac1e0f610f0c7331b9c04063d9d0b48559ac3275b053067b8de7c29d814750c14e3c3c1a77edbf00ca1143c268a8d4b0ce32aeac1102754d003558adc33dfdab103dbc9a9434e67319078bb071c25448abd00cd9ec14067d569d07821d4341dbf087f049742f8c2685d1d50660b44f4171f0d2707e1c60fc201fb5150049066540c5c6fd1093790fe418432e910c4c5866c2601c28503c60d6f414dd4bb701d802aa40e14ff4d04673b7ec229f12db09cfa5cac00bbbd590186532ec2cc967050cb0d8d5416f5bb3500cb212c40de0a92100c0d805c0c19ff93099573f942b4a0d630c017165c29bf8f170d3175c4406c1774b078d143543056aa2700e674dc4144342cf0284298ec1519bb9103ad52b7c18eae53b010bc8c1c1004f97509cdde06c0ab9299b0937abb542222c19d07a26d2642003aa3d0225af8240f5e6db1047fdb8041c42b7c907e6f6e8c183c1b010307838e414551c7d09ff514f42e8b5efd0ae4d18ac0365ff0b059b740dc2ebb2ef507daa94040aecb185033c3e27416f2f757009beb47c1cc61a3d030fdaf042c377203072af1e6c2c5da2090a81382642e84a48906338125407c2899d034806a2c18ed448f058ab701428e68789057d832fc26cbcca3040669c840136e7750ae0dedbc104d369b08a1b882c0f4a79a70385908ac2d7c11b70d07c291c09750035076cec68c16a85cb5001e2b2fc2b1f5245020e969d42598b24f03e0d5ce42de2988101ffcf10c229574010ce1557b4162b6c370271627bc0bafc90d02c5c03742fd60479079d074241130ffdf027f0e19407509d0b08f9a18941a4f9c1f001b6d36c2a6a00290bad85e4415c47b5d0c3df79f404a99d0f02fae879c0280089900d4de1dc1caa9cc70a664808c1fd22afb0703db70c269c7fc50acd11d0c14eddea705cd443fc05ba6dc30287384042a824a1d06e42f3e408f77f3d0c633f05c30eb24670cbbb932c0ff89d4b087e5fe242e30e56b0aab3d40405443d1105975db741c74989b02aeed65c19c6c6210a4e45d6c1cb50deb02952e5f4315b3aa7028dca82c2d0080d1028de629c1a02ff430a67a3bc41bf241df0aace984c05eda0f90430a9f04323bbb9301232788c19c47e1d060f8262c0895c4fb00c0821cc1029bdf909308c7ec2ea5a07d0858cabf408fc89190b8bcdadc11c9541904bfe21cc23296e7b05eb572fc0ea43f8508787812410e76f4d086720e941de5a0970398854a416d3bfa3008c6d50426d3d60d0272555542412938f030540ea4090f244307a22465c13cc2fa503de1bc6431120c8f02515fae401084a2502e14dbec0b8967670afa5863c1bbd47d70968e78f41d9c67d700eedf53c0ff4e16b079f6e1dc0432575d06332760c132285630c14eaa940d38c4b70aae1d92c292f985b0308b758c26b558eb04eb48b84044a06d50b672d37c332597f3096b220442dc8bed505ea74d3c219c42850c9f76e1c170bf8a702e7899f425bb8ae507da0f7cc28f84aad046996b0c2478f3ad07b2ad27416b8cc35020e8213c2ea497a10c3f9b74c1e219eb3033f38fac0d2e3d9306ebed3dc0f6897d304361ad1c220088e503a1a2ebc02ef10e702a3bfacc22dfea450cbe85d44093d6d33050f636b41b1b8a69080266bac0009fa790014d2f9c0d95b0ff03fda400426a064050227ec67c0ca71b9f083ca9dec01233e5b08716137c2dc02093026d0a884125a3dc50487cc9f4120be98b04b65331c06246ea504c8bd6141381d61504a61275415941c9f0a0f434040dfb23ef0b68e4db425d66d0b00058b20c081d4cbb0616ce96c2f03598507143e614186c379502e4c2e142ac5e191013b60ca41e41ede705edfe5f4075289b109f625634277058c30ccfc87b42550e36b096d525843359ca3704435d3040ffaf099005a0449c1ae59df503103967c24dd532d0cb3f16941f2d4dcd07242f15c048624bf00a006a44106ca9b506f5790d407ee6d790c3faf394002420d70c49d268c1e5e22a9035a8995403519a290053f81cc1dcf232704d516b2c2b63c44500471f154002894f9092a7bb0405a1d44300fb3dd0405d85a1b04be1825c1bb31ccb073e9bacc1e4521710461039942161bf3701cc36cfc2252531107c1349f40068140f0bb63ae942b99f93d07c475c3c22feac8501404af44175d2a3708afbfe341530aceb050e9e38409cc6b0f0747611e402de40430095872dc1c106ac1093a1a11c0002f6f705cb5c634043d159d0764caa64248e31070467c814c1304dfb104bbba15c18174c970517fc48c3274b53709bf75c8c0baedc21004ed7d8c26dc36f3002bc2e9c225c69fd0740363040a8b15f50871e0e14279693a506dc8726c17557e1b078266dec0dadce8d0477d1ac40c83c919070ccab4c12b71aeb082e2666c14650fc504bf1af34006054f703b64ebec1b93d34701cd7fd3c31b84c0501f10f51c035bdbdf076015dfc20634163076edca2404a1239f0659666540d34de090c2b1a0dc198ca443016696abc2c3e590302453ac441e4a377d00524f0dc18d8a78f073c2b0ac043c60910396dae74322bb2650509f7234020088bd0b15a76b414ad881d0cc5ace242f689f45001978a1c2d3a5d130c0f4bd3420deda29010f0035c100c5e7500e2392d4236268050cc2fcf24216421d109de3313c2a4b931101812ca942b1993db04877e26429950731085955cfc24498a010b15f851c2cf5906f0618df5841d7aa74905c6d5ab429df4dc107ee64914067105d10881bbabc0407afd503ca2e1cc2f288bf70c2b3cfc409d4077d05693e37c110a240302bb0fd8c06ec32b903ced06cc16089ac7004282ba410f9e959041624f542a5ff59b0675f4cbc0db0922b00f202004226ae2bf0c5665774303ac20b0204b39342277d6910c186616430fbc2cb0adcb75dc1596d9d50aba9b7c41bdb2f9101957a4940be26a4b05ffe99041adc32e5051c8113c1a3515570573049442b80f5bd096fc6314227f65b703a2e5bac21769d3f07250905428114df90ca73cc841e4377bb0268bb5a407eac33502f1e8bac0fdf6227 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_18 : Segment 226492640 526924865 239075552 418593267 :=
  cert 768 16384 0xafe23f54055ad3490bb701a94094cc1230c78f1e5c2a96372501498f574118fa81b0a5d0e874181b6d41097150f14018ef40308ab39a5433bb9bdf0a01da8bc280f4bf50c392534407fee8010d527d05c1ba700e50d707c97402f5ccb70899efb94292a678d0d171147c28f532830971bbd5c2255c5530b2e1f7fc281889a3059bbbdbc28a1464b03084682403cb1989083b33c5c22470a4907b1af6ac312c0f570915e87e40e36f24f0db0ac18c3848d83d0b44d4b242f2f91910c529581c000d2be10cf2b836c1311758d0c777baec1c758fbb0ab9fee6430b610f5030e44814329a2e1308cb6a91415d1b91f09a5d1594226c41d50da8d1df412cc5a65095a4d3941c584f4300365eecc13151db1095b303fc09339e9700e46c5bc32ab47190b620372427c883550c4a8c774236348c508599f25c14be7d8f0d8ce47c42b894c5f07e23c6bc321419410acf74bec37abe0f50ca91fa2425543e6b0babfb35c14f004f307315960c2a57f307096d66f6c1c8d35df06e4326a40e899ae900249921c1ccfc06700badd244012fe40502247f2243678ee3506e597e642196f93304a45abfc067767670a1f072f414addea70deed087c3141aa750b87801640bad0e1f0409161c42064f4ed0997068b412439b17041b9fab429b512090c3574e541d27f67b05109889c2cd3bd6901fdf1b4404438fdd00bb2b50c2eabb16502e965c5c10f43d9d03e13e03428fd11f104823ed8c244d4f4309da69dec2198375d0cbd2dbc43804dcad09ababa1c1356be6904549a09c30d16b23023483a4c0b3abdef0200b75ec03d01731047c234741b1fd7450082acb9435b6735503bc0616c27817ba70e090cba414e48b330da165cf42838c42b052ca0b0c0b1dfbb309ac9d8c404392a570b6db1f343461162f00a8fdc3c014191250b443f50c1fe294ab080983b4c20d4721d0abd31fac175b32d9061b0577405c354270ac34ab140f37309503c5408ec2aec4ed90264252d41b8c12f901ecfa31c2fd7249902c71fd7428c57d510083af4e40494f57b05e4ac0742c3a42b70c65a92bc0fd2178509ffb7d8c1af1e5550097d27d4343c011104fbb6b2c172d1cbd0c6ab4f04269cd0bf010b062d41a0a9c9b011b570842d70fbf30777598dc25e0577307ea197442e57d02b0b101cc9421c60307041b1da8c0c463e1702024e15404419e8306cb92a1c090c1c83036cc8b0405a6ff250309fa1a421082be10cd79b98c358a7b7906626a75c0d5e011b032d16bbc229425210659f4eec17332c270a7a174541e6b2dd302ff8586c3488104f00f0ae774212fb4d30396da7ac2188ec810d9bbda7c2f6c08d1050cf59ac1d22102d039eb2a7c05b97da10c8f68b9c1ae0ee9107558ea843034031d0d0c9f5bc2b57496508dae73741a1a1ae7067173dfc0615bb17003b80b1c165e3e850dcd1b46c1b2dff0d0b7f273941276c21700e699a34147b871101ed8116c24eb2ef3020989514174e345b04a3778bc291d54cf04fcdcd0c2de294b90b8957c5c212e469b0deeb65d40bbe931b08a27e8fc0de5420f0339d81fc2c8a42d90baac464c221fbab501538f12425d6139b0107d2e9c28a6f8eb02a4014341440e6610b4b27a5c3220358501f4c5394072e082107c4d4c6c19e6bae904170e2e4345c96b50150f2c5c0692f03901cd1950416302667095dab1ac19a49e89010aeb7e43428125901094a0dc1aaa6f090af4136040364b29704371d6840e9ffdc1049d1f7140446218508c9dade4283cd3cd0a9c1c1b41e881deb09dd8b2cc194fdeb50a731bf6c0ec1410f0bcb83814038d4e51083f8c1ec29c9a54b03819a7fc2267b44f055f9bb541b2d80e5096cab25418a2318d03295755c3400c08f034fff5b40aa1eecb08ae6a8c430eb189b0245590a41349183308510704c13e06ec90a9a971ec1e5d072b08f7b29a40d6c766b0dd596e141f5e1339053187304080c8ae903e21a1540a3b0b03009a98fd4121202bb014a9611404d329c3053e3dbe437808c0700573f39c2f1d78a10a2388a1c140d6d670a7e02b241205a9ab07cfecc1c1e8de0150388d0c4431e88dd108cf33cbc2af38c2d0ad324afc28e20bbd03a926a2c189129e5068e4ce6c2e705a2305bf95a4420ab66490844af8ac16cf4bbd065ec6cac0af743f1054500d6c34f1bc870a8abd5e414128d1303a09fd9c04490a490012f5adc2717bfb1028e0e2ac0e1c22d10443e7ad4056c635d01497b9fc1ad136eb0938896442890a3e503102786412459c41020c9a1e41c9f52010cffec13c3302891d093a03424101f7611014e7207405e39b2909d343d6420c866fd04743548c28a3f25d029ffdc5421958cc703c61f4ec13c374f309a650fb4166310230a5f62a542dcb942b0d537f9641901cf910d652a7142b57ae7b03aaf35342bb509d309e70610c2e3978f907fb9225c140d2ab90c1b9af142231fabf034f8606400c6a74d07f136a0402fe5a23031d50884372084c90bdd657e4052d31eb0d42f962c27ffc4ab0bb5832041c30f98502afc6e641285a73f02923849c1bbe45070aa4b4844209bde8708378e74c34e87e5102653f874111b5a2107680c09c1173057d0bc1f56fc0160444901755ef8c150e65ab01a01c7841495accd03d42bd1c285dbb570ada47164154fd1af0b2b3e48420b5d2370a3d5b93c2e37e75707999a6142f1eab4509904a3cc095f0e0d0cb1f25243532132b0a33dd57c2fee0ce303f53405c078ffbb90c544304417ce2f7d0b9ca138c24496c490d5a6068c1e0b0e35097e217ac05a2e981084308954212aba9f05b7aef7409f92f3707f45bbac2fbec02101472998c152284db025c7fca4257433e30040df3341294933703102826402bbc6bb0653815640e55b73903267d3fc175bafd1012be7ef41026d7e903547409427c64759015dbc0e419925359066745cf400732f13046dd71940a9d877f09828ad842bb096a504ad52b0436b33c3707bb5228c2efd98df0576cb3b411b45d07010de2ebc1f7dda730a4d6868c2828f3210d3734e442429599306593e4b4268a290503e1213840acd6c830a2cae2ac1740409109230b2b406fd62070450fe7d41ff8e47102ec9bf8c0343c1ad0132974641de2ac1305dd2afc4147906e503f29ae741befb7fb0129b28840af3c3130095312fc1b2b4d5303490393420c3baa307c2ef7cc2955ff0304f6a80b41d8890590c1797aac0c2075910779c232c2d84689d0c26679ec1ee6c72f096cbada4007ace8f0c6b0a804257416a7074a7d87c12ff133b05aacf2a42609cecf024a83e8c29f741a503cb351c41c72b0c90a9ed20ac1cf4332f094a3b29c1c8673ef068cbc3e433a1036305aa117c4094e82f908e0053c4122b47430bda5df342574183707359a95c2eb76371095633c9432bba5690baa460cc1e8e5e0f014ccb504076f9eb10132f5e0420475555064fc16d42faeaf5902847297c05e0aab709c5f93dc0a6ba9cb081ceafcc1a502d670a445ee1c051027170d87594740e56dc0b02d8929941c505357026012a4c1a3aa1e509a46744c2ec99ad707d21141c10b2aa2d01795a13c0f2281210973e5e5407406bdb0d26657241796ec9b04ce2aa1c12b4a1150625dc26c176cf1f3063f1b91413ac36350343fd43433d6067906032740435531d0101f506fbc0d725e8b042d9961c3568461d060a659640ff8d5970bfff400403cff2c304883e10400f60b070bf050d5c28fccd4105a93e6042eb2266f004a49df42d80b4bd02d7d235c040e1ead044b4992c2c440adf04e4157fc02ee393708273f694009355490d2a8082413ff8d3109a82159406e2b83d08196a0242542d29701eb0d204095076730036327f429497b110d3813f041a66691902c0b78440bfb3d070539d66ac1fe9aa2b0a0d8ffec05d39769087eb2d0422e45d2d001131f2c1535be83002e904ec1ca8a8270bc58978c28f04c0505b8f100c1997d2a70a39f11fc22b661d901e31a8b41013006b02270689c278001cf04bc7fac40b84f649091dd2f2c0564466f05a05aa54150bd98b06cafdf4c07a40c030b4ecc3cc170cdb130a2f5fcbc0df89c0d076412634222affc50241ce9340db45bb905deab17407423089022c3ac4c1df4102701750be7431da9503036c07c941d56846f087200394320ad88f0a714a75c2d8c45e707db097fc2ab6652d06e9c27cc194d8b37021b7453403c7a4d107da858441f4e5b270250108f40465eb9100f19df5c31d4cf6d076eee57400d4397706cb2b3f40b880c3d005120e0c176d018f0155b3b2c2300ab5d010b9bf740524cdff008b5c51c0ef5144f01d3a4ed41dd974bd0339565642b42e9410739868d4163ec08d09791de7c2fecfd4b0603ce8743431c2a5040359adc1aeb759500cb01324258ee8d30883089ec2fb076bb0358eac442d0b7c43019fdcbac1e10eaa708ea9938c0e21216508a971ec40645e091012bea34c1f0156930821f9b9c33d2ac6f0c118ae7416889a3705f1743cc02e3cffb01d89a66423623d35079d61bb4224672a10bc8e3b8c2f8738e3060a6b8141eda71b3023de591c1f683c41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_19 : Segment 239075552 418593267 251658464 623783983 :=
  cert 768 16384 0x6e8a86d4322bf65d06c4fbad418512c570a77c2f74013e9d1908fc6113c22db0e6d0b13a635c223c4b890c2350c540e2aa4fb0a23a15fc3aa3b2c70dd0dcc8c1469af350555bf9dc0e8abff1047d4f4a42a4d268503a7fa27c16e454ad0648c3de42d46a94b05f1afffc107f6d290927cd9e40dd19fdb03763d0ec1b16eabd000b7cef41137a3550175b5ef400bcb01308c59d2d4020e217f0018a1c9c02bfc5250407a8c3c1e9c099100aa233e41cd8ae43034d2ca0432fe3eef0a5c6f5cc03ce52c90b63ad96c0b7f646d0571eca641ba654870ae9ae604026ab5170cbbda7a42a90cf27078e8bebc3450a32b04d9799f429963153072983de409e9a36d0602311b40d6276570a40000fc18dc944d049c33054031af23d0c9c90d1c305f0f9d097538dac1d508a0f094089ae4224d07190a2c1ca6c342787690a37e751c0fb86db90cb8f76c4345e3b5508a6f5b2c201e00b503f545f4c177898450b4a6dc64274617c7093eeda042630f5d109252578c2dc42ae100ff52bc41b2156490d11ad024037e1dd30cc9c292c3b57bf21084e51d941bd041a90b89d407c34cee7dd0ad2f691c28e88d8102270e4f412da5a6f016ca41a41802b5cd0db6fffd4154ca11b0c4ad25ac118845e5007ef1b9c13f54d650de6ad31c01734fdf05019f01438fdeefb00f6b43d4375ddc4500f3c3dfc114e327507914036c37f3e25d00d08fde41ae6ee610a3e23ba4117b155d0a34c4b74094d10c50648de53c17a1d57b01f6177c4162a0f6b0c3b9b54c01e40415049d78a1c390f6ab10ccbf0b94205396370e3ecba8c2d9ec3390593c6abc3687897d0a3e60c3c13a58fc90761fab2c27d5e2810946a2f3c0780f7770e53fbfdc3152caf900303a79c1e4b09e90a5ffd51c05d9b45d0b1142f5c047e38eb0063fb6642b7f1f8b0b8ac0b4c0ab048490bf1e96e4359765bf0ba28af540d137e27072d491242be6eae704254e23c15c486f901d44ac3400ba15e70d98bb97c07cfd6b1071591d6c2778708d0acc8ea1c1adf3a8105b12ce1c16b08a4101b31145c3079d6eb0357ef83c1fffb3dd068ce246c17f6843508a176f7c2476429f0bc50cf6c34b7bb4f04e2e20fc25b050870e627ce3c1ef73d4b0c4c2e584011868f107d09f0141d79f0370b3b0be640039df330727c8ff41a5ed60b0c6c6a23c1563baa708d736924063333f10a7925ddc0930e4390aad568dc1b4f56630419ea55c1da138a304d2d941c13b953cd0c01c3d44120fb80705daea3ec08c60d470ae5064541be2e4810d0f6d89c142f89410da236fd40cf82593051aed80c009b2feb0c35c178c2adb81c902ca5d6940862c3bf0c92c21442e15cc3d03beb1a4c2e38d955000e37c6413f3617d09c30bd2c0e045e2b0396f44d4255ffad702cb2825c31f276f10cc0322f40acfaf090cc96f5140b8d2f6b0426aee742addf673073fa6b0c320ed58706387734414e7a4ab0d356768c12b715cd04722bdd410bb657d08623d8ac29643b8b0779407f4269677d705903654c087a39970a9ff537c23bc2f5305297781407a1b7430c7bcdaac1a2b590902fa99094023001af018a6874411359d1f006a83c4c1864f6fd0313aaedc2d8679a7092773644332ee6150e7fa9de434fb443b03acf29f407d490bb093ec862414debbb7004473e340727db1501b897a940ebf49110e0b5053c283fe41109c25246c2392367f00b48f3ec01d1398307abaf3bc2c433fa301123a88c36b713eb04fa687740fe4e5d90b7a9baac29adacb90548e973c1e61a4bd0983bf23c09f0d56f00435abd421e528fb02b35ebac24a6f799067cb8dcc08929dbd07fef9db4207ee94708c6d78bc2fb52cb9048e6c95404aabfeb01ff803dc0c9ac20303376641c25ce9f5305c1c570424e26e8b0401a0c0c1b88b4ed0ca2a10bc35b24fa9019e4224c1d8b52650d1a1327c04fdbb4300cadb5cc1a917bff0c01f683420dbe8bd0c835effc23fc98e7003e45cec147d976b0839c64940b96293d0a7421cfc0b34e53109b13ce442da7ab3108b99c7cc0820a739079b5049c2df3d2e30c07b5e941b09a7290a3f0c34c1f138bf9014c36d2c12b454bd0dce44a7c08abcfb101a92e94c11ff60a907bdaa47c0efdc74906cca532c13626991069d716fc09a24a85099d73c5c01b046a30d6276b5c193933430999df2cc1cb7c1c709098a5340837b60d023e23bdc2d3da4ed08f02502c19043f4b0a5c4d69c3839d10300b0255640d8fcd150aa416f5411f4edef05099e8d40758820908d27ff5402618b2b029c5a004012d421d07f69ff2c11533937035730f9c219d8e85069f9087429e96fa106a294ab437dc6e1f0739fa924387bc96508c9478c40c53da81058a7163422b217fb061dc1b5c1e336a65091862efc327b3df5079beb1ac0d646b4b08d71fe2c36ffb7d90771927b412cb3d89026636d0c2637614b09ac864ec1b364a23048e06ca43724fe45078da491400efa0a3091dfa98c3a26234502837d13c149d58e703df1a21c01c525410052b62441105459f0cc7a2e6c2b0c2ff909b5b441402c2654b03ef2a49c158a96a506cd963b4048280fd057df34943713de0508213acd42310a499021f573541919a0ad04548eefc077c81770cafc394c06e30a01038b415a41484121f0541079ac037c136b06d36183c180fbde30e26d71dc1d881c790bcf6fa143272933d0c82feccc0d15ff2b0d075f194315b2ded07bae581c1cdc564104bad735406dec8a7017376ebc3444096f07339f05c0256b9750111306ec00ba1b750aab497b41b6ef9630a14521d41bdec93307cf4400c1adde65b0b2a4e774159405ad0b9e4b1c40ef3767500eac511434f0a8550df867c34252db3c5085dd1cc4128ed1d50499f1f6431d3046d04338a20c1046d38f087f179440a00d0ed075d62b2c2d07d5bd0b46adc1c18766cf707a1e12b427886693085fab88c0a523c010d325c0342755637b0c143c7b41654ce150457a32840f84de7d09145f2dc0dd79b9d04b43800c3482ed670e6a62b8413bee16103b48d34c3697ff630d84a7c940f3632cb09297b31c12a416b30e4d9dc84189bc9d108ca2185c0a1708390b9d38924353a3a7d04a1b5a8c0987c00d09d54f09c2427eed30181d3d042534204d03f53822c368383450d9dde5ac216741d10a64f4bec0e9794af02f996704028fd71303cbcb05c34b683430c8f459642a632fab0ae71ba7c0585d17901f836adc2e5bfc5b0b94c04cc28d72ee1076c6772c11e2f0470306d297438df7c030933fc86436d1731d0dcc881d4356ece63099b27b4c1e5207b50be6ffb2c194171d903c73995c29977ec3016f2a31c081960f505b7f61a438471595092d18fe4368ff3f302615e3cc25d1f74300a0d4604179a4efd01afd344415cf7cc908e0a6e1c26ca77d508353d92406b9038305686430c368ccae50e4948d5c2936c0870a026451c25e38a5b07303c8bc1c5c916301b8e94641b017a0d0ca1f4a8c1f8834010a30356742d3c431308f1a020c1899d07b0694786742ca1d3c70d4d9b23424fc2c2b059e005542c9405d302036bed40a1cddcf01e15a04c3251d40b0ca6a9214100295c70cabace8c20b673ed07226e0040b36bc2104cf18bac1f78f9a30c19b43e403077aaf02ebcd4942269e013011660a6c0caf6e8b0d03c89bc17a4b175088a8597c12ed6d3b01129834c381d41350bbc065bc08cd747506c898774128edc050d8a1a1f432fd0c4f020ef522c369fbfb7068aa1adc1d55a08304b85a86c0468ed1d06975edac384a16a303c35e7dc2007172f0291ee42c16a16af10d790c7ac32bab6a3073c45f64013e349f00f62d2741140913902ffa17dc0c7468af0cf51ee2c112a384105944eac40edf83f501ee6d5cc217078f702087c2fc35fe698d00c55cfc40e3185b9049749f1401f37757091b4565c0fbcf051055ee1c7c10177f1b0837ebf4c10045351090573e340b20ac1d0844c822c19c9fb1f0714da9dc2f60169f0684c03141a5eb579044083e2c24b9425d0b192f2bc2ca137e503d0e21341a2e1747070952cdc0c4399c30e39dfe2c16726a7701cef32842f8182c10d58d027c23758ed30b43907f4298638b70844b2f6c361a5d0b0bc2577fc1516189b0a99358f40c435a05098b60e6c388382f90c56f7ddc178e23850144459442fc1b9790c055895c35e83f6f0b2c97edc27a73a57039ab13f4244026ef0611247040764c7ad051b72fac183514150dafafd3436fc46490726edbf40122e995009fdb8e421a4c449074b783bc2a9b34e309380cc4c02c2a52f0743dfac414d063c50abbec5d414576db30890132941b58066f06a2746442678523d0ace8792c364e614d0b61910e40378e2bd0c3cfe2cc38c66c1506ebeac8c01600d2b09063f2c432b40e470d0943b1c3022bab30b8cee57c2a6f7a3b0c51a489c1c2cbe530aedc9fd40f7fa761006d9b0e43759fa1f00c052bc4000781c70991a570c069bd29f0a25b4d741cadf4670006fdae4115565d50bfd1e5042f6981d5090e7e0fc1a7fcb6d003fdf4e412456a4700ddde0a419bdf7db0770606f418f339f3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_20 : Segment 251658464 623783983 264241376 331527993 :=
  cert 768 16384 0xf7c6bb2432b7b02f0df456b4429c3e4230c52c24d42ad7556105600450c339db5e90e7e46cf4003b76850eabbd86c2af92a190dc697ca43bb7fa0904d35615c1f197da90231638c408b72b0507ed303a41c81ee1b036b131841e185c55000bc9e94246d1aa705857262c3d2086ad074739fcc3db16187062b2c95424521c610c0559bb41e7fdca105ea97e041203777b0aa59129c215f9bff0d5e993cc101d8de9007262b142bbe8a0d084445e842b5722c30c044235c3ebfb6850751393d418dabf6500c8db5d4208c4979036559a8421718fc309f6a1ffc1b4a4353090ce0e14043aa9f1027c1fb1c328bb4eb011da0534146aab430694f16dc3e2461bf0b2f3f04c0eea9f0d0549f5a0418e827910791516141275cfff013bf95940c1674c70ad0c276c225b6feb06f0493a41b73c947016bd414c3204c5850262ed84c17c76a3504c21a1540794d8df0c930630c39a79fc90fa42cc140215c5970b5c4aea42a126029063827c0c285de71d04ea6617c1e535b0d0a757314c2ba8b6ab0e757012424cbb409029dfd7e43aa3b5ab0c4050a2c08a7b1830debc70742c3d102101177309415973b0b02dbebfe40e5d512306b760a6c158400bb04de2f4240635b93f03ec5202435dc5e8d0b4aff1bc2557e62105fd10d641fedaf9b005c34d2c3e445e050cea82e7c340e7f2d0358ab72c17f16ca3048aae0fc2b800bed08d94f8fc0e2c04dd0cbab01cc03a3d5a103abcd66c03e63ca304f8e2a8c28b5703301bc3aebc04452f990069444343481158b0ea96499c1947d76f0ae7c71041d28bc3d05dcf1f741e708c010aa0d417439aea6f5045af8eb409d90d430af932f4c35234b090a083b1c41e046fbf011057bd41501d50b03e691d0c309756cb056cb0aa4303e3b3b09caa838c078838a702130aa1c36623e410d1cba9c43e024385072bc293c25d0028f0c78407ac313fba9d0cf5dd6342d4cb0130e6d7eddc39d11607001f12af40908ae790c24a7d342204cba308b67fe0c15facaaf0738c030c3a08f7a70e4f756340a7e477b0785f2f7c3b0916db0f697f7fc237d2de50ca69a5ec066882fd094bd4a4c34f4993d0816fa1f42fb6a9c90f5f7a664379ec5c7015677a54086e828f0802a827c1c8190310410ef92c2b8c8c170b6afdc6c0c7bf7090588588ec1bfd90cb0088df38c2c02653f0683dfd141a06cac7023cf336c165637b705cc27e9c347856f10352cb97421172d4d04ca319fc27cfdf5508d33d13413f9b5590d290691412f6f39302aeecc3c05c5f30b0f0119bdc0687473b06a2328442d6243c102669e74c3531183f025f3c72c321428d108ae2f92c219fea8b0b6d2c90415417f9d0f01d636c0ad95f9f0ac797a1c2c00004104938665c2467885f04e050eec2f4fd7c30a11121040201374d089e329a41f78e24d0f5e504d40beb1bc10c47106b428e7ccdb01a00ab842bfa42410c04a15640e5a14d702bbdd22c251848410c2b8a75c1d0b64c70943a665c1f70fc410111fae3c20f031070b54988ec2f85c89709d5fa744352aa9cf02f1aaa0c212751710399150e4325d6c9f00745acbc33713c63041f5c6b414be87790229bed44073b1c550d042f9c419f069cb04f16ec3c1277098f0d36f717c2144f0b908eb6ce94090b87d306d49cffc3b883a8308f6ec37c04b0b7ad0b80419942215828900d58a08401c434d10dccc753428241a1b0b31663541c3521a70aecc4df4209bbffb0abe90cac03bcfda70a9ff543c0141765908166eb1c15a9e52f0e6f28534364f105d05f320c0c328979a3064ae42942d800f810c2b42bf4298669070b4f98814010661f50cf59d9dc07c98cb1089bb1e240f0f09490f551ab3c366441650f5ad4b140f4f24ab0b3af533c01a601a50a55d2ffc3a05e29d0666e08540bff8c21047b20cbc005a888b068c8e4cc3c1b12490b7bab5dc24ed25070d9fa4404110e14e3031364d1c150a3d2d09e4429fc032360bf0cd83630c256f6d3906148bf8c3d7d67e70bfa940b40684702901b47b1ac10d443e50a11e3dac33bd89fb064d8201426198ef901797053c3c7b083902701b34c046a38970b3f5c7ec13281f2d074170cfc2b5366a90608b2ed41841dd410064400a41d491a230242147a40ad71d910ef57df241c46b46706d50927c0cf8b6510b587238c030e23c70cc4512240c87cffb0f504f3141691de23074ecc93414491d0f0eafc58b43aacccf900155aa4c126653db01de07d1c32155e4b0dc04309c00f4b6cf06580c51c020a9849077e4d20426b9ff0507814a7d4359714ed0f2f36eb413f948590478bb58427af137509537c1dc0b005c05004e3371c045e15c70597026f4148096350a75a74142dd41fdf087dc722c0e96d0290e7dbd27c0510c89d09cadf2c40617b36d00c5468c40a5bbe5d09ea1a8043d23ed590e97863ec36dc752308aa4425435d718c30652bbcac071c927b09061bdac15586b9f0d973a55c1d362f6f0a9782c7c209072ad04a91c0541ae5b98d026b6cd54155a5c7707b4029ac3a74253f00ffa54240cd5daeb018e85c4416eddb5f0525924b43aa4206301ab566d411ac62790c10881a437e62bad057e42c942fd51b39006d9ebfc08b107cd015a2bb6406c1a3c309a729f642843dd8b0c18fc6340668df6b049c15d7c176806ed058992ad42859738f05dc734840e512c250ca3831cc2533e761053bdef9c354d48d10f12b03343557108d0626ccfdc1910c4c30a9668cf41a78a3cd0c56161ac056e48430691262cc2f887f850a0e8c57c2a16514d0a1876d4c10a9d9f90163402840ba53b770f271d76c1439be11013f568f43b22e55703205ca242537fca505b969b1404344abd028350e842af6a02d0f1dae7f4214e3e6d09ddb6c0c31e534170ebde43d4030c35d50a6ea62a43566d4630abd569d405cea90102616c24400b0fc0909f5edbfc15cbda590a2bc24542c2383910371c4d243a542be50054e690404494273099458bbc191b4c1d00fd1240c34ca8d410a467ab74228b141905ca99e4c174e433304d3254ec26b175d90e98973cc3b7eb0df00a2d41342a8bb3450d8ef78dc240364df06c039874215ac88905a98fedc1650383300b5dbddc012aa9bf0647b475c3499ae2709827cb8c0c8b815300bf65424194bb0370e77348a40a310bef0eb13777c00e9ee130ed0c7d040c807cff0f255e534043c442b03632cdb4171683810e2ca5c94356fa2c1058a10cf4164a4f490a70fce3c1845044305668a7c4339c07f70030784443be851bd0bcb575540b363007089795fb4084abb5300f15a0cc23b9d63d09f20553415cdd7210523d3bfc1cb18fa101cee506c039ce1a9042a14ed4324a0dd50a27ebefc12573f890e02f51242fa2d1d30af521e9417e5bd4f057fd95fc3a1d14f10a0af1cfc218a322b0cebbba040cd7a8130423260c40e68f1210865f13840a6d93ad0e942e2d40f6a15590cde4a79418bf92c70b784d9b433f368010a12cf2ac1091d8250f0d07ac416e15d8f0782d014c1d88574706d7547c419fbb3fb030e12c3c1dd580eb0b0b1c34c2f88407b0b9238f942c7b8d0307007b7640ec5d9e50a69a13bc26a2a5310cdabbea42380068d01baebddc110114210b2766eac00f73c4f052c79a9405a781390ceaacd041492cb170304d258c25a49c810d2c2318c19ad115b0ca098cfc304d4b950bcdb0e6c069627b100b185b84018abacf0d8ac227436d90f310bff332d408355cb702f23a23c022394cf0d5e469d40797aaa50f1eb50a439270e5f0ee7bd06c119223e30ac70351c16dd54790ec064e4c2406f925006cda694221200af05ce769ec38b6abad022347fcc0ea8a7d3014289fb42e108d8302b344b3c11153bf908e88b3cc3b0f4a9102faa5504305272c70370396fc1372aa230cd856e640663f409042b71e541b3cca23058e753c40dca124d08dbda9240a40afff0d4d21b5c149d0787067a1452c26dc6bbd08781f2542fb0c57d08b4eda1411ef86030ed1525241490d6b10225be424074a23ef0c8a40aa41481839f09871019c188a930d0e8dda3540d6f118d082acaecc2dae874501930becc3030ebe10907bff7c296fd9890895ad1dc0651809700789c0dc018245b1059e476a43079107b0e790307c30a6c795020f45ae41c40d58d0066269b40393684b0057e72ec08f11af10e761493402b083970e9a63f1422386339003af2fd42cd7be150882c89f429d823850b72d0654127440750b16f78341789c34f0136dd7340538207b0e20e890c08c4e45b0a767a7042cb536fd01a8039fc3b925edb047129bac1a63f2110b04977740f82dadd05a8e712c1fc9103702d3e158c19b1221904bf52d5c15177ba3060bad5bc04dd73f90a9b5d70407a258790d14a293c0482093f0af6df48c166334cf05f579de43bae60610dbfb5f54241a52dd0a1f29fe423a97d7104119b7142ac2d0350d3651b741fe0396d0abdf4bb40784c80f059861fec126277330262f2d340bf4b4f702a03f15c1c1f912500b53728c374f26390687ababc05dae1e30e3643a540806e47906defccec2190bc1d066c1cd14252e302f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_21 : Segment 264241376 331527993 276824288 219348103 :=
  cert 768 16384 0xea30fd44065e49a30e78f08dc3a8e1af706153d1240935650f08c5b156419afd61707adc9d640747164f0f7de1afc332823470b39f73943d33ed9301e3f65fc16b259530a33db4840b13e6631013674842a5a1351085ca1f942c4d335b092cb3844157ac7cf046a07d2c368f9e37097a94ee4364f8d6f0f0cd4c0c127bf06b04bf397140c5c2e7107818c5943a4156410a851c2f41ab730fb03d6a870c01c0d5050702d3604000c1633078187b9c160a470103dfbfd0429bda23101f07235c1972b34303485f9ec3a631c8f02eee63b41afc34a309f60b7fc1d12b4cd018acc7ec10dadc790cc1e6ed428666efb001fc180416d1d2c50bbe2e67c0cac4b790c3e9ff1c214a62ef0d51a363441ad84350f87353d4396447150d19d1d743963c22b07124ca9c3d701e9d01c130544048c65fd0c813e1c40a67414f037d821740f7b1e890f8e8507c1a04e40907806cd240e66cfad0da4dc52c4087ecdb010816f9415d9d48507a08448c23088f7f03b6c6f94094554a309c92f6e41330567f0f6d07654317eb239041c1a6fc4106ba37090097bb42b568e6d03684fe2c05cdc7bb0e1267f6400c7d2e109b1c476c274fc9870368c0f543ac234a70ee095fb437a0142f0eb53c99c023d3e37059278b7438d300e50eefc554c14e6324708356136c3149c12109f8f375c077646f904f2b97bc2bce2887042111ffc1e9fcc850123a2be41a77fdb90b57be514076908a90fbf8cd0c0b8c72bd0b8e6b9ac40ddd18106b3826c4360f6aa50b23a0e5c0aed4e8f0a84c53643e30d8e308bd2b6dc406810af034858a3c1d1e89ad00ddb38e4347a0d7507b03ce7c294eb08f01f52852c2edc911f0f8c5e4641ee1a769015c53ecc03c8638d0c81310f403f7f46108a3bda4416c7548f03d3275ac347d95f109d998b340968357f0cbd8fb2c0251a1490535326ec15b199d50f2868a143219385b02828031c388d42890cc05563413052fdf0f1cc239c15f0cd0d0e52a441430e3d0f50051f78e40bf7dcdd0523833ac0cd56ccb0bcc1ca242978928703b1a8f8c3aa81f710af8b9cbc0ce00f010e1257c643813776d003d5e0542d7f0df502c9efe6c3f5bc1db034cf1d5c1f41131f05d19547c056f2edd06377efcc2e0b3e2505e38fabc05104ec909b4d3ef43eb9d791021d49d1c1874a353073181f9433bcb32702b7a4cf417060f150bc15522c3971071f08bdeb08c1d340ccb0850ca3240f2d61c7005a1ce440f055a1507a7fe02c1c12bd090dd8bc19c1aee606f06b87f94c2b7b15f90c26c8bcc2c6cb26506ed406bc04dc156b096019a341c20ff15078a2510c3a5da5490ba48ae64244eab3f0f596f3dc1a7617a9032f6b7ac21c5371d000b2cc5c4022fafb0d8e152842b63d0c301ea7445c34c8567709a7075041bba1f7b0794d068c075d196d01496b0ec1f6c70250b78ffc340ae051d905ebe8ccc0f67800f0287971942cdf844f06e545f4427532dbd0826d031415884da50b2f9c5e431aa6de10ea0269dc1956c81708d2dbbd417312241001f7cf043ac8a7170952e0f24182f072f0d58b794c007b6fb10dcc0ed7c081c70170f597bf5417c899950ef57a9941ac69bd70df2602dc3c2ed8a90a074cdbc3635f00907336210c39b1f8ef073aab41c20f2d0d104635d46c287e7ea7100a11d3c14a2d06303a9eeaa41d8d0d970bc061cec27c013f10fc43537c002b74090975a8f9c0e14a73906b84bf2c1212b1e10fcca81f4152f0c370df0e8c840d9370eb019334f2c0ef48bb507b72c81c1a4f2d2d08835befc27f6b10103adb0bcc210d7c91008ce9e9c27779c8d02cd8f2442fe5337f10318612c11a896190178500b42a29b94b0a80a19ec195b512302d6ab2fc1b7fd08102d21ee541a970b7f0227d48941f847c5f04990379416e8969b06356ae043a81405d0cc94f17c1cad574f0887b2a8406e532af079fb58d40b58191508abaeed4188fa6fd0f178d9fc16c76d510a7a6a90c3765a65b009d147a40deee90701be344dc119494390f6c4c1c40cf0e5090ccf675bc3bc560a50f00ed5343a50eab305a8d1e5c1dbd1c610c00586542c8125cd06dffe8440720cedf0499175fc2187d5510e648333c31f09bf505b482c7c23154ae300873e92c0b6296270e34725640ae7053705614504c2b454fbf0ef53df942cdbe8c503109c37c26c1ece506adb73fc3c9dd5190c66a4d5418314555092cf901c05332f670bacd2b4c2e29a81f0796ef17c2f50fc690648264ec1ddf8c1f0b81443e43f47bb3d01863addc1b34028b0861476dc0ecae80d0ea20760c2f75e4b30cdd8e0640fd4b80d0a46fe5542bf37b8d0d0eb03642b52fc1509663826400bdbfb101da683cc03c04ff10cfaa756c2142fb87023d3e64c13cd7e0906c68a56c176f5daf01a25f9b4025b2fb5063ba7efc2b3e78410f194278c00b0be6f0b06f5ebc1c2570210cbc5fb3c2da0056d0c74a4ca42ba2352d0fbfd329c26a3a061042a1cf3402d0bc3503e3159a409234a09061dec0fc1b9829b3013702bfc15c9f35f0058f91f42a78d38b09f3774bc286e345108b19202439cd247f0f4b8427419dde93509e3c09242054109b0ed46e65c1952243d0ac0d9c8423a545c90ba5a89643e79f12b0000354bc16079ba50613d4da42246203704a09d7e40ae2a87d0f617b06407309c250a19de1443b2c62ab0a28971b4088219fd088bc7f34318c051f0d0c3b5d4227ff077014e1fb04038429bf0127a0eec2a33d7710de3c35f437d929f105dcf16441020252108f19e1b42e5392ab0af1257a43bb77e2d070f7bb1c138265330cb14ca440712e611056c7416c1c04e58903a54bb743f49e5190a7b9f4742bce9e9b0c194418c375bbde102f85eb5c0a7ebd31084677804254db6cf04b4aa10c3e5679e308365142c03e02df900e2295b410d2bb3d0ef5417cc08e1c95d0e1b27c54285f2bb50077b7234125aa42b0606346ec24e2e1c906973b64c0afadcfb007e0098c1e925d530091629c4170692e7077c6c9f4351759f703a17ecfc1ff5300b05878f33c025915770147605a4289599710872459d434a250b50a18d251439dbb3d90f55a7954235dc18104006e36c3124865d0807597343ae0f8a10c5c8e45c19ef7e8d021a2697437dec15d0e8f81e0c2888cc2701cd8e2e42d9fd8c90b142c22c331de3d9040c67b7c16779cdb014a147f43473e89103383cc2c14d41b6f0fc4a47bc3922f015028c858e43cab1acf0863aa55410c19d510e30041ac0dc36e2500c88bd9c153875d50490d24642b26dfc90ee61d0843ce3c9d703eab6a4c0ec7c61108dc31d04394df8bf09967e28c06163db7097bd4504009fecc108663af240f021fd306aa9c2f42863c733074d1a1c429a0bd5d06f0dccac26b4909b0e36eee5c12406d350341227fc2231df170edb3231c2a3b797d0d0c8fa8400af3efd0929181542231e4f30fb4c45ac384ca50d0ad9b5cb42dcb465b03f456a9c035996910b4a11bd4165fade70b13c5d0c1c0b364105654b38c3c406a2d0ad3c0e443d9242ad0e097defc0a4ca32103a3d37fc097a0d5d018a803140002481309e04bb2c134b6fc1045e8e6f4397c83f50252d9a541733e9530ad1f49e41be037e5052467a0c31d7d22309b4009542ef11ef7044f79c3c15cc78f30b3fc57340475cf090cfb59e1c246d5a1707ce2b40423e0581f01f70a39438218cc30a339e8dc00f7d0690a119610c1afacc8d0c1e67a4c0257f737075d58c140272aa790663e2af4222be9d10f614232401069e690fb41299c2091747d0d6152fa43f205c23025f7e57c20b1a777018522554024d0e8d0b67de08418e10e7f0ed38ccf42287633d07e458a6c37cec05d07ae238dc083880d30387c825c1531594300e10e67c2d0f61170594bd0a434dee2c50738db6ac242f319b003c1b4743bf8549f09e69efa42130385d00215d7ac146319c90e78190a406034d57014ee99c4263e3ec104f03307c0222190f083063e143b66fb6b0a03b88dc1141d33d06494005c37dd440504942a74c07007fd7000fbf8543cd1a7c10e402a88c14d7ca230cae595d421b14c210c312a8dc354733330104dca4c31c90cef0ce8388dc0bcd3be301cad4f14143cb10b02d19f12401c8813f0f753d79c004110190a1324d0c3dedd20f0aeb9f69c31000f690d365237c2ce399cb0f7655dfc313d4ebb0edfad65c33d3a2ab0703e74fc27b49e270d2ece89409736fa308caa090c26923cc50ce77c6ec1c6ee5d707f76e8142806ed790c5ac4a24344c3d0d04c9a559417f8c4590a0d70c6c3759d31d0f88ce7f41af3b42d0136db9c40552960700df4870c026467e10534578d435e609f1072e8ddd433b8a08b0b4f60454124b0a310c12f652c2fcdd3070efcf5d042d9cd4710b2f8c97438491ebd00104bb3437c4d1f5079418b1413c136eb08c89fa1c11e2a8a90922a95cc3beeffbd0fb3b99bc3a4050b304aa15f8c3daa0b5b0c32c2e6435bfcbe7034d6d1f423492f270a939553430bae8c103ebf2a4c3e54d72d0dc9585cc301b5a4f0995e7fe42570d3f9008df14c40de514270e95a1c3413c2b739 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_22 : Segment 276824288 219348103 289407200 58245487 :=
  cert 768 16384 0x90ddeb3c2477e57b070bad5dc29f2a2070ddc2074424a8ae5509f1dd7ac40635abf0df0c114422ff9319100753e5c40db7b9f05752436413fdf91b0452350043f0b96e908b83a9841db35815092c24fe410abe6e9034b5418c382042950cdb8f90c3d1b7fbd0f9c4554421a201fb0635c0d743f7ecc9f0b4c5c134256b24b70c96cf9cc2698f717012bed26423d69a0100c88645c04c277e504980fd34438ad18d0c77fee7c353056a7039150fb4196626cd0508ed02c3eb080cd0b21d8184177482fd03b6cb4ec0be27c43076fe7d5c074272250f0b416942c2c95e50de0448e42b1daac10dce7695419e30cd70cf683e6c2d634823012850b240fd6298d0557c925413d5d463013eaf13c3d73a33f09896d93c0f1852ef0aff97c8c37767433077f2e9dc2db68d810f22b49ec40b0c62904f21a4640029b50b0a054f48c10edf1290a0e615ec2c7b8e230968719942216325502d99b7c43212e4f50a071bcf40494ff8708b4f848409385a0d0819942d412cdf8b90ee9216440f9f2ddf08c694eac44995d550fce4570434aefd4f093c0304c41dbb4ab09dcb92a42feae7bd0d3468bbc1a49e2b50670eb3bc2bb8ee770a69dff9c385d013105f3f28941ed939f110e097eec24bd1ee708d5fcc2c333a76e50c9749e1c3bc0278f0982c382c322c17471101dfabc022a03ef0531b6a8c40b7a067094f5d7dc246316cd0b87f5ed4373e254f0ca4c8d2c2014513f064e44524207a7e4105bfa30b4100ac1db01e5f5dcc399dd48308dc04b3c2789b9370ba5160a43c566ef7070b71fc4094416770178701742d5f2fd30bc412504371db0db04b9b91c43757defb03c7fa24c20d6f4ad0ba528b04227bb16b0e625e924073d7bd303ca7e57c3c5ba7271039a16ac1eca554b0e631ca2421c64db90c46f1ff425f698210c79e89241ed221ed0d84ce864142f9fe70c273400405f69bab0c97dfdfc0cd6e89705420d11c1753030311153f8d427b1cdc90d7eb148c04662d63044c2767c1e6125bf0f47056141379b3ef0f8acd0341dddd34d069e5b93c2ede571f0ba717eac021842670dc7dea2c427b30f504d3651ac149f25fd0059aaa14171adc5b08352ffa406774e2b01aeac3cc13c0175b007f8eedc07bef947095da09043104b6f70a99b8464308c574d03af5b93c3a4548090c415a38433c851310fc6f9e24273978cb06b1fe83c0882b3f30057a032c3becb48d0e213688c4086511709ba7f96c1a8aaac901b25e7240f2f58ef0f4b25f442c59409d101c839fc439e8ac10a5ce185403bfd9c50af40d11c29d1b6171035928c4382d2aad0b216fffc06ace9d30a1dcaf3c061271e9014518c4c34f52ec701bf3b914087d8d21021204d1c007371b30a83a25741598fa350ff630804435a6041027f0ea041347b2f70c9741adc2c6a5a970c54e3a34250f4e2107525181c379e8cfb09397312c412b79410c8bcfcdc0b0071d307e85869c3a3fb9c5109fbfbdc135649170bd8c99ac1ea12f550912e90b433480c6703ec18b842b00d6d309a5608543ee21597103f55e4c35afc6a30da8bcc241fc44e3308361ef5c15a3d66302bd2f9843bc5c1890ca9023241f5f6a3908fb81794338a170b10383b65c076852bb10401773434e5f8b701fff15d43a047b790211e626c3cce96f508b9a2a941245a8cb074cac1a40b359cb30641321ac2f3685d90b5186404113825730f3c996744351e6ff040bee48c43770dfd08e6deb6c1ce5519b0f4c4d6dc20cac1b7007a3e0ac1766d3d504aa6dbb43bc12c2102d1a64ac39dc0f27020a5227c22f3a30b02dfc21bc1696ba1306285c6dc0afee71b0611ec8041647f8c30e3080414105322510475575dc1bec8e2b07e5530443a74a6a30371093f4401e4fdb0504450a40da230b90e1d1060c23618297068ea570416891d710717d257c12ac7bdb0130091841cc8e94d00b6d50d42d8e24590f666ad04177b3b510acbfefb4005d4def00074924443825ad30f3b80d041c43ee7307f2857e42750949903a828f1434e37e8910ba6a80c358e49b5052dcd774142ed96305c91a7dc208d07c905fc7246c2580ded306cef4b343badfab90f689b02c0a310cd5086fc15bc3254def10d99f9bf403d152470e2e8f02c10e06e7106eb9aa743d9cc7450febd764c0fc4709d0c70a65440f7857b10bb8e366c2d05320d03e506f440f499a890ad09d9240f349ead06199930c041a8a9d07aef435439be88cb0fd3d900c3c2556d30294fd0a433199bfd0b535d45420deb2e101822ca1c3ba2d63b07335631c2b25b47f05f22d50c0c263bbf01784095416699417055025f1405d63bcd0db31cf14278eddf30ea2b787c4246364b08b98d1d437e3aa4f0773f236c0d8fa6390fdad74b4421d4ba70b68d309c1290d873063301f8408870c8110c240574167022470aa3c01dc01463d130fd9bb7f404255c8503a02964c071b45390bd271d4c26af09df0cb6110fc431879570821652c442bb3e8106ef544641d1c3f370c845901c41e973e709900a76c0d37491f0b42e53f4299fb59507ef0347c000408dd05677021429a6b8db0198cf4ec41a5918d08b1d41d4095af4870f0c46b9410bd9e5904fa73a44154274350ceafba0c3d8eaee90884dc17438020b7109df1c62c2566935707f3a70fc22f575c7020cc150c122d9c170371fe0640ff8584b0a45a7a74376128df0463c6d941fb8e38f0395ff40c40480c810824acee4220b3681026688da40db14dd5062738fec2f85b947109232cec1f48d62109c9805bc0a422a2110279bde440f84b170cac8b474285adaad0b5a369ac1996887706b374b6c0153fb310da5f6dac2ceabc5d0e6fa30fc1c2b6aad013c3d43c3ad1b44d09bdc442411d5341d0eed2fa5c418370350c0ea100c286cf069080f7bd943490eb7d041733fcc14f9e811065c4f8d431dbe7250d59f4dbc3f98b4a506b4f8b7426459d69081ad13d4291cfb2f040b5b88c3ad2900105b83dbf41a7203e708b5e66641e16ee0708dcf876c0ce6261f0bf5337b42c456c6b0b62cb4c42d3f0a47083da6c2c16e3d53f0aba3b02c38564ceb0b26a7f24227db13505145616c4213f5d7010deb58c29fa8d470d88b1134044f314d020466344154f95ab0525554bc01dbf3b9043616c4c06c13e390fd48182c31bb8d1d060fc2a543dceed011043f48bc03f320f100d80aa1c2a3765a90ebe7aa9c3114f9c70cdf7050c030b3dc50f4c801cc20dca8db0cc8b6eac34e2d8fd1052b75a4279299630bb51afe4024dc887072ae7a34413d3ff10b8b734240308a62b06e5656843dc109a50be9f5ab41685fc3d0b10ea7d41bf9ba6b0e02508140b6e16f30517afedc3aecaf3d105cd9934379a7fd506d32fed40f5918290f0c5b6340f5ef5ab0e708169c38d34b1d09f7d10cc1ac6f1f90b60286543a6c1e1f0145edd7411a7a8810753001b414fcd10b0d106bdfc0d016eb104b8867540d929c55000e7490c161b5f3505a3c6aa429fb56a50c1f5911415e5cb8f0fbb0252c344e039301bd5ea542b3139af00258a3c4219ecb4f0f442eda435eed413075e6c2f42145171d03f793164176641350123ab32c26ceebb703f34d12415da12850ea6d168403528fd50b462fad41d6e9d7f02148e86c1326a6e50900f4c5c2a58dc6105a9fb61c0d6c66eb05e96e2cc3a44b1e10504c48242d1e4bbd090b8261c2c14e3fd097efd12c201796c70cbe0fb6418e472df019ef86d4253784c30afbd5d1c36a6d535009411d1c2120f9f309afa777c310c53bd03219f1cc2c485bd70e3e679941b0de15709c1b016c1f62804b0c3e8ab6c07f0bf9f066726a6c40a2ce9500f49696403d09dd10c0f594940502fbbb03a2acdf401ea9d930111f80fc26ea793d02da538440d57cdeb0dac4bd2427b5520f04f5e83c43192b5bd07f6f24bc2b7ff69d0d35f032c35f0df5f104da820c02ab904f0cb3eaa242032cf1b0699fc23418cac4d70ae8be1dc0721e05f0ea07c8242c2bf6990be698f3c372e7237016cc820c0377d84f0e4e92fd4186c27e709eade7a433917cb900587ecfc3620f3cb0db9bbafc2ae10ae3034857f6c25df7d5f01f0e935c29b7bdb70d224c9ec375b05bd0d83cb94c0fc5a13d0013b4c9c25c91deb070a487f420a0090101f6ae16408ce6e070e60d1c7c0031381904d19aa041c4be773103c029ac41036ecf0b625a5844022050710170b0f43bc299250d880bb240a51d1e10e448eaec0625b9cf07ce85cfc3b9ab961004ab331419d9276700b94b0d434b6bb270b4709ef40f55c02d0489e43bc1d87fbf50725b9ba41930bbd30c43e3ac435156ef505cfe64242ea5f9bb062e733bc35c7a89305390c77c11503aa301629674c05e2a6250b2aebd4404f3d22b0d053b964236b875b066982fe412cf57210153677f424905e0d0318f12f41a582ca70b8f46e640a6c0b1f071cdc12c2a4850650eb4bfecc2899823b0bf9eaf8c36dae89501fb5aad40982e2cd0c1e7f2ec18bbecbf04459814c25f4c8cd0d79a75fc39af67090a679ba742873b1930c30db9dc32576add091e0a76c2f18084909124ae640d12fc87 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_23 : Segment 289407200 58245487 301990112 332546411 :=
  cert 768 16384 0x7896c8440940282709c6816bc134ac6270fae4d61c01fa88250ec99ff840b3606350eae1d4ec27b73693043d73ebc35845bdb08a5e53bc30818cc10b1713d241d9c11170315db86412bd3a4903ddc2a0436e753950fc0759941865c33f087d4f5842e8a39150025dc4443da00ccf097a54bbc095a5dc300a26d7cc04cdbc1110e1d93943525733f0223674dc37588ea3072e26ea4271e1cd707dc332bc312df8bf016e374fc2cbb30e90eaa44b640fa3405310060a7740d81e33b10d501264181f13d909fc97214399db94f0e7e266d43d4ff96d02c43656440c20a310f94903841c3003750f6b618c438d58fab0de29c4d409e28a3110faafb4c1af97f9b082e8dcc410730aef0c9695404011174f30a7444a5427b3cb3b0af5d1bb422c971430ed986d1c3303226705e31d02c1bbdd7a10cc160ea43dd42df300ead05ec1665bb870b17b47ac10578bd1009a5adb414e1d2810af6d709428ab022906236c62c0d3de23b0b06a1efc157d592d00e3a67bc252d236700bae0dbc0596ce2d0ba5353f424f85cab0bcdaadec1f536fa10cd79db6424709ce50e728a3941b8a019b040bd7d8c3ef88221010becdf44372a88500f1cef1405a036f7064ad7c8c159a1cd50b91313840df9ee5711b63603c41b8b3a30338de4441e1890af0ca7d18dc23fe720f0bb1369341dcc67230776781ec2a2876c30f5b382dc317673810b2074c842f84298707ff4462c3304e57d04c78b79c3f6a591f0bcb3e8ec3429f80504c4e405c2a1a9ec709c42d4c434234aeb03fab06740a02302901b9c77342d9131b7054f9145c1dc35dfd0faab3b94295a669301ea2a35432d616f10561fac1c0dd37bf905693471405034d2b09416f9c4383774030425d594428fd8b6b0303135dc3210cfdf0d840b254085cb4cb07ccb84a40d8971850d4359df446b621470bfd54bd43f91ebdb00d01e22435ae769b1195aafac1978a98b011d68e94118a1463028c6765425625caf0b8451854172fa26d0f6fed95c03b089a10a7f9167c3c1f8f5b05eb2ef8c44f044c302f728c5c2e4597eb11ca960e4462c31470416d6d6c2407dbd5084760eb43210450706695ee742a59cc07114ffb3841c0b4aff0bd346d1403836de110e49449c1e48c2790f4d1e58442d432b5110deebd418bf464503dad246c39232b290d9022994060f03e50d2ce8e8c160fa3770fb07f564232362bd014a6b7dc201cd5b900f82d56c1002011d111ef8dec461ed87f097e4ef0c226e042b00fe84fec3acf3a4900e96aca41d34ab87037972e240bf55a5f05a1a5c2424de0a4d07cddc28c116a1e7f0dbcf8a2c0b1e49470dda57c7c32103a6501d46d10c31bddb61108c29a2c3a82819b0ad634a7c0d89fcff0613b552c2d6da0bb04646b9443855719906a63e4e42d05f9510e53cf4ac35e92b110b0ccdf841e0a4e4f0dbbc20bc250361010417090141be58529107e4962406745ee50ea539d7423fb89790178c51ec2c75fbf3033eb4a3c0003d9770acd664ac2db11fc900c661b4c2663c64d060a7df5414fb20710f0667a9439f9884910eebf7b41b4e4f6d0a8d3ff7c355969ef017d7da14117d150b0d65f98dc15ca5727076533cbc2c1fb5fd089ab089c107c93290af1b10a43327f9670d2d2440408337545014f520a40282795b02b719fcc252fbc1b07edd88a415232bcf09cd698443bdb21eb0746b68140d93dee70bfce12a42e9c5a4303c47cbf427094a610b532e95c034c2e4b10be46e2408ccf299009163394319438b306b9cbd1c134f9ed1010ea718c16e6da2510845838423df42150071747a4438df0f707fff36e4360ae0f3070feb99431e307cd0553ba64425839a6303d6fdc2406b94d930b04badac0723855b09a8cfd9c003b492111af28e941a67e6a90726c7b3424850c7f06eabbe8415b1231300d1567cc2d550ac50df7ea4ec14770c31109fed62c102e320b0a8a2618c33cd8d7504d7fc7243509556d0e5fe751c345df7c506b61f11c1d10dd5f0a306c07c13cdede10ea9ebb2c1b93570511088a7340b7612ad03d879234048568dd0cc7d55a400be14470a2e6a4d41e4e99210f002e5c42732e5fd0a3fcbb6403a61c4310203fae4008fd20f0971efad415561dbb0723306fc25359dcb0f17bb31c0981212d0eda8b2ec2a41bddb08706296c0143af8f028769bf4092f5d2307a5a8ba42d9e80150249c9a6442fd1d3f0185619343537cc4b0c5f34a444427099304368afd42e2e411b0b69a092c29d7b21902def4c0c1b05d2e7059eed97c34dbee070c3cb74540611ed970d0a5d8fc3804382900cb0a17404c9eddd04f51df642f63ee7d00b71987438b0743d0b140badc10b0e01b025595c343329aca7116d7273c2cd9bead0e64d159407ac8a33080e496141cae7d8907b5cea3c07bcdf3b06108225c23bdb9c509d3aea84085d2a2f0edb5376c27a3f6790fbfd648c154051d90985029e42ee5bf330e816da5446217db103a514d74154888290fc3e25e41820659f0f33b97740828efb70287846f40de54d630fae9d79c0e40f02907bb58e2c37473743061dbb58c45177c030087a9e442571510b00951546c155b04d101e82fe64038771db069e836fc2705a7d7116b80aec29da1393102c5000412e72bf10e459aea431dd10150792da71c3458df670a3ae1774094680a106f8d2364429916f911061542c4529eeeb0cfc7244c2ce2bf1d06b8cc574275dd00b00d4be23c09319f5f0166b2ad4430f26b706a530144321b27c50b7b5d91442abd2d9002163af40ac954ef026b6792c20af0313002f20b540db747af07ac4f21c32c8e9a90649ebf7444fa2c8503b7da2b415cca3d70ab3a3d3c2b3955fb117eb90040f4288ad1006f06e42eacd21b08b6def54378c914d0905c9d14047bd9df0435dca3c1ba54b4b0d633983c37863931043818dec1468a11b0e756907c3aea1557044845e4c1b46ae1f0fa8e78843dadd1f502289728428f32881065027ff42d4d2191015f55f942a82e9d70c237cc340ec0081f074de8dcc3da3af3d0784914442b09c3e5039915cec410af8690edf418242e45a8a91097fa6142b48edd700d324964416ae7490e0ddf54c1740af7d0bd499b7c01c7a2050c3f047e407c181bd0001232f41995ca670e14c7be440c91ccd02be531d4160d447105d66c60c44e7cab904188bc1c4491ef9f0b1548b8424c29bf1074430024157771dd0e7a76d343c93eb1707ee924642daee5770f4216f3c2ba4e43b04b231fcc3b0842970a980133c02bc50230699ab82c1034d0b703e32594415360b570879a299c06afa42310b6dd7ac0f5baf5d0d892e2e43dae70b50956f83fc136a17c30ab65e5b418dc58190042d113c2a6e71950020d6164004db08d0aaa5a2d444507497002afe8c40f01ebef0852becec30f32b7301cb6728c06284a7102a96eb0c0822bdc7079bb2e2c0ce161590035276244530ced10352713142ef44c7b0a8a32fbc2747bbbb0e608d92c167e68c100ead14943b1883bb1136534e4022ccf170a4fc1f4440d6b81d0a5519ca40ba6bab1068387c9c15576b45031f93e1433fb9ebd0a023df1c08a317eb0276a471433f0f9a5023a3fa0421e933070d99965cc0eb156dd04383f8a40b4f634f057b7962c2f5482b30593905bc342e6767101c5ff4c1b87245d07328433c29df231f03d9fe14c10098003041d22b3c2580e72f0af6e7c840a5117b50571f9f1c3a0ab10108929fb3c16b12a210e045ab7421eead950bf5859442a67cbad033ea2f4443f151cb0749a874c34a64fe30b26874c41513cb050125e95cc43ae5e510b4b0945c21e0315d0ee55730c2c6b3d1f0c137ab0c0488bfb50003b3364386f5e5f0107430ac3feb753b010aebd0c29e0a6070b2defe74235ffbf710c8bd8bc4023800904fc647540f82249d00d8c0de4165325730a3b4dca42a623c470478ec90c335bf43301f6097ec22367bab0ff82e07c296a97d10e32d3b7c26c3d785071fa97e42ae7d6f70b99127843620f60310d59949c3b3ee0a70c9227e4413342ce7104df65cc114ed2d50ff5c542c1f5042650361fb63c0efb644707aa5c1342dc3877907dd4490c2c452561017bad6ac30861e970b1c4e8f430a264e90d6c2e074307f75430ce778e143521d2cd0d53a326c1ec463c103b7caacc448f1b050bd367acc3d1fe3570612057242b0a312f0042c8534062fb18f03b114c74287b29bf0b9e9727c24a4a6110c9d6a92c04cfb01d0051a6a340593b81110828d91c39c66dbb0f72fdddc22506c01087c43f2c3bd9825304f3eb8c41f66de450abe5255c1906f15f09dc1c54436b3149508641b1442a9eed2b037f6a9fc013a5bbf01bf1620c1b1794ed045ed2cdc0f533f2f08201ce3428e238f10a228bf7405f80ce70d79c28cc3dacc0c308c61f1042df3eee70980efa1420da25170937b2cac162da1f30d0c47f2c253d9c710d73bbf8c038094bf01778bc6c15472245099c15bb41b32d5a505aa6d2042e8dbc8b0477374e42a1c06b3001978b341f6eeebb023909e943e2ad24906ee61e4c277154fd0c3da52a43fe92d0f08b1b1e5c0378c16f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_24 : Segment 301990112 332546411 314573024 1103531765 :=
  cert 768 16384 0x985824643163eda703c47789c20f7e7d91275b4e6c23a44df7122fe19840fe425830b2691bec0e717ac307faf873406de939d0674299ac1f50e4e90b913ebd401f7cedf07034e90439f841411130ba75c1a5b336b0179782040bc2f893117021a84058861b503f877c0439b2bfc903503d14c100c8e3d021687c5436e6f10b0bd8a075c307e3ccf0aa89995c035f112d08a8f89fc3494bd2700b109c24071d25f707c87255410d36d8d0eb5235e403061647094fd439447a0a36702487c4bc00de6055128223294429212cb007451c8c0e613f7501aec44140c0e83b504a6f1cbc0cf0b8b30f639718c095a849102abe5bcc4158fbb9126d5095c28a00dbd05315facc2ae8cd8f08bba97dc243d46b70056466242887dc050681a21cc08f793f90bbce20d43c98a5ad0a10ac4a416f7b929061625f2c1de1b9110f88504bc0e132def08cce6ce417e2b8b906ff838d42e7a870509218bd3419d7438309faf27a40a72468f05538ffec37c68d0305487130434573f1f1286b48d42175c56f0e5ba24d43440c91112149392c3fd94c0f08a8a92a4291f97910dd3c9fb415be227f09607259c2369afd5082ccaa8434631caf0ea4ee74412db059f0efad1f1c3bfdb91f1083ef8fc1810c86302596199c309878c5064c9871c408e2d830c633dbdc44ac0f5d06105971c3279a14500ce41e8402f6f6a90e0b6d65400a4c7570bf1132bc19c7737305f25fde42f93a23b025a6ce940493c7f707f54fb540ee350c710f03ace40962e32300f0c684c3e0861430978d11c42795223f0598024cc0e77df7908e5a957422c0ff4d06ee2d0f40fa5d347097adfc44100fde1303d19b24c0e03965f0ede40c7c12bec6f10e40a7b1c07895b9f0b89e30cc01e8999b06a3c6d1c44d296470f6dd95e433f6398d0f2a2af7c25abd67b034238f8c2db8427108710a8cc4533d18d085ed885c00034c3101ece2764057fc0b70adb6213c45a22f8304176e3843caf47d70ae220a3c4a19d8d90486ab85400060fe1126cc9d24115f0d950004e424430eab45b108971dd4240c71490d9ee92642791e9dd0bf32808410ee4dab11628dfc41e42431f088ae405433aad9990898970143c922f2105a972ed44338ee0b0efb71dec43c303f10b1ee933427bf95c911228e3a42675262702ae198b40950acff096339d9c461e5f5b03e25286c45bcbdc9106d8388439956f65064e355ac4529d5c50b8a318040f99f2d70629a095433ba38390239e9bcc0d72566f0c9779ef40e1043971069c6d7430a13b031106136fc3065d80b07b3e415447bd53e90098e12f440ec35b910130c9143b63ecad0dc9f0b6c20528011087a238e415d8539b0272a931c497aa89d011ff343c163264970d00eb10c4029253b012acece414b892730c857e91c13e1f3c7028fe115418fc7b090c35b138c29d4090112496a79431426f03006b594b43c02725b02085d7a402173fdb0cb6747e40256441505c94d14c00b6f5c71115dc1fc2ef372d1064d45d6c45b7c6b10c2af5ea42900e09f0bd92e41c05a4999d02ec9b6442a521861041266b0c32c35cf91051adafc013d4b0d069b4210c0adbea5b083fe5e242f2ce2450f8b4c584208df7370f9ff52a413711e750495d036c345e6e450270f3b4c2489ffd30495e798c073951630a6731b041c46e89b08061e48431f2571908050d8cc08db3a9311b7c6ba41b625921064c21cac0cc45bf9074fde76447981b5f027c627d4435e3f230f7e40024450c52cb112bc413c39554c85017588a042e74fb210cba1e25c044334df0f516f8142a3dc7f7054206abc27eb4d23029eb120c1c485c490c4d8adec2cbcdafd10aca99dc2e254423101a42ecc2f17bf7310aedc7a43b3e96370de1851bc232f32350d36b63ac41322fff01cd4d05c037829790254b369c1be1d54103d857b6c22c1e4b704a44f89c1324c97911f6a462c363e20090f2c6c704234b851d01e730a144615925706040fde4156039411110d1ce400f4a88b0cde2c97c0939d4b5030bba7b443e67eaf0ec21eb4c3fe8d7d509e452dac084bcbfd0a6a0993408762459013c4c34c444ddd330616c6adc2ff33a7f111b945fc3374cddd0e250451c2dba47750185cef14152ab8670459c38bc365dcf210e0e29acc28ab9197036cda3141426ea090405c571c3b24742901fe86b7c3551773105b8caf0c23acf2e307eb48afc325692770cdc496c446bdea351084edc9c3589aeff0b1217b240be4490303b6c94ec4483400b1244e58f410bf2ffd04ddca23c4677439706d4b24bc10ee33d1000ebb38c2077e50b04880177c37e18ce301b40716423636a630c6c829740b28b78b0fd82fb2c4449fc09116497bc42dbb42fd0a34fa52c295fd5c512040e5443efee447102236cc431c488e30791e80042fdbb2bb1163989a40b5f56350ea699a5c0e4e3ebf0f57e3d142364e8a70b1028db4314418950774226f404ba080509bcd993c028eb1530a7b0ba8c2ef122d507f07a55417ae4cc304848c4bc080cd67302bdacc4c1fca4685061712ac43e0144250ab0578a4249696451241ffa0c205403db0612d0d9430daf06707ab7a59c0ad9dbe30ccbe649435dc9bf3076ede17c135d29c50d42756841f8c7c3b02607608c3a3b0f090259e6b742eaef5e70f1532504461cd4cf1141462fc373d9b810d1ba5e541208f7d3025c14e4c18eaaee10ac2590dc42bcef7d105b7a6cc0a588c0d0d912df3448903bcd08829d5d4348e738f0697b8c0c082d69c507e69c4c43ba5c2b303ca0e06c1c19b9d501590a4140095ed950360c2424259c51710b8c3707c3bd8ab3d02db6a94445ef2a59043c17e5c3f404ddd08284aaec0de82bb909f766a541e40855f0bfc60dec301aa8f111b6ae3f42cb699d1106c67cec03a8baa9048bb017c1bd8a42710dd41bbc410a0e35108de81e407e336fd05dc26ae43182637f0703061843b1489371241febbc480183eb11dd9d0c40691b97d06dc932c42ba2b9e30b1c269ec025a25b90c53570b4231d0709095d02ebc44b5648f0475ab04431f33beb0dda4f1740edbbd7d0cfecccec3350dad90ce99fb241204ebb1109508a5c39abab610f68b9a1c2bb58ad503e6e00541f25aa7508e655eac19944e9904a11a77c1e92b55b0ac8bffb443ff8e110db4c840c17c0535b03dc8453c1ecfa9b101f7c5af43cf52b0b0cf71f5a409552f2b05c85ac240db69e35055e8367c07db83df02f219fe4053c674d0ef8ff7ac4263ad1b011dae254421633d10649d87c42debb8b5066365e441631779b038235a3c482f79f10daf11ff447b0b2830fabdb3640e670f8b01920f92c1565d0470f4c8f9bc23e0a1710ef80d4643a92002903aba70ac46094c2105c76a9b44044b6ab11e12724c307605130bb2770bc1feda29f081fc07c4199a606f05bae816c3076fc830aa71ea241c23a8cd01b6e97e44700d19500bc3939c36bf7ec30f294371c1484cb3d0b6a4945c4442a99b083d4d5843d19fea10af804e8438a5b0d501d0a9ab4158c67ad0de81903c0051a7f10d7a72c4c3337671b11248ab5c2bd2dcb100c8a44ec396a6ab90640ca1343f4814df0230031ac4032c64d06625120c27008adf045d0a18414dff2db03d1199b422e8d8ff05ccc411c35defc7505c5fe7dc4113373d038676d843e0416570519b27f406c83169072a3b4443c0175cf02f3d86d42822913505e18313c017456830360207540c3b86db053e4603c24cf10650ebaf96840cf8a99f0474176043877d60504c75a05c2adfc8e904d8d7f143c3b89c10bba0f6a40915eba10d02c9fdc1321b67d01e178f0c1a072fbb0849fcae42f5fab2310ac9cfcc1153970903dc64a7c045c9c8b0abe2a2940bdcd45f10f58a744097e37dd0740d914435e3d7a90d6bbc0e424fafb990e330a0c4296781170ec66f30421b093e10712a3bb44575051501a64dc142bdef98f07f6404dc28afa7c703b0817fc46f5f3ff01bf25464198ef431036dd1c8c1328e4f50cfd213742c31b80d0533120cc3c04fcdd0cf8d88f4298918770d375a3d405bec1ff0a0eae60c042b10f30f65661442792c07f05a9777ac09a4c9c1052337cf42815cd950f5e22b7c20b6c9110c4c05ae433a82c6104c4afbf42c6a9a5f099f2e61c15dfe8050bed7482434de7131023181d8c25dc282b06a93f44425a4cdb101fcb84443ba0884f0ed7e56e43c1204c9066793da4376714c50b5acb03c225a151d0b305482c2eff30e10bb516eac3adcab5505e2b444c2d4029a10e2a4535c35a51e01110262c7c318009690d58abe640a5cbed106b5187543ecc5691076becabc365e3df90574d73040ea12e2b01c30167c1f0ca0c906c29174434c205b90629d44142b5a6b290d4937c242f76254b0619872fc028aea5f00acec8dc22c6ccaf1111e185c4242fc51058a862ac07abb8910c122ffbc35abfd11074d6f564426df3490d93514f41442c66904c10a83c21e31a5110b767ba40bba383f0d5304944099ba7f70e80383841f2416cd0ea73e8e41db20f81077681a3c0f7181f508195cf943b658c5110311b38c198cbdfd08816ab7c13d2416b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_25 : Segment 314573024 1103531765 327155936 1294845055 :=
  cert 768 16384 0xe855fff405ec55b90e823969c1d66aded004dc725408848ca505882efbc029cf32f08970c3ac1699d0a30ddcf043421622de30431dd5b40826056912f38f5a40881f6d308ec8926c0a41984b1127a635c0d06c9af0e2c82e5c01802a73106884d04125052f306d87276432889171069ab16c430272edb093a9326c30fa3b79080502c1c357d70c912e1601544d2b0f430bec6af0c35b65c39008283ecc4b4c5f710c18b455c02d9e85100c0b5c2c0acfce571348d4ebc2c1c5b9b111120a4429e2364512028bbcc431d59fb05af078cc499f4c310b34380c440cb647f0ba6c485c06112739063785bc40446059711f82369c0b43ae3710b4a4b040b7946ef0c258ce940fb51e21058eaf2643f368ceb01a7ad63c4586d7c30051cc8f43cd8114f005e5d86409b9477b0578372544d10edaf03a38c47c320f2cb9002851c0c365b9f4107589b11c384a0d4d0424d4c2c13c3cf450e88d44cc4a45055d02322cd4c43d5820f0c0285484423b06f70fca9b3040681815b116ff238c16a72d650655a1fd4475aa0b30e10e6d842b704b1d08a8f08044a48772306b99a40413c18a2109839462418de42af087da68e442b7129108c9c9fec407c6be512bb8c85c27a643370e166b01c364a8f011108c850c40db8ca309abd3d541c34af9f03d18cf040cc1fc4b06db4036438cb37ff0c14146441bb44e9d005416acc34b9e9e709b81656c0a6c0193078db85bc3c29fb47010dbc99c30208fad084d4368c2a0fe34f041c08b24432dac8b0b559856416bf4dd30930104cc1067426d0cb3975a443733431017519cf41e76e8790c0866b9c4108898b02e3e589437ea60210bdb275944d449a4506a42b4041fd54e470be5129f416422a9105760a0dc4a80652b0bc17436406df65cb03c0ca5e43a55eee7073864a841ddb2a870988ef7ec1131b35f0fc05e0cc2926f9b312990fd641e3d68811083c04ec1222720b0e8b4a114465a978b1038c22540f6b44bb10f0c093c2bac66c703304f8e420836da712a7d1ffc18e205e901bb359bc1108cf210a42839241c4db54111248836c31d815351010512241dc416bb00e8fa7640d99a1f7120c50dec36f690710462d39844796f0df07687b83c4cbdf37b0ccbd47bc2ba1ab7f12379281413f35c650df7333241ec34be902acf191c1dd014ab034a009840a6725f51118e96bc017d7df308cb83154483364790b56af26425005def0a2702a944b558ccd0d0652b1c1d424d1f036ba800c2fd7b14f02520415436ec130b12786462433c25eb10305d102c49410f8f06c052b7c2785c6ff069fbaebc1d00493701c6c7cd406ad2cab04fe33fac006be79305963d3ec37c39d4f12e902d743e0d44550b7a1c32c279440fd12b36952448bcdd330873cd16447630a4d0eb3ecb3c0b25ac390b387655c3c9d47eb0c9f054840774c8cb089ee6bac3f8b2c830ab4bd60c09fa5b6106dff17840e7ecc7910be2bc7c1e6c1b830047326cc15b2e3370880f5cdc0c572ad71124d46d4125b3db51031e221c124d1fe10eaebb46c3d2faf1509ed05044108c39cb02700edb437b0ff0310e337d240bc178530f8297eec0a6b23a1046a6dacc4306d22300ed0510c24f0a0c90acb4dd4c323e3799058f1455416837be3125d85b84293f695311aa92fec0d840b33107859394463ba499101c5a9043a426e1907e546bac29fdb2530790e402c21286eb108a0deffc0fe28f4b1062802bc482b5503121bec57435c7efc1029996dbc1dfadbdb05a588f940155d62705d5ed5c42d15a1e501d02dddc090629c107edd11143b95bc1901111b93c0a8e6f950c53d67242e222d93076092c5430fad6d907f04358c27a17c6d0c77a6cac05ca9d610df33b76416115cd90f8342004181cb4ff11533f39c1457e07709f936c2c1177a0630e9d3ab9c0762ca090cffdbb4438960cc510217093c3ea6e11312fe7dfa435df7bc508cb4361c312a56b10e12ba8ec2b8d66a10f22e908c2abfe1ab09f3a69540b7b2fd10592b2ab430acf87d06cb89aac3ba57849015a12f0c080b6d650cc39ac6c25f8ccf50c78fe18c4b7024391131082541a220c2d0ab183d041326ff370dfc5df3402dfe6bf0d76f48ac49b0c4e30de1d9a5c425a3ca509ededad441558c77077e80cac0496bbe70ac9aaf641ea6968d129dadcbc48f9996306c201eec0ac45cc904ae071941074cadf0100a61ac2c0d0bd50df17b16408f931c911af027cc04880e230f3c53e1c1bc078d106dcc4b2c2e23afc10ba72eda44c3c49311084f1e2c40974411028d0d00c3e01d8cd0830d797c1d43e0db04935b4a437dd8bb1011d0023c0f7e02ad062b3e9cc4ac4cc310d5d8ab8c193ec3490a082d7c40ab77cc3085970cbc0691b77d09fe953d429107a830228bf17c0c3378a305894debc3485f9d903bd014ac250ee0490c1cf76a42734ed9903a94a8fc48cbc97f0f6b301d4369cbaad0a48f106c08656953126acf64c3de69db9046f7ba8c2345423f104025f041e5cc037087b0619c31463ac10ed49921c08f4566b0c29b5bac29d9d5ef0b08b11842ef9c2690925b597c2fb5ba8d0c6af86ec3bfa7ed307719017c14a268a905b2ff15433b57da305d0a1c2c397c65950ec76176c202b2e51102663aa43e7c44c10b1c4996441ce178907fb3d2e42374604f0ae97f6ec42d1afad0669b12e44a56036310cdaa0fc097ef3bf12737dd943aba52a90747099542c24e8ef017599dac383060910e767871405b8f6e30ce7cb8cc2bd65cd30f4ac28c4276393950e191766c219e09930e34c5eb43276b05d047cd51fc25a8c0bd03e1f00140d0458670d342c2042215219b10a910b7c4a3b90a711da4be543df18fc90961bd52c1a831d8b10a4000f43827f7b30a6e084541da6f5ad04820386c17d574df11379afec40268a850bbe29f7446b2220d0f9fd634c098f95ab0a7bf9d6c1feae40508a7c04641bea9e4d04b84e9242e8c921902981ab7c0759e8c501bc1876c1bf3c9b9064d073540acb848b0ea0d155c3c4e42a900e7bfe9c33aa05c30662f02bc4a25aab904915ef24368fed0910db1210c3009c339044b0f7a4430dc6cd08963df1c0ac91937100c733643c72d5f705bdb37d4368e48cf045dc8fdc0ac7262b0d1115bbc3d63e8cf111520b8c4990459310cc4145c09a84593097eb07741a8d193f07697b14c08ec7f7f0632a9c640fdc0ffb09c891ffc1de1c71d02467b08c145cab050ebb8a9643fdc04d304c38ea34427ca3a700055fc540a702c8102a4bc2244164760f074d25e8c4985b68912491637c2e47b221003802bc435b9cb67039f05ffc208cf4f9121b4d5cc42e63ae10c2e7623c4b572e991065f78c42f7a1f3b0461299cc4b41b2b90a9123fac1b5fde6704fa6d9740c3fc11701b497ef43ac51a8f0947205d43425fbab009db926c0e3449ff0759c9a4c09b848070837358ac037daa7b0962593541645f4ab038562e6c22aaebdb01e084aa41a9b4f4301afee9c41da197b107da445bc4b32b9e710f443e5c3131b91b07f60dcbc3db55545055b8f08c18e8579d0a9ff10542e2569f90eca8e1ac0ed979010e97bb7f42ebcdb9311a64b00c319f54630c50adde42fb42d75032d2efb4256c10a70a27971942839fa67035f3e36c2e2b00b5022af6e4c2dd3701f03a24cdc42ae67679060c4223418f0136b08bc9e5c4352c36f712534332c42ccebe3020f5915c48f6b74b1106b0e9c2b93dfe1080b2e64c15ee5cf50af12f91c10d0339f10a6b4dc430a1b24d012a3aefc46ef9dff06c233d84391aa52f002584894480d22db0003ce2cc01090663028877d1c308f9b4110fe796c4169d98830a2d101b447db5c430e812c1041b9a07b50445cbacc497a5a4d0fd1b48ec4581d94d1160dce943c27db03122737afc283ce93308244200418db0e290f71960b4275a2aed12ab3c87427f25a9304e17b3842ba92abf08eadf4a44239245b04968e14c1479c9c512610c31c36e6ab2b0fc1d16042672785f0752208c43e7ff0350f86174442a50ad8d014ed91ec0cb24945101d86b4c2c5be78f126d37b740d22bb8d05929af8c028f545b023bc96b442e434811207391b42514a76d06d9dfdcc0b9934f101a11fa1c0e6a51210878c0a942a5f51c9033d9a60c0b53e62f08e09533c2b7122e11294bb6bc2425fad70e7a4a52c221ae695113342acc363c83ad0b161d1fc1c0b2c6d04e44140c1e9934c50e15aa7642d6a2cb90171b07cc0b44672306bf52ebc1ce6f9f90cacdd54c2486d7cf11c007cec409f7bab062c8e4bc40eda3d91214519fc2ec38db70a0c7e9643ff737390e6d78b542974346305a1cc3bc4123dc010aa6d689c2ec5dd51029e672841e631af50170c89440160990f008f41e542e7e01110f15e6374486d12910617d441c328abf21109ab35fc282220550497a68641b1c3bff0cc04b4e4113c5bb50e286f00c02f6268f00293f71c4064abff1261932d42820f4690e8bcac2414d7fb4f10a07e614148cb1f30317555841809b82d0b8888dd41b750e1d01d0f160c27fe317b0c489fdac43a38b290d29d500420230f8903efdd2fc41c68ef5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_26 : Segment 327155936 1294845055 339738848 298469731 :=
  cert 768 16384 0xfc2c78bc38d165e3016a24fc4365fb94f0804359bc3a1686730cd63f5540ffc56cf0c3ab3cc44c6a34250ebd38b1c15c3a3a311f558afc260639b5098a1a3f40d4d32d91099ba7243f6aa05306073944c062f6e6307228d6dc39f7b47f0c2ae898c064cbd890370dd07c12ced9e10cb1a61cc20f004d91123e1b940bcda76b0820e153440ec853b0b6677e3420c6f87f00de44bb4132b21f7012d252140f1913a102dc677dc39186b7b0bcf65e7c2b44727b0ad4eabd405d2538908171626c2a84ac8b07521a21c09b85ab10b057160c36c2fa010c4ac986c26f1349b07c3b5cc413330e070ca0ca4d4368bca770eee728cc1f72e00f00c8f9404422b9c6710660cffc0960a9f312a301f1c469872d902c140e5c0fa8a775078f5345c4ed2528f0d3459d64354a7a250d308c3bc3f14e29d074fa12ec1589e14b052e60c0c0ac387ed057cbb0cc469c7b9b119af56ec40457eb709ff2fd9c5027673707e155c3c3ad959bf06cf0684c3d661361032b221b436f6718b0dc62362c48a7344d0ed24156c18629f4d08764d0cc091cda6f09a433b9434d30ebf0e3b1543c2845894b0c3c17dec0fe979ef0987b99bc0f6494ab1420e488418c1145f1117ac7cc459a15750a6444cf443d98ebf06f42e59c2dc8b7950867b0484215b3c87014c14e1c24b109bf13b47c9ac1546f00514058de1c30b051cf11a0a062c4d4aac311222576442829e1950dcadab2c0ab67bd311ba42e3c457d10d10b33ec11c3feef5e5126960aac1fa486450d89b81a41ce66ab7056ab84f404b781df03ab4ce543e8ba75703cd002a428f0dc7f017c4425407ebe29f0e7d58c5436d4dde111c41790c4acd7c150909982ec30aaef6f119c8dce424d153c70ac7f4084095306d70771699042f822e9512e7a8dbc2eda55e50e6a8551c30e04eed085fefa7c4b815ee902361660c42d8c9710cd6467d4245a2dc10b15fdcb42b0aae6101d6373ec1b91f54309fedb9e4040e721f0ebe2070c21a43e17032b9483434ab23af0cebb5cac36f5d6bd094aa14f43eaa2b3f1177319443ecfce330827d01ac435ef8930def444cc3e9c82cd02172f2cc23b8dda3103eedfec4bcaf1810b7c8e2b44777df150726c112c130248010fff10e3c477b4231125b803bc355eacbf131b78a542ecafb1f13bcc83b43b2858390058dccd43c4a0a5f109e39b6421ae4f3b03a98236c025d52b9102ccf1540a7f18d903289230c3cff8ba904e8a1f040b5d8499055c22bac18e47371006768a84149a4e67027b951dc0fb5c9fb08a88cdf429f8fbe70d8382f5c1d95733d02a0ca98c3a5358a703c4d179c39250d2113c0aa13410057db90ca4199d4177266d308be6aecc1d17f03109057754409817b8d0dc1cb4e4427cdeb5091747f841384416b0f93ae19c1161bca10213ffe744ea1d949079c096e442b447bd0ab39dec4474ec48107c4a21542776fedf102fdf38436dcfa8b08cc2190c273a118312902d764017f86e911c18db841c36f9a50ec02b5944321d9550b32d2dbc0ba7379b0c39d2b440b9da947102e62e3c44a79f6103f4627fc05d859070b8ed692c267af6ed0e95b5cbc36dcf207075e10f541fb5c54103f9795b41fbcf14f029e5ac7c01eb20130bd80eb54433ebdf5010b0500418734fb30c24304e40e3c9b13013bdd56443b90ce70859a95ec2daee24b01583836c0cd0b0cd11ddcb65404052dcb08b8a4f4c217c44d303066605c474770311061d4cec0648893b00dbf3f84054fea830964814c42c9918a10f1e2be5c17e045c1010660c643505dbed05afa530c45a472430c50f732c4e8a494f133d23e54358076a50ff0a6b4400cf96d7059adeaa4341263f112e5657f42ed23491124ccb9bc130eef01027b6a79c1b55afbf0cf664014038056c7078f73b0c2c4407c906c56a1ac06aa37490413958e444326dc5046bba1c41d7caf23056d779bc003064131069c356c4ae5ed3b114c80c644c880a590f231ce440f3b67150daf3e7641d37f9451218fb00c1e70611d0d9aae2641fc872eb08cb2a9fc47052d4908ef9532c39b610d70008a9b9c420447110dee338d42eb8ed8500315944c2b2283eb0c57a5b041721e5590cbc5c0d41348ed1d12267b72c4f5edff703e84e26c286a5b8d007dd48143b38296501f09632441e31a8103cbc5e440a6ca9c304a62d68c35210af30555b3754482265c50bdc165e42c052f670b48b34344118ab770a7a6296c2cf187730c76215944c8b7261001bf99fc3b95fd4d0e73ac3e426112e3d13585c9ec3aeea77b0a509e66c21db90bd0355fece427ac00ad059b55eb4033608af09cf84b5415c7ea8d09613943c22509fe90cb8d309c432bf701025ac028c1cb7a89701208fca4330de0bb0db6cf7b430a35e330d10660d43f1d06ef1217b2fbc34f0c3d509a0b7fd44879fa4d0bdda0364435c0a35019c7b58425d3aad90fc5994cc368b3f7304196328c33c4587111e65b4e41c73e1ed03a62df34017c1f0511e1a498c167f4df31118f91ac425e2ab1020ab79a40ab06a631021f54ec2b40e42305bb7299c2a40509b0068376dc479f34c902198d69c12d5478912ba2bff4191c35a905509195c435a9e410cfb496040fdf06090ae67f3dc4d1c03e30fb1925d43d6a91fd117a0f9cc3ee553d5094d7db2c04cfbff313a5deb4447bb482f0947d06dc2a37470d022301604450497ad03baeb51c125a67a70a9dc941410d4884b0a0820b7c1966c62705aaa21c4186f9a8f0891a4334454c03a30eaa76e440140e86b116bddb6c2708db0708b86e5d4063cc86d06478edb402cd9b8709acf8d1c33f6d8910cbbacb240f3199f703833060c2c83e8cf1051c1fec19da9c810695214bc4a4b2dd30d1dcbcf44aed3fd7136fc451437af70430f0813b843c32c5230108218643f31fa650e3e74cdc2d24d3af024bec6ec0e84048702ed3490c1c8f14a30e63088ac239448f30cc30627c4279b82500dd93e141561d76108cebc2a43955a3150d62851344ecbceed05698bb442838c64312b9411142a39d2cb112fce10c01318cb302998360402b421671233d24cc078175630c7368b8448e86f1302282d3a44c554ea709c4a385c4b4f016104bcdfb3c49d3806f00d2103dc30ee485f009f7e9c418689d3b0937b6c7c4e4900770d4351d24207a9177082dc5f941b1f163b133a987dc3a89f32d0f33d3a1c46f27c85031e039943983e9d70d35d4f24431c44bf06c24048407b5a94700d6640cc0f493729006e134743d8386390c51404dc0b5fc8bb12d1f1dac355f8d4d12e659b7c15e24caf08ebd8a8c40d790790a076c904207d0d130b2572cb43a00dc410a8412dd4428c1bf305f3b717448db8fa9042f51f441f900c11131c8db0c349de6bf0cf74a5d447cfd1e900895bce432019f3b10e413ecc0014f6cb12f29c94c3dfa837307d3d8f6426ef9af90aeff167c0cdf43e506f7a998c03c4e1a109b657d9425a84a9b0b8eeccc41d09658f02e63ae4c43e7ab1b112e2c29c436e4cad04a1eadbc1aa486490e98dd57c1e9c4eed05071b4ec16baac6303c0b0bac09ec1e5d095ab0c141900846702bb4fa0c0ee6bbdb133011c1419dd81a50c1355edc471c383307fb2dcbc2ec43ac702bfabb4c30d3ed8303c5ef674418970390c672fa2c4d4251170fdc0a45417db88790db218ddc17d6f80f0082058041360ea930d1da851c0210bcc503686df84058c44c7136b7b66c4024295b12af4a89441009de112cde660402eae01b049ad08b443501a0b063e0f21449578f0b07667bb141f4ec7ff0f3f4809c45f23c27094aa548c1b5d68df12d23ceac141da7b901393efec4776e5e30214a2dc4384b343b0f179d924301a06b1020793fcc39148ce31235306f4025d7ae70c65d83842186f9a30d566083449f3a5a30f0b74ad430a28f3705b9b8d5c34f7e22b09a15756c246daa950b8860a7c2fc82b530408262d404081f630ec20370c250a785b0abcfa27c180d495112187d1cc30789a770bca90b84113ae58500fc30d0c213a4e330fd73d3140946aaf913084c25c426eff950449476ec2a7c23bd0435c34c4178a022b10393d62c2ab9bcf103b3e6f2c48462b4f0a402143400933ba304076c0744a146f0f001d2774448c9595d064cd35b42443a02d0e3c8433c0d0b40511294c18bc35521e9b03efaaa84473f20f70c88fe9cc2e62c5cd045f8cdfc105f168309b50f93c1fbbe56504c01b494301d61cd13558587413e8589f07f997a8406a1747f0ed4f6c443a404ccd0af0524dc1a7ced2300f0dfde4209cd27b0acf192c41b3a38810503ceaa446a4cb930f9b84b542dd7e9050bd53c46c3ce1f88701d0b95fc3f9f4cbd01b2de2542c9ff97706c9c6c742d6401b90a58ae08c455c880112bfafe24300cea810944d0684305b9805117b5b43c0cdc8bf70f1ff585c4d76e8510da30c89c035b88250f7a2fcb41a29d6f910e08ac2415502e1b06eb53bfc3765985d030de13fc29eecad50212bced437c3ff0d0f83d04442c44e125115b6607c1d3a7fb703126f6fc15406ee304b4573f40acb83ad116cb722c4a7871291049511944d2dc47f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_27 : Segment 339738848 298469731 352321760 959266239 :=
  cert 768 16384 0xda0bd81c4fde1d8f0adc8bda41e23672309739d92c26808d6d025cb338c0e1e0fbd0f07e3aac5158d7090815eb52400eea94708fcd298c09f3bec111ad019b4119b063f07b6a146c3abe801b12901e77c2ed7af2b038ba101448273ecd120d9f7bc058b31b313f5a672449cd713712eb0b4f42528d9b714d9e6314213d41fb03b054a8c1a28fcf100eb20b0c051ffba50dc61e2cc0f25c8f5056be0a84511b47330b9ab15243a045de501953b95c4844754710534a4dc512163830ac6481d41a4137a71184cf544175970810ea55f58427daab6f1352319c4481b1f9506e3c8a644eb386e106b18437c02f9487d14847dd9c0117df1b0d5069b0c492a2cb90a4a141b40dfe39cd01c293bfc37cf8a2b1395343841889753103c9c9d2c0fe4052b0e3fdbd042f9b10e50c5fb095c02cd2da51175a851c45e801af0620fdda409a6f5710c20f91941bf18a7908a4e02ec40f1d46d08f732ee44fe87d990bf58f69451f987110e300fe4409368f170e6b94fcc465cd9a3114e4be844e9d603d12c4dbf3403282f71121e61e2449fc930d0631a66ac38354ae90041a661c1a2bea190fe1404c42634c32311bc8ba6450633e0f03fb5824c0886f19b0d47695ac0f104b1304aa74b3c03f2e3bf1128b7ee439ea31f707414d65409032acb0258eb1d41ab277430c40ddebc099a4aa90a518a5e411bc7ae3094123c341e9aefb9086994eb44ccc44a50aa5c6b2c04c8969f075ec34b44ecb90bd0da33466c3147ff791227c0f844442118f0679af20c2e6c17df147e8ccbc03ae7ab30d87b474c408c25770679f24f43ce45ae710463a2e41a3961f1089597cb40ba68d4b0052472e417eccdbd075323c144dbf149f04cd6baec4384dff10c7e19b3c3c900031066b0be9403b9a93900df30fdc1d17136d01cebb6b44a1a6a7311ce56a14110e068f14792008c05ab285312cfaddf42a5f3a4b0041d846c4c18c501092e779fc0e6fc4f70fe43aa74441e1f710f6fded14153cf7210bb8edcec50ef4e9712881b004294011d50b253c58c3b3a308d0da78ed4c3d8813dd11a8ddfc4401fe79b109805b3c518436a70d84bdc842bd181690b63ee60c2bcd1d5f104d6f1340b3c81af0605c24d42ac029dd104391ab41c62d2e7127eee1e44c2687eb052a0aa2442b505170919bbaac1252da7f11c6d7f2c4e481d43047477e0c51c898df14a33b134013ffeb50ce3f1f2c2b47d67710fc937840494184d126b7a87c17cc035f08f065a443dd040950b1c42c0c2249508701ce5757434a3d173033325fb419a36cc70149f09b4300b24ff08be55f7c41ba33490cfff846c49075efd0881fe98c26c0113d0249f744c16aaf13d0197d612423f94ff90a666b6543a4f3d8b129c8484c28f5c6f907dfa07241da217f70708176942cf6b8d9121c46db444c6903310b25b6e43fa5a7cd0d52bfcb40936958910ba8748c24b22afd09cd5504c4b810c4301368cc843ac3c2450dc0bc2144588bf6312f59b24c1e1ca0e51325f671c2818edc70a1fc6e34462dbdb9131b285ac0c09ee2d00ab4263417bbeaa106b7bb7f40ddad34f0881dd40436fdb6ad12670555c1494a37d0d999e814220006830f82a29841c6263f5039fce78c09fa43ff09223abdc485c91171476ca8cc3b05167f1402bea1c3b9e386b05d8462c40fd0adbf04900c6cc22f39bbf06c09d73c39fbd9390be7cb5f44fbf455f0ba85593c2fb9c1cb00a34e94417695c4b057aa08dc4de8960502c4704fc27081adf078bf094409c29dcf057a936344ef30bc10ca0988040b44355f0fbb979041d1207090c4ea77340a895d551402e8a5c50e240050bb0b26e42e6feb410c63dcc8c1f83548d0d31c368423df1a63006c343cc0d49caaf060020d7c4a88947d0bd47ecf43594bbef0913ad9343bd473f10c88edc2c2f7e23cd08527535c014ef59b11ba63fec3b6385f910a6286e437b936670e945f48435edc055121ceabc42bf8abb107f9aacf4474a646108acd8a344d883ae102a7204e4333f8e750de754b1c448d7b171241c7e74351261a304208b9ac07a31a7f145d7ac044212c6730a10f89a40a3bc86f0de8db79c2c9012e9113037de42d5ec4c507110a584041eb467036c5ef2c4353651d0c3dc254c0b6722e309f632b144869af1b0d5f012d42074abcd007fbfb9c308650af03e88e65c339eab031021633dc2f26454f04b0181fc17994f3b10fa33fcc4ecb469709552aa344c69956d03238c9ac2b39eb190a90069042f944e9d0861be07c0faeee910281f2ac4048c41c30fa6242ac2827856d08d2ebfd41b1ab4c30648903d450efb9310c1d984043950e5ef0ada66444423c1625042747064343929d3124f8886c13d8ede7139fbc41436070bb50d141375c490297cd123dab7e4093a65670c71fcfe415c3d5050c31aac44137d394902454c60c1747ba7d0dc321d944629a54d0d9da5a5c1f560f330f2240f744e2481570d16bcf1439c32b1f1264dd2740256e67b0cb24011c012df5e90720b6bec3e6d0f4b0cb75125c2dfeed5b0b2e86b040edcf58d06c527bb446eb0fbb13464c76c0ff8d0c3012f80d24308a49830e39de59c339eb8390794db9842225a8d90a22b38fc262049030aeb35d6424b3d2410b2f5fe5c4e13989f0e40a5ebc043b40010f604d5cc4de8df830f64892ac2f6917850d7d79f5c48c956ef03b3ac0f41cc1542f110e75aec42a48bb30a496cefc21d691350ad1851b40f17a1190a4c274dc354e9f530d4b419743d4a410504b7fd43405a8bb7b09169f1543669367104b6d6c341cbf0bb50fcf2e344319ffc630a145d1ec088c17fb0781b929441e2659113b93667c1f83c3691401b91240812dea10e20eb7042e2f579f13d5da48c16428471029961db416d1fd010eed4a0e42cb61e4911af0e05c17351ae10af38eb244fbaf0ff098e89b1c2b50be7d0759759e44dea7b210ab33564430ae23d5064428c94261989df13abcae6c0a119105107ab34e43043940d0cc4c35941efa62dd00eedfd4c3b8a4c6911463167c23a3836d0893b52540ca43f2f0706799341b18bd5d04a35c28438e1c43910deab16c26c88cb10df26904c1c40f8c10b65882344f02298d11a98fe043ea6cd4f09518436425cbbc4b07dc0e27c1d37a63f12484b5fc1509ead500df99d643e5316c70a076c7841460628f04034e58406fa556d07a17a03c47efc3c30234ccefc2b16ef9105ed815ac4a662501073a6e6340cdcf9b70f9f14eb40553c2930d387cc34424030210854e483c4576dfe70aa17a5343bd5f6890c8a304a43e510ffd0c81ccbe41cce399103ac9a1cc310d249b11763e1942d8ed61f04ba5cf9c46afb7d701c8db18c2dac2ee310d9f948441640cf11336f112433776bcf1136320a40b4824dd0d6c3966418a0a8b9134475c5c1b5dfed71450b6a143131d39b11c0c681c49ee65b10389a9fe419afbc450f968626445a099730e522500423e0fb3b0d6ee00843d1b6d830d527bae43a1e10d7014ff5a3416912ef50f77d30ac4df1f7f1120fa1b64464252fd018321aec11f8f9f91103d57c402b6ffad0046937540fbaca43062205f5c2f42866503ae275e419bbfcff0359c79d41623b28707723a224407724db0e5be71243a2d26090f8120d7c29cdeacb078dc29c40ca4886503fc8162440906d8511ffdbf5c12baec0303d222aac1e5a23e109b032c2c14cb7a570ee0b8ba4060e70cf10d988d0c1761a7b90d1b4fe8c14f8612f07513845410c83da10f05a40741176652b09bb78a1c12a71c7703b4a1d2421fe87dd0bc72b1fc3acf50ff01ae7f654067a1e8d12ce4089c22acad1f0661a9b640cec76e5048e2c3f44daa6d790446203d42de4e41712649421401de18810789b2c3432004e250a5d8077c1b7f36431060f8f6c2b4434c113def721c2d99e5970488c83b4222fe0c311e58fd743b327cf7117384f0c23da4b8f106456f1412834f5d03a9301ec4c8dee6d0f52b248c1e6500a71197cc55c2ba2afa313bc701744d370bd31446a8fd422981bb500e5f117431ed7e8902eddcc4c40c58c8d043097da41ccdaf9b11147f46c156895170e3a42714145832af091d9feac12512a99065fb87ec0762709d05118e7543bd6d96b1258de1ec2d8e51f70efc1a07c35f9fa7900c38fffc41fb9e15018dcfe144498b1db1375e99540fb46c6104ed71cdc0657de810b038b91c01fcdb170bfd372fc50d970ed0ddc8cae402c2dc390ad8d38242b9179a90eb00670c0aeb237302c6dc79c161a464907057708c508df26b0cb5d1bdc4013effd123d997fc0e12662d11d4e338c369d2965033d6bf740629c37b041e052cc3c7cd7eb0cb131964207c7cdb0f622b10c011ed3b7085e911c407d4e343091b9448c4f64e1450dbb9dafc22160d0f12c03bc4450cb6e3b015ed32e44fd156a90191e80d45038dfdf0b5853a3417675349077fb7a544d29979310a0dc4343da0b90902577377443989ecd044fd672c0d1f425b080b0273c0858098b09ab61af44bfd598d0e7401b4c3268236906278188c2a078aa50e76a192c03e0e479101c6c66c41329df30034f3abc11ca4963 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_28 : Segment 352321760 959266239 364904672 334413897 :=
  cert 768 16384 0x4749ea1c3996c82910bdc903c1660b74b14407af5c1d95d86f0c28b476c468e59290c66655643217641b0cfba273c1bbfea8b0fc9c39f44bdd6dc70a81981840fafdae7103954d4405a97d990e648f6c44511b5430c7bf6694295f41d312df2812c2ff00f530802643a433eaa54903b1354ac1d511f19130a37b543f5e5fcf00091737c2939545d0ac45537c317767151441c63442ca62e59111bf6cf453296005074c8ff4c344c5b81048f706642760ce5b05a2a53d4038592e3074e67b3c3007393305fc5edbc1708e3410c53c6dac3b28245b1264473b41a4fd63d0a1bfc6542d81b8d512ea868840a9cc10305630a5fc220f29970b82dbd143cbac1ff00e917c4c0b3594010c989e7341bc668fd0b4e7d79c494bfae70f66a3d043175fd8b0178946f4193f186f10991305405ed8ee50f4cd94fc401d2b4909c8389c44817f91b098fb7b04152b32ed00230b2dc54c13b6d07f44284c10b6fde10e120a2d40733c09700ae7c52c53ddb21b10b29bdbc567bf5c50003f60e44fa03a05048397cc43cf90ccb045b605a4539b7f1705eed4b3c0f2c18270b28696940910c1bb01e07f80c04dfa101050bace4c44d33f8d0a4e833741fd9824f07f37588c16dc71b70a43a483c2972840d0b979d86c156fa15110dc2b4a42f60cbd30572ed73c20a2c7c5106d5708433c654e3065d00da40d1001310d81021e40c6e02d9012447564308224bd0ce208aa41ed994811598504b44cb94d9b0f6b6f7744c7a8ccf051c6ceb40876ed650105c5b6c1a6140cf0c203a8040c8f8f8d0772e30f44dbfb46305fe322143e7ccef30831c3adc0e42063d0ba8d425c05c5169d0674bf8fc242c24b1107e12abc31a0e2d10faa76eec1cda99d50066b30a406a4601311d1f38941355599102f8b88ec19cdda2f004f9ab3c328694430729a006c544e4f3505097ccec564c55e10d2f888c4288d48d912c5d364c3230772111a7b2f64257ef7c5090a82d2c24f0578b101e82174181d20f3045d9cdd45173e0df01e29a3a404785b9d05bfb942415d5c6e30e2ba5a5c24975c2903df66ccc3a2381e10299ff07c07ad07a3128e7d86c3e9a5fc30c24ab12c10b05e2b01ca50a7c1177cbfd05a3e7b7c3f8df26f0930bbab423cb378d1306b86040163814503ebd99740eaf2565108a1606c04f5d6371356ed53c0e1a3dff0921dec4c3da2ca571039fe83c4ad8bbd31280546ac48275bf90435ce30c33518afb022887dec40b08ac507331f2ec05ca10ad12f22719c37b5b3e90a111c8bc4d98b8b90e8b09afc0efa11e504f23d814375c3fef0a1cc56fc49d9dfa906134d2cc0aec7d61139d3ad2c1b0b96fb030adc41c51046db906b9d969402ec34ed0c375d12c07d3534f0ac4453fc49105d070835bb56c47de7f15140abd77c04c53bcb04cb855241e60ab6311f1c639c44ef21ab0c3338e5c03b4b3a70906586a44074ef0b04ff909e4486c4c7f13d50f3d455e8c0d7140dee25c4aff087700a2aeb1c10e0ab951338a0a4437f578d50376fe7ec3a6c85a11209ddaa445db56cd10199ad244576067113450b2dc1eff22910e7a5e77436c924f10ee3e37bc1271cadd047c76ee44b2ece1112b37b2dc279b4b53135e7753c4ccd62ff0e70bc2ac2964a1d90c6c795143316b32b081f6ba442048481f09a0324b430a278f10fd67a4c40714a42f0b4424c742c13c9e308cd8691c1dec8b5f023295d540cbbaac51411fce74105a910305e9bb52c137994d70eba212943206f68714285c0d441b75b01091e8a12c4d9cc70711e6586a430671e9f10f86528c1c90bba30ded5bf3c0cf5e75d1233e66ac44551575057598cb422e3891b064fa07140c0386e3097fd3b94448a1ead07f089984165a413507688a67c19bde3df0e7d8e964344ea7c315610fddc4f9d7c530c67b5c9c2f22ffeb0f6bb6d942f7789430c49e823410c817910c62cc6944d76c56f0b8400164454c68d312bf729cc0b4ec62f133bfb71440b1fec90dcdbfa8c15ec977b1199f149c4bee1be10819c9a942c730e3b10c74c5140352f07b02fd8ba7c26c5d7ab06013c37c38d1572b068bce334287bc5d70d57f15a403e18bbf0edc6e62c2ff395510037ee70423a85b150f0f9e7cc473113430d501708429102525001114ac427eafa51032f8c79c2a61e71113ad34edc43323cff0d94b9b2403f3f1a7148348adc27064627016ac44b4473a0c610f7919004087ff09105f4b011c31dbfcd7155a2f28c0cd702cf06fec4c0433d2cfd301fe8e3a430a9865f0aa0b12640647133511f38dbfc336f4a2f00a72504409174fcb0ee4aa0144461eeff010c3404c30b38e5304850a0a401a1289508613b7640a62d25f0b2891e2c10ea99c307862f33c177535ff05ed8dbac4f3bf5530e1a61204281d379d01d8ab3c43e2e12ab0f79303b407d088cf0db2fe53c362821630d641dc5c1f9b75e7079c7677c3eb504330fe76e0645446a3c107fdb586c0f8eddb700f272e8c223cde710bf3579641ff21ff7151a464ac09629ba5022a4b7144fc0c0c314bf237041f18ab3b0114323542650249f031226fb441cd28710c2ee0cdc37a65c8b0e568d23c4640488b064751d1c239ab98907765989c0deca31f0437f134c17571b6d05f80a17c307278551282840f44083bab7089d51514238ec6bb12dca8f5426129b4712211d3fc18504d05008b353242e9e7beb0703dde2c3b39ebd309a48f4bc21d92a2b149aaa3bc2d29f737036422bd414bb7d9f051755b34387c71d90c2c893bc1b22d4a309c17370c29608dd50cca7fa1c445ca5b10899dbf3423a3ae490b76864f44b81a1d514b0563a41401e303061cb48ec200a5eb51101dabfc1299680307f0baecc135477a904948608c0795585b106fd92143cf7ab4f03059fa1c45a1134f09636fe2c2d1d038d12c52533c20bc2df91147b851c1497cff507e07f3bc2e8f87dd0487b6c0c11b541bd12ea9529c33d00b710637881dc31d8e98908441b68c4cc3f3030dad57e0c4ca7011f0431d884c42ae14290592447244116adb905051dbdc4f6c754908e1b87ac25d4967513bff1eb40e99e37107c52857413da4cd50c8d2e33c426fa00d10f83d94c2e7db78511833b7a40e58c9e50cb7fdad427990d4f0d99aa49c14d3e81300c40d61c26b01e190c1914f843206693b0ddb368f40d55af59065bf66ec0ec1830101625f2145134e2910bc609dcc28f98af30aebc09c4046c65a309cb3af942042bdf710580c13c04dbcfcb0fc6bb9a444122063006eed05c0bda39ef01666d20c4b9da6350afa87b0c3c8b2b610c75141cc3733caad0fff7c30c146dd54502a397c94382d74fb0fb51b56c264ac3350430144c43ba779ed0267ebf1c09b9b3c50ecb403cc4d0647f7104203d8c15c9266d1372077f4248d66cd0a79d36944ff55df904d10471c39b3023f09035b2ac2227d45f08636168c0a6325270c3d5742c087afe4f0c717d7dc36ac07f70bda5744c2b87bcaf1197883942aeef69103261ecd40afbcc3b1414e14fc1ca7070b054d436cc4015480f13203ce040d0cbee50b3e000ac21a973d51177c247443266295125c38fc4302a02070275cfb3428a8d4b90f98fa81c43a03b0b08821581407c008a1006cf486400c68cdd0007c415c127700cb02d53de543001b85b1340fda9445dd5dc112b2d9a14485d37e511d679584238db1e708da2576c36215da502f77c2d419289b2314b3dc9f4145ebd6d108d0451453a77a5700a6975ec1820c63509eb8e38c47be940b072ec993c52bc9b5703b5d1394513a1d030d944716c0069d98302a5a86741bf1d4990507291a4500546331509d6f2c5223017704bd6598c1e9aec19150de520c3f5455630a72649a43e57e92b12733b7dc0d21dc1f0da96ed8c501bd05f065de958c2cc1a4fd118f6139c45728f4f0b27078ac4e420edb133e983b447cdf1b5016ca404438964b9b04e2510243f4c1a1f14dd0c5cc520374df00593cffc46f538a107d23f54c0955c56b0f4fc1e342c1b9cb108c4c810c53544fdd10fa42e143e0df93b00aac4d9c3fd270ff057e763a4400fb9a7134192d5c36c241a90ce92604c01fa9ea5075ae812c0c57aacd09bb24fa4207fdd370ca27c3642614edf512ad4e8dc2ae82ae307818a6fc026e19410580fd8dc42290b8f001dbad9c197ebba30f83b8f042ae2c72d055b360bc0fef97670b0e0d86c4dbdd90d0eccaf15c0be0a789014798a3c36669b3f0d1615e4c4e28eaad0d8e8bc5c3201b65b139ed631c4195fc730132a2bd42b458edf021c5e1844e208abf11d14cce4295b88ef1317b4b7446bb701d0a5cee2642c9713190029bd9e431c5f8b3128901c4432b3b8e30edc9f9ec39a8c5fd02202b5ac0941827b14d9328f451bdc5cb0dfe1f02c0a9b53290d38cee0c3498712d02d357a640ec890ff12d0e5cb435b41621067f00bbc0b6780610f06b79b4362dd6eb0cd9132bc398891ef068d548f40714d129057f32a843365d22f0a3abaf6c29ade2910d25a77ec14262b8306967c9ec1f3e00cd0e8bc278c4dc11bcb106cd2c142d31a23b10605082c011a0ff513f67f194392d3dbf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_29 : Segment 364904672 334413897 377487584 1351659167 :=
  cert 768 16384 0x30cec30434f8f5a903468936c41eba8b70a0835e8453d02e190f5d1437c29c247ab05b2a423c3f32be73113a9f8dc042af10d11c4c5d2c4c5f31d503e0106a41330d63d11fb2eef456959c010d55e1f8c45563ed3005f3384449afbe8705d9bd21c068fe2e90cbb81b6c4400778b0af0edd4c4e5dc7f510127d0d40536481911c895b542cc5d06716219d6c43ab665a7061f2246c2afff6e902b007a7419169d0d1227e9c9c1b8b0ad315e0a33541f3973e509c5bde7c3530f49703572360c497577ab06f4d36cc3e6bba7b05653753455f0923315180facc4737ceb309c29327421c80e3101b507ac4510d090700189125c00ac8a5f14f846fcc04143f730a4c8df7c34de8d230d4f0f2644a112a9b0bde8a0544759fec51414aa1c4588fb99b08aeafc4c0febc15f0c1e78254265a426b0a306541c4eabe41503fddc7c4145822270166fa2c43edc201d0bafdb0f454a483ab1596f7c844ed7c40f09c3b959c4ae9d173087ba4edc27372e17143f509445389146714a93fb6c5316f1d70bef4f17c2a860e891171242043f4055831619a74d425836f230d7f0ca9c0ef5bf7d097408f840bccaa8b058e78b94401f5fa101bdeaa3c16799655149696ebc4643c23312fca70dc57e0b6910861c6c1c5739493303f4e6b9c51ca1cc3039f6499439b5d20b0c02bd5bc2657f6810463fdf6c4d0be23b15d942e8c2ff0a8f900cf040541958455f12653e8d442d8cd4112fea53d40e9242af0d6ea0f64227448d503710f20c55c8325d0bfc88b1c35d24d991396e84e456ca3bc5123e7898c4f37615f03776e60c27e74e970d508cd144b21e2290b24d6e4c195b0ca506d8805dc4829fcb5020fe1a3c0895dd5b003a21c3c21ace78d08d2742a42c0c0be700c48224c5084de850af42168c28ea0eb30913f2b1454b27223075b9332c50ee092705451c70407a478e50567690fc04a72b3f0fb8a805c5521acb108a42de04461044f113944894c2395387906fd5c09c3130dcc71374d2fd416e5fb690a5ccd06c44c2c9b1085a6cb6c0f4d1fb70678427c43185cd2f03f2ba0ac482b6c770e5799e7c1e4e8805013ae43cc57adb18b0d3ed73b4517ec14f02b0beec44609eb2503738de7c48a007510f6f27a14179b5ec100d5d10ec42d614df0a19d60c45645e55701a7d3644237584c70a842fd4c0c379afb154583cb44b1e5db31526f337c538e3995058e5d87c24bbe9610952b4e3c440728d906339d46c4fe295e10341e3ea44038492d14f13275c038491850358a4d1c505ca9cb147d8345c1b8e1adb052623dcc143429bf1203129ec31ef836b0837ddb9c4be4c1b30f1f631c4166380bd13e337c944c6604af00dba230c5638feb503262d01c498864971638bff9427a93373080df7afc238b468301e7d70cc3d7dfe8b0218032e412b540cb15a984cb404f60ebf07f8c6854541ce9d702fb744942954670d0de668d3434000bf702dc713ec1f1a0ac9160c5c46c4cbd06af0dbd3c3541e64bd890806237343832c4c304dbabfc41ecddc25001540e343d7fa6e70c6e759243594e33d0d6f17f3435811a9d0ce43f83c48c3aec900b463ac457a976210f89ed89447b6bffb07ed2e1cc366b716b1042db2bc22a8a3eb15937878c270a1eaf0f445510449fe08d1149528a8c28cbf8ff0aa18b28416c2a19105ed4980c2c5a61710e0bae5f443a0f2c51156a0b5c008366d30ca95bd04537646710927ba05c0227f77b0b79e998415effb330147c8c740956251d0d5ee70042a78b8fb0510c932c4c2d8e8b14f3d0394094eb7ed0a2fb983c4d2cb74b04bde7f34148051c90b03256dc43b225fd0e166ff2c1e97dfff143a40dc44d0465390c1d0c1ec190b478b0b4810cec043104c103500438437ab06d10850554542cc3989b0422fd26c3fdaf82115d1f0ddc2a7aecab099c5770c392ba2110f3e7f16c1ed8d3bf13e4615143ff7b4b50eed288bc4bb48fb71444381cc0d2cbd670cfbf5f4c39af9ae70413cbe6c55f8b49912e5b147c2f4ec0df06cee9fbc09e1803d0154a055c2ad00a6f07dd5799443a0c605108bd03442d59d6190d26fed6c32dba0d302762af742abd4ae3094e5f53402562be303e4865c42441746f100d45b740667828f06cf916340e9e67770287864cc47566e1d0f01994b41dff18f1150fbfb0c0516d3c71394835fc4540d0ad03c5f5cdc08d2bf830ba14b64c1687591507e2c1c1c1f12d9f90efe417fc2e55a51310806319c174ca8090177dc5dc32f4e4af02c3fd7cc56c6b90d115809b1c48899177014d0edec3282c2430ebef9c74397278e3099730df454d6cd4912517eb4c478c99c90e77f57344a3ae1bf009c66e5c1463fea5012b0f50c49e8ac5d0abd75a641e2b92f50650fa9345124974f152be288405e55863133633c1421d245e51480020d40e399d1514af4bf940d0878df11116860c577eaca701ba1cf34219d2a5911a9afb2c014c2a4b00907983c2a7337c9103e7fd2429657b710e3d91db403a93e890ba4cd94c562f5b2b022d8a914517049bb01567d3a43ce1bcd7039c188b41268a9890aabb74f40dc57a7905155fdd41f8266df12faaa2cc099c88f908966d58432c6a75704fb55c740138b7b90fc1d927421ca70bd01f811d2c19a61d0b13b8969fc4973b0670c4f0dd8406566f11025beeb6c1b151b850bb30589431ab20a70be4b60540f4d7d770e25c98842da93fc5155c7ed442cf1d91d0dbe0e58c25784215099015d5c18c7405d0f9eaf85430b26d1f0293815e426e781f7101d2c1ac3484da5702bd3a1cc0521c77d0403dd5d414876133100fefdd4446131630110621dc432f9e1307d1fa58c4e50c96f049df78944ac3248d0a85ed8ac1678862f0c979ab5c3dbac383066a644e419554cbf15d2e2b2c116dc8ad147668cbc53e8db750107111c4189053fb0b12e6b1c35afe55d018644ba40760c057032988bb410335ff910b6547a454687d050a90a9c4c3822fa690a43748c44c889771034be4a1436c3e1130e10d8a3c3875de1314485b13451b6f823147c3a38c2c4d174d142dd212447b41fd111b0cd20c44f5056704d3c14042f92c6971236c4344306b676910b25bf0c165bdd7f123d32b743b8b7b5b00432922c3efa9a0b15912298406f10b7515ea485341a11cd9b13244fab41206ddd315673e9642dcbf80707d89d8642d19dc6b12fbd666429d8de8d14ee5e7dc30cccd790cd240c8c1ffa8a5503d3fd62c1487a25301247570c51fa67dd0edf80354294a5f270f912694c3a13a541086ef84042a54b6a10ae69f75413c862bd0bbced98c2cbc41ad13bf91d5410e5fb0107a271aec4baa633b12e242a64259c42310c902eaac04cc7a8f12489941410cb5cb70fa84f9b43a6c65d500815b0140130d22911949e9744e81e92509731094c46c2e88310c9bff54294bc1f108ae92e3436b255fb0abb2686c0ce56391140611d1c228059fd11a45ce140161c4b708f58d88c5309cf3313da0f36448ac8f7914359e5cc29751e95056e87d1c1e9f809513f7cac844f876f1b12039c6a4497fb22f124b9371c24e86a79127b2452451604edb02bdf6e34101190b504b860a244f3f1dd90b04e98bc36d66ca1068cce9c40a151265018b9a0942168f15b14a08d1d435d007e11286fad9c1e0b25c30276af20c11e1460102198401c0f2476ef00be4bbbc204fe2d1114eff984535adf81091ae0a5404d6524b157370c741e1cf753117672e1435178e9f10589dd541cd500af0ee51ac9c3d18626d0d47486a43958099f031c6f4fc32dfbc0d1349cd2a4061b258d02e396f1c52d2d3810e528079c1fd7737b02f32e16c2af898e50e613581415f81f330276d0a1431693a4d025fad1f405859d410a09cccdc1614487d0c174a3cc1e8387a1153e33cec4b7e01270955157e424f48be9071cfd5242c21e8470a9b6dc1c2be8dbb90fb5e066c0ba08539158160e541a4bfb1f0ced16cac2b295ced157e55e94384a2eeb0a3a7c084382531c308aed80e4335a161d0a17d70dc04f512970e07375fc3d8aabef0bf55f744376ae4dd026e7bca440ff50cd12d673adc4e6eadaf13182b7dc022e0efd06eccd6bc41990c8f0d9f8242c1875fc9d14fc2ea7437c8ee9b0b2ed3a5424054a6904e174aa41191ca630ac79476c18d7d8d90036a23d4119a91cf081de74c4023a709109e5a8f2c4d412d9b1019b352411fd180d0141256bc35f3bcc507f383e6443f0992b0568d646c247bc6e5023944e3433dc17ef0666ccb8c51e0dd8b012955fbc0942cbc10ee190bf40cb87ec10f869c32455d2c85109511eae44b3593851282ed8dc2b12a0d30c4b9b49430d068c703d75c8143ec74be907219bf440e4070e70dca8e1342a510f150590f198c38a01b6b020417dcc12cfe0cb06a1417543add394b0dbfcb2ac016724830c196870443bfea3d11fdde7d429e694d713b48a7e401150b6309daaf43420e002f50e221873c1c3bc47304b7e044c07221acb1464928643bc6bb31125c75a9c02ad220908fe688144bbe56791396bd12423c5a45d1026f1d9c02aa8bb1116b3033421e7355102e9057ac13eec049 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_30 : Segment 377487584 1351659167 390070496 233261553 :=
  cert 768 16384 0x7f2a4c3c2ec1ce6d026abc3044dc8d0590ec6401b413fd06d114c3bb36c07c694cb16c5960fc56ca7e610b813109c20705a5f122657684315154e902764acfc23c6b9bf0fa257cec250dd3d9056dd24d40f3297c50a47af77c439ac1f503bb5d55408046edb10779ab6c2eeff98d006975ddc03c697c707c7f156c2ab99061026d262141813b3c308328b6bc19e3ccb909e5517544b4b4a5f0471758a411c7afc9088482a2c4e19b5bf0afd38a4c0ac251eb1482aab9c128b054b07d4066644396ce8909136214c163023eb07839697c551e837100962d004404d6d9b14f27c9343c67350711faf42ec353d7e9d0904e8b0c508942b70449916dc1f65a3eb149f95f840766e72b0e379c05c1b4acd6713553977c49f2486f0d0537a7c0b7e41e70812963d43422f7b1160f68fcc41610a090017c432c1d32500901c9243dc03acf9c10aea5bdbc0f8168530d998e7ac1e607a9d1632bec5c0e50de9d132c06d5c04a3d7fb088f1560c2c771957138f379942fbf4d5f0bffc654c39ddd2cf0fbc4b5ac17bddbc108c883c3c420ec29911841229448f2244300791ac14012cc96315155732c05e795110942e30944aa832130c29da8444d1c175b1129241b41c104b7915318bc2c08898e55142322b340641343b0650b038c0e548033172124d144407556f16c381ee4358bb1fd100e7fa7c0f23502f067a5b27412b51051096c63e643fa5ed5b0df6f52c45095723d11aa53fa4370cc5b50219c67e43165ed1b0c6c86f243850f6510a60644dc0eef3e531679eecd457e316431276b1644520baa5108696b7d4497aab6b02e0e7a345bb637ab0c317d49c1a7ca0b50e423f41c111f43a70403dfb6457b6055d01be55fe449c67d3f0d6ee9bfc42e226ed152a27e643b5e898b169ca66a44b209fc50a4f6786c168d9e09136c7f14424a2d5db1322203f41823bcab01fcec3dc1765531516b76f5ac5b3fd3dd165cb8acc20027237020f6fe64570d98a104105437c04eb818f030f6528c3c1c549b0db18bbc446dace2f06299029416c3b97d08957490411b1ef6310ed3244454b83fa515d99076c48f90ecf10e44f8ec014b69951097ffbbc2d249f87115df3fcc1aced79b0fcf224f406e0e4070ec20309401a276fd03573088c0c9b84fb155e284e423296a770c9224b8c006f200b0635608a409882e5300ada5064185799650acc7358c142b41b70821f44ac4cfee203038fbb0f445e7d57f16affad0417d7c4f911a1f686c14405c3311f688be44f3700470187e40dc060b9d0d131952d54081ff06b0e1c0044c089af43d039a367e436aa1fe103ec1a18c1ae85e030d51ee93400aa45db091c8b2a424ab086d0e46c2cb40296ca3114f5008640e5e8e0914a3c615c16fb63650534a6cf435d5fafb0d48a1fa42da09bbf0cdb54f1439ce970f000bf883410454b530c332fbcc21ffe73d0eaefc2dc42c37e710cc8dea4c189537a703f5cd4f44dee3af50612019c446e1e71f0ebb022c4504741ef1433051fc2465a2ef13a0447545b7b2bbb123e286740b16059d014ed6e443ec88c070bd1f1bdc054688f304b306f444deaa4ad02a84257c1a7991bd103d1b1ec42aada491467d7b3c22ec1c190ff29c1c402b0157f0ecbbd78c0233a2e31638703ac2b10e439064e173dc342dea9506fe86f2c5387a81d0c3f3a9cc0cf9314709a36c4cc2c20f31107fa9e40c1428627d06d05a98c3ad28e411200e8fdc1adffd8b143b565242ce54b3d0b4ac843c2bcf7a950b5a250142c388d2516c9bd46c13fcad0b05d1c96ac06ecdf211028471242cab4251050d370c45b51721f1441cf6844c5bcf9f0da450f24204e46df002f431442acefca30a816ca14150a5ad501221f4ac197a78f90f0471b7c0d9358e713eb88e240552fdcd12d4b275c13f17e1f02025a5bc56d844f30beb94cac2e995c8f0e3f4217458feb3e301bc3780c2ce2c1b90a29381541982810305f12c5ac3c1aead31452a7404400318db016eee98c52118dc91599b775c1e51016509fa2b90c315fd99112d26740c1293b3c10915e5a8c291478190beabd4a40c2a35910aa1ef33c4d6de903014f1a1440824006d0e229bcb449fa94c90d1fa4584219294b3024d9b33459d4b41b0538bbb9c51f1786b0bce8958c2818c01705fb99f4c2336dc211334410d44561060b07217c3d41834a3eb07afb5d540c1d0a210c409ee245774a8971303917442abf5c2515c417a9c4420f3530689488b43d26ff411005bb36c0de7c3811582d96644040dc0f12c4ba63c10886acf0cd12500c1931be2d1035940843ce5257f16093513c47ffb5e10399138141707c129145a243b41aa8000b12a092d3c0ac6465705779ca4c2d0e485d0108ebc240f44a5ed0a85e68ec0559d739064bb087406b8e3bb09aa7965c3b73c02501d24b4d446ea25b904e744cdc2dce2eef0e547f1244aad10f904b4affb43fd5edf10fe8bfbf40e46ee3910d05cd04323f5ea912972186c1218f61908e55f0142eabd25b12662a11c4f47b3ab04f8fbd2c454ed28113497a844183ca14513f48148c1b276ae70aa9b221c4f14ee53102f80914495bf135098d104c418c0c5f1112ef550444c8d95d1001b6d2c544f595915b08a76c2da1da5f0b5fde254540bd4090fe7615641bf45aeb0ab8838344314f98706420609411c62279076091f3c5a5fd84b0616a99d41f58011712da96acc384a23931298defbc5939c5ad11250978c3b8080490c8597af419640bfb0f09dd8241eb350e10acaeed9c57dbf18b0ebcf992420cb87c3144d28f9c26890ca30a07b73ac0bd9084309906c69c1f72a91502ea458943a44c5d30481b167c48151adf0a8da899c2c50e99504e16eb9422aab2e70e8014ebc40cab0b3019fb59cc25f2f9e702e3e41dc4e9d810f13f907d4c4ddca25f076fa74bc4c9da6f1094405fcc444ed78f0b3116d14024a64850300b5c9c27568a8d10523133c2f8f1c390ec4f07543f8c39490bda8104c1b8684fd04ec1c2442ce5d6db0196f2ad42bca2fe5119e29a7c51c83e4108e79076402fcc7ad13df5a4bc2b6bdbaf01c9f97944829a653001e7d1543e397da914953cf7436676d710887d763420ad726512865827421db78430ae8ba0c42e55114f13c79bba429556b37123ac46fc3b45756b155504bc40c5a98e31449de8bc238afd190de5e251c03582fdf0d70fa0ec428860f7072d1934c0a6b7e370e05308541b588b370fa628d5c1051b80509de6ccbc525f11a90e46af704079bd6dd13c5abec4123562c70da424ca40e9cc39303c9f5b6c09fe9ee1140818e7c290533cb16759f8041ab7ec150fe83dc1432d0c069066fb9b2c0f364bef033efb9844d1d66c5005ea533c3a30eea7040f7994c492bb0e1010b01d3c0cfcfa7f069936f04398b24b91321b3a3c2c8601470701561941a8d761d0dd8e8c24294617bd14901db5c26981b210b3eb1d1416e19875000ce51ec294ea3d1147591e2c418c8181038424d8c3ecb879510178edac43a522891561f040406be1ee50739e8874471ea40302d6b3c040c481d9d147a51a7c20318189095126e0c3b26f4930d9a34604227cf9150990af9dc352bebcf10458865405babce90d3526b841b5188dd15304048c1427d287028a04abc2b85a95f08e273d244f9e54910aa781a8c0cb1a07d08924a5cc518cb6b11236628b41f4192290309a604435bae12106179531c206e3bc30c47de31c177b2efd0e0bc9bbc15f61dbb0bb049d2c4627630108c9b1eb42e5517d11663f0d0c007118db0dbd4519c58baedab0cf4a2e643d7bfec10d69d334c151d6fb301b0526cc0f9f11e70ccbbb63c14723d510fb58d6341f170a2115b68f4042ac028db0e63088cc442c16b904adc917c2263c2731252f744c2573311312846357438e3c7b300a6b05cc1bb492d5003c2e41403388c6f10342c0644700f65b0c61c30243ca43f6b0094e248428f391c50253841645452be05157cf1bdc1dd8bd2f096dfc33c4fa68929054d4943c314941d50330fd2e43e2179a90e6d4778433d31907159af3c8401a8c733033edd9bc1a6417d30c02294d41291e4b7140c49114373bcc39071fc91345603743d0f8e7d2e451a614a314e67f8f413f034030596d323c34804dbb0ffd3fc8c1c6f9f131366b795c51e048b90cbb55114010071b70678804dc22622b8d106eea9b4242d89a706c049e940a1aca1b0fbcd5e3c027a191706f661af440814a3d0bb796df4552e1c850f00516f444f11d4b059f854bc38d2990d0b525b9d44495698d03d04fdec30e4498d10c8039fc54a201150f471faf41d00467510288f29c373a815d08230a734076601d3016ab7f4455f2a6f31415db52c57bf122113cabb60427463d530f7d3376c1f6bfd2302f2baaec3a51d0ed03bdd0e4c38288ec1159adbbac232283dd0d5fbf7ac15f80e271078deb0c3c27b0590dfc4b90c309f4c7702827539c42baf6f90afac1b2452a79c8b14898bff4040b9355050c82cec2c8b744b0aa5641dc02ad2ad50b966df3c31ec07c305c40920c17d380330041014e40af8dfe905c2d5214422bd6cd0b4fb8aec5090ae9f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_31 : Segment 390070496 233261553 402653408 1093762865 :=
  cert 768 16384 0xc6b2f07c5f46b8bb10cc7e6444859f5bf03a8f92cc1103a54b032e0a7143d8a722d06a7f8c5c381f56a101fc51354452140ff0740e84a438dd8fb5126f291dc586810df0be6e919411586e0b0bcf556cc53ad363115a86c5dc5ad48e9f1477305dc3451839b0f37c50a4555a78ed0d837c0341e1330b50f24c80fc315f8cbd0312cd5c4505566ff0370a4fd422edbe17094419ab45481b6bf0f5967fc44662669713b4d32fc2edfca81120fa18cc299d7227145b731940091d92d09b848bf45349f26913dc9e4dc49961c790db2f573c5b6a912b12669412c2d9c0a4316519417c02f9f3b11789c4c941087ca5311099a8a43b6ded390ff0c83fc53f80da70879f1a8c25e99cb50d241350c0e3ed6751223af1a43e5592cb1008c43441de3dcbb0898d55cc104c9f5314fdbc344250b5403140d7c8d45d14ec3f10431374420a8730b0a7eddbbc106fb43d04cf201a447f85da5018f1711c3495984d06b0abe8c282ce4650cbb5e4045a40112310e84dc6c0041377b131b2e76c5e53ef390ac7b695448fcb02b091be724435c6151308369031c2f319b3909a124bb4144d5ff70b050d8e4213e92b1085bc5a0458d58c0b06ef8408c57f5cf9f155e532b4293aa27d10d3296445f3e9d69084efe88c53046a311074306d42facec0d072c37354248552810a5ca8cf4269de4590f7c56cfc5dc79d21071dbcd0c507ac8a3037f2993c5e942ff7153bd5be412007f3b0ed293e4c502a91fd0696d561c4eee61a70275849b40047573903d2c0ddc300ca94105700fb1c5436143302da02a8443b2d073115b536bc5a58165f08580d51c3ff09f37094e347744513f84f118c4dbbc3b61bc0112b7fb71c2f8384a1118a357cc4d92f74b117f1f07c080d65531020494642d7532270e41f561c0116704903829302c1fcc63fb0f35d8ffc2096f3c302f45825432e1a6b512fea46145643c6650f15ebf644b3f44490e01a4f3c51be38370509c180423f664cf020ac7b6c0766c53703b88673c28fee6eb1229dc07c3fc608fb0febfd62c063518390f1b55e14569c0f4f1188dbe7c11b99fe91689b74841174102706a9083e42f1c2f870a90935dc0e84515f0327b4db4042c4def13eb060e41af77a8b145892b342491740711ce23f0c2d0e2d1f0559d4f8c4ea86c0b060b3db3435a253cb103c349cc1d342da50956102ec2fa8330b16f38602c07d382bb17166381c45d7bc631349fd72c4911529b0eabfe37c3fba31b109a8f4d042d1cc9d517c8f332c15c686050789ff7a427e114ad050fb5f94277120c1123f878c458521157024ae7d4c220128e50814305ac0466907706d87ebd437d1bbe309d936cfc242655ff0d4477b2c1fce5ee5070a729440c32762f15a1dc2fc0dbf7d2706cf87be44492251706365cbe44fac78b70febb2c5c15fe54d90e24701f45090bdbb0f6ed6e340739b9b70e39a686c3a4c79810e430dcb42203601f132f5f0c41145892b057dc60f43fc45dc7127c6a8c40ab47e19171941f8c3c7652cf14925ded440725c7b11656ec54558fda311300ca70433c4d09916f87d76c32a662db14648627c5d7b23f907d4c5aa4566f1027059288104157fb51f0b8b00af404045b950ea97e5ec5617e11b11fd8736c170324d310f9f58140c93fc670cc9fb2642b75ae0f04ee94b1c1e884b71032e5384c294308e70dbc9fd34265ceb911236dd6045738aa63039bf0fd43e089fb10505918fc47ed8b4d12da1a54c2176ba8d07c247b0c53eefc7112baa1d740e4e4e131475c6d94329810470a8069e64265cfe550c15080ac22970c7b00427a184407ed2a90d4e01d1415f4fec510defb1ac4807560f06f2a03ec42e02e7f004084afc3f90de3b16ede7c2c4e6c74ff0253b337c034edadd164b8089c529e379f15b257564554811df0d2bc3a94555c5959141f0c91c16f2ef3f03806cd5c389ad55506d06722c3de6bbc10854459245ce616fb14d0a2054239bd3a91559588c45d57cc01039fc5a4c0b533bf315edc8bc43c3622bd106bdb46c053abaa5009ba0c943c0220c70576f6bdc44ec627b144d5e2cc5c33e0071735716745b72ddeb0cacf798c562bf297127d7ed6c4c07c9d908db374e4337b70a10fb1b1f541ef467a50b81b43ac1248118f1479ac61c1872253712a6e36545aeebc8f0dba48d74431047570a67cc5445378ff7b0427e4edc2f332dcf0d94f5f1400f9778f0938857f44391303b13c3a08cc523c0c391074009544bf84dff08499581c2de56485173010c3c43aaba7b0eb589df41dc3949715c20827c14b300e311bd9a45c171e2e7f10aa4b0a43438cc910be1df9242cd9b96d15bcd7f2c0ff3c273083c1897c3aa6b1d70d6ff3aec0427f6ff17320b38421d00d03065794dfc3c6ca69906727eb8439caeb130330407042e9dfd6b083ff1f6439c9486d0a0f23f7c36b0a9e50a4c8f7b4238dcae10646d899416dd861f02e52ee4c51a1d5bd0b32fe2fc23c97ddb16b14755c45b043d104b6527843965c15917347d79405f529e1164e3a12c5a674bc911e423b04543d96fd05ea7aef4398623550f11e10645497f5e10a811039c587a47c70ae7c7cbc05fc015f169ccef7425cd18130b1bd37fc3e37e7730cf5f4f14096ff8ad0076941dc1ff24d290992299345b1779b305bb80bfc31c770ed03001b32454995ad70328752f41ed63be117003f1ac0a764da7001ea6f4c565757bd03db4117c14396e8301c8e9cbc030dbe19005196cdc49943d690751373242eabe9eb10614fa3459ff6bd311ce9f73c2e585d0f13d3df6cc3ab43667019f31ac400625e670b1d1ce4c59cf2d350ec17dc1c46b24e910977a30dc35e43c9b148958f0c4e9cbd151228b3ff45b8ddded02abdc15c0f56403d0fa996114088f08510fb776964540a0c2311604edf455bb036912f6cf12c505d66a50a32f3754317410b90343ebf141cdc2087162e8cf3c4028e16f0687aa3ac3d2f4e91079f91c0c2e28f21b0cd962b24202f3b250c82a27c451c28f1d10da28cbc40477fd706609366406c20a9f0417fc6c436f56131027fb6c5c3324679f0904a427c1df5f8950a802be0c260f7cb712772ca9c0f86e797022d6703431639eab0c5bbca2c233dffa711f9f536c1b5814b10811f578c49803db50e20ae7b42ddf766702da6d00c27311b4303aac75842b18a5710481fd4f452668c7504e76dc2433d6994b1360a46543583f0db16468a4b44c0cac8b089eccc5c480ee9a711ac761541eaf3c6b06202f98c2917173f10b8bae7c085cafd710c9a4b8c16bf9b2909865b2e442e22105171408a1c1de38425140531e643c3efbe104ae4d7dc19ffafb112c36baec2840c39901a3ea424578d866f0b6bd1e7c5a5fe41f0438017f43e3f5dcd14ec690d4403557cb14d42172c10544d1f04f4221e44284b41513c6ab4dc4415f4710fbe2b5444fcde2af078602824277a3ecf0f3c1c12c54c6efc1162f2e1540484c88d0a5f1a7ac1195c35716d5a71243666ea6913bba3b0c18c3890d00e0f532c425064bf175786bec4408000304ff47ecc45c3ad8707c6cefe426bae96d15d931f1c20121f610bab4c1a45acbc91702c053d4c4bd0949d0e8ef2ffc33127fbb0cc1b3ddc1aaf69f90f5b22da430099a6f1388d83745871a04b0ec5dd00c05d5159f0b47826b4210092af027acd72c3cae0f330d26440bc27bb96c5109d9893c3e1170e308969866c4a55110d1309c16a41059cf850eb39f9a44e3dfd5903f6f39c43e04e4b70fa462f6c1c8264c71376f6bf452970bd50723596a45a1009f504e515f44399285fb028dbd92c4d852cd30e0e39dcc0b18b96707d76da4445c5605f14fca9a0c17c4932112ed29b8c34adaf3b072094ff443e9f96711daaabdc0ed5fc370fe02fde411b26867135671d4c2d3ef0e90ab90f31c403a033b12ce44c7c2e9e629106f067f3c05ccdab5161b6c05435acec31120953eb43599b2590e94692ec595e2a9b0df4aa5d4341ac2ad05cf21cc41b888f8509208264c2bce8c310086650bc02a926691127f7c54052faf37093d0d7d441988bfb03f59059c49cb592f0ee22656c3730141116701594430c620b90ebe445f44a828f1916f4c479c4ca4b63b0d99d3874015e79310f915a4e45bb9182d154410fb439092f9506d04f35c36b82cc9007fa3f24538dc2cb0aa8c565c539604af0943e5bfc0640c1c707f1d693c4d6646bf02a6f15cc4a0490ad01a6371ec0f0f06410e8a8ce640ab21807048c2c5dc1498e3570143093c4477fcd77101e5351c322b9b8f018a026ac1f00b5c71287aab9c31c9635b05a22e86c38f4dcc300425cff4495b65bd06349c47413eb3f2b15264d29c3b202bdf0433c5954507e3c87159d7952417bc8ca90e0b64aec3c0795b90d1e4fbbc2079ca0b1611de42457716dd90ca758e8429e8ac5f031ac814433039f490e2563a0c3dfc028505e1c4cb44ec644ad14f7a04dc4e687f2306da366b429441139003e1bacc1af277e915d0ff0c40de2d0230ab8bb17c097b581f02fed853c2f8adb911475953fc3028dde70c9ce19fc1e2b795d10fc4b624582988af0cc5d46b40de749f1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_32 : Segment 402653408 1093762865 415236320 423445749 :=
  cert 768 16384 0x9691d9cc29e86bfb0dfdcc00432f8677d185b654b40c592c890e14cc97410f8ced30e847f22c5598f9a70417cdc2c1f5d577f01f77fc3c149eef610e4398bac4ccf6aa51617d94d432e35dbf06e2586bc56579a2712e132474500225b50fe97292c2ad25f65122ba426c2ad0d08d1425207040ac8b065119695a74133ca8e903362dbc43d4a45c5002b39ffc10e3d4171662a79ac5a893615153a4c7d410fcac3d09276bc745e9a289517138b04433dbdb2316bc8533c1b0b576101ac235ec444a2bc90f08ff1c4096591e908e07348414a976a7176e44dc434f18a5703cd0ba3c272aa08f00599f4bc33618b850987a4bac347e77450507a807c46d4f19d0d2bfd5644ce6ae5100eaf83f4436ec2bd124c7b3044d22431504253ace427268df3008f4696c1e7be23110d78223426b66f550a6b5bbfc4a5909ff07ef3dc3402603d0d0768d142c5a6f8413149cfe5040cc3947915bea379417b5a9890102efec44f3a6b190b0f9d2dc60b499f7061a7c28c179abd1d00334320c1f7cbb0f17cc8cdac2b2a66f905aa949a453eac46d0a336787c250641990a4db0f6c1b5b4f4f11e0f04745779542507d9dff844c5a9a41144b05a3427092219104cf4264452f189d0f48aec1c0b8871a9151d946b45b0aaf650fa75a8f44e76aff317111d44c34602b2b10634d0a424f8e009157d741d40247e1690b721bd245c76f875055bf72f43f6ffa590d1961eec3826160d1275599fc34f8c8d5071f11474550921e10560fedf4591696ad129f67dcc426673c9189dc1d2c1f081a4b0704df6541c2ad66d0582758944173e467055ad8104471259c9132f148dc2d9b3d7512d187bb4297fc577012c3b32c0a9232290ed92564c02ddd8f711d06ca7c6125e35d0f6fbaedc24a1bf4114f107eb4212ed89d015c7804424bd76bf04f59fd0428377e9b0199c5dc44e301c770148ba21449c17cb30301b94144973f099103ad07d45e48a40105be8c00c1418f3db0aa51e2dc516b88fd12efcf9f42ce0021d12392d1ac033797ed174e6e524456cc6e10c8609b6459e6b5e70458883a4042a92af0a1dd3c34012ab13513c15dfcc20ccdbd717603303c1dc7400304eac901c3a30135502a6122dc05ab13770ee9ababc5fbcae2f178e59acc2147e75b1060faeec326799a113b9f0a3c1b3f41c30516bfdc40748298f04ae6b7a440078329122b57e342e600e6d14aa06dbc54607ed3182dbae8c3bb27d2505d9db54c024244d1162ae78ec3ea3adff0dc32fd3459ff120d08b21d01410c1da7f038772d4c60964c090292dbe643a0aa0e314f8f967426ddfd911070f6084323dfd4f1659b4b8428773117020cec8b42373672f18281c1fc287d7009085b2465c3aaf0c1b130ee7e94070a290f0bb13516c4276125f0d22f30445e2cdfa1181580ff460a74d07073be0cbc1b670e010d1e58f24296bc1070a1e02cb44b87015b0b5da12140c97ced30dd5a5eec55f166a904cb2ea6c30ee207f175f185c40639354905e01e2042ca4330d0afc1a54c3217a6fd0db7d68fc4e20d85b094c0ed1455a6df47027d461cc2987ac6914f690fdc133504810ec5c9bac235735710c7c2211441f8f2150f112f43442539fe106ce96e6c3bccf1ef0aa000c1c0fb675ed089a8e33c00d4006d1298e26a40a4c7ad71431db2cc2acdc4710cf4b870c5121834d152884fe40027412d177516b34097094f70e459edbc05e6b943056aa40cc1471ebe9016b510f432708b290d04db78c36b1394f0944a04544b92707f04592b91c0ff15867077d0d4ec3647d11d10fac3dcc15bc224514647c38c409b9e211556e98640591ceab15cc206e413cf7ab10710134cc2dd6f4c909bc42b943f087231173a10b5c2f3cab4d03fb118042f4d3c870281c6a6424fde395112d12a2418dadbef0207f3ce4136fdff517a1ab89458353b0905ffce1943624dacf0f6189f7443105e0f06dcfc90c2fe266070cdf42eb411d9357908d34e2544a05bdff09bdf3bec0871cf31184e493b41e1834c311e8892ac476b99d712ce3d90c0fb195fd06f39a6044416bdb707bf43d9c1175644f07ae3cdcc126b291300ee197ec0e0d6b3510d23e3a4193e6e1517498198453442797088b5ea1c4175b44d0da8987241e34fb5b171b23b0444b737fb0c508661c206f970104504b594025889ad13b129cdc3f29fb5b08cb99034549b09271078dd01c42e681410a21e640c2f42ae450f477c96c07b96573138fe3d7c2f46a97b09df2387413d278b30f51337d4457a6d81080378d6455af1dcf0a9b5f3840e2a8a7b0a848af3408cbcc5b09586df941ea7454d075a0f394371fbaf5091d6b164101acef5115d2324432b8b01f0e5488cd41b51d47d08a528bfc3381bc890821f904c4b6e6d8f09195b914309e895f0d2d7ccd42b964d27045162dbc0ab685210d1a4ddbc5b586adb17af9882c60d1a52b1667b8894495cbaaf1094475743d9f4feb01e87df24401c213d07ceed614567280ff1327a950430ad6f270571ea52c2793b4b105c549e4c60a5298b05b5f54741aaf2a9f0f77e44dc4ffd00cf080dcb2e44547a38b0be19103438d6b977127df0b1c03c6a98712db8f974424bf05906e3c462c22d54b370040a9f8c561f13ed0538e39b4099fd7f3094f398245c26687109051d93c487e2d7d1647101842d671b030686e0ee45da69d41065c7cc94310e9cf108b7effd460cfcaf903e9531b442224d110cba20214261e4ab304fa01d9c2171142b095d60ef452453d730a0ebb46415ab90e1107bc3ab41fa13e7f045cb5f841a48a50b1417d6f6c0b4ed54105cf6726c2070690701a6bcb944efdd2c9035c6fc0c57db350703f05b3e41c7ae571181d12e1409ab9e77013200d244c1317a90fcd7b86c41bfd7fb01354bfa4338072e5143d1c1cc1a7358a1162d465ec347ba10702b373d044633bf7b1469e05342497572f13aab720c391ce69501b8b42444824124b09059dce4214a60db08a83a7cc31da06a9067528e940e3d5f6b0f2128ffc576a895d07e29eccc16f23e4110c6fca945eefa76f071eaadec132104b908f25480c03aa2c710c39bcfdc3db317eb0f95b112436918a7f131e73e8c466a793302950e0045ea58abd15be4e7c432a9e769143dea43c38a0808110a82c1ec12de38df1390bd4944c16d5bb09345e2dc1a2d905f05067a3f40338d8dd0637257cc0c942c8105d1b9ddc2af9864d05aeb934c2f9e305b0e82665742c4074f509d7325f41159abb114860c6dc255ed77b0e8384404285762c30eaf30a5c2616f94317a616974181fd8e501d92fdc42e73f4e70ef3ff6b404f9842d11d5555343b93f59d136a751f4370cb797103462a0c35e2923d010bfb5643f89d41d0252f561438bf18ab0c900a33c41f1916f0efaeb8c430aceb7b0afb09ddc0609bc1d04dcce8ec0225792318211a1442435866315302b6c42d5c88030d8da835411c64b4d097573bd436cf683505565f9ec5723d581065739bf4361e36cd034d816ec0000f461175950b6402ab660509140177c541d6e6b11bebfbbc3b7b4dbf0b214073c5bbdef9d0cd7835dc2e12fdd107f840dcc026aedc311d87e1542ed72edb097f65dec03ac825303807ae4c4462118d12c18c9fc530e698b0d42bd56c0178015d08efbd354444327e11484606741fc77dd90c634b53c3fc5da0100fb2d0ec2a7ea9fb0edb17e6451228589091ebf8dc58aca521100ec4b945b4524b113c7b57bc2fb0b8ab0d9f5516448ae550713751f254096298d912ca2fb9c3276209105e31d51c1bb784b70ceebcfc45a00d88f13ccc204c2afad04f08e99ba7c36393fcf16ec9c58c5917d64d00157712418b992c1057debf0406f3c69314e6d9ff41637206d06a6070b40e32159d112f76adc33637c53157082c3430d860070661a0bcc26aba0f30c58b64941355859d063e075442391c2330d44e516443eba3bf11092dfbc1c02df931324abfdc231e4d3b0d266787c23b10aa3083d1c4e40485282114b85d2840dd2d0470d457da943038c2790cd781a8c025295510a7f1caa4448510d305256143c2d25420517176e21c1fcdfd691758999ac346007fd01bb6762421f618d50a5a8ca1c3641526304bf2578c28d20051147fc28041ee89c0b052dac72c0b15f641136804bd41b0cb19306854643c4ab7b683067689e1c379638cf0d446df5414fddb4b0bc0eed743b2671090b8e754142158ce1f119a9e1b42d93f74b0a66d499407c1726713375c5742e7824370635eaca41797b0cf1151b295c1b9a4d53110d2960431003ff10a1f256f409b31abf0ec0ffc54118fa11b078b7b44418a2995b015a2646c50adcebd0f5d513f4436b02790292d5a642ba8f50b0fa745d64074494970e699455c501a64170f832d02c11becfb115f8766445ffda307024b844ac3f06659d00667d85c0fbb1add0eeaa0a841c8164f506e089ddc53fd5c510fb78d1f4414049130447481242bf634d1024a5977c1b4583a703e9378e437a47fbd15b2957e4292ae7250cdd57f8c13e4580d011968ebc50f2e07b0a86195e43ca7d90d11ae4b2dc2ddec83d1210c90bc41317f31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_33 : Segment 415236320 423445749 427819232 156105971 :=
  cert 768 16384 0x17836e2b4364d6abf011ef84a42d55eb31154ed912c0031409f07cf76b3c180e8fb103eb5d72c504c16a902390e2741807e3d5109bc704c36ecf5910a889578c49938f4307d9afe6c4c72f9890f5bafe7427392ba50dfe3566c41e1636d0c9553b1c18ea06f709f0075fc1896826504911d214291dc39d0bb8b521c4acb78bf03256993c251f257102855508c1ed4fbd90bfe077bc44a745c9174c0d234012032f9015f0848448744df70c8ca2b2c4c1787d111bdb3b4c56bf80d5171b3178441d3988916f4c7e5c2fb97dad088c1478c4dee58cd15a8fde0c5d14f3ad0629776b43e611c7114fc5c0bc5461afb1016f9c7ac3de237310b283bfd4267d26a3110a45a7c3b84204f0408ec0ec112c7faf0724e090401b0cf6f0986ebf240737787f0ccd5ec5c1748d6110e9880f4c284eb5530ee51c60c11692d7b0076c56dc62ad3faf0e0ebb89c5cf601eb15756ed3c0079e7a11706c586c039072f90f60a1bdc2332c58708c98b9941665a9a313a46078c507d092518099ae04349e7e8b0e4abb514563de92513b4d432c5918e2230d577262c343304cb082a12c8c09262f3904d5dea940b94d32b1508dc7fc16d8a50909e68173416c57a030ea9a828c01af306110f25a0bc3a0602eb16536bd4431efe6b10419eee7443415c7703be2e71c0ec488a10f722bcbc1ab4d53d077eb3b6c3d13cb870d7b343745f095c6d0c1d681945e5abeb908e3e379c159587c50bfd19de44bc380991404c149c2abd3605109ae616c1cca69191101ae3dc2a5d90b712979b94c2cf81713067c5459427e7b05510ca027f45ef493ff14ac6aad416baad4b024f4ff9c2ebe9797007f048343bf3ca85175af05ec5c72ac89178d52e843bdb2a8704721328c20160d1713705db7c0f00f53111395ab8c0a122e0f19214621c1ce84ac50d1b7d0a448e7d065169a6e7a4303f539b0c50f1004187bba2d0f90ca3242c9c78f304905b56c193a5bbb14f05b12c63d68201055b488ec39bc12e304e5d5c442318b51110ec7bf4c20be72b100c7eb8043b76160712197d4b4353c607d12d67458c61a4bae5159b8e3944686640b15af8440c2bbd8cad0684f78e455d3439d125cf70540932839d02266bdd404a5c2af166295e4c2f5e6dfb0dd89388451288249015e98fe402656f1511cc3228c158c28430a84b70ac0a4edffb01236658c0b02e487086dce81414c375f904ac14ab45889c38717bbbc1f40e92dd07037d7209c4c092d7b11ed080f40600f8d90b3bf7e9457c95923046f16f0431ae895716586f1342795f4910e512bddc264f043f1554746fc3b24be7d0a7d894241aef46db0c5a03b841a141031060e2553445cd73f504dc371c46132d4050892bf7ec0165349b174be79041b4dc9f90ef12b09c404d7fd90d28e716c1b1bfc7312140ed8c15f2273b0b82d2a0c412c0ce716e44a45c5d02608b1838deeec424280d502ef6642c17bb1f790dd6739dc38661779137aef0bc06d11053115e9b684269573e718888921c31f71ac11704b162c52a0727b05710720c0cdfb401059bd8d1c4c72307d0331bb3845c5430d3070b15a54566491e30ec88624c29bb5423078b200943e0f0f5f08563976c554a246b15d31c4f4194ad80b069091a7c3338af69020f202d41b54edc304f38ada41136eded0a2126cac4bfe54e513a1691e438fecd4f0080701bc17c84871119ed8e4c35ab4071034e7faac0ef201f913e797f2422ea55850c2d1152c0225355303129b23c3ad417e5073434da4279ef93f190a87b1c00fcbe9d10783899c00bcd53116af8afec255715f314c4d671c0746690b0d5bc4dc4417eddc51872a0dfc4e3f3253125faf92c4fd62e5b0b59474b45b1e5025087f2faac17e3d4d304f6053640ce2343f103f86cec52bbfaa302852ce344da6ca910054fc98c2d9f2aab14178dfd4251efa83191a720e45df8383b181da527c134eaaef06e5c5e0c3a5b4813103589d9c015fbe6904c306d4426f2e3d9170cc10dc52db09330c01bbd3406803999095198d240eba0de90d65dfe84296f2d650207534943e3ae57511ed0002c37e4876d13e75a6d44346e7230d2a6fe644f1200ed048ab8ce41242030110cc848bc404fa2fd0b1cdb0fc63f94ded15d7cc82c643ae4111313160ec4662012510cd2816458f3d8250acd52c745a13e1750c76f4f2c3fe032310eaf67e241f7cf4ef09acf26ec143bd2b307fc6d46c28171e3b06fa5e7fc1290da5f0f979ea544014bf3917f296ff429363f9d0aa369dcc0a57e51d0c93eb1cc237d81cb100a39bac3df8c9910c26d2fbc25f9b1dd00cbcb7ac57f4ff2d103e157741841a295131d716542fed8919024171854005665bf15b62b0243b8b6643158d0588452a73ed908cc2fe1c4453aadd0a76d185c5ce13a9308aefce2c0fdb74c106b13e22c513bb5850be4c913462bc2e6714b584a5c0f343359064fb8df4306812f10cb7e7cdc1ca6c9e30b8f5a3fc1218705f18750a6f42bf2cee9019168dbc0254fdd50a11df734574ab5550abf1c30c30bfde8315298c0e41e0e308d0cefdc43c131d39cb10bc4ed2c1a703f0708942b31c087204130d9518a9c55b3ac2902e75e3e45b1099f90a8b2a55432c05fb30c2fa8ab43155d1731808ceb64187037eb16573a1ac43dee483125772e0458300e1b15041e8f40277327f051a3ad3c593b5ca9135f180cc3bbd33431757c93cc5e513935093aabbdc15aaeb3d0d1a58044313a24b31754154b401f815710c5f5236c013f901b0bf917bcc103a6cc710999099c413bf9c9003bb54d416f22ab50df210c3438d5c01b14158a5445524618d17050366c43c6deb10ba00b96410fd24c9083de8c044776f74f132cb05ec049d2b9713f0de83c1e71074515bdbdd543dc050ed07bb7cf9c11f0d3650904a3e640de0618f07d50989c4dec36c3114e8edfc2eee75a111884b3940e245919147d041bc062cee7b161aa5974266392691102bb20422e96c3f18c95a17c158602b314de3477c07e9ed3315d1dbde45f568f2d06c16f9fc4b442ffb1685be5fc1ecb52c10196335644b2d21eb10260598459a6b1850dcbdf3ec469a756f1817bd46c1369136f0ea073ec4623d12e10a92fad3c102896630c30bf8d404a4a6410d2fb379c4e088a6b091f4927c38431d81041b7eab42f068565036540d2c222d91350b8ec6f343ea3f7a907763fe14483cfeed16a5902f463ba6d69088e434cc31f69edd085663cb4136198ef004f79a0c49d5897b0296249345cf088d901619f8745d34257d0328658844f84ae131779d5f5c6069deeb11b181d7c1d4f424302f1665a431f4a7a9110fd6e5c5c91e63708e420fa41f51148f090f3bb9c59ba423103e50fb8420eb16f3000c587a4621f7f09089bfcca456b87273182fdf3742c6f8c990e55b837418121cff0ceaabc04559c88850b6ab8e440e04380f01752f2dc4d62edb300615fa1c0fa8572b07f0d33ec21f543850e9a5f0ac51e965630c6ec59ac2a9b4243188a1eeb42327975318debe4443449d01f0ccf81ea433b2ec910389b21dc3a828b7f0ab2113940b6bc8cf0c52782341c12ead300658eb543c4bd479118ec78dc5c94d1f318c256f14049263bb159f577dc56ada3a307a3834942762dca70aa3e0cbc203973b50631418c4530fa57f0651b78544fe72c8f0a21761fc202873a71879cbcdc31e1b9e90994da2944f4d289302a4d57ac13330c6917402819c396b8d510e7994f7c58fc8233151406cac5391183b092680474569489010566f77fc3859d4450e64bfb44594ee9f313c700b6c45393c35036d82f8455113089158933cec074e4efb101edaee42aef15dd0672b70c40224c82b15365958c5b2b4fc509c73212c57939435170e873bc252b61f30483758a4087f3fb704eb86e044c65da3901791bd5c0d75d8e312b0cdf6c31a39a191018791d439fb4efb0e842042c19c08c370388ee40c4b63db930ad8d140c21b7daeb0e4c60d84632bc44906544a16c573055530fd290f542bf4326b06efed3945ca535a708921fa2c1229050d03c7eda0418b99ff10789ff2441332c17f085e4632c2aabfb130fc7b7e1c5913e1dd10e7ea1ac4729579d10021544c4540e18314fc7352c201beb63124f07efc1d0c90c511cc22d143eb64993097f3613c51b032bf01c071cfc026716d911c130dbc4ef7aa11090e25afc01d9606d0c5f6875405a348dd0500263e4040ad0210f6d8b1d4397d38df12ebb3dfc1c07b79716cc490ec40f95af9169eb4dbc481d6fa113a6898fc1d70f587145d02e2432356cad0527c4eec237b1d391480ca80454d5ff7104793bc740f7a49090389b52740d658a7b147b684ac4d969d190b11a31141c3fcd1b0d904a2dc60edd831081d6ccac47896f150db22c4940d0e8f990435422ac34aaeb5504258fbe4617d21470a5ff17a453373427121f230e434f40b1b11515586417c7b403168b3980428251e97026073b7c06dffba505adc29a4606c8e67062a4a24436ec256317c607a7450352a530d6f96fc436fd6d9103e08ec942912395f05d00dfd40541e7a518b6b9b44622e364109d63fb5c193d44f5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_34 : Segment 427819232 156105971 440402144 264473215 :=
  cert 768 16384 0x8e2212fc00bbdce90e0a321241541c29d106c92da42742cd31010f8c264112168851791a95e43b4490190d61cefdc68e421631378a59ac3c407f3b00575a98c00e43d09179579cc4212397710f2e9c41c157296d300a2ab084341f607f15e2efcec37048b2d04c3ed53434d80eff059ffba04177ea63719f3c887430006c430f810120c1c5fc3010c02d480449d618590b1a7b33454173be1014a20f9424d279230b0b714fc303f332708f64c31459d4cfa508642ba045064bb250c869d1fc42fefe4907fdfa08c38cb362508bdfb99c63e841d70eda865cc46f5225702c0caadc491512d10294e0d944c70c9c50ad8f1fec0ced12d303b3a13ec240c967b0cbcc758c1590d8b918dc6d90c14fca44511d93393445a41ab71273748c4635c02b90cb41948c04974efd0916ae2243cdb38f909588f6943bc17ae1048135bdc663321f50e02c7d3c0337a459021bc5a4443e833cb011063cdc2fd9d19316d91e60c52cd069d0a7c3c8c42993d5a714ebb0b3c638828cd0c63d895c22b7b4551597d4b3411bb72ff088904f7400af9a5b117076cec578bd23d00bb5c48c5733e8c516dae5fb405286af3104c78d241375e54109772ddb463458c8d068997784364d57f11949514bc0c599807179f340e4603240e7015684f2c4beb522f02911e2e416728d3b09ac496842dc03f331746c698c243bc85d00927eab41a36599f08f5a1e8c5061ded903eb2b16c4204e0db124c75ef428aed5bd159a9f33449d040bb09de4c14c11748c3108378df5c13ace04f1008823440efbbe950709d264c3391094711dce03b45397042b15a14e5942df64c8d0b3cbfcfc1d928a1518778f93c0a0c65ab085fb421c2ca1c8f10a18968241060a1d11001d1c5c018570f516b7ea7740421e60501a2a1e8448c9f741085a758141026e7a303254a4ac04c4e8190dcb4555c17f53db502533df444e515b2705e76f8141dc18967014a6543c2d30dce9108394f1c39c967c50a0bd544c65bea5530a3aae9b4060e939912c7809245ea5a6db02b23c0644650286d0f5352f1c2e2b85b114c1ddc9c2eb4bda1125c0f93c4c4e76a5153398a3425cede8b0f6514054135c63870dbcfbeac11a8a2c710597e7b418b5e2f70c687d6ec2e053937046b31a7c183d8caf18a2486642cc0d6cd05cfa1bc467ca955f11f90784c0187d37507b7948dc2b6a7d9505cd25d246482e48d09d16a3d41acb281912b04e4fc240896e50968463cc07f7e25303a63e3940d69f38702f5bb1e42ec39cd914d6082641c6519c1125c910b43644882f04d99b1843d097869170977dac18b501970fe75e4744f89c8a10ae3b208414caee390d064b0ec3190e7f9043b5c614215bd1a312fcbce344bd4a469121d4eb0c3de749ed108e372942e95112b031522bcc553adc550c6bd7cb44c25ab8b1742fa01c1ae4e68708761dc740259c47f0615380d45e81a66507ce8150c4ad47427018fe8024137f6da10307ed88459165f6d097683ebc2cc4084b150b8742c5d64861903f16025454dfb3bd033a4d0d4510b180b0a724b1dc49f56f5b00e89d03416d468c109d5a79ac07d3482917bc806c46277d827024db74445ec53c93058dc5ef45b6010a105e0137043ca5abfb0a210ad14391089fb16b07055404e3c5d302bf859d440c265110b1830a841a8cdc7b1692286ac610234510f9e661ec4bb3be9f06d5ff8343f3b47b900ea960e40ffb89c51445eeefc07b119650a7521b8440f651e1147d934440720aad307f7beb34337f99890b74a33742251d49706d4abb540303c42d0ed0709b4259b5db1169eca00c4bbbfbf703374fe6467c0d55301d4242b4059f03610161cb62c1ecd94a90058b146c08faecc50279c1aec1773400b04dd0489c55fdea5b062a6c4f42dedf36514a687ef40d6212bd0b838ce142321f75501852c6ec3ee157b516fd142cc26734a5509153443c2d3b1e7505b04e1943b0433b7174f815445b04cd0709baf8e4461d5496f0b5d56f7459093f8106069860438c2f3e506f57b56c264d0e5516bfe134460bd3d99163ab4dac349ac18302f706b542fcb13130571bb0fc011cd0e303df4107c51dc547516bed20d415b507b50e2e74d9c2178d87509b0d23c423183d6d0cbf3768440bad6970584a62d4584c14a30b0c3ddd45ec347cb001932984620d0d190be7e72cc1690651306733bac43688fa5b069eed9a401f426e919cfede042fcef029181da0a2c4b456c5504639c68c092b8b630a80ad25c5590ddf110d0f59141533027b05543799451b30ba90d66c22bc63ab8e650de4a9c9442d136c10419304942e5179d514d20ad4c220f21271641c9e744073fcff0358c40f40d4e772b118556f9c3a9ff8a30bb77619c2fda6589031786bbc00807fcb0b5f2400c0700766b06fbc089c10f6d3530b1e75fcc0ec0a7d30fb4ed92462435a050f0c998d430eb30750edc3fc2c1baa80b916194d60c0bbbf9ed051851a54114139710c161d1ac290c02250c29f9b044f96632b12ad4a6f4532d5cf3097445c0c5b3fc1c717646a1c40e050e3700fc369345f89dd330da13606416b9469b0fcdc76ac06f2115713556869432508a070bd0bb04c0cefe92d17021fa6455e56e1104da4e5c44562ff2515f3f814402df310918b7da0a4108552e5100ffb3d44a46625702812d5943f9409af19932357c50a555cb0753148ec4a3c5dc50fbf5b0740fc980150ca54a51c5b464333146b5c7244bbe49fd0ed578eec3d2760390d015cec419f0e4ab0c52835ac0f7a303312246813c4367547903668597453d9c69d028a751b42fd43f9f032add05464d42fe30350e727c5dc5eb3b05431062457de5c710d0910c4c437804290109405e460b3557109b400c2c2e49c4cf004b00f844d01fd0b0d41646144ee0539508cc8f42c09adc10717fb1305c5a9816db00649ca5459bed233068161b64292c7d3b178eaa8a4450d9255169ea7bd428d64cff117f19274416ad5bb168e97d440ffeccb5186cd533c450d814b0464b64e4446d7835008bd00143e7d77d706d3cb02c46073a3b0b35cd5dc19049681159cb376c0b869eaf0d315f0cc20a6026f0e9f853e41bca60a3137f39dcc3df1d77f189a1a59c0352ecbd000f2b68409179f1903d8b0f8c3e355a0b03e86521c08b47b2302c5c9e8425a4859b198c6108c16ae21ef0c8bf483c25a88f3f15c1f923c0e9876a70382f03d43730317f16ebe710c0a17a2251340f83343b056be30b8ef0f1404c01d1b0dddd339c4abf884b1176ba6cc66158d071406d98cc22de59bd0f557beb429d0298f0e137a1ac0db63b25064c3b94c055fb937037ddb2442a0980110d705af4c4dbeb7250597af2dc127338190427321a43d427915131329c84344d6183058a22b44573d49d30243ff6ec12f8539904a490acc133029450d12955ac1c6c8f5f14a46d59c4b0f63790b020b9940dd5588318499d4843c965a0f028016d9c3535d7c3128152d54101eb84b0ee6b640c2f7efcd317516da4c5b20dfd318e315b9400d3b233014144d643f994c191255bc78c1941d341070287db44f1b649315ff58ce40d43572d0de9ce31c2d56c413164e1dea400fdfcaf01e1971c429e87393096e0f6e404be63691061eb58c46f62215163eb01344e22063511c35c0cc4661d28f182366f6463c45b3b079d4f8a40ed2cd0706cc7485c4a8540f7173bc2ffc567684ef17464fb54652bf9910aefc4a945357ff9700e83716c1773170f07285d2844fb9a5d10ded4523c42cfe55d08ba396740e60d7a30fe96278c6133d46d1003d2b44538fa9610f10a50ac4e27a6a10ec2412745fddf0c718bfbc49c4d13ef390f4bd870c0dbbbc5112569b0d436eebf1d1244ff7d401b2adad0379cdeec45284bcb19103f99c2633ca1d160ed1ea4076af4a3059cad89c2bdea817148c43c9c3a8d553b0168275f43e61238d120eba92c233a1c3d015b450a4642e97a10d77aba842c727fa50c4ea5de40a783d5719812006c5b02671f18df8adb40715197b0252261a44f34dd1500d7cd754335320c31361407ec637e3ef30328b79345f736159190ccdbd4664214d116853467c0fcdc0af157f755ac0553f2ed0a8a881345911f4ed14987538438221a0d03d304c54603b9e2115bfde45423277291076c869cc5633ed711700cf9bc14a4d59b133ef8f9c191dc8f90ff062cec0f3587bf17aa250d430052c7f0260fd2443323f4370267afc8458e30a670d12018cc63386ae30c5828b7445846fb111b335acc1b4079b50d9016a142e3189e50eaca0ec45cb275610b7468874294c89a104bcc84545299ec7d09ac96d8c02b0c16113675b4044c9a554b0458b646429145cef17ca0307c64a0110100420b6644c5877c7015c89c7c4c70e3cd0592123044bbcebcf0fe8459e40f0218a70d86d84dc2a45e6e70ed7acd645f620985192e8430c2d8ac25f098b9aa742e8c9e6504832117c2d2d6b191846b91b445e8454d056be62744a47585f16f506d5400857c1f112369a5c5e6ef4d100a7cdc544e48d3f509e427fa40103f4cd081fc10f419743dc30e4b5c5b40e0e12051863614b4094dfcf3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_35 : Segment 440402144 264473215 452985056 1459994413 :=
  cert 768 16384 0x83fb6ec232d856b0139059640859e2cb199a8580c0f9083f50edd2a3d435676d070685255c462cd680d02e18518c37388bdf10ee821ec10f2e7c3196041994595ea7a3156039f3c24c19f2905e0425d41716d6a70b97d887c26c6b22d04fc564cc1f1161ef1049d14f422409a9b0a55c264c10162b8b15a9610e41f714b731a76b3b6c68364e9d1887268b40adf1e29033b2fb7c46b167c70126f8d7c13e62f411a445da5c2ed7c4030f995bd4c2971d31d0171b2994667df91910d7d1eb43bfc13e918b5e65e4349b537912d57983c3428affd0935a4f845083cadd0a296c53c2ccf2bd50f0417e446160e0a519cf45ea449596cc308d3447bc1b3a63810ec7b91c41f81c03d17ca795844c0cf8ff06110617c2a2489510fb6f890419420713039ba359c38622e3d148da6654507e733b11aa9799c69eeb6ab07bee30ac33c742451765a1ad43d119a1303c2b32fc59e1d59116c15be1c0424241d10b4100b45505a7c9124072a442046597d11726539c0483be43106b2fbd4426c78cb0d5a7bc7409df6f070d57e020c4edf43ab172a9489c0f5bda83100ba52c4490246670fe69ab4c09bc59330553927fc58a0981f05ba96f046ae4ca1914a6f4ebc4cb13b77087077a3c47ed414b015969a242d9212ed104b4d8c4101b53a908476d70c346d050104bf535041d945ac5197d5c2bc5a3567ff19782506432e4ccaf0e950fb14062c741513efaa20c1764c42902859019c3b2e4759077c43dd44a3f9c9503431578403b54fdb0713d875441cceb1f1457ceac40130836902b4ebc643136151b115e233d404d299e5015fd4da44d6807ef00c62a44c14ece8f50de3500ec337b36330485553ec412e05a516c0ed0bc575c5f87182b53bbc2ec4e6df03b32a41c37efeed30324dca64280f4bdf024a10db457c43221089a0f8445baffa7714a43ec844dbb6385072fa8b8c504aaeb70698d862c658733e10bb7030242c05496f0bab61e7c1b1b508b0df9a927c084e3e3d094242d145aab02090a584a6041424276f0718bd57c6afa21c318945abf42d798a8517795f9341b374ef910487dd04636259191161663dc316fcb890abccf07c1f2e74591108c43042b3038db0b0f6270c627e0b610081fc63c51c3617b10084b6ec099a08cd0ebb3ab8c010051fd0e7d5cf1c67b6f6751106290643cf82c870b443deec52cb21370c88fde4424a4641f00cb28e540fecfe8b199170d5c60f856170d328185c078ac26d031f6c79c0a0cbd8703bdef86c69d3477301b0fff4c3c96c3410db4f6e7c54be284317791020c0eb7d1f703e42add451a641e1038c6131c38507bbd179f1de145d9e4c3d0c615b994181e8f470a0dffd24520fef5305723bbe4047f6ef3186cd763c085a4379018667f6c1643f79b0a1ef1a444848b6b702ecdc3e414837d3f04a5beefc231de67f06b920d343cf5ad7713beebbbc44e4b97918d9e11d4515a2fcd13d676884669c716f05860ea5c0407fd3b081d38ed44addb5450d8c679b4189530fb040d60b6c35475cbd0e864330c0c6fcf550f0627cc44ea35f6f17784f91443abf7771946ba6841dfd91bf1346c5c4419bc37ef1019573bc46caaef111cb8cef42b1a61b516f9e776c607d7457153d32ffc1003453506434055408775a3b1131e84442bbf43371789b993462caaa1f0a118683441ba101f123059cac0748c47506ac42b9c0e15d265168af49d440c261ef19672697408a7baa3055c2266c05f3b62b0e89b6d24664695e517ba03e643bd4ebbd0b93a057c24a8cc6101ed0d58c286b6df10e490eb1c6a18c0bd0cc55a98c60e9e5eb105db97644f6758630e909383409f1aae9183903a540d1dbf330dcec06a43afa663906fe9f9841c808ad70bad6fd444f6e31950aa6e27944f2712ef08afff4bc424914b516e19548447cf8a69112371c8c340164230c9db389c30646081153632bdc31ba6ac50d9b0264c4000bbf90a760fd9c0504eb391a5f9cedc62f7cb0716f3463045778625918d1be6c432db7c2f175d24d1428c726a5153d5f82c5a644a2d169d0f054076c33e90f33d244c5722504b009c0b7f4379f2d990b9f23a8423aa3ff70b610ad4c44d7f571154ac8c6414fcb7e515e45fbe4384bdb8f18c1e0a9c01fba8c71367d5e141bb903e902968306431e085eb0da4594fc39f092f91313d21dc5143b3c30f1f8f8243016dc5110257d41c2e9fa3191742070643e2745db01250ab8c272de09f06126f90c24f819a1049a93bcc0d48515913dcc466458e9f4c708adb01d45e68f6ad01fec08f4326b7f351848e08b4568994ef013a4738c67e58dbf0e7a10b5c4943ef390693576e421af17d90eb19c3044aab2e5714b205944213117b917c6a723c256c5e3f17d567e6c464e446b15c1915b400576f4314f5f6de452cd6ba106da6cfac5a57ccdd08fdf2adc56f37d8f0095ba3d42fbef3b10600394f46471860b0c9ceb8cc6385524909d29638c3b7b5a811407544e4307085851556a4d54447395bb105ceedc42c516ad1004757dcc08e875db10ff46d143598852d06a9ae40c5702666918a48b5642041131b14ff439340b4f96d50cb4c7ee438f9856b01e5101fc0b0babbb0982ce0dc4b2dbe090ecd56e5c5ef3793b08161069c054475271271093842c500cdd113007c94213c317d10bfe20dc507de73902a226adc470cca93193aaa77c2398e74319f68492c02da5f6b18f80b33450e5e0851483ba96c518914890ddc727742851eda110fe02ba44e51b17505f606ab43cf4dbe30ba48cce436c4e8a90d32f00a42afeb0a71544058ec147ffdf90d4174ebc054dfceb01e40dd4465ddbc77009aae7fc440af51b150d59f845060ae1918dce09bc4b3d682d00f135994612c728d16debdb6439e8a1051735865a45706b62912e5445d4348b38ef1a64d47b45affac3f0a8be44b40235a9f702e78d6ac00b1b3410cef232f4152905390c9f17c1c0229d52b0aed00aec611f6459025b7a25c48b862f70b3aab81426cdb1b111e7f9f7c4ec401cf0831b31d440bf2e7507ce6e8a45b52b67f0c1f4f734270e7a2b103219fdc1032a46f0f9502dac61c0a5e719449b76c0b24cfcb073618f8400b1caaf03756b22c60a3e6a50014de024263ba61b18b403f2c64b8d35b0143d3ba42030e26f0cced28bc61c515af001a40a6435f9be6d01ddb4b2c50ba1c930da90267c4870d025177ce523c5c58284f0d2b1257436845a470bdf239dc0a0d960d09d97ee7c02e2449303bbef85c055026450b533947c0956375f059bd2b9468d31c4303f6313fc1933bd610196aa97c60555c2502000e28420f7545b193e3bfd41777decb13c430b0c0d15b24318a36d134466520df0d555867c48b0abe1147984d3c2c5b66451040e9e341a0db29f18bd05ea468d2257f156d4b5fc5f735659000c8b7943bdb1a6502313d67c652bfcb516c43d11463e2ef3f197d4e6cc26e9ab771985fa4bc421ff6410ced5628c2c248e2301e22559c6093a97916555010c2a0322fb142d4588447ed12130d27edd6466556525028bf9b4c4a0252570e16c805c04f6831f0ef06dae42ac54db50704031841cb54dc3199428d241907784d1539e4e3c00ee9065186795ab401ed6a0f0615444ec3be9df950657df8241a98aba900ab5f02404422cef039a674145f1950f100b0c1a2c15000bbd15323bb8c4c4d8e3f0b4e6bb5c3aef55e916ce72a7c4056343700550fd4c545b8a2511866dc040b9c37f91337376544b30281504ef3fa8418e87ef302cbb34445e8b89fd0cf5dd2ac27f6084f0f2e537c411074b311137c663430c9896516f4f154c235399530dd54e55c41dbe0db0622b3ce4696625030c0818e4c1fbca44709e41ba0c18bad45d1662900140d73dc1f13b517edc5c671b77017ef284c153ecce518fd27dd42f9c82a7134dadcc41b63296b0b994ce842b5db52f1468891bc404a13c517b068c343cc58115075d927144b149a3f13242820c0ab8fcf7118b5d9ac5137015706c016fcc68430b87084b18694659c12490d1bea5fc26cc72b51429edb3c0a213a490cd7fb2dc077520811406b11bc38d77da70668dc11468c0494b10efdd64427524f6b145782f6c1ff5fd190a3794c7c18dda39d13fc1f0a4028c7a03166f070fc19c6c6550f91c087c290a156d1367681245af0969b075da707c5775ca8514c22d38468ef3afb1402f1d5c417d6f1310a0b57cc2fbfc75b17cb0ed1c5c63d819174eb0e640f13d3090e470cee409f19f1715012eeec4cd84d01081abd49c3dd3d65514988aebc2d7cb7e904f55089c199424f10a1bbb6445b6b068b132cb442c134c76db00e83fb5435bc49530280721a41f9e6b7901c5224b417645877162fb55e4073de5d706bbfd9f429f826cd159963b9c68e25e170b0c875f431c438df126f5b11c2bb3683118a2c10d41a101165147cfdbac4f7d68eb015e9300c50ab805906b19c43c187da1e30689fa5cc2663184510189a2dc4d4b014f0f12835341142828d094a021d42fc699c1175477c545e38cfb900dca3f8c316958c318a25cc4c4fc9e1dd13379e87c2fc0a34d00ef8c93c0fc38a7f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_36 : Segment 452985056 1459994413 465567968 216507969 :=
  cert 768 16384 0xdd9d8ffc41ba9d971acb54b2402d38855096e0637c3a718c850d638cd9c3dcd3865017221d8c4acd7947109e6a0e4604b917b1203600f45069cbe1059ce531c19dcbcbf00dd065ec096319890782b487c0c5501c51b3d3e47422457a7107a89ef9c1b47aff318b06b4a409774e5b12755a3dc17703ccd02fed4fec0d7779eb02e42a4640b4c22d30c5b885ac3b567587130d8e57427b945650ade7f3b404c2f9831692fbe7444d6022b18bb98c5464e3a32112da629342a0d308d12f106b740ee338430ada0dd1c6238c9d71675857cc09b33b75113fff9f45ff49ded01650410437a1846b135c70a7c6132d3a111c212974250b39ed12dced5842b930b3b15f2612ec091b0b3514837fdac423afa931aea6323c376c0f270d5782e044fc4af0905f391bf40e161c15138a1b1642396d8650defd3afc22a4dafd05caf175c6140cc6d14c0a2bbc68a4585d12e09fb0420022e610c4d593ac678f101115fce0f4c6dd7b83d0bf64ea2432b2c59708227782436f1bb9b00a435ad41d5f831f0f156a19c4a791b0f05939a2243e7d99fd02f2090341d26487f0985144e40592b13717b14ffb41d363b651257cd06c5d67c8af16544ce745cc568350ba0c68e44279b887145598cfc04e30abb0a6025a9c3a92e1c30ec3a208c2fe6d98d175c5f2f4547c80671066d3d2c305d7a1d126dffebc2ae691fb1b204beec5e2115730cca77c2c38bf3a4d04fd2e5cc0a5cbfb71409ac14c33bb726d18ee38cf42edc849b08f7eb6b44de7859f1820bfa74397e6041065d990bc1654a663001388cc40e952e8b0cf05fa4c07b21b671b1f661040ae3d2d7012cc03542aff03c91acb88ce43d200ba705d0278443d4dc3d5191ed915417dd31850d7505c1c0922cd7111ef7bbbc045f096d1655915b421a6caf106e50df9c4935f7c305535869c4f8fab4d065ba9d6440639bf718d5b94343cf143c10a37dbe6c0f9317950826c0ea403a4628d0bce6143419673cbf0ba0281c42392a889145fd84d410cb9a4f0e48ecfcc5d6284b518ef775cc35179ed518b6a662c60016b8918258694c289835af13b326784584156c715c7e6e0c1e461a95022b0cccc10da0cc71b1eff27442e79c0d110af6f745480538310e4462d44c79236d0a054d08449486e3302803decc42fff4db068ebe7ec0c944e731905d37cc6652ec2b129485f14265468f70425dafb41fb99ca71726d4c9c275b54af0e9dae75c32ba76fd113f5d67425c5372511f1d925c27589189042216f2c2582d32f1b605e3946d8d86b301d72ca6c581d1c0711fc7b8a44b673fb512436485c133719050511bad340c4045d51a45ab3bc595f48731ac0c1ae4510599a114850944c39c7cb9103379a974348bf22100e68f5141faf77ab18198f9ac13afc2d7035e506fc39110b070427b653436961d1f1ad0b14a40e72d9c319ff1c9746c08cb131406c38f4225f3819106968f1c2d18f97108f22dc545d8abf710ebb8dee4241acef10ffa3259c6b318bd108b3e49ec54c40a2703060addc6a4655630a95c4d7c50b449e70a028056c244b711d0266ac8541fc7406d192aebcfc5ce9c6e114880838c3188f1c3109d04b1457cea1b70461dbfdc672d6c990e4e1449c5c4d5ac707b22d31c3dd654a9144a5689c32ec01dd18657dd0c23432bb51985cabd41f6545a901aa035442663c889154d8db7428de83a714f51e2b465c000b10940cb3840fd952850e03caa8400ff99eb1692fbdbc2b5c613514cfd257c320a42210376c927c115ee9111b742f154383a475d1ae5d98dc677166d5136485f041b7050171aec346a4417651c916a7fa3441f99fcc108f7b2cac0744e26114cc3d40c5a4d2fa9024cafe5c5a79f539162787aa455063e1f182cbd68409959b490ef6cd2b40866639f0f16383744a5baf3510e6f7d3c655bc951147cf07d4321f2033084d6a1dc571313471ab66d2c435fd86b70e830ab141b07039917f671854342e149f16b3380443880365900a15b5cc6bbd14530ca190bdc5544003d07bc9440c513ddd6f1749b8bbc20c561031036f391c208ef8810b15007ec41bbfcd90601900b44e11250d14406133c1c6ea88d01ecdf20c67cad2bd0d4b2caa42011bb3501d9fe4ec630bdb6b07966968409a1486d153194bb40391313f0860514ec4d1bdef50ae02e7c44b04c21f167314a1c00ee63f7193fd193449193b5d10cde6f1c4665cfab1b29a919c2c6f0ba101c7b091c56d480bf187e2785c3ff89dc710d12f0344942effd06897cd7409db9337021a7391459c0d3271699e4d1c519b574f0697e95745adc60b116c06c0743515f8330b338b35c2ac7671b0aa5f2f2c61e5e16b0935150442f4c132f0f9a41e8c4a984e3315ee0967417a987ff00b37369451d130a708b9c4264370d8e2f11d5b4004025e950d1275487cc291aedcb190013db46aabe6bf009389c644052004702e7b8354377542850deda1f743a43196d0a356f76c17c76cf30ef0c18546bf96a5303e15124c654caead19e3b38f454fb89430bff9788406ad226f0f26a6a9c6d0e2e57075144b64395be20f01183c69441e2b02906a16ca9c0a296c81135e41ffc1eeee7310b7a2c87400c49f29062a870fc51d1028116e7e10142646656d0ab21fe0c60f89d810c44762940b798af70333663fc5e0e13690597844bc685057130406bfc944bdacbf90883c769c00c11db707d471c546711c1bf02cb547fc5a4af84706c2c79e44028170908bb066bc07da88350a038b8145ad53dab18597c35c01ed7fc9022bf898c15c3a87117fa5a964627955b3112a8c9746ace0bd70d652cc2467879a2d03df1f62c312372710ef13b7cc1e18f27f04c606b2c2d7a028f0279ac0c4698a8ed911fedf96c2e92901b0c2413df4020a106312bb3f29c050307af0db00376c1da170bb05d30d44c01649ae718de8c8340760eec1132b6294457453b9d16130351c69cfd19114207db64106fb0870f49a4c946469b6a3050bb230463895e4307688399c59a520bf09983c8dc24ef73cd1007b7cec5ea502ab075f5ff645238f92701ea2ecfc16b9cc5d0cc75343c086be579113b08ddc14c184ab190e1b5741a33d807013363d24654e7c2f08601d47444a69edb0795409d45cd852cf02cb63bfc452ad07305cfeb83c056bde5901e9ebbdc6901cd7912b21ce9446f2fa9b13faab25c209cbd790005d9ddc464ecffb192157c7c0497f9b3080b50b6452c865370f84a27ec0e2452e1050cbdf9445001d450d7fa1334289ad2b508ba695c469ca4ce30e97510fc5a9e73eb054a0ca04689438d70e2e7ec646cc00dc30e32c179c3323200d0dae5c20c5a5b70e1178ed092c5c99dfcb08d78e44c34756021062f984a46a4921b10ffabca1c6a7d93510cb56301422bf0fe7112bb853c0e10f8430d450f94c49925e3918e493edc6417be4b0ca540bc44bc879bb035ff3e54159ca1ad04a292b342738864904ef548e400c536870507b415c18925e470fd0be6dc4e2eea13023d9123c44f5138509cb3bf8c1b397d4d0924dd58c3ab9502f19d53f0dc1a5553271371dcf741984b9bb050dc3c1c54d599d714a5ad75404bf30e30f4ddb6fc2561a41916aa624cc0cb59ccd16a8526c4474623ad1572b32dc31525715137160a1c0597b29d06a4b10143d5a7e990385d844c1dad137516038573460031583171d3f67c5add8613081a6c7fc0e1286150cd6c88d44ce1170302688251c603b156f0532164dc60606e5f1a63b422c3549ac5b01796738c4294ce29145a2012457e1c3cb0d5f88bdc330a9dbd10aaf923c0c3460ab0dd8fce244ae0d5c50d419e56c4de6acab18ec5a9b414a3cca9066482c4c43ce004705cdea94457d6203904f11b9144370dd05173feddc462481e0101b3766bc0c33fd43144946cdc0a79828b0a2265de430f9c52b00b9d28cc06613a4d0f469aa345495ff6d0535470bc5330844d0c387be444674d21313b3705f421f0e77308aec57244aa4282f12da01edc145f263f0b48a89045967f07308d9f90741f639463024a8e79c2c58eb4312491fd0c221da75105f55108c52208c7500c12d67c2fcfe11119378cb643bd9bfd10479e65a42e76834b079d2bee4671f514300cdcf8240e1bb0110e10dc9c417dee1d909f7ea8cc35d9ad810c9434df4097980f50c5d94ba43095aef1025ac0fc4204aba250d6ff5cb412be9e790083d3f44449d47f919b3c5aa42b1d0d590a5d9471c0bc1858b0dcd92314568b80eb0c5b1307c23bfcba9038d1dffc043893211aa77490463ffc987094b7c0145103f0b7170a4f1ec2401f71b02773d54c1850abfd0f307a6d4238680750e63c431c3c1bf5630425375943dccf8d70bda723e40052940b18f6dba345d39bbd107816630c20b9ec0f1988a274c0c670f150519e966c0c10bd39031741ba40ca48989068e0b25424ad636915e3d5f7c643565d504c4e027c5daff42707b5b4d5c446f1d8706e8fc0bc33844e6906443e95469dbbd9501d2a59b44209b3b707104498c64da4b3f0ceb98c4420a59b5d10ef00b2c41b9dced1114ddf2c48a3a81b05548354468861bc715e5f0d6c5705bf2d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_37 : Segment 465567968 216507969 478150880 902326783 :=
  cert 768 16384 0x9d8942422d617111c13f07343034bbbf03780fb5c1175509907105ca1c615111b3155e8c45c40fb2dcd13c2b660c3b442f410c117ab0c35eb77e3115e778b432e0816304c834474299e690b047d0e9ac2fdd8c1d143f954cc5f52d69710270330c5c30eee10e9cc254c20b070750a66bbc3c08e0d8f514037af04518d41051bf481c5c1fb3f2eb1489250c44426d16310498e1a4672e9a151bf58946c262a0679028d8aa5c4b9022f70edfd63245ee471010d3a9d414208fbaa30545aa64c256924e1074a6f72c1c42113b0918c93c469c4d5c519544d0ac6e37891f019b1e55426b547bf03c9091c424405059094bc4d541627d2db0bb5d5fbc6cefc80d161300b1c2a5b7aa50bded6bdc2877bec51c11d8c6c6a89075b09c4fcd740fcc7ab3163004c0c4056e4c5098575bbc1452e53f04d8684cc416fc91512557913c7001d66d0416d01f4362665ab1a570939c7011166316f23665c1cdd8dcb115f344fc0970e00f139b88c041e76b89b17b5c2a0c1827ff671bc6d052c3ba84e0114a07e29c4c6e5c33146b79ff45a12324b0e8063614522eea8712f654b1c23ecb00b075e75fdc15c3e065012a65264420f46a30e8092b4c3bcdccf51a10316e412cc6bef0b82acd0c0ac167ef033408c8c44307c39172906a141bf18455170517c4c0ec9911f0ba8d7cc448bfebd30beb1f61c2d3cd3d10df8340ac4325b70d02632d09c1faf0a4b0fcc6349c6fd5bd5f0cbb6c0bc30ab2a63065acc8fc2836bdaf04ae6c21c56cb5a45061dcf5144bcedfdf0d9e0d74c4b9ab01f1bc3afd644274be2719721b424452f36f10ed8b398c0bba4b5d0e616006c11c47bf3145e09c6429ecbac70033de99c2ea5576703138a1fc0e7d4ad707e542eb4141501231a33ad7f4289c4f6b02f54d694434e67770ac99795c6121136702881158c35252bf315837804c382d278505d4e687c01dd4c6d0bf8640f44ed9726f1bb2135f40aeb34db1338ead8c1d85c6b319efc399439ae6c2710d93d3dc35b50c870ce0653a470801e9f0e1d881dc0160e7df087f0f63c0489d8f10c0558184511c03f30cde88d7c11daa9cf1c20f3db41361fae5193de2b0c50c3b89300465adcc3e9f43930cf05afec3b9089a70b3d8aabc2c0bfd85077695e3c3461201f1074b421c2adc15c90e66a34bc6e3281f10aa98eaf4355778510c478eb54460ec62b097d97d740e6be8d90af1340c45e4e2d6104c6279f46b16efc70aa6e9f5c386655070eef660ac2455fb491bbda24bc126c311d10eca4b44075cb55d08ab833cc20a700bf0e58a6b1c116277bb15f19c224509008c30fb78bddc0b6c685109a953f6c085be0931a6f1691c4c93f38f0d26a62a436babb2f06204591c191c7efb0150129ec3d01ad9d0f92124cc1c4db5e518fc015a4604453e501c8b81ac046117c315a8a940c1d93928710d80df5c6c59420d15945d3fc42f236a317c25e4dc4d9de2dd183191e7c3355fe4f07c19d8fc6298072311538991c4e4ebcb71ac362a5c1c6dcd130003aa61451bd8f6f0f5f748842624020514d7359bc316b30a1144b67aa45490a40b15a19188c45dd62e905c3edebc26b0b9f71895c5594705b52ed09894c74c5b9051211b5af87ec3470c0cb01c3a6a3c29f976550105716146ef9fbcd1a0f79e444bd95d9d1601ed46458eac4950084939ac20e77b2d034dc667c1d668b3d0fad38e4c3e68a3d1071dbcc4400c54e03051eec5e434025b99071bc031470bf5bef010b5948c5a04decd189c8fd6c673d83f50f2463d9c35c1a89d10a8aede4526fbe6b141b996a4591b93031372476f41e013409124b219f4328005850030e6e8c52a83dd7026b317b42c74401702f1b7fd46d5deecf0cda01bfc1891880316582b75452eccb7116a592cec0af94a67018789344459021f104d65675c27e576af0a12df8542af830990ea15b4846ebe5f930d17ba69c49f8a7cb0300ab0147077665915493fdbc37e3c86914cce4f4c6fdcfa93127f0e07c69bf94b11adc78e2c32362f3f169035b743243e9990f21fc0c45b669157014c449fc1c8957e3030d455e465576ba70dbb7dea4186c5e7b19f8791046e2cdd1f1819ea51c59869d8319372792c6b7f7de511fc8210c4ae41e9100b1be7442445365510232d4441801072d04b2430146c41b0b30d7d1a96c2369cee30f54eca342bdc0109121ad14e4329d5caf0571796e42dc6cb1d0cc6271ec60920c2109a0578e40adac2e11923a203412377e4703c3870c408c9862302eba056c548dff2b132a179dc114b02d710b429bac2929888b012ba1c845264b8ab195cf33f4019c3975172cb2b6c2c75c5d50e4cd7a6466f075bb05ecdae7c0610900513a9fd7441e2a91a10c7b47dc416eda2a314184e9f4688d38a713108ae2c5b82307112e9ccdec4582ddbd10ec880b4189459c5095b04704023c2b871be6d4a6c504ac5ad0a538016425a7db7103d895aec308c693d048d56c541323b23505eab51f4085bc47f1939f42fc45fbc87104b50674c03ee8c9d0f4629cd4039cf02710ea24d2455f3eeb71326748246fd2707316fb821fc6beda77f09c6035d44d4568a103a77f4046dccff1d07e5527341d4cad750e067884c3219c38d11c5f834c12343a2b0bf976d5c4694ad8b137e23ba437ed462d06e9fe3143badeabb0aca8616421012abd0760ca65469813d911c055fb84326692a509caebed42864cf5515440a3845d9ea1df073ed692451aef5730114b5f24316340b90b238a2cc27fb3d070167c64bc6896779d168ba747c6315db4f10b1ba04c3c1b8bab08d83826c66e397370c89b3ce46d0e38331b0d828ac4f403eab19b49b64c35e4183b0d32f675c228119bf1a73906dc06408cc915124168c1a1873651737fbc543b328fe3111e3542c2fee9fc1146d9871c15a02289104d1334c400918751ae7e6b844b0cae3d18515614c43263a2907abcaf2465dbe2971550dcf54042786dd118cc29841db0c08b0fc9f35e41cdf1c0316321d14c65b81a1f0ab56917446993cfd084dc72bc5d96551f0c0bb636c604219b9146dd396c3b3b341f0c725dd0c23e9a545079f58a042c88a96715099cb5c1eba9a670f6cf78743535cca70f01ce80429ed9f1b0ecbe412c4605d4ab0f1fda9cc35c9f1f919b79f1f427cfe93d1a28ff6dc3100e1f506114979c60bec13d0d0047e9c065f35a112a784354178748e511cab829c301acfa90ab49aedc56f8d547178f0a15c4e4732a30a0ad9a6449d1cb1f031d0fdb44b64ed230ab82afac5013794f16e3c90b45c29e6e30ce4df5cc6ef6a47500da3c7246628138f039a3592c4456628f1bb6381ec1dc9c58b10725406405ed0677133a4d6bc0b5ee0890afda8ffc2e230d6709335dccc589c57930a499bdfc367c942b014b7cf9c0acc15d5042201b8c5a452efb08c4f14bc4f78b7ad0a47feaf42271ae3f197c617143bfe437118e4422f40521bb5b11ed186a43870b409129b486541758077916849611c413366850a8b8bb4c5174bb13100fb08dc1e305a59097d1915448a8e3a50696109644ed740f3056d4b1ac06cf9371101e08dcc69558f4b013a97ecc4631f9ab125c6365c4b3b5ffd0bd2336bc190d94fb1bbd0b11c0afd3b0906674e4b4203b08191a724add42e3d15fd065b30f640036b06f02cb7c89c26c6a5f5186d1b7e449d641e3010116b0c410556fd014605f8c565122930886421ac4d1ec86b037284f644c756f4d1a6eb037c3cfa2793140364b7448f8b20f18530b62c1ca138371384253d45049da63092f1951414b05b950d0b47e7424f8ff590e69bb8045f45a15302569cc3c20986ec9155d7688412676aa110a134724149fb1190151c53541bc543a71acd4090c3931f43705a55e30442f1607b106aada342761857504649490c1661e831136b264dc059f260f0a28d182c22eaa0971a80c44544ab79d7501bc1733c539d37a518a104e1c62a996610e5c021f402aa241b00362307c08caed431a347abdc589af0051347b262c183a65111aec1c8ec20bae6d1054f27e844e39bd8b0e5aab4a40b7f287f11eba2cc44e5c9b01064c4df54580c6f071b883296c0fd454d707c7404342cdbbaa50cf946d7c2587b50f0f7dca1cc17351e090816619043b9d3ea305bbb328c3c8cb6fb1aab716dc6cc83ec111516511c5651390f17fc9c62c4cf3f2191b51ffb142f0321df03b62bdcc30735d4f0da0c45fc2b31f1bf066ba456410e7094506328ae5c5b0efbfd0a262cac40968188b0c6d11dcc526003df0f3a03ce42785a49d0fba713d4273a6f5915ff487640a1bd9cd054684e5c38687b3711b9db48c253189790bc7ebf7c58a185530692bfb8412db6c99048a94ae44c8cce3509e15c57c55c5bb190aa25dd1c552743c910c7b4cbc23fe2d2f11a0a9cd4432aa2eb0c2300a045ade02a31738a39dc4ae9c549038bbfffc11190ee300b0e829c120cbf1706b98c98c6de630f11a353922c4018502f110209ccc4c122cd3123c27fb4626e99a10f0d3e3e4523a82791312c5f9c3554fae918625be3c33fb6bbf074d8a05c530a3bbd0b5c1aaec406c881d157c7fdd40ce7a641 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_38 : Segment 478150880 902326783 490733792 1412627165 :=
  cert 768 16384 0x6ddb202437b03e3f0dd4a1e9430c528fb0aa87156c1b031c010026ab4b433bdbffb1806f57040e9a2e8100794a2342daa5067095c8547419b3987d1d1d6dfc42e4595e9102008d5c22aad42b1aa1168a4108aea470043b509c6ee3d2a30ef34785c2a06c35b0fdb2e86442d95b5511d9f1e346ef4e107024761884151ef7ff045d39dcc1c19cb9b06c5c898441f993350342adfa404998481031bdd05c3cdc948519b46cf3c72b2b94b16a5c02cc171b3b01044c9ef7c543990731327cfa643cf78221090d554e444abc9f9002cdd1e415b5e0bb0da6438a41438432d1996935642def0a951092e605c671226d519293edac2fd1ab510653660540d044afb153fd5fe4400a23e90045dd504184d4c0f14d5e2a44484729cb084fe949c2451a54b096f73cf45f1ba08118143a7ac3f9e043f0c0097b54090d54f509a7619ec4730ab790c278826c01a9561112b2089dc1350a8ad029cd7e541507624d0ad54b8bc409865c50cbc146e428d6c6bb18fb8b32c05b5b60319f3044c40b561c2d018b3cb6423c3288319a3837dc6b97c64903da8f81c3424b7a107aa0581c16c0c9870e4501244727138cb0679adc6c6b5334351c6810a7c1e537a5b176d8143c0460d5c907ecf7a8c414a38cf1255d6b6428da0ee100aef509c4f805583006e69b6c2413db090ffe5ffa401c34513186a85c2c213e500f09e9c65ec0224709700685656c11d262730050a6c7447a32f5f07607931432fc38210a25fc21c5a9ee00f17064074c01101583135ee567c49adb00f19c25ba24127c6edb133fb45840bddeb4f0698ede4c6c39bf3b1b93cd39456dbc27d1817e121c20304d7f1aab642bc04d9def1096ca10e40d1600390c66fae1453ae9d65001efbfdc6dc7f4590d0b9644c7277d273050bb68ec06a91a2d16f4ed83450ed43290d7ae7614521eb91b08053503c31e3ed17082f77aa41e4f59751156a6a2469d67c771034bdfbc4663699310073051c175c57050572446cc20628a6d01ffb4c846e49bd7b08a8efff462ad384f12a474dc42161aab10b75d9a64120682e50630e965432fe1e0515c64958435645aa7162b4bb9c54c25e5b1b938ac5c502bc3e31bc239ae41c4d1dfb16d07e86c472f4a0d04ca824e46ace524b1c3a72a4c17aace4304d4f01cc495032d50bf8edc7c4656712d014fc218c1f499677098542c6c17d4beb7007594f244bc9d27716ac8b79c3e392ce104ad8cbbc36511eb114d6c0e5c6917cb9f03878e9846e26c2a317524050c09af363d10d32bac46cf77dbb06eea496427ff0cfb0648c17b4578657c1086cabe8c5ea374eb0c3dd930c3c4078b105d8615dc3848f47b10fb353fc6b898ed71a1b6589c71e2eb2b0cf43d6ec097eb117187f38fcc690dc5f11576b4114274d071111523b8946d569a430db02ff7414f97b270332eeffc67695ba1123b5238c3a6cd573187a2695c6d01259d060fe356467c56c131a7c6911c14272fa11358f4f1c2bcac11f03a2b33342d9df5b917596de8c5d79ea6304f86969c20fdbe810866e3a5c13e987230681e70ac4c6d6c2b011a4fb5c5a52d06f18784a19c4768eb0118c0c655c2c2e106d17435f5a464cd366918dcbf0dc168b71e703948f1741b54895d10e3212d42ade6c81111d1a6343b60a04f066ce46c44c1503650f84dca640c406d330009a2d140579a0fd13e562bdc268751d918d399ba4681dc5f30ad59a8642ebc91f9001f2eecc320cd2db0ba1e1ad4733ce7b3023e1244c65401c8702e1fe5ec2dcceda502bb34eec11d8d637160e9f50447d9b6bf1b80a018c3a95bca3110e3d91c641491a712b31d62c1492fdc50af1565a44eb586e71b30859b40ffa6b991244e7154244c2fa50e42f08a42440f60f18eaa30d45e3c95c91a769e67c4505f46b1c1ce18c42798b47d13c3b02bc4cea47d90556e727c43880b8b0e256afc4130d92d50935a948c2ab515c51bf767cac1b99da1115b584fec44181a6b096b0435c5a4aa2c506e228abc2992e8231a6857cac0e717e2f11d3c864414f13b530522707046276e58d1bd2ca6cc6fdb528f0ca5031a407ec6ccb180f198143b80ad6119bd6c66455cd180109501d5b43b76d7a3054eb8c044be24eb5062cc62243f23058914bd65dc455150b011986d94ac5ccf866f07def48ec3f00da7f1abb2636c4a482b3300e6afbf4734b5ab10c43b8b7c5ad20989112b3d19c4561dbf11ad2e723c517a48d904a87c6fc387ab46d170d9a3546daefd95023286124048e7f39067577ab45a8321b305fd512942a24f663150a2b8040157ef711a020b7b433ae6ff900bdb670c64ee59a90ca5443243938c7d70af1d53d411c5f32f19cc80dbc074828b70c75e40b40176b1b30f3e8b1fc6c04f44f19ad7ddac41d3d8bf1b6d9e3bc6e0ac0f91516d2b9419765f9f1befe9fec3429ef1f11b445c2c34f1c37f1a33c611c6de0d9f30c80b5444655f5db109ce911d437316ffb0dbbdc7946ee2abb1051cb270c1edacc0313c15a7a42f925b0318cd0ea1c2cbdec1b1a233ce7437cc229900ad55b344db7c95914290b7745d15ac0918c52022c18e9209b0c98ab0642fda7f6704426416447bf9f5318f90ac443fbfe4bd000e218dc406f6cc51831741246c3d13f316fb0dc8c3d1b4e6f1049d973c0801a1770bcc7bb046a92ac63067a14a644c1f723318f66cfb425d77ab30f749c41c03abdb45064dc365c397a6be71c6bf02ec562a910b17696a1bc5c8aeb2f1a8bd35b403773c6712569da24696d55f30cde06f6c3473c1f904c1397ac05bf56a703daf7e2c5b05f5bd0af2d409c13c4844f1318d77e45be057f30fec19aa43e1660f10fa7b2b443611883501730e64c0b73feaf0de77639c4d02e23713bcb4d2c3800eda90743277a44c02cb611934d6ec42de83c3b0deb41c243bf8f70b15d68c4f43873b9c918315528441654ecd08ec1522c62ba0dc508d18172428db93ff05409b5b4250b6c89079bac3bc158f1fab13952449c5ffc0b39039d4fbb413a62b6f1640c07143071ea3115e7a9e6c3bce7d3f1a8dc1a0c470671cb0479629dc726e8a8f11f5fe584383317e318cdf505c2bcd464717ff04ddc6aaf7e510cc2df29c672990d500846c0243edd4287193b16b9c1cb2d3b30f394a334487fed4f10283e2d42ad0b16511a95a51407fc437f046def39c6daac49903d52202c51c6ef2904d03190409fbd0d908a25362c13005e3b146a3f3646ae32ded15df80d84200c864d1301897fc693ac21f024c1c2146cb58cdf05053b7440e57bc9b16a1af3dc486eb01914ea6bd74580d4647041a26c2c6a7dbf651a926d87451ea1c850f60af5a4008bc0e10b30d606453fc9b6716569a61429ed044d081bcdd9c573dc84518e5366ec5549954502c3754c463f375db034f04d3448dceb7510b086abc008fff61093c762846873191b1ca5bea9c431323130d9bd6bc44d755d4b0e8aee92420442bd3131b6bfcc4955523d0ae9a0eac0e26547507b79652454bb872701a3969e43f8226d70d035fe0402fbee25059752cfc514c4d330d3b8326c2d47f2751c827bd0471ac50910f469460c556bd87d0b66738cc4d84e2b50ab1ea2c44674312510c386a441b74942f1034451d40b74f3190685fc7ec052ae7c70e3c1c21c19c47bf11283c478c28a0269903469a3cc67e261511516da09c694daa4306cfd06644941e817062f2f224177307830ad7f7f740de0436d132ae275c6d982cc91ca0af9fc1d7b86bf196b532ac3a93c68b06e71c78c1f7fed9d0bd70cb946fa85f4519dbb658c199772dd0ad3aaf8c5d981dd111dfd42b41a887fd512976cafc1bbe68dd01c9280141bdc897d0dfd5e374019c9c9b0066369745b82dc611bb4b0f44367a46f51ad60e5ac5898fd351a1d70ed468ef8ff300875da9c6519f9e1082e524ac08a5c39719c2ac05c5be4e8ff1a1f6ca84128bb209072641d844df3624308ac0423c3df1cee9068e56a24014947b716caae8640f59cfc50347de36437c827c104a6c8d2c35b13b8d0da571c341c7a3c9710f294f6441a25d35065d9eed42c72e05d17067743438e5d6bf05afb24bc298ec3c919a8becfc6b11b33d028613d545eff0e4303b7bba7c5536c753069bc235c69496aa50bb41755c4a00f43f13ea59a244676d3431457c218c55dc9a0710f6935ec407950dd155fe48042ea03cb50666a143c11535edf182e830745dd0377518f595ecc5afe9cdd0e05603b4250832bd0550fa8440239e3af00d3467ac441baf11111e041e44de453b712d2989ac1dbf42c104ec664446dd3a9171b700740462cbdcf108668a4445d9c2e4b05f550c641f29649f05dc2ee14139ef37919b89fb6c01876fe31c5b8cc6c69edd1e91bedbf9f414612fd109e5dcfdc4f67700f00dbef33c637548b103b92cbd4576e492d046e3cd04655a269d0bdaf78ec392051ef0bb4f750c3008d54116dc51bd459bf37af1817a0d845ddcdeef06d2a112c4ec8c6d91aba9794c34d0bdb30f117962c2aa62eb71a8bb4d2471cdf07518f65be6471b3703d0d796d08c3b85c4c719c0cc80c210e83950bc2b82bc1a63f5870e8c03e9c35c869ff (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_39 : Segment 490733792 1412627165 503316704 1519983757 :=
  cert 768 16384 0xe5356bcc31a4f91513e35ea0c1db0608b04761522c16a3a5f31d89b3f9c23cdbc330396fbc2c4f1d9ac30717e0d1c2d5e0a47196cac0a42298ab4904b8fbadc3f6fbeb10cc9e919424fa92c50be91c94432e9fec1087acb86c707675990907d5eb474e5ef810b2c6abdc3d8e03891d8f5ac7411e682f110ff57c0c0a8fa39d0880eec9c5b86b7130c0c8b0bc411b890109ed58b146437c42b02dcc132476d10ebf0e981b3541311d871057c8fce45e7fd6af18e16a56469ad8ffd1259c1a6c46611b0100bf9b08c3dde409902ece3dfc69964bdd09b74835c48825a051a10a08cc32f2367f1c529e0dc2d09dcff0dce0814c538087db0dbe81c8460aac48b160b49b4c36778d25033c12bd46fdf53171698e361454a636a3063f090043c83f277048bb4f1c0147fde314f46479455345ca30e8d25dfc2319f3b911cefa3841577d93d0789ded143420082703352e9547565a5331182c035412584f7d181e6c5a42b9e29551bba37e34020d2b851811bd8ac634394fd0ace9fb7c2f39997f0e0558d9c4e44091d00796e7241a3465230970c21ec597d67991ae7f0dac62fee2df1bb9b651c710c127b076d141fc139bf7cf14ebe81ac6fdc43a50e1b042ac70ff95591bc460db470589eab023fd6f8c49bb97b713d54a0ec077c9baf00b05a194092744151228b2f7c313167bf03c8c762c37b0ad9b145e507a45fd6ee47000d5a7f461af27f51973c331c36d156d319e0e55b45f306a070830a055c017ec179134ad90d41806a0bf10125858468eca8391b79c718414b2e5df1c08a99243ff2c3d712ccb8444646616c11d8c98db4636156a911b9b67cc18a4942b0e0c679dc0575bf471b39da2f443f36d93063ee717474a59d7f02d635a8c57265c4d039ebe42c3cce6eaf079efb044026d9e5b0159b967439387a631091fb24c42b5a847193eebdbc3fdcf62f17a34168c5d67d3750a786f22c637c499f12772067c05e2249f167e444b44dfa8cff0d4c345fc49112ebf197bdccbc2e7ae2611c3a665241ad1bc9d173daf4bc0bcdaa770864067b44770244d056cfbfac25aa80ed0c4a23684635874cf1434efd0c547749bb12a6a2aa41aced5cb114f8dffc1c1d1b85028dccd442b2f72090303570dc47144a270f52a22944075c3a50c372064411dbc0510dc14f03c1c88547b180266c74535878cb1508e7e9c4b2d520110adc882c2c974b9d064fcdc8c75d6422d16cecb71400e70c471b7b7f3c445fc2e77034427e5c1948619919f7d3fac77298b6117331974c1523f4e30a6d2fe7c4ac17eaf18a6a67b43d2ebb1f07e2bb4345034db4b1afd81abc503397f11b02cb2ec1d67e6d712c3bfadc4144f55708bec0d2c07411e570ee6da9a41b3838db1a113d8ec4b606ef3152a9df342850ca4b0ec2c34fc3d7ee07b12f63faec5c6b9ee911f5681bc4c7035110b9cd3b8409b63d6f0ebe0b46c3618778310566e88c6baabf851a8279c640c24be0714636212c34d32d45123592b0c492a2eb51882d880464483d1702cc3c16c0a6abf4d0fb7b010c633d98391bda92cfc5fc41bdb10e8da8e451854f5b1566606e46ffc04c114c1da92c605f5c391ba533b0462547db110906125c69668c3102b9c60ec0a61f7d1079b9d0046a5a0dc118fb720fc75a5b9670d65cf5843b1946711885b756c5e627c3310c9fcaec365db56d1020e3d344237649b12496b15c318919a706a673e5c4adf60e10456366ac3f385dd50c6d6b30449338ef90263959e464a146c3069b2f0c43421a6970b78ed2f403bc8af501d810dc409c6bb130d7492d446166333906525eee40af6ad510dcc782440e7cab8b14bd0c47c36fdbf3115b33b83c6f4069e50ae5983f44fe9ba0519d4c6c4c037582d9007d8bd0c4dde9be3126debafc17b482ef12ef476cc3bf4ee871cf89d34c3d6f03910a22592c424147f9b11d2636542ae699d11a7024064385fb9851c1d489cc1df20fb508bc4d0045b965f9709a22b1cc0c59d28d000c05d9c3fafafdf17699f87c40c4ea090207bec246d09146f0eb771f5c1b6803970a09234b44b01714f0ef20db344a931b2b09d13913c29357dad0fc66ed244225e3bd11574f08c13e1fd870191afc4401a0bb510215f817c743c566102109a2bc290513b90ff963aec23e085d30e8d344f40bc2e03108251562c5dbe27a71281f08e454f4f04305a4371644789d06b0be76c2642324c245011d6a20c22dc8c5d0b29266840b64448b0de98047c24e20c970b3140de44a41b76d07912bd34605b219b15e70117c49cd71b31ac5b406c340e68c70db568bc43b17af871702093e42f5df72b198477b4c30f14d0b1b46b9224483cf0d90b378175404d12f6515bf78494570fb8591d4f03da423688e090c66bf0a402a7b42d13919ffbc18e0134b00c94a3044d95ca6d0dde3fa8c68bbeb950b368e414696e4ca719babcfcc1b5ca73f13746b4f42b9b494f17de60b345570b44919e252974335dcfe718777b4545edc8e1b0111cc6ac3f3dd4210c4fe08541d95288706be1e694663760c70e7f50194305bde870a65eff843ac7b6d90ea6fb3c41afd50931c2cecaec52cef1bd161d122a475a1676d197df010470347bd90a057cb7c522c27911172eb5946e69c2cf0021c32f433460d7d0b3234fdc65d6a3ff0f5049e8c5fb21c391462dced444346efb0b9be00fc188eb7a718b32b094678dc6ff0980e8b6c31941cf30ecf0152c4b8e17b31aca744b45b4063131c4d9ec24446a53651238b4a143fcf599f1d5a6477c4af698210fa3c124430892d85135eda7b44d40d5510efbb6cbc602cb63d0954691f462556b911cfc48bec75a7e22f18f08619462cdc17309ea5fa74589337c706c3c2294186fa5011b827b6440b83f825070e1936c3bb402330fe90896452dcb8ad0d9148a841bddbb4d0264afc645e570d7517178cc64226001591ab9abc0468904dbd16863042c135b29ff1a02536342bad2dbb1475b85f4380ef23d047f1082c1ddd9a1516ea384041eea3afb1504cfd6c313bc8a912a2de024228a369d06cb942e44231db9116eb45944062c5aab15356225401ea62eb09f3f5c2c216793a1153e583046bc610130b86d4d543b793fcb05397792c36024089177f7cbec4bda7475110bddc6c65a7b8651a4fb18d44e0115f9069067d1415047b9319a11f72c0c6836a90d7aaaacc15ac9e5506ef6ae0c7148f6af070af6bdc50c3e77b0c162cf643be00803128bc056c7058a22511a0ee1dc353a7ae70bf3a274c4e4f9b490b9dce034524cec950b60c1dc41678c0610133ed88c35061499176156bac2262727f155e7a37c168bd45d0db23ffc44eb1451f01ec21d9458c2f30314c54d72c348c219b109a6962c736757111553f99ac2996f8590a53f941c57a1412111fbdf63c63ad78c11c200c44c2e5978370f8a1fc8c4d8e92111439e4efc0636f97d00233aa9c04b5a12f191db7a4c4b0791491a8ebf4ec3d34d73d1c5998eac5cf2052b09dcb007c25c4a4090505625d46221d4831838d3a3c6b9d2e85002a4e2ac187486d3164e68bcc40569d07080cb02e452b4f22b02dd5b68c57b5c9010ecf328e4496bf9d31aea0b4cc4fcd96430ec9b5ae411f4b307016bbca7c122d6a291a84700dc7447577f001641ae4127ed6e912770598c276a3e4f006c77e5406adda7712be5313c5c4bd82110da2e51c07f5ae0904e37ead44f261a3f1aa09ebec0b09a2851908229142e6dcc2f11909331c592dd765103f473042ed06dbf0e1484c1406f5539d13488796424450b8103948dccc0af2fd790b9e01ba41b3311390f76deb7c3e03cab11848c09bc2a50b5db12845770453d1957117bbaf8641b95660d00bdcdb8446225df5173d2923c4903ca0b1a2858cc404c539410237f0e946413eb950319706ec16580f0305f40b64c561ee66100e5c23dc09d6e8290c62724640ad33eb10dee86a9c108641b50ca9e671c50cc26e1047ffd48459c8b9b70e24b7acc0deaf797142ee2e5c4dbfb4231611d139c1cc4dcf31c97263040ebaa5170df58fcc41586a30707e3d0a6c4c9523ad05f7127c46884cb9d0d740d70c19ee67a913d92b1e43de1e95515020fc9453aa3b210e766ce9c5d8a1de517c650f8450c012d51820d4d6c3b0b16051cd835c4c496077a510606ec34530d08df170ee830c480e6bf312f157ccc3932a8151508023dc38c9449118c1971d40d65bd6b023635ac44a9d9dc10e9bf22dc5eceb9e3179ee18b43f2d45ef0f433d35c699172c90ef2a45fc253370a7058f346ac0f9a21b707bab2e0c0f5d42490685e4e740b612509130b6b3fc1b60e40d0bd0522e460ce1ba704399d96c2d8af935081fa063c2d1a00f1181a1855c0b89b4d300da4669446a1347f12a7ed104013971ed0a81efc4c4c77f3150bda83e14117b97c318978ccbc514cb20d0b566b23c3ca42bd300bc37bcc3495297f16fd5a60c0cf59c0111b91d06c6d2d45fd108dc478466ed1b6d020b2fcac0e78c87d101b9a15428f0309f078afd3cc3518e0fd0032de35c60e925e510b3b2fd4332fb613149f4b2a46f7b3a050b5e6f25c3a6d45750f3f0709c5432fadd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_40 : Segment 503316704 1519983757 515899616 247431019 :=
  cert 768 16384 0x1cfea9c14756e4f2313d2c85dc1ae7e2a90f74de3644fdf9c850777db1fc7861cdf90543ea25c0b109ae117b33f75c1fe6f39b0868c6a4c031f52d70237315d44ad956510b1754f4459682fa51c8e3723c6962a603149e4c6d4406ea6f9150cf7e4413c8630916b4e7d7c2b1a15cb0c800932c4cfd6bed15bd0e2b4560f86d51704527f459eaee7d03141d72c4fa8ba6f1bd630f3c2368324b0948a5c0470b951cf0b7d0018c56ee25350214b96745276d747189d93b4c2643be710b7093da4368e635907fe216b41ace0e2312dfc7cb47167f85503f9669ac41d7361d1635925f434e63df311ae5555c651623ad0b2246b947795a8671070df5c4297f273d1e070a65c2bf35a550620a7fec4b6a10f904a5767a41566f7231e7ff1d845aca5ef102d50820c02c930151061d192c400492af0198a253438df2475118dab674387af4cb17dca65f4334bef9b0c166bcb412b0a587095b92dcc53ec4c1719cd8d58c6fcc7b270153ec70456d5545f08d4f214c02f712f71cf19e094318d79cd019f2b14412a6373d12e5bb5443964671b06668a31c0ab6f827011a9dd3c441c06b70efbd149c097f5a0d083a552f43a9b1e1d16e48912c096f8b0301564196c6120b8c701128595c15df1d9b1b1d4c16478dccebb0f7d1a80c472655cb15e11162c3896fe110aa9152342cba266505932412c47ad93f91b72bb69403ef3c5514858311c00b8b8c305ca8ba743ef8a9890d3e753e479cb676f0119a349403851b8d0cac2a6f40b52a8c50370f240c6134d86f0c69eb9c477e187271d1beb3b46bc484f50339be3c437698a5b0ae90ea140139c7d50ae832de45631bda71c056bdcc37d2f89311f51d34c681762190e27914dc6946dbdf045bd438428f3e9ff039a92b340039547f18aef514c78eaa3e9099b76694447e724f16f304afc249ae6590761a0984734a248d10ba257b4010a38b31476389044f4e23d30d3f535a4723f57650f729388c07fe53b11009629744a38ac5d18490f70c6c43cc9101b069f7c68599439049c00efc5dc998830f7f6e5dc1b5f10e300176c0b406d30a370e2b4e6bc254ac95d04a260c74512d46b70f31fc4fc4535cacb159f513a4544b62a913bdd2834541e4e97085ebc8943c5d34571baf42f34402acfd50ea79c8e43f08d4010b06b82842d2d0b27126a999cc5fff9a8b1cee5a63c1993f9931b1f1f0c4246e24810fd6165fc35c6de3113bbc77ec1e827c8516ebb50044c7d8b571d5e05c0c6d87773f0257d6bec460830bb11a742cec5027dbaf18116e64c5a56f1731e27b782c71bdf6a508c71aff406765b150f5864e1c47c5d8651143516e40675110109e04741c7065ec170e2d5045c66686d9f1bf7c734c68538b9b062f51eac61c7b16916e184a0c617e12f10f16290ec7855d62f06f3d752c38b991471d3397d5c69c06a930f32ba7540d4610550924091ac5b5d027b0a06583645d26468118a5d7a34080ffefd1833daef4127f7e5900b1df77461ff7803103dfe0646348321d1dfe03b7475ebb8451e48ba02c24d7c7bb06574a2b43d1a7ff10ea9ea24c5ef400ed0af75086434b69cdb0a979cdd42dd5a9fb0cdbd08a427f28c811215047cc50a00d831566748643ad6b55716e0342ec711229791a5ea9d946f199cff0d2d85b740349e303065d3e3e45e29890502a1f1d7442c12af316162f7dc034b05bb010e8799c62bd7a9f1949184e447b6e99508c50b1d471fc50f11c93a63cc15a1090f1bf382ae4185734c100fe54da45a5831cf1df05b5fc4f98cae1144beff6c609018230aded8e1445d7c7010ceaa48ec169f26bd1c815923c53ed831f17803d76428dbdafd1bf3b6c944d4ac0170de04cf546991390f14de74da45a293a210db7f9e9422c095250bb013d6c42249b3900b9b3d4476aebb97070d0749c6dd61fd104a6a0cec49ca158f1012bfbfc3eec883b1cb163e742ac8b8dd10e82249c44cae70d14dffb1e445aa107304471e2242900d11f158ee230c52fbdbd9083805774331fffa30362451ac1aeae7ab1ca753ecc2657ff0f188e108ac2d6325fb0bc0b705c2abf5b7710622781c0195f0b10532a75a466d5bb831535e8dcc6c52fab315ef390045ef5c3a90415ad92c2945e1c70bd8640ec48ca5b5d1e434fd5c2d373f5908a8fb9d44bd59c1b1aaae06542585c107050bbc0a471423d7d025f78014097553f91889d9a7c30b583ed0a4c576b45094e41916f5d789c411e8d511c8bcc644739d5d730cfec04f420ac20f9086a197246c04ce0d1e13fe8ac417e89a90f169aa8437bdacd90a716876c450a3a7f0bf9537546fbe99bf0cb7e0334472dcf031b78574e41236851d01b3a97fc39328ff717ec8b85c46780d35178e8b4cc0b4cb9a30b87bf84c477719f113675c7bc5cf7a4e104f9b407c32566ef30bd06530c045e857b18d4faf8c1ffa9aab1c21b60e4170083bd0178440a42ff483dd0a511f004596c3a65019f7554c656206c90ec3c1734436c486113cd1cbe47914ac01191baa5b425457813173a9edec24735cd71313e42dc3fb34d591135426ac151d3a39129c349a400501dc51ba6520243e41eb070dd38a9bc3d08fb451a22c4c14496ed5f7030d53f3448b6b0231881e8d0c194b0cc11513e3f146b785b750bac116745dd05bf30f43c9b3c784a1a0f02b47935415f1cc150424d9fe4091edde313de460a41360d38510480c44c63b250031cc609ce44c4338d914b6e7b1448447cf71daae569c6cb2104701a058dbc413be56919a7cda1478537267020c1d10c0226bf6706967cb7c4fddb78706f0e83ec4f1ec41b02d6b7d6c29ebd00b081ecb2cc3d70a7f3180cc7d747127e87f092d0329c02ce2a1508a8aa4ec2336534f154bacd1c707db72d07ae22ecc4882c7010bddeaec417629b4910a7027ac335c5f8d1b11960d417c00909026cafc7c419db8a716fd50174447376cf0891e7884130d27071a38ed94c2003a7570592994144ba5210b07ddadbdc73286f530b8c5706c2a3d28bd0dc36b3742f14b5d70c9ac40740ff2bf3309e04d4b42d2671fd0d82c6b7c2ba284c5070b896c4557bd71f154d3bc5c6bd748110ec6da72c0e4e941f1e07e576c7527a0a705d63c224615a47f304302e6343742af0708151a83c58c85d8f104a1fb5456afa1df17988c74434bff2ef1974d39bc400afb5f18c6526a4260118e718d228824663ba2b104b91255416f5931703934cc8461e168ab0b15f8b946b5464cb0a0ad493c342e94371e13df1fc469a07030d9db181c4f6f5feb163c7c1446457d66513c49f1f434eb90e102a9181f46195c4250acaaa44470d0c1a710457ffbc031f0ca70b481d0c456c6acc101c0f3e8c3af82859119996dcc49d0e0451233267541e7195c316be467f47024b219188beb4ec543c2fb704e94c65c3e3fb28910af248ac1ce7958b03a9a6b0c1d53ae071580d7a74466b658f035ea16941879140b137bb7c4c6436f08f1a5d89554616f3541074fbbc3449144eef07ab4b2440f16796d04e30e45c36b529e90a459a71c259e548d02a5bd1e4780fd5c31e1aadb6c1a0c73471c8c887940695be4718d3cddc44ab2dcf703db68624166e3bf30ac43d6043647ba71183021864647ec03f0c214c9fc2fda9b351d9d9359c73c78be102f7d66ac0d7ef0f70fc8509e44c3b49cf0bceb2a4449ad632b02207fe8c52b9902118f395bf42387d6f71bc6d1a643725c325099bfd78c330141fd1958fbbdc0de9e33d06ab5f60c5742beab08014658450be2b0b0188d4c3c4fb8b3d30ea77bf8426f91125103defdc44c5c927f17feb911474fd702d138656bf46f3f404f0bc528fe42f73494f19cfde2344e5e80d701c3dfe043b617ad1027acd30c6aec497b0e162cfec417d95fb111a1959c0ccf2245091577f24623f6dd90210d108423f1bd6f048c58da42de3316b11bff5aec11b5189b16be4ba6c6764926d029e259544d3fd3ef17a17781434bb39b91955b78cc53ad1ab106f89cbb444eb86bb18dd3276c6eb33da50985883043559f8971356a47cc0c88167f06c01a9ac63e5500f127cac63c5943059112a6871a4288ddbcb1574c8fb405050f8d1c6079b5475fb2e930a34c8f84737536f705aa620b45961a4db1b9a84fa406309faf047d5f8ac339e6739027357dcc5f28d6ef18ec655cc0f64304d1c09f880477e257251a1506d840b87312f197f1f13c311e44cd038a647a456710ebb0cf20b71c179165bf0ad1776a40da297fd192051aec6815f6730d34c612c6000d15f109750d7c41936bad177f092846fbc439b13dc5aa14645c911116910bbcc1da0a757131b9ebac383971850c433f7ec3260d4b51269546246c3d919f0a4a6f93c6866a9d5104ed030406ebede50a66294846cc7e65104eff0d94448eba651401234241c71268717e5ebb441bc2083515f525b441922f13b1d95094142aed440106ab9cdd40224a6830a13dbcac3198ec3b0b40f383c1a8962990fdbf855c20155ee714de35d9c77d2d0c51b04fa30c48b259c30409ef79c3a4f1f410736d9e0c67d075e71d92b779c23c7a4c1022f933e43dfb35c500625f8045a991c8d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_41 : Segment 515899616 247431019 528482528 866743219 :=
  cert 768 16384 0x175a6d5c43dc289c115770f65c19806f030c5008e4474ae62890b353a2a4122b605119015fccc62b1e2731289ed2ec0ce7ec170856b4c4c001f02291a7ff8eb409885ff90da2c036479088e891c9a5dd945f5f9c0d015e9f85c56cbc9250506fe1240d95107115a018a9c274882fd002c01a7c411be333117eba4a4282abffd1634874a475fb8fcd1e07cdbfc3923f81d089461ea46eb3b57f1ec6a2ccc33e61e6701310b6ac01e7a9171b8c83b4c1b808bcf1234b55e407f010f912560b4b407947de31477fe67c1062cce306ce59464446ac0f70d2fc3d5454a0e1a30f51195941f4304a70b545dd6c7aef46cd10d139454544c06790785dbfb41669664f1d7cc6dec51f3e2651793fc3e42be3c2e31e344a6e45786dfdb098fa2b840400c6dd0ceb7fdcc480019d5028d57aec007a488b0c98fbe5c0fac0e79068e88b9403eef0c11bd70fd445892cd2d0c5d25f04781e658f0f92d7e74461253c9023ecd03c2436e8e110b7fe1946aec6c1718a8282ac3edf1bcf106e488a40833ba911b97f8afc765bfee10f7d4a6c43e191cb518ed50d045483ef5107a24e5f4333229cd01fdf40c43927de17095ae75ac5ea89ffb100457cbc5438494d03a54a8ac60efabcb1163f1a9c2ab836111a9217f3c56c7ac7f100b5a524701d585d1059c15540310fd9308d507bac7132150513fe0c1b43b1fd3bd037cfbd1418d1f1cf1846d8ddc13b324ab13bcfd2b4207e823d149f94fd458905ef7011ca6294087e14170640496847797869508200b2442ca54f9b1318582f4613bb94f006e2473430d6cb810440544ec0953b93b1d135627468fc3c9d1ee4cf19442652a85002e9c3cc7c5cfab30f5ed0f6474a41bc91aa94843c031fe4c318b0fec4c1790262b15cdfe844343d71a50b58100c45ffe0a3f1e22a58945c4357170277d39b46855608505eea18c400e74bf71e150fbbc30102f551e8cd3e6c5a7e6e35153c924ac49819c1f0b8579ecc764ff3810eae92fdc52379263047cb76bc069d7ec918770d05455bf772d03c45e12c01e7d9f3125ec5d8c0fd87da31c4c1baf45c33f945120b84f1c363bb5311149ba6ec41717d7f05f99140c640413d713482760c14a1e4ab06298a6a4126a42e9107e261a41e58f8f1021a585c437687f031bac59fdc2465341718b8eafb421db502115801592c2b180177066e7c89400bd9f291bd975fe440cea5db0e1fca4d4413de5e90c869ad7c4088d9531b56553a467f8025d050c67ea44eeec093041467d0c1c9386cb0e15db3ec0935855b0a65dd4bc77e44e7f047f2ef7421aa61c70f7c8c3a40bfdc02b1de5ea44c1940822109d0c8bfc0722020f0b86d6c044d716a3900619504c5e0c0a43044de698c382b996516f23271465a6fbb1016a90e0422768691058a9e174021c675909425ba3450b1c3d516a5b35e46dcc2757173c8a02c5d13887709f0f5e9c4562ebb31d945f0cc40fdb15b19e86a2a46f227bb91bd636f34123eed2307f6b8d4c0aa50ed1115ac862c3509c71d0e70f7c3c75516b5504e95668c043ee7b319c21c87c2c21e41f0636688cc2c7f03d7001f57d3c66682f91029fa1cec79bcbea70b2408e0417865a370af3e3e143ce048770421099cc06da12af13a34f8f414490c870c341cccc09658f610653d19f477607cdd199889ffc4930602b183e167c44f92cd1d1675e42ac58723ef711e2768345476962504b6c6fd41a54876506d876c1c71ae5f9108c355fd417f3c42110ce6d2542969b685054ba6ed413d282711d5778d0c1ecbaea119be77d041f0821ff0c8b66bb4083caefb18d2c0cbc2170654709dab2cc41335e58d1455b09cc6f67cd4106434c18424dd50271bffb4bf46a5ac3371c54f4a6439e964411331aed3c1e91425d04c45eedc38e1efad101eb68245264859303ab2598c3c04a965108efd8f47aa97aff01b3b22e4297c5a67186ff57ec34321bcd0026798041e556d430337146142ed650070d96b140c79f3a3bd1e6faf034117bc2df0e809cebc30fcecf311287581c76af381519894118c327fdb1d133aac4345a9455d51263f09142f139ead09675f7d448c99a291a97a718c632e0af3126e3dfdc37afbcb51187e16441fc8dbb31e3468244412b0d211751de2c45a6928b510ede0394437043bf149d471e4305f810708d70c8cc28be6db31b5a15e646eecf7850f851160c4e2b547b02dac408c5ec4a49717a8a864c564ffe6f04f27a4ec6c9d3b1b0690f8d846f9f844b0ebd0ff347321a7f1176780acc74d71191117d34bbc5634f1e91d5889a2c6b71a94f0eb1a27fc0183ab55118f0797c18e3f217080644bfc4099063116fe350cc4d7bc61916980f094463a787917e06d72c3a3459ab08d7ffe543bb893b91dd2fb14413caf2251e4c6459443eea98902cb675f441c02ed51ac1a8c7c4895643100932664c2e15962d04c3ca4dc4d299a071c411d89420f46b0d0023c103c1a77575b0fedee87c67d8dc390ea35b1f43946844b1cf8aad0400d709110924ca43c56fd099316d2e8b0c700f532f192ab00ec637ce535099df5094725724fb07f5ff9142c2e136b092c208cc02dffb950ebf258b43d09e0f9018ac7d5405011dd30932dc0b40d6207b11bc86759c72f5eeb30f52e3d545d65e913029c1857c4844f6791ce6838fc462312e7161131ccc221271370b5739a8c457afad31ba074c7c1263849508b0b19ec324cbb5509517fb242c8aebb708f1c1eac34a859550b0fa07041c020e570b58eefec754b6ba30b66d9c5c36c76fed1959dec046ad3eba1057fec3345c3c9ba51ca46b97405c4ca791d295d104391f71031aaadf5840df1bb6f0d86ff40c774e0d81047557e442e3077cd01879f9447bfdabe91d604e7143ead41a50b6fe0c6c17bb237b009d1e72c41e6c62306b1b4c341626474503867d97c0bf5acab0c302832c23090385036ca978443e0597d0fd5c338c021d5cd911c8a70dc268eca2b1e18f105c56213e191392a5d4434ebb08b000ddf6fc1b0be4bd1238276e46c40f01513fc7b7545dfa31c904d8c4dfc713bd747143c96edc102891890c4103c54736b50611ed4fee54252a346b0a88a5b64153f08710bc8bab0453a5b67f14f3894a45cd8b9091a2507bbc15f6cf5f147adf1e472ec22bb1cda75bfc44ed61cd0dc947a143a7e043f15bb1db843d65cd1b1eb4923dc43e511730fa1ccd0455b6c83314287102c187e433714c92eb5c16e9cd2919ccf9ccc7014b0770083012e42823fa8f0ac99505c3558daa30905dcd144620b8bf09459d3cc6f9003ad0d95370343d83e4df156a431fc29a92473176bdde9c5a7e02cf0cce8102c383a00e50bd42648c43041f5911bfbd85c39878d4b164fdd6f405b7731d02d712404163e22cd0254a39ec36514fd90811c4efc332d5adb14a56de1c1506dfdf1c4b9ddcc66e6d60315017186c719cd01b0ad719074762fd9331e2ea44d42c3b4af516b4c0c2c4ab5764d191bcf44415540ba308b6ab4c41a27a8470fccfc2e4394014cd1bb43882c2cfac20f0fcb9fbe458a241bb1ecd13f6438a47cdd1502d937c4c7d6e250c345d8cc3770a26b0648f60fc5f73d2d114c8634bc20150e1918e82f284504382f51c5321e4c357f2b4b0dfe494a400dc2b9b08df275b40b27c6bf1c3b77f8c4daea577075098cdc3eb20ce10819efdf4237d1ef310731404c1ff8a2af11b06befc630bf72f0f86714a4482e4f670d88bcdfc6c93f61509879546c47a320b5025079834244e4b9905e72b47406fd12f100b3d0b847593067f19f6c2cd473e7c62101c03a13c73818a7b0665809bc7471eb53056f3a4bc50f80c3910e9a94e47afbb47f10f57f68c4e0331fd076badffc79d6cdd7079cd997c66ea5d3f0a4e1df7c747c568512f2a789c30f492f50d4cdc28c0a83000f103aad9fc7437fb8b00452fa0c71e41fa707a87325c0958b9db0c1de1a94326f7f951df6bd38c0527900911816170c2295750902940af6c131f13691bd55f584479e52bf141afe6f4746ba7d50614551344d5fcfcd135c426241d73287d170274b8c5f2addcf18ee5c2b45f6e844b1c21fdd94047f4e4509c65e0d438c905fb1003091f44588bd4902e33c54466a00ba7008df23a40667dfbf1503bc294068dfdb30148eb7c4642f1d751023bbd2c76f3f31b0c8f22be4417d26eb03f11172c6f43cbad07423ec6c0a7fa5ab05abcc4ec64d4def512dbdab046f44c3011ec75f55c0406ca4f0a21808a46838e7c5187d65b2c7288b07714bc2fb7c0642f5d913bba9024472524771c065cf345113692f109de9dc41010d80918f62c68470786b87052bb4ac402186bab1d361e36c0020817908ef5e27c08cf4407035acd03c41d80c470c3c6f73c0f6e2f3b112e2091401a0d97b12eeaf2f4203b3a0118ce7bffc4d899a2d105d9c5ec57049ee7187afb9345033acd50d72201144bd2be4101cc398dc58e52e7307d278d8c43cfafab0b5d7539c4759346918b080f5c6da71ff512a531d8c127b58491aeed1f84763c8a6114a9661540f6035d106611c6841fb3b2f7114477bfc3571c09f0372c31c40e106d590a6d795740ebf7f6b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_42 : Segment 528482528 866743219 541065440 1127643137 :=
  cert 768 16384 0x1906f7ad48079ede30ba10d1bc7bcf57f71a930190c3da2b0e5119e6f99c7d772aa304c0edf6c2b5c3a691c46ab92401830777191db09c41bf6f8930e432319c1f7bf95f1476e84c458eacbb51cc828124718ba3531c2a5141c596d0ee50817e35cc369247251744c89445524377110f2fc05c2b6cdb7d1e09f8d9c3c1fa5691d5f3ed2c5b6c1961007a214dc2756bcb50048307644ea1d2450ca2f04ec19c21461127e165bc78c746d31fa0a0c9c7a54af091c3eaa464033f8ea917604f324244b5c9f07449f6146f6c4c6314fc7c4546cf3918b06c7653947dde1cb30199c6dc475e0a9a118efdd9bc7f46c89310cbb934c41041439110a0861c212b1b5b0569a4e4c5744164906a0fefc45628324513c74f02448599fb3167985c24329f0b0d0e12f671c79b77b251167cc13451553479075353aac51166d5d1791e0c1c2623c8fb1eeef91c46f19fc8903084ce5c5045c2cb18c5204dc4e94015119f6de5a44f0727d3018903cdc0b8be93313d17e9045be3007d05ae6026c09597ebb056c51b5c75d938230394b051c420af4d312700371c3a76ed1906f602e6c4ddf3a490fd0bcb440065a13f05b0e0124737b36251baeb2f446c4eda490935397cc7a042c7709a220054741b0c091097d5f345e4bc9c50637cb944038d9a770845b7e042cdd7e0f0e8ba47fc677a5bf910a78b9145f4786891fca5aebc5f2374bb1c823475417509c3d1ba222ca4413fae690a6099b6c2e3378fb17cd57f3c24f91e9318e08559c28c43b6715c5e97747438ed7f1e383776c3368408d034781a9c699578e109a292394338f7ad91cf8063141c50f2250cd711d0c4c843af90d47ce6e43f0d579b06b4a349c0f635e151f208178c53136e0b1f10a49bc57b7237b08d486ce44faf10d1088034bb43e0d550914db7f1c4552844e108374df4c44f1eb2b14950672c6cf178a512fa2f904154e9571095bb818405beda3315221033c570b4cef13258349c61ec375507ea3a2f423c376d7025f0e474653ed8c312d858db4776cc8511051d48942a2a6c530e4031ddc48aa05690fefc02b43357ddd91c22223a4480e6b8f1efe19c4c32363325060bf698c58b8be7509e80c42c52a1bd011fb8396543bb746c100ec15ac4576eeb8d05a6d1c8c7b62cb430eac0f1e40ad073bf161e106447b97442110e2e817453ab88af09bcec1cc7900e07906bd17e942142b5410574f698c33e2ada7087f08e544d851b910ec628c5c2ea0da2d0fea16a1c6dc4e6190746fef945dca57d1120cd0d24498140f30bd232fa43a0ef1d301d496c1c3d8de1f91dd1fac84059f7ab7040eee4bc314c02d51992e3f8400c677bb0df54094c572031970276f2cec07b49c3319ad8df9441156ba7183c1dccc2355e6d90b4f6d8b419f8f9d514c7b8094609b6fd114f4e748461745d83077abd1cc54f0c6351feb6166c283bdcf909c977b8c294e715f09de0c62c09a8cf7f0fa817fdc3d998cc90777112640b6120cd0201b5a040c1529891da44c6f452e3028f1064dd4044fa7ab7f0439e7ef43b6b199b0f9d0684466ca4a23021b6d7040198e9f50efab94e47d7d6c170fd2af31460fdf073084b374ac55f1bad3030d4bcd412b699770a3a5839c089b6dcb0aaa33d645aa8fe67034c6d95c730a0be315905873c033b167918f3aa99c78890c3f111fa08cc51878f691c68877dc603702f11fdf802a42f1f24c703f8588ac6a67202f1a40c6d644646f07b1162755dc1bbe23cb0617144cc3edf14ff0d550618415bfe50315de5d15470e17dfd1654e9d042f5085bb10ba0fb640c73be75071b5ebcc5fe2e5d31d5cfea640290dbe30587788f431f59c550188f23941aaf1de9194432b6c33d92c55067425fac63ffad0911688bd9c60859ee50914e3184075c45c510eafad747239738506e635ec45f7ba4e10c623847c3324e9bb0aea6baac169c7efb1a57f848c04f6437510e8987146015e03b09d29bbd40c89f10d1e9b2e984088c361100f64c5146b968ca708b3915c4755f80af01cbf933c6912bdab19ba8b8e458783b0f0fff8c36419340287065f3cd3c78cf916d1f42e930457b9a39b0e0c0f09c2b3696851b9113df475fc3e030da4334c478bf3ae7022e855643ec55a2f04a914f0417484fd70f88769dc4986d1470b7b886842a64541b032aeb044705c3fdb0e9ae726c6543d4d11116459d41dcb0ea51edeccbf4432d67bb1c6f6122c4b5788ff0ebcd9f5c69f89217104ac7fcc7e7aaedd07665a24410bae9f1037cbe8642bbeeaed0b9269dd4799ea23f09e84e01c1271223d14f849aa42b7fac1912b45a77c18f51469052b3ab2447fdb1cf1ef729ce47777bb110fb41646c2e5ab4310549ad85c52c6dc4f09a260fac54e505eb188cfb5d425dc970b1d38f72ec653f821716e9ea7140e8001831d8bd527c6366b5e7112967cac21b1672900d77b8f468a398d31b6b0197c6a8409691e222349c3c72d7110b67290147ced05190f14f93245768577710d7ea9dc71492eff1dbd7fa446d4fccf30f46ce0b4486166f9048bec05c5d5aa3b71cf9846cc03676f0f125dc46a473b15a1b19afc84747ce686851a1cc47fc03776a1d1ee7feec45bac274d14085ba9c61415cad01602b7dc155aaf55168010e046c43abdb1dfb7d4ec314914930e7428b4415bee3930df55fb3c161cfc2b067c436fc2fa22a11177254d142feb0bd9049549af43c4583a103e2283fc3e86b5250b4e0b0cc694cd4e70f23ffc0c6d7d9521001682ccc0f05f68f03fa9fcac0252c2831599c9d6c3779320108452a88448f510fb120f0e3e44ec59015183528a442ae52b7d18f0365043a6d154318aee4a7c0e1240230808088f446ae011d0f501edb46b55469710d43b4e45324c5491b0ad62e46fceacb303a06534446476e2d0a38a3cac1e825e7512a3a85bc667dbf250e8b542cc07395dc7198e6bf2c6d8cae030e0850e7c4844fcc510f22d8b40b27d1d91ac1f9ecc049b253f05648704c20aaf0610914694dc53ff95df0355564044900727b1f2042c54354e36730342e3b5c3ee5bed5003fbfd5c1d960ca7135022c4c557bcf851fbe114946bb37bfb1ba062de443948697046d044e45203784713a76196c68776fd91cb8067342edb5a5f10463e75c33c785ad1017706fc30840f831ef5a570c672bbded0432e351c4c1ac41f077b1711c3ca9bce3044e28794194db89b02c931e0406471a1b125fbb1144446f14700235d4dc55b5505d08180dc9c03eeed650ca8248dc48db7eef1d7b2596c7dcc42b51f89cad8c555aae23043109d8c7353873d1f745a6940146b3670964ec54c597dc0351c0c5cdf414a2c14d08520fd7c10e7f4c701f5c9ebc1bdc1f13128562fcc7ae50d4f031e48bd4228630251179961840ff2c6130c4803b2447ab15211d19c1ec46ec019690efb593744b09f2a511ca836c47b67a8c703879601c5a130b7d1e6c1af1404b383c31a6c8fdd41f21c3631550f33d4550490450d3fa59dc4d1a933514f92e17c48bbf7951a107085c322361b50e33697344125b2711a4c7dcdc4d0b9ba3138ff5b147e8b2f8b0b9fadd7c41fcc5a300badd4d446c123cd01e7ddf4c208a10a505e7fb1dc3e03d1f112d5a326c775379a3012e3e68475a204dd016fa702c4ffbe4391bcfa03340468364501b009724250617e103b994de4752cf3f503ea0847c31f1b7ff1c9c4f83c138da1390a8029ffc18bf5e5706957966c6ae0bdc100269862c72eb1de10e11062843aa324d70772645ec029c217504b761cfc2fac75f30677a8ee47cee33bf176e1996448cd45c308ccf5e3c7765e0950837d04dc29a2d1a9026b343ac3d7f656519cbdda0c2156796b0719ab9f41e4613630840c122c3348a6f115db410ec1b1c391b179b6a96c3bdb107108d289d84773b20c71e589aaf423f62cd50be53cd6c5465c4271b16bb80417cc4ac71c3abe68c2c0f523b120d361a428a5dedf19f5c4ad404679dc313fce8f242b5caac31c68ae51c259493d90cc9ceb4c7a50574b17e3714dc5ece5ca9141b1c72430136d1917a52b184112a6f4f1ec395b042ecb84f51c315d6545a18a1870ad6e95d4268868590ad842a2c36a3764f135f4c54c18371147142593734580fb49111975750c5e745933064a29f4c326b1d371e1efa42c6c72168f00b99c45c09f8a0410a0c2510c77b77a331a0d263840fb0fa9b054826fec2a81f3bd0cbe4c17c08a9e3af0f975239466b73dbb10ac4f5244af5805903ee0d9ec3b5784950bb8a67f4241de6471f4508dc4547eec4d0faac175c51bc1de50ad88d7a44d8215bf0e84d82c46156533d0ccd38c943410316301aab3604769d09e100b0ddf4418eee70d0d8d8954404d5e9df0bb6aabdc6069f1af146634d9438b500571d81083dc61d146bf07424712437c7b2130b87ca6a430cff75302b7f075c6e5d2e8113d3f89fc23a6551512e0b86b45be361cd167a9de843bb94b9b0d98d3cfc76e3151d0b096db3466fc5f1f1577e86146c30bc7f0d195157438e9a685015cf5ea40db8b8251630da7e44d7473b116d8a780c27ce838f03227125c5abc72b900f6c141433a973b3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_43 : Segment 541065440 1127643137 553648352 238377549 :=
  cert 768 16384 0x16509864c4c87e88f16398340c221442051aff1062c22fa0fd118ec52b5c562b4959195ba8a7c6604d7ef192ad657c445aa9db18044827c02fad9bf0585d4454394257930f8b3c7cc011780410754e8b4c45b5ca0902e9e4b0425c0b675130738c3481f1b4c70fe377a84099ff8cb1733a322c7d8cd7430f1006bec31027b7b1aa72d39c0ab78ba5113fbbe5447301737013f579c4588c3ce31ff0576bc33ddb52520d8e51144b7715e50d966d8dc3c331d2f071bd522c25dbe1e515483bfac151f666d1fe997fb4744f014d028bcdfd46600f0d3176c609f437b2db0d14db1b6d46bf8712504f6d441c64b96af1051f21d54805513890fb1ee7ec307b5bf515aff11647ee963fb062a4540474e7499313f0cc89c204291511593e3a8c3b342d2709934d60c725943b5136f3340445f45d4307a308fac120bd4b90fb4a4214265c0cc10c5ec52941823ab4b1d05290345a8f7a6d095c1a7f47e35b87d20dffe91409592ea51b40a4ecc0038342513d2a587450c8e8f70a5d70eac034b15551dd4493e446d7754d0d840f4e4624f11eb0dbf66f542e54d09f027a92c6c4efa1c1d1c77c2c2c6b5c8011127d622441b766bc7206773ad44ebe79e1002824dac07c10c7d0fc5780c437a4989116375cd1c33ae0d7b097df38ac129d87131062cb27c75ed3afb16807132c2546dbf91d5a6d9bc7bed66291be788f640342f9391abe44e2c12bf31a7206755afc17bd05d90d622ebe44244aaf5139137f340e4523cd007415f14477e438d1a5eaf1341157bd7902bdc5a2c42a2f4711cda563b4124b78f30c731e62c195ea4810033ac8cc435a46cf051a1638c5a419157025fc33bc63249c550880c9e943c8472431eb452bcc372ffedb15d78dd1c5e3ae2031be971d5c6f3515610c602562c4661a857049ec1eb412bf2f93083af6944498c47b30be2ab3cc1ca418f51dec3c40c7ced03791441faa140d384f1d18004e3a42c0807531e0e9c044736954c302245259c0a4dda39118b4fdd42e9afc890c416ec040302beb5001a0ab9c208d1037038dc427420b495a51883b111c1c367ef71bb42551470f52dad0792befcc4d15e7d30c0e1b55c5ee6c8ff07b26574c6c19d82d04c9e5afc2dc7befd005db29b42afe288900a0656cc2dcdb4c5163c4857c70f4d5a504477e28c2e55e38d174e892e40577aeff1f1f70ddc6a2526c71ccada6644f6efcbd17189c694745164f517b2a86cc577909f318e7b2de45f77a1b90d88dffb40cb5b0170af96cd0464925621057ac34fc19916e811fa5d47b44ea4eee70ab9881d41245221d1928bcd3c0774a2650a73fbc642500a6991961cafac81ff0d6116833324468d683410c3a4a09c6f31911d1d86f985c37d49a4b0ba0062647c2c23571eb8c538452c9cc650d1e1b4cc6e1bdac50108295646064ed0d1677b0a2451f309ff182154ab41739b91b123a1bf9c53a0c31d0a24006cc6fdbfe371d1a7380c38b6656d12f1706344dd1c363129bd1e041141f6ad0286550fc521f406910187fc547e9bf5650a8fe7aac4709d46b001a2af5c5a58fc051a7d8a014081c470302812ecfc19913d391ad6458f41d5fbfd114ace725c7212dea9138ad446c1fc311bd0daeb910c7da15e5305ff0553c24803c210aae169244cf3e5e10ab5bf21c236df1870aabb20a400235b7f15f6af99c7487958f1154e8a9c4cbe094b1e3d686144c62f08f0ddfe3f0460bfdd990df201bec1b8cfc310c32d804c369101ff1280a4fb47781b78d1c8be00bc1f38e9c51ac37eebc6092872707bb929a461f473b70a408de04682178d70c26f123c27b29fcb12b3737ec299e926d1703f538c720f76bb161145374251849330462f0f9420d12db700a7683a444c6f5e111af8dcc40999417707d7d010c5932c1370fd671c64784dfae71f2ee501c386f7f91172aedad43df4191300310208c4ab840e30cd4d11640e022f911f81cecbc250179830bb61349c8051b3930f70329b45cd767c51a4eab67c042c1f791c40afe7c7084117b090373a4c41ed81a10525352c453a13c2f1119acc0c5ade7ae914e494dc4100d38cb11997752c3e6f95c30cf5791d46c270f23163dce4bc346852a10e53975245831e073100c1433c27356be91d08689145c1005531f6b7b4f42500ca4719b149f8c43930ebb1c6b94a0c661bfca90d37b88346df708c31e8a7a5645305c9a10b570a4044b461dc5142fe89dc3f67fec1023b1d2c45ea6826f175001ba44369538b050d5879439629c01080e7700c2988a2190a2e2043c447c8abb1d8a2d02424ffb2af0282deca450541c211010e9aa40c89140f1c8c080ec2a43a06d09e99437c30739fa30163a568c7d70e08d0b01dfcac0f13e3e1045e1c41405a524c90286a77c4528a412b12ea5bd6c3eb4f8631af06f11c6faa91b31cd0577ac157c2a8f1ea9c311c3b4e4d5f0c4491604566b225716adbf8cc01b063f51cffe163c03c7f7cf1a89806ac76497c130787d3b0418e42ebb08042a44c4d10c87d1dae43ebc1b607cd30a588c19c7a0823770d94d5b6c640eb2f714dd42ff47d474d49138581f6409fb7ea9160b9d344126060a11286f6e844bfe5e07181ff4b4c0c5f4ee31543d756c70d01fc30a2e59e1c1fe47beb1bf6984ac09636be10fa222ecc0e0868f91c917c74c569a1b9b00b99cb644b7fd389186b661741eb1c1ad10023334c5aba195d1e7e8917c33e480511672369cc268a2a9f01ba033b46fa5ab8b1bca843dc819e8603050660b8c3bbff9b30704c2b94329107d30950229a423ae1565061bc425c06f92603174f7bdec5be671b31eb55795c7e375bff0d9e5cf945761223b01fad7bfc2c36d2a9127650234323fbec300183f0d47ca80d2518d9d622c072d868914310f6b44f00eb4505329c0fc0e8a3c7f01a9a7dac5a78bce100a2d33dc43a7969f04a34abac47cb26d70b9a2dfec6b9133670ad35db94444700171b860600c60819677058d78e4420c808e1084166e54316480870fb1ec004322dfa650f2c5ada44bd4e1ad095f256d42a62379310ff9a83c18868adb1b3769ce474cdcf29119d9c95c134ff6d10b5ecf67453db9dc312bd8732c25fb615718b9f8bdc1f3a864b17379c41426ff5c990f1c7d6b47058eec71b2de023c78db10f91d0272a1446d94c3112a3d011c6c3b11df0b92e33141022a19d033324ad44fc76079113a837bc30b2289519c5bbf7c4eeca85702292c54c10f0920f100043a9c18839d8512e52e44c0764d0b105bc23b4c2ce161fd0add0b1dc3af0467d06ab4a39c3aa8b6991a4417f843958bd79098b36ffc7525e153172a087641fb6aacb1f5bbd97c797f099b101a3a30c31a836ef1a8bb31cc20d892b502efb550c3f6771cf05bdfff246c0c11050a8e5d7940902f3db1d0efb4fc460350cf0ddc4d05472c0cbad03f3c5ee4724e58b719b88c424070650f106e8485742d256fff0fd6e4c7421d1e37506a9f8e945a327bd90cca4233404d16ed5082fa0cc43cbf68250b6f3974c1aafb2e9168bd66ec59f6b17503544315c5f9166870207a61540bf834f30d7555a146024a5670b11ded3c1496292d0db6238e4546d91230fdf3079c5fae30f50d1c68edc2bf369b50d47b44f417096dd118078dbf406eeed771587ae58c0dd6918515cac66042b404743202448e74095ada7f05a8ed10c396284351da1dafd45bd84de31d552d17c1b5f23c502af997cc0dcee8e71347e464c0589512919f55d2140768e6fb0ea1fbadc72069a57022df31543704aa830f717320470b3e4d114f3b856471a05d3d03f0bcad44d7ce79b15c1e2f543c5031a5107c3268465a9ce531b60d628c250adcd10fa6d8e14580997b3075cbc4446fd0010d0e4db1aa44eca124f1457e2c74061d52b50305124641b15648d161a8385c6f00e6d709ab6565c3ef8deb3197fe47f467032e4d0fd195df4375ef25d1c2eea0240c342ef5049a30114641c033b1c9c8c664456a769d1a8a9ab041079d57d0ae28b79477c4be250caa8440c8037fe591b2aa90540414fe4d04c83aad456fb28c70dee9aa647e561ac7057aa13d41370df5b0b905980c635afc650ce34d4ac74b735e11ff782a041d83daa51fd8d1bbc04b6bc670c662ce6c6d2730930b4ace76c13a19a611df582bbc3c9fb28f10851d93c233da2d718bc8d28c0ad32d411d818cd7c24f90b9703bdb05b4717ce8730ed5740dc7aa5d5c3187d9a2fc2b50c7a90e77f647c68c75305048c6d1bc6da73df7026eac9d4401e49f906eafaecc801af7f31c68599446dbbca6914a86f01c6edb11c10f8b33efc0004751b089d592f41d1b864f15223f54c5fd554db124d5fa742b6d62211d59ef8bc330189c91fc27c34477e9df6d09d0a404c80d2a24d1a5d7f13465d598f51bf0f132c08d6eb3707ae999dc6927ceeb0486ba5fc7b979bbf120e340ac6da478cb18237e5b41985749d0f210787c20ac46b90bccd194c5deff37908c51530c5a73a1650e580faac5540b01918e02d9245282440b0ad9d5ed4501e1f6709b300c0c04372e111bec4577c010867cd09ce4fd2c0ebf5d3718da78ddc728e694f0449c09ac43367801 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_44 : Segment 553648352 238377549 566231264 2245488357 :=
  cert 768 16384 0x1072f903c7a028a61049ee721c4901471919331833c796af7131c33ab6b481aa00850f8006374065f9f5510bae766c32db28b71a20a2dec4f17565105fc9cc4475bf12e105b31fcec3864a53b0ffa18c540e385d7f0f9fb7f4c11f5a55505ff8c1b41d29c1b1086f99e841e36582d09a9960ac3de6b0b508e5a2e0c2873531d06803e20403b3591f04754bc2c177d873d1479367d41dd322d31c4b04c544bcf26c30a173eb3c731a6b8309e7fc9d4216e062f2030a666c4413ba8506c071ff4692bfbdd148cd601c6318bcad0d083d8d4056b616306e1214445340ddc910d51158469e6a117001e3491c055402e516fb1a8443493128f1ca77762c6de2afad0f8af3e1c58453ef11b34b555c6e883637151b2cf146be7535d169c7a1142961f1f9084a4784c4b3f1d2b1b0f353ec79c739f5022dc644c2296dbc510666fb8418efc85d1b239731c08f963830b6650aac1bb5c4d503c687cfc31167bf70bcf2e6642f70aafb1155a8d442d3c6f150df74f3e401676a2f024b5e0a45391fc911fc091594203fce13057820e9c662775331b15e7b647d6155fb1d07f1cb43bbac2a51cd1010545f56734519cddd1e43743f8151f97975d43597f5070125ee3dc3a8bfd77086a32e9455a464c31793f797425aadb5b1c7aa636c5d4194f11942814c44be698c50c0cfea3c747ec277069d1c2743a32b6a701c1e90dc857683e70e0ca087462aaec631dcf0efb44411ba230ac118014454987cf105a219047171c49f08e86d41c295536ff1d14fefe4571f1a730faff7794393e7bc9215270c74605b1d71214e0a43c07044553029389c3c28ae885d08f5dcac42dc97925042638e74045dda5520e92d9042e4b71ef023cc33e4690429f70b7b984f411cd78330954880746aae3a2d1e375056c669ebe951fef3982c7a1b4e4b1332ad73c2605e65d2099937ec65afd8191404c69ec5b9196050beb7dbf4336d53471840c195c81a6a3711fc56245403eccce1206b54cd46135c6b50348da5140ed711ab1ee22abec5a381f350cd737b9c1b700bd30bbac061c19977afd0277702046be8620b037b12e04624ade0f05924fdd44d365ae710492252c7324e0f91b9068a846eccff671fdfb0d7c328a895d05115191c52b24eab212b64f3c2e2e02d70bb0bded455be705112357ec3410dabd850057c2a8c2b5113af1b2adce5c2ba3ad2d1a3426c8433228dcd1cedca60c8206a29f06b5a58941fe3a57709174d3a441a58b871d8739eac7e19812317575188c00c523eb01c14b22c0b032d170d370d8a4004471990f4c95fc408d2648305799df2c0bca726b0716fd27c41d6e54d011706e4c09a7bd3d1007e802c103af8db1fe72a1a413f3eecf0a2fd5e0c6de471070e477782c392c9ba51c4978f640b76776b085942b446f4e98970f73414d4461986c10bafc4d4439f9c31502e639c24544979830e6c7d1142d55c2a10a28e043c0107d601162d532b451f336750e1f571241757763f14bc1728c35504eaf0633ea9cc11e69b610331d5794540e469b0adc4e11443909f491a3155ca40969ab7501ed2aecc7b5c81e5068cb08c47bdbf8dd1d906047c8158306f0124a9fc41f3d630b067d6bdec4768605514a265f2c4c3c63691a89d02146adc7d8903d299b0c4b7f857708bbce9446a1320150e1892f44472163af1b43513fc0d89eee716cbb0a9c5843b9990c6c4078c82c2eb8f1610406cc3a8efff5042429dcc471804d718def3e9c213be87f20182749c2b2a1afb09d9b8dcc605953250c035e0dc555467b90337c202439de433107ebe78ac09a5189709495c95c152a918709e961c9c7ea3cdb120f08fcec16d215d310ee7b2dc6b1791d11ce7bd9e41444c2290bded6f9c4d32e83120b6e23b428e80ab5095f622dc21a5a77305363f1346f438b370e2a9523c136b4e1302ac3acd454af0d490f4a2a42428efd1e31c3c5157c1c036c7b0b25bf3bc4eb533670d0622ad46cba777300d1231bc4267db191574151446735e5811baf55fec6768647710308f15c797f1aa915c72acc403db62151f166cde4683941fd1f0b8ed5c2bc710b30b52b56640b9cb73318a0d4b0c5778adff12b398cbc32e9bc8f13887193409bb75fb0c17eccac38d27b0914926fd8c2fc19d31209086e146878ca3d1bc446b8c189ac8f5070e4c184388bfb410db83063c221d06351827cea941c5879f91fb7fc9dc1029665307e895c6c5870a6cd1679cfcb440f1ea6d0957b7d4c5051239d18e6cce947bc30fc70a5844f147e1796370f48b6104771073ab0b014d5345d465c4d0d0a6ae6420322bc703a314b546d71c9391b21ad92c437ca7b91e547f88c514045af09839280424a424730fdef3cec173037eb08959080c0a8d00870f5cf466c3b40bef7199149c84008738af15b9c243c24eea4cd12773b8ac6f978e310ff1933e438d8459900c89d04c6ea9bde90f91b8e442a74abb51991baff46c94f90908b482fdc58f84299194cbb664194417250895eaf2c054f3de51362886c421fd11e714412655447760de91e6991ecc84291df71e3e1a7741837939d19b55317c656b3eaf080607e6c0e8cf4530c9b189f44678d315207916f744ad7983b01bc550642f160e572063955c442ac3383194a9de8c13aa18eb0614ebec42eca1c6d0baf4729429f81edf11a08fb640593e0ed1ef13578428fd7ecf00500d4d470786e7d0c889b05458b78b4903ebe596c1c42c8951b7a90fa42f764b071aba1ac043a12b3510338d076c27c09b25108238bac259352050621b1c3c72ceb44b14d24e38401bd8fd90ad9622e46e5ed62f07766c2c407ccf8cd0ccd01e046639d5b31aa0c5bcc48eb4f850eacca29c50ecf5511c42c52a4053137931f755399c03e8f6a120dff5c942ccc1ac311750964c36d34111112a9d2cc333a67251ca83e884813b80f9137e2060c11e86fbb1ed8cca4c0bcedf611ef15214456b610eb1e80ab35c1bf286491491c22442a1a6be305dba7ce4062c9e2f112c8fde40e1bfdf10fa9c9d6433e082272106ad8cc204a8b1f1d7d4ff2c4959083f1d7a918740aee2a05072185a141d5c82731b1f4c7e43a5ae85d16279c7a433c88d7513d2f74345df83f43103619b6c1ca2e68d092d402bc3a35043d071f113f46cbe44fb16fb59a148085439d1d568e7c45904dd431486972a40270a53d04ff6a4dc1cf2636b02caacb047c081ccd0d9aacd6c02b0a11b01094acfc4d601e2103268dfd41da81ab31db0ae70c475db79b1a209c02405421c031e3b6231c4c4adcd70a57872ac25c057570180e14dc095675050476d0eac531e2ca302f3075c416c636cd1f47c21d472d4aacf1cc67332c1875d04b1f0975e645ced98f31011d5d541e41e0750b1061bdc7fd49c670bc3154344e27852d101abc8dc1e96adfb193d1c7e46bf6f05d0b4c0d51414ecc59d0b39ca19c6b4a5a71109c85c247f7aa6cb162c321ac2dfa383b1eb1cec4c4ceb880d11d051d840dfae6cf0450d21941fafb1fd15fd4bc44254052291f08d353c7f01dba901f7483143cbe7b111755f5d8c46b7202710de0fae483a982130ab9b84ec153ec9c7136ba3d6c6d8f1a27200ff9e8c1d4a7a8711b613fb4429098b120ec937e4286998a717615793c03a6aaf50cbd609644b3d3fdb0701dfe4c6411d8431e9461a1c61a7616f0e519cc2c57f6ad93157b05e5411a4e32912505907c755431a313e3295bc7c80543103781a26c15c5a8850a3197e8c7f160bcf14295c8f46d8e33a311ee3f24c7e3998a70c2d33014816677ff03d3234e43d920b170a8ba47145eae4c750a07e2a346f6ac02901d4fbdc42d25c5631125e0fc41a47258d063392d0c013531fb0350287340b4a540313a04ef9c42d7d9b51aff7399c6622264b0f9f0cbb43f8b63b704554f81c28f5d0f5106de201c3eb8511706ae2145401d2c319030ff88dc68749b39066297304419cb48d033057d9c1b8a82f712d8b97ac10640daf15c73b5bc48645c6105f8f5d5c574499490a9fb1d9c38f6e33116498c6343d5189b3025c2eb5c0691ca472078388b42bb6c04d08e7131cc617c87d51953c35d44fcf5f0114927e3dc053b623905b37c76c7918a9490a12d470463b1ee0d098b8c98401dd921b1c3223bd4490564071bd8f02dc0f00242705524110457d4f5f70140710cc1b792dfd171d9a87c5c4fb6550ed36861c1a7d4201129e7554c43d7712b0faec9dbc49a17acb0897dd4b443682d171417416ec30b78d8f1aff21934255513a520b8b54845877cef9208559b7452bae64d007200a54204b4ae3104dc006465ec62d3011abf36c5f7b5c8f0cba29b843df5026f0109a168c608e259b1a25ec02c1307a5a301a3def7c5a7408fd0741a9a4c3c778e8b0d39b598469cbf2491a326ffb430a467db0dca489dc4158a75910cc776b43344ec0b1e66743ac3cb618171920808f4182b8ead143b3111c37eb950b1df77747c67ca8a1114f819f842efa81ef0b4f31fe4538ce7c71d290279c5c60de611981534641d61508107e55a3b45f6add1b162ede54c0c4e3dd30047a807c32a68c8f1a2810cc4339ba09108a50387c0e355a4d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_45 : Segment 566231264 2245488357 578814176 800117385 :=
  cert 768 16384 0x12d31a0cc45645fbb0ad21275439197457156ca1ffc0802d1391ded9d1bc246324db1dca2c6446b3d5d170df68aab41e2146450e8ba2a94538ef8ed091d2241c72331ae7073309d3c62502ead0bf30df146e0a2f871da940a545792f3b3195c0675c7b735f8d10705fe14099ea51f1098a246c66c5073b082e0dc4448a7d7c31ce60945c55b4afab05deaac9c2604e78b22194d69c0213a57f1b56fe41c70a81b131868956ec72ec682d21f5a8e04176565ab0eaf436ec5391fe1d0e1869584705c762d08cff0bec2967f20706377efac2dca3f511f51487843c54cba118a1e23dc82459735147252dcc1b7139f50b7ec7cbc498bb8d917c08da548044dd4d0e9b84214339092bd0b78bf82461399acf06b0fe91c2e124ab11fb0fd0ec7e74db751fa8555240e48a73504ea1ee5c513903d70b3f482942b8bd52b1398c407431de8d7b072ef73ec7f50ee7d202503cfc4973be1f204780c142ead4c7b1eca571a443aee4d91462eb624558c7b43140d6ff945c7472c31f9b561fc3490ece1033c881d41e1c7513195cb42dc2ac6ec6b02634c8345c92fb7b217a4d4e40e132fa90dde752a42ce5e5cf0ecdd4e947ed72dd70b34b50240384da291efe8b1046dec9add191414f2c0a6fd2e91163481d4344ec4af0b07fed444d281d97152b25a7413756619157ac066c2f6c02d900c45a774298d4b4b0d4848d34504f806d0c604a25c55a943871bdbf3e2c781e383119a9831ac7867601104bbf4cbc6dabc589075ec84d4398c0b0520dcddc5c2de9425502eef228c85e702ed0d594d1c4843c649719ea624842b606db5030576a8c14c8f47117abb741c3747da71212d3ca5c5ed7f6bb1b7e96e6c19580ee104177b5cc4698de0709aa14efc1d0b8215190f94cc466b218d121d9dca742415ad7515284b10c528a1fc317bbfc0dc830986331c63428e481d3159121569832c3af28e83143e271bc325e48732022534c42e830fdd0e3d64d6c04d4aadd207020b24554adc831f2eea05c0957ac9b1b0c0c87c503da3150f470f34c1ae264f5033f86f9c00f56a870194d774c55de202b21eb7418c421a9c770db3b6abc2f5b1df11b282819c406beca71499714fc1dc33dd71d4595a1c83fbbad719f6ef40c7506eaeb0f4eb54a4194c2385144a92c5c18f5cc8d0608c227c24dec58900a826b6c1c0d5ccf098565274088f37ab08ac0731c2c92aec1071c69d446e865cef023d82c545316dced0d2ab23fc1b54cb6511f68e13469ec4109020eb67bc3b535fb1075cc57ac2687128d13311c12c18e6194106074869c2db10843170e4ac74614b1cf30f6ec64148413b4c30e9ff7fe46b5ebb0504d46419c1d80436707fd22a4410f4e2711b7e440d471a52bfd15d7c0c8457fd79670e4474c14704e34cd20fbacf745adca79f0a4241cf4529be0bd187bbe63c0e244b970a9e78cac5e76a28103cb838845eeb3b5918e9dc4dc62ba1d770aae472d445ccc9d5056ddc6541c8ff6bf19898005427f2680f1a6fe2c2c4b3c3d3f0dbdc75a4146310651ec8175043cc2f6cf1363e9dfc4d6b087313f7da0ac0c8a3e1b1a64bccb41696558f156c641346e344a8719fadcc1c6ab12d930b0df7c347027251701bbecfd40c04bfbf00063b17c79481ad91ad627c3c71c39f171f0b9aef42b7c79db183c41ac43fcf665f13c6e63c41b4ee8e9138291b4460f242c30332b9b3c2ac1190f15c533a2c486849690dfc8bd641c98483504a2820b47bc2c06f0a01c120c156cdd870fb0497dc59364f8f1c3d74d341f47fb3f1c12e18a41f71d9590164a8ea431cd4f0f18cbfd4340e487df70fa8abcfc27a1cc43138a37a54257e37951f7ab7194583b314b160538e042ea5f8751787043b4465aa1e106a9ff234861e30f71e2f2035c04217c35209ed2d0c7074c0a9106842a3c11e89e931d55b4fcc1d4a3e7d17f82f194371c1bb71860690a451e5787d21d16d24c15bfe8f7079fcd5ac1ac39bef16c5ce86472eb72bf195f996dc28089ab116ca615dc5bec07751eef0e8341ba0aa19018dbee2c09c96b9508c45931c1ebd97471679bd4fc1b9fcc450a2cb8c9c6e0289e11fb5ed95c6a0ce22b157abb2141c5d1fff0f3419b344626f94d0004130dc4d5ee6231126edcec05f3693f01cd2e82c4e0bc09f2017beb8c5ecb6f610c2a8b024213e66d70b09897941616861d1b3aac4bc3749efa5212a94c8c366caed91b1746c947e0826b319f3377ac68b3d26d06a75457c40cabc771a4acffac52a9f64506d4c7fac3538404b213efb1145bc0a57b0ec09430c51038e6f1b38e7eec7736f68d035bdc0ac034b5f2f198488f5c3584220d1c58227744e6759a5063ba9a8c20dcd5810adfa9c5c450ee4cd105dacccc32502afd0977f59fc77edecf9048ab28ec501bf59d212b220bc5b5d7e1705a6f5064578c512f0046fdcfc511d400104cd65a34726e45f5112a4ea5c767a2907193abf29445214171064f5620457f7920115ec3539c238d073d1b14ed85c4736d6cf11a7d1d4473dea32119f96049c21538e4b02ca187747f3d9a0302ef4ab4c170312b11d63f9a642e1afc8f166d5b2d424befcab183cdd8241316d93b047fafbb40204c5a519e7e9f94109e7cbb166c5cd6427e73a69042cb3af44facc9dd1907e8a043136f94f064e35eec4804a181065290d4c1eb938c11907bb50c7c625ef70cb0d715c73334a8303296938c2b8ffd7b1fadac1e477c747231b0d547b41c8ccff905aabde7461774ff7059f5d28c128e77910010cd2fc06949c6b1aa31f444291bd2831066f0924580252c506f19ce1485e87493095fdbb5c2b2e36b710a83c8241aabcedb206ebad9c120f5401114438f1456320f8520368ff244044cf51149283e2435274423141c60c1c820312fd0dc4f27cc818834af11fc1630c5f6645f115fb875dc2566c3b7175cf915c4e07b50b12c65f20c37173b45027943224647e0635111a0ebcc67b4f48917894d7d45a14a00b0a04b28dc281671b51e2091dc403007de711f1877445e7c4e91208c9e7647790b8e306280eb4400f62e231e75531bc682f1f550e27feedc47999923159e5fee47c343daf0f6e42d6c770abc2b06118b68c260a78550b45253d486179c0f1fd993cdc224bfe9f07423b1543f17784321f929e3c1d1767cf16c6d638c077b35330e21caa9c084c38a102a102f8c5f234155106efb0f416b23f951dd0f67dc2405b4010f69304a4573203291f03ec9347fb6b55f126ad78fc3a2b935d0be6e783474fecc210c53c953c46535bb70f8cf430456b2bfd11ec308db4689250310456d832c20339ae106b7a4d144f36372b163e34274491899fb1da3d510c22d1bda9199c173340b7dd63b111e098b40a3c71a90e288a6dc2f287f8510610b61c34fbeba1030c6ad04371027cf1a4977854104a82651aa30e67486fa9a1900417541469542c0314be8d8f40a46a78702cbe627c0d36b0ef21c65c27c5157d2c91f379ef147ed072d516ef17cd44ea1904719e562e5c51caab6b13c40a37c6d2a565d1d7787fd42c5ec70306ffbf44c09d62f2310d482e84727c6af10bb4f8a9c5c4de88d00b692c44687b194d1dbf2405c629ea9630a28b44c47c2dd1350ffd6a15c764bde170a4d8afcc871cd17b1dd238dbc2df125930d20024f46ddb4aeb05de98eec03bd8de502c93cd9c2d1f27bd0721d177413aeb01f182fdde9450878ecd064aa679c6017f9510b144b0f4209227572113c341c7c6da9ad16cc1f48c570babc302a3f370c725eb5050c1f090bc476615010e5d19cc4721c596f132e8f11c2372176b0914ed54c27cf289f1cdd8ab9408f43a870f352e73c289d66231008e9f0c38bfbe8902e84a92c3cd1f2fd20e6932340f8d41571679c0e547314b9cd09e779c3c66b69bdf14dafd0dc59ece40b0cdb94bcc0f5a81d9201ef43dc3b1ca30d03a9e84cc3bba4b9310399425c833aa5c120bbfd5343ea94f4d0f58a958c5b425819143fb09840db7d44520d55c9ec874ef74b013b43654201d936f170205fbc3eced61d02c08588c43c8e1a10101b3c547fa8e0fd076ef78fc2d62d621014e79eb401924cbb128cfad0c74d2382511863d86c6641ff0d062175124098a93130325c48c45788903910be7aaf40ec77f330a8ec965c70be67270fb0cccbc2cad992104f7077dc4e2c9d2d178fde6ec6d14abf3040ee29cc1c8050cf1e1b1529c2c4121a9008321b3c026f99f11a518a18c45c2eca307ace8c7c4b9ebced0197dc1040a2487450ebbd82ac705893391f544eeec7468ee650198b0f5c7e8a9b4b07627f5d4786a333d13a1a975c6545883f217427fc47adecbd10bac35014429f79911e84480cc47eced9504525e0a45822459518dfa128421a3af6b003a1cf7441a5188f0a83363a40a52afbb0da285fec2db5e6b50cbde9cfc08bcee5f1929fb29c3756068b02efe5a2c54d650350cedea0542d180cd503bf68b3c7bf6df9b04f4e79641a2735e11841b360c35b1ad5d00cf94e6c2c7f60cf0bfb2dd8420e456b1102c3da84865fcefb1bbddfb7409dec8fb20f9273646c7783d10c0eec9d40c3d93dd005dffbfc85d76ee5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_46 : Segment 578814176 800117385 591397088 604746771 :=
  cert 768 16384 0x22f69e61c5ff4cbfd1201606d4496ab18304f8a50b47c9a534d03a8537cc34db2e3914d7b817c26da2bb707b2a998c89023fab1607833847827e697220ce76cc17f113111f31dc5841b9241d115e9ee8041e91ec1505cfb06cc7b55814b15ef68f1469f0d6a91c7b31364777643631d307b6540390e9290a92a4024074afe270d0bb1c3c086eb339035e39e5c438f77d11c35c5b8c2d35d3fb04d3153ec3492ac0121935e86c144cec850982f4a641f167e5f166700c8433fa9a770fc87e1743fdac1851a69da3b4680e5ab91ab6b8e046e29ef7f0d48bd54424c5d6331371d29d41c7344e911333d62c1776e8470e7c38fac1391e9f7055d45f8c2438a4d50f029cb6c4b108d0f0cc8522045ca10f870d2183f247ac361e318514b9fc200f140715ce8e98c3c5e882905753f5745cf4c06d01d2d282c5b014aa30972189041cd7112d0b1248df45e60e14b0b66ebbb4388ef1110cbbb1d4c74a99e510e831437c56a5a3a10baaf1a443f56653315f69390c2f0bdf3f174597c1c577f508714f62a4c459f95ad5026b94d740704f60d21385193c688e281314ee2724c7b446fb7045c26e847f03a8cd04163e3ac1fdb81e11b4ae0ed452bcc1a30cfbbaf742ed649211d86f34e485c1f91720081fc141a665adb10baa51240fb1ceff14c2e8d0c04e35fdd1c448dd347950821b186d7a2dc3773bba90ad56bd9c1c6bf64108e2134041d9a9a3f0f28b3ab42e821b0d19d0fcf2c762e85eb0cb7e0c541e04be331bcd1897c3afc458311c35f13c4ec4561d1cb536564300c860305a3830f4684523231b1e2ca04238f7be91a804005444117f7f0c5a42eb4306b0f99089fe230c3f5ae96f08360aa9c5300c09d230cd88642d89aef11041a57944a4f93091ccd214146e8c292101c8aae643626c6611094e802c6980d3b50c6f610f4454e4d3f22dd8051c0baefe591ea009db46fc560f7083115abc33bf8d7305989c3d421ee49f3035c13ed40c69172d1c5d0c7c401524c1b02f8f64a47208e2d100d68acdc0764a56910fd431240a3af01916f9d3d745a774ea71d3e2e7cc2d2937db0a0ed9e5448c947ab071ff43740a2238e30c8f3638445776823011616dcc81f61ab703d786a8c4b604fd312fcda81c08571879140b50ae47d4270df1a6d14a6c49593ec30de08246c7ed7fbd319aff95bc82697cd11e21baa2c8acd9b9d2079be8b4050d4d270541b8ebc23c953d51824d5dcc55a6a915139ccde441c7fb7cd05615a9a423267cc313a1dc6fc16a90bb716de4387448f70ea317c7bc2441fc450271317c27c406217b2f05d389414823183951b7ea46ec83d546f31c3cf54bc30ee523d06933cb142e7514671d3d722dc7ff6455308fce9c54481ef1d904ba37ad404286d6307c99b7841646fccd1ed38821453034a1318ba0194c38d3b69b1855737bc46d384b1149bebbbc4c06c953217f3fcdc0d947d45187d36864608a397f0ee59bf3c02af67790523d2d7c541811c316db176bc8640a30521c16351c696f42b503c75e92c19397dc7196003cc44309ff6902c8a76fc3507763720a648fbc3b1ad22922a5d894c727d2e9f0c6e676542114dd371760665fc3f65304912909a5348a4ff2b3201568a745c01a3c90e9e808bc84abd6d91a4495e1471eac11f19ca2b91433e56df715a55ec94236f5347049c2dc0c6794739d095e46c3c26734bd71f0e7ebb420a4e1f51540394ac0d7adcb707d287e8c65bfa31f161017b2c42fd268b0ad845e7c5137fd1d0eeee8a2c296aca751bb980f8c724a1f8d17a2346a4613ca14b12fc081cc5afbca890a30a3a2c05ea40751a09bfe7486e4fc97214b3343c24f90f8d1c64b3d9c28d8fa9d088a8272c71d4f93111fd63534431a777306e3298642fa9aa151ea3b15dc22305fa117b26eb8c4a64da8b19be0a2bc45aa78d921ca7b73c70d5417902f6b6d1433382da310a3553e44c0d504912572cc2c2e22d1670fd36a4641d374e2b1a853d43c284520490f3ed1bb47b92448f1cd2418f47a8ddcf10739ba6fc792eb0d507eaee6040334f8831bc81c62c3fdb598b02533605c85c92927107f81eec7b65d3b12070d8d4c840159e50e7fa878c88da27c1135519b4c54315aff1e831217c245d2b3722e3c762471ed01cf1df1e4ae43fe7df7721ed0c34c2c53539d0ec64d81c8039b5b31aa307ec411d263591b30c861c2e5ba9851098839b42a2fd5db06026303c7007dc7b08c987ec44dd04f651921664fc44cdd523152e1159c791505d518f73fd541a52c2e50cf7537f475824b870f9053d4c6a7fc03704c8a23241c187c650352105cc01ce585f0ad5fc6145c3a44fb10766520c607dc96f073316554857df7a7201b6a8cc560241331f3fcd42456ed4c93073a593cc8af1f2db02604fbec8a5916ad08d652f0c18844c9915d7c71748067d60b0d99f8d6c5a1d960b181f8e24c25c3a3e7169e290643573caf319fb0761c8362c56b046b86adc79b16c870a68453946ede99791cad50644852f36fb04bc831841a46dbf5002a58b3c1620ac3501fcc237446d55e510e804a67c849e5949011fed2d44c5b8e470eef3d1b413f995dd0db0e3f1c601b25630e0b5f49401a2fa7f12798efbc398508071e7516ed485a715371bc65162c405df5bd129c96fec11bca865211c12e8c887f5ad713bafbfdc7af63f230f10a91a4327346c10c007004c51b9d1390aa8b986470c5c1370099b968423d7a80d0531d134c64fb51391fe9f65543e69c025226e13bec6d98ad371b70ce53c3c2214df07c4ac93c39a515e50939ae2fc1e8038d7114742124392ffb4b12b6965144897519d0761f9a4c147e70811f29c1ecc1f03fae320fe1bf643ca4e91506c4771e42b1d045f1c3f100940b79da5b18d77399c1bc3a7d90ded808ec6166f7d50b5a7766405b5de5d0e681a3f4214fa0d708ef111b4543a272b1c0f39ba4523bc6091006d8fac5ced2c0b01f191e843733772b05240384c0f7dc53b16b19685c11e455e900db0464c76f770671e0d63244741c88b318a2a4d440ff8882504442fecc6360df650cb1b037c0f404ed9139355dfc0cba39370a689a76c45ddba4d0cf924dd458b073851e19fec9c3229791104a51fe5c5b76cf5909256bf44357d41971c288cb1c899bce611f61afd9411b3e59d0178ea7cc777ef6fb111f2af6425a65e7d0a7b784f43ad86b8d063a6299c55ceb22506c1d3aa41feeb19300d9d6d3c10a3f9cd0dac547ac4e5902d1125808fac8a0f71ff0e9b24bb47cfbed23077542e144fb0b39717ff07aac1f4551cf142a37afc1b3aca5b1453f65340476ae9b03edf2c3c09c656e700ab01eac2ecdf82721543dbe4280018011f20078043e99a0b5005fa15847478687708f86afbc52951853029307dac3d6447750acacc19465c2964f072a5b6443a04e7c51a102e89c163139291c558d3242f9b390717d323c4415d99deb206c6fd4c09d769791a4a5582c49ec606b0d5ab8c0489d2436b08364e68c089f9c6312bca19543cea9f9d0c0ef1ad40d51604d181a1047c6b4f95cd088dfc49c64cca1d71cbe03f745e9bdf01037f45384830db30717fe441e4084ef00f023183334769f238d1467ce54477315d510f2126a1c0dce1bd318ab614dc09d726e5030ba73dc5d66a55b0def7e5840d8722a904f988e4c015691fd0a6ecbdf456b90113050c7857c7c44c1bf11c7cfc9c3f22ff9d0493f5cfc38d36acf1a6bdde0c07985bb71cc4999341b222c3509bd8589c480b5e591e776b4b48810d0d1035e0ab6c3e737b7508940d2d47ef65bff03abe29ac4150db1f17534cf743e5b39a3079effdac3be7ecd71ff3407943f70506b1b79ce3f4383d443d0f4496bdc4556cd050ff3a58bc6b464b7921cd2d0843518907507bbad4e4727481af0b540effc5353c45102ff1965c2460536b0c1657d8c5faef5991a5a91b9448dbf245168cc94ec4d8af8e91878bc1145d30863d18b2030ac52ee47371085dc45441d4434306d2c785c2ea18a31041392ef47b81819b037d63584608b81d91452e77647512ee491216c223c3a6f6cfd2098f79140d2dd70112295b73c2e2a14a119ef3789c268f18cf0e83811fc0ea546591152125ec7b2b65750efad142c6d38e68108c8532bc5fc7f39f1c160f6341c5e5429116851ecc5de007b90103aa9ac46e1233d0acf7e18c04f3989b21ae15c544838403d0f840ca4c18659a37178ccc54c3b893fab1df8079a42932b8771c75f920c38a6e45b0a57b2e9433498ed91a3790d445908202d1b8a1adbc36b770b10daef9144695a136b197717dcc5c939b5f00af413347a24328102d5de0f415a506ef1cbf784043114f5d501d4aa21c202881590f9cc75341c6c88bb12520d05408d0c5bf1164f67ec5ac0b19b03041523c7767b1e109ce67834110aa5451d01684941cf909f30149bfc946425304908700c96c43e03a7714ea39b946809ea211d92400ec3588694106d94c0a489ceb1211456e5f4c437a16f3179ef017c500a22bd13cc735b4761f911520f84d4047c678e791c942be241d93bba301de85e1c1c5caf8309a4949c480b72f83163cb8b1c2fb0d289 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_47 : Segment 591397088 604746771 603980000 99706419 :=
  cert 768 16384 0x1bc8dfddc7786e671077a2c0bc40f1034702fefb394675c02811f5b2f57c06bd390d0bcdc135c8caacbb92321190d4273337cd00fd72de418161aa1029d6809443766019078f8dc845de5cc350fb3dc41c8f0d59dd18195d48c6c65d79f1aec66124130ddb2d18cd5c00c5811ca110a9566fcc6ecd58491fe3dc10c679eed59014f6337c71b714f10e913d12c28ae5d4f190351d7c4ad9faff113d2f1946222064918cdcdf7c72977aaf047e0a3dc61ee4e7903cc7e3cc212178fd0de3db3e43709f7d70210c38a40a498c2105086a70c62434317038f60eec46c249c901082650c6f1c33cb0e619e84c6d8654e70dcabd16433254ce7140a120648062b8670c588352c4504e17910701bc3c7cb4c71109e19ab9c40f82f891074ffaf4889718e111893bb9465719cb3108aa2524505b541b147b90ae4738ca9a50983654a412adb09f058f9d6148cab292d0f699888c6fb317f716db7c30c4ebb4409139d4ddfc252f66d916215f7e45a79f88314e90d42c141d09f1207bb099c74757ad9204d7e17c18fa858922eb1405c5cd0ac730f31a59d41c59e1d51176d824c25240cf91b27ff22c5ad05d8b1bd87dee45f359bfd09e226e2c77592f5307237dffc295aacdf070a573a40698afa712fe466ac84f59f170d1cea4dc4cb4679719966c294731ccb7d16b51b18c71a2dab90abdb277c154be4d30f40f35545ac7c7d9073c71e8c1ce7ade91d13cae648c8464570dab3dd6480ff9f8311e8aefa47ba25c47163dcc5540361548b20ccfdfd42bc1c0b11c5638fec559787a3174fada8c4548e61f17b9c104c1774b6811faffe14c78142e7905fa0c3bc196694050e4de84ec58733f070130c410448e6c0ed12c86ed74098d5471138cdaa14106a171913073adfc68c3ac8f0e4b332dc6e0c979f100abc18c4184fd51079a0a05c0ab971191f4a3187c2c32ff2f0c0972d146ef526e31336aa9c48de52b9113c4e72ac64330901024af267475a011031e63f4e24674a1d2d16757267c2ad30adb172c3e0f46711035f1230132fc6d389e3f1f1bbbfc4823884251be1b24ac1df7b0ed22fa5a0ac275e133f0d627f5dc4beef37b01e373adc1fdd5bbf14e2ce0c41034609f15b432b448b6802f901a8ba20c3dc402b91b3c7bf9c25e5b5731b34d5d9c0175070516782fe3489d4703909678f9a47ec9f0ef1c1009f0413ba5e7f09063fb1c258c1b8f11fce46c43cddb1730ada73b744894f63b219de42ac391641c5136255ffc0db6cc190e7e1113c6fed89ef219cb4fec57e93ce50005e6d4c6bed1aa112ca582f422d5cd951af3a701409ced2fb021c0100c315d018315e4cab6c74221a7111d1ec46c8531749500f630fe44ee701530daa2856410642bd91558c54d405cd407910f30f48c162a428f2068e46e42ffe0f1312339dec4455bd8671feac436c1594d11f00deaeda47d541cd300a19b93415c0706f139acb04c5496cd910a146f2dc6550478b153635d7400aa04b108d65ed548db98fbd1c571ae3c3636728b0ea6efe6c5e6196cd204014704505175491b94ced740bd43f51090cc23748a220b9d0fd8e04844a4c01090935ca82c76f75f2f06e2cae240f0176171bc41f95c0b1756c92082be36c41f309f3113bfcbbc7238359d10901df0c45d5785109d1800f46eabb3e91a107b32458305e09140b626b47256aff91604bfd6c8ed0ed871c1350bcc80f76f210dfbad18c17ad1f5f13102967c5710e04f02ffc4b4c3ab9bbaf1a9563b4c472c3c150f2a9d804855d74871aabe31340e0a4e91007d6f16426f711031aaa23fec53cca6350314b3bf43ddac7af200fc3fb419a72b750389fed5c509026491a6a402bc5bf852d321031109c4dfcb1d103767952c00ef344b02821491476360e790717d38f4461dbd0b0a7405b246d1d19a11512d5edc7c3aff850bdb490d405cfc3e71726ba03c1c7615d10da1140943f15b5d31d6aaa85c2ad66f87071c0baa4126426930bd8c50cc77d2ad8f04398a84420a92e290d668590480acae251849d568c7c70b12b1bb2dd3ac64039511226aa51cc3e5907a517e38b9bc683d5d17007cf65ec4c5f90b5138e9453c411e89a50e00fd60c511387d70ea1ecedc5c998c33045c01b845d9d1ed90bf16bd0c0c77864f1fae9aaec5344aef30b0e56a8462f871b1224222824281919871c2def9441a8dafa3029781dbc4e1032010013b5ef436b6512d0b50c156446b4c5250a8e78d346caca39305f16a1d435ef72bf19e8fca5412f17a5d0993cef1437d5a6ef10c94f5b4245ed08b1eea28d3c24eca1d104c2f479c688c95ef0a80a4b446a80f0510199fb1b43eae014f1a69b44145651c8cf0ff3335b48a73c37b0b4ce657c13d44eed0104164544902f33309d6590642bf813490160736ec1878706305fbe3604882634bd0d73a228c232bae0f15842e1c42807c88f0ef8a8c3c77886255132e7621c8a82a4b70a8f3bd6c7add7c1b1a38cb2ac745ff29f2261f623c7480a4f92232575347b69e19d197ad2fac01e4188f01c514854497071371da97b7043f85d985137f08d9c191e36c701966872c1c6d932909d4954f4074b978f09143955c3a1ae617180db0bdc41c9f9cb01e08e5bc47bc630f1c5a3d21c0b778f3f1c81a5aac36f7a09119fdeb4cc14b15f07049ed7e8c36647d571db90765c42b783131cb62494419c5639b20986fc6c4eccd1dd0b390b37c30b78235173a3f114428028330e1e8576c065465f11b53160b411f7f3d500c1f1b8c43d9ad7f1912389f40182764706087920c6b3f4e81175967664534e7ccb154ed7a3c5204c55110d5f795c77a666431f3a554ec4c513c5907bfcf58c74559d6f1756d025c2aa12cfd0f14fa804002b9991099fa1ce46bea96fb145d737645093fc33200ec2af45d8f211518e027ec484a930bf0bfb1c25c356a042b17e2006ac879b45bf05727f1348b0fc993124d08af421f2e1bd1833bf12c7610e4d315ea0d76442a7fe471cfc2c70c7d08c1d910921ec84054045610056529b45775b9f50c8296b5c235075390051d6d6c662d32af0d7ef35e42bd5feff1b06f2a1c232bdc211f02b5c2c7bf7aecd01c81519c1111cb9100bbf1af458a11df91593233ac038e138f03025424c1e9cc3411941eb4dc89fd2f7f069f68a7c0da55e391298a9ab428cd64051ad9c8cd43b5241e917d11d37c7d236d9d1245b40bc3c07870b1a23de1c48238f84507bb2937c2ef9ca111f4ef38145365a6b70f15dbaec0448e71501e30d074467129c306447d47c72286cdd14d33b40424fa6c2b1c0261afc23b3256901128ae341baf19c31737d9de418ca9f0d11e2f227c0cedd8ab036ee7f347fcaa30f0fe8a50c4000f62830c9c48d2c8778f35b047d925bc103681c9019c9d29427dc9a9f0563ad34c4a59cddd176ced37c486692a11c198524413d84ced0ec49955c7e84aa150adf593ac6ca33e7b15ae33f446db14339187efcf6c43a330eb08249dbac80a527d708dea5adc8098fb4f0adfd5ed48d756d1716d37175c019cb0ad11a5db534488317632164c35844e0428970b4f4f844655ddf7318ba4c85c11edba8910dc9f98c3b34226d1b99ade546cedbe11125357e7c3628a1e50ce8f3b840862a2a1162c035c4604221d504087322c3ba56a29014dcbcd48a4709d51b2c4d2ac14b74b4b1a975170c6daf20490c3d51e04818dc0ff1681dc95c3b7b030108a1e9e7417aa2d5110679d1143e2543e30ff934bdc64062dcb0ceff302452587a330ab66102c426cd3e90874a133c267176a70a0ce9d346660c49b104a6b5bc227e6d87135535f6c278b9e351f757641c6a5754611baae54346e41d9ff0d3b2bacc89f57b8b03404305c100acbd521381a6545ca9588d1b14a3d4c531e55392331bab8c42171a09163eb4514505b15350c71bc7747386275f0f18427b40134030b03542fa147961cd7b185ba54ac4dcf863711d08dab40075067b1a4a13f3c503091d90f903b37455142d8104fde4c0c3b0ee0cf012e2473c79c0ea011578773ac2700a0d302c31a8944d2ddfd30d443eb54044a5ec71b7962e3c862fb1770b5dca12405baa2ad1bad6553c33662f3b1eeb0ddf413ccc237184bba63487cca66312edc03ec2939098105be20eec31626d25212abbccc262da5bb1892ef1ec19e14b091a6ee2bec5a137cdb22562dcac8276c8cb084e594cc164aa403116841fcc7b4b7fa907acc89b44672e43b1ed5c3b6c4d628e13182f7160c2a5b5b551d3b74bf43873dfa5106130f9413d3f58d09adbece4738b5c21078b15ab419cd0555089b1d224187827bb098d9283c608ac7a9079ce0a84415b71cd0fd3716846d9105af1db516ec4021b8b130965640c4191cf9571466b330c2172d951223931f8436bef8d11535b7af40c4ddd1320cbbe5ac885234571daa5dd5c34cc0b09036e2b5d44a26d34b133255edc1f7858990cdc899fc0812a6611b513b78c0e2fbb0d1019c7f646c1baf1d174aaeb4c48bcf3ef104f02744016d40730b62ee34423dda1ed1d1f13e943f9dcddb155547ee40b3a17f30cb01d8043fe3ee231c729fbbc8099a4d1185b3a3dc240bb413 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_48 : Segment 603980000 99706419 616562912 288491739 :=
  cert 768 16384 0x1b31ce7478cf416f01406813440ef5b471e84f35b4429648d1165887f247e4276ab1de900c5c0ef490ab0727a9a7c3e9f803116646cd44393119cb1fed6ef6c5c262d0312329d08c84bc1a4d1a8bdbd74358bff25063c4d47c64ddea051022774542b1a461702ab6b0ec6ccdd0df16979fd1c37b962b50360fae2c678420431078b223c54f770d91eb33de4c1b0e309b17705fbd412dcf2f70a4b09dc471a9080b1e672b28430ad36ef0fda222640afd72711d8d1f65c49f505f3127432e4c1e80d98f0eafcad0427c8c61f0dbd24a2c61f167e10641c98bc74d01e2d02d53b2944655d825248b3c554051de63f1c4e5f91c780be66b124b223d4860d9dfd1a743da947b1b2523127c957a46883de1d11baf047c6415a8d50d26989cc61f355751be50dea46a8926bb121e7fb24448a9c7d1afd09684425f0c01200c63e2452b596ef18642036c77daf2050dd87a55c768ab7a11c469e67c4972d713169d6800c3d96f44310fca69e45864e05f1019d62bc51273dd309b8127343a9ccf4d20bdfe7c446fdb68d01df634ec7d1dbe010cdb69ac464818d111c041ac142f034a591c6067a844b70ed57245aab5746c75713b15e83e83444c6dbfd1c354af34365b4b050349be51c814b73ef1d6ee0b2c6c1a6aff13b1248240d08366b0a7705f7478c3ca950da813f6c102095eb0fde28554189f8eb3057be036491a2ee2b166881fbc011736ff03c8eadac2920b7212373e25cc8f87f40d0ff7779247d331451094c4fb1c6f186c6f1035a36048d307417224de25348122437300061cc944d97ab9f03c780c34042f0dbd0b5f2f4dc6ec2b9771c5cc9cf4760f60b921b72085480695a791c0050f0c6ea70b0504de45624668528611f146173c90b60b2f23051ae2c10bcbcc310c964dfc5ca6089313b3db86c2bc82e0f1efc8d99c53ccfcc5230977b5443f3c5d71c7c404c470b849fb0c1a6a97c5c31f0132170200044a5d3e8f089a0a48c14a30e651efd1448c472c95110d565bedc0b5ee5390cbaec7840a87aa770e946151478df6aa91d86ac024255a163f1fc0a446411180cf10d450ccfc23bbfb130cd72a244737ae9d3205a1453c856bd12915f1453cc8d3435ed13a0fb994503cbb2b038c6ef7c0b53479d1a32aadec856dfdb119e64387c11d9339f0851d69342e29b9b120630a0a47c212d370e466f8ec5560b71b0d46a25142109945121e66ce343c545fb714bf2474c754e9159059add4fc0ed5da6b07673a93c07e57119121a198140b38262b2025308c424a11d4b15fb62b6454d8e8dd045fd2a84906d576f2022354b488ca73c100cc0583444b74a97198c924540928308d1761b890c70b48a75229a77e3c48447ead13af27984666aac1b1245294fc0af96ee7247526c2471ab7b15001e963b402b567450e044de544cbabf7522afce314466b003b09737c5ec43e432051925586b40c4fa8a3182a8bc0454198ccb0abba9f2c0d0577ef185e8772c36f00f2d0e86311dc1956cd8b0820f3d1c90a2ffd10aedf1cb4223fafe516741766c87fc9a5117d9367f48c03eadd16b7abd047ea3dc631b25d2c246c9cff1503f72aff48e22ea070db46a4cc913b9851095a280ec4a6a5021102ddd06c1720762f118fe1a24445bb91b12a464c244bee5fd503362907c1352151b08f946ce48d5704890cacc2dc40edf6a0d057e5599c8e8efc9b06880495c16f532cf1c9f8f8e49005f42b16cd29ffc60c091130e951ce3c009e3b6317dc71b2c2d1c19cf20513913c4c706adf0c1d073d4680c7a7b08784d734341ae1e90774e715c2598772b028361a84607e53af17d9ad7c4164cc41503d72537c72ada7e71895b94f472725a9b023be2d643a5aa807169d99b5447ec39e50fead7e2c7bfa24d91b89de84421a660f706e56d5343503c8cf1a74449fc2cdb299b0a37bee044ce420510ce0046f487aa12370796871a48adfa46110bfbb1dc70f247af06df93bf463481ff719ec6610c6274bd031a6b99e2c71a4c1511b7c47e2c446108ad159d1480c0a20a1c5230451d5c37bb0c1f12399d6547bf5e89d0f2bc22ac0f1f4fd7006cafac43f4d3fcf1e339c1ac1dd39953136793f04295174811e808c2d4334d2c77178b732141f42e927040f98bfc326494f70c093c9445f92b1012403cf00c02827ca101e77ac047c43c5871ce092fa41e4047f702d38017c13a80b2b078316dc424869b0503a2212540de7a3ed00b968a048c3413d50f225c9f43232e29f0e83b767c00afb74d1f0cdb0dc56fa4a9913b8413ac7cdff7eb05543705c636b88e918476c42c419f8a4d06654485c78943e5f094a623ec061ec8f10e42a62f42a1cd3670385c78dc2936907701526406c0acf969f055fcf1c481ffb2b5136b3ec5c660f14ad0ec373b4c8e5944b30793e713c5e5a07910257a9b94226ffcb511ba9e814224a913b1dec1bc3c0da0c305118328694165e07051448f3c9c1ad2b499021addcdc23fbb3691c46a769c3a73d6911db81523c477af6d9088b29f9442da78c51eef8642432307d751b0191644578f9d230332f425460545a1715af48b9405f193b7176381cbc87776a810a0a7c9040f680e7306b61fa7c434fc5b71cea8441c62cfa397154e14a4403f7186f1ef14fbcc801d5b991e1efff74226e8ce1148378c1c5619c1170d2525a1c86a70e7b146fe5ca41ddd5981204b67dc44a21451718436df54801c84351475f791c341324531599000940b58d33507284281c513f95530be7c9e9c7d6c923b14ed40b447152664b15e30dfc47b0e39630a30d47ac51948021096e7550c6a1e204519188c60458604d6b172bd937c3c1924630409ce8444ff4a22b04edbe6d4620aceeb21f70dd8c64394c690f777316c5c88f0bf225bd88747fc4b11305f9bffcc00bd8bb707ae7a26412ff1b011f2b55a6c7634e59722a5944d487f333f70b50b64dc2e66658103eaa3b1c27731e010f4e4e8b46156e8df2083d6c1c4bc53971142f8a2c4574af9231e5c59e7c8a93a679001dbcf8c6a4de1c715cc0b594796fd0f104bbf342c0f0337551662272946008f059113cdd11c247974270f46ff29c65a3e0431080f7fcc5f2ef1950b177854c766ba909040dcfce425be9ef7151902de43e58cf551a71c947c09d4623113c9f630c314707a71f72bf8045beb857504d00c4cc64b42e070d10892cc642d411f19ca4e95c0f5ef5f10abd930141ba51e870ec64c0b4241727970b5a8214c0acefe951af326b9430beae6713f0cd20450e3c73716558d5ec294c35d901dc9adbc883bdb7f14d675654894bf3eb104ca91bc6703de0704741f64c2fdfe3dd0841c518475440e871197b5bc40db713f512f00a4fc7d0aef210f72d7bec8a778d6b185a5ebd421a924591c0758d9c3a41a5671e10ecab4738b86db11a6b644c1c1743190ad0254c4754c047f0bcf37b0c69b204d10404ae9f44dd499cf09d16e6c458aed3c123aa944944abc6a170a03c3e6456583c690da10f6643439b3d50bad8608c4d9b0f250465e89cc53d0c3ff22a9145348c23f29923b32bc44664f03c904ef0803429928d6b213416fe43afd81dd07c4dd4dc246a0c5b2104c68b405d61a4322bc8acb488974675154eaa2bc851478531f392e454135afff1177c0dc5c2dd703bb2315ee58c7153d2e519ec1684c71ae52eb0e4136874231ffd7b0791500a44c8b25a509d483b643aec7ec319c91a1e4255c8ae52212ea9b443d010bf0d3fa2bcc7897203320fb0ad9469de4ca1052c5009c7606c1431f627c59c366071410a0c847fc015c2c2101c58b9946056fcd1098d115f44e2092531386faa5c3e318f410e764e75c4b9fa95119993d24c89e67a851bdf037d48d53c3ed05e48f254146400f31fd43dc7c12951fe50572be88c25d3ed9d093231b3402d40a231e0c89f8479b7d4f50f9c57c040e6b11571def7382c45b87b6115961c62c25935ff31cd97242c220527bb1f45a8a3c452dcc051bd179dfc5211d1310ebe814b41d5ce8510ec70152c8860165716776f25c4a78451704ce1f9d44a0ac7110dd63ed7c4909009b01bc6ea5449f2a1730d689c5fc6e671c5b08efda8f45d4fe08f01c6ef424731930d10abae981465c6449f0c1c84ab4777e9d250565923647b7ffcdb1cecd64c42b3897270d51b000447578aeb1bd2ea11c70de9f95187fa87a44db41c29049716474272e99790933807045f936b5b0e02ab44441146a6b23c32109c3c0741cb12a9aee4c65cfad7512230ae244d033aad0072483048004398f1875aa04411e07fdf1b71ba8c4666813ff04da3862c8f4b087700d9f8f244d4f07510313c67e4000b95db18c921ffc7529953b23aa8c40c1c162343207d5f62c8187274b1fb7901ac31251aa720e0d180c68e56a5311d9e99847db17f691ef9f5e8486f67b0f03fcc11ac104cf7730e160890c2d544e011d1c4dbcc596c871305fabf82483d5b45921bf220a41d57d2451fb3f4624417db4d11b20430c41cb1e30f12883f6942105ada916fd3bcdc0ffe18591f00ce26474bee901081b09e746003f04523f4b9d1c3741acd5185e58444151b7097057a5a06c05f16633 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_49 : Segment 616562912 288491739 629145824 921281389 :=
  cert 768 16384 0xe02ff8ac8626f7ab114b64c1c24c4c7e11dd0f07c424f4a6370df57878c5edfd68b1b82baf8c2e85d605101dadc2c8be402c906f3e39ac802d47ef1520168347c2d90210468db60c4b6bc78d2352adb4c5f604919003638184959209b717a54a29c8f9d619521c8df3146075baa31d46ef21c63739ba1208a2d06407ca305f18ab90bfc1e1560d1008be43d485df494b030c95a6c4444c7d112b9fc0bc52e594bd0eeefd8445d45cfdb168bda96c8cb11d111ebe3067c1ad9fb6907c869b2c41557ae3002cabefc4c13cb070fa6ee9e43f7b09891cd826c7c2c205e0f21deafcbc34d071051c2f5da647de7ffc116cad13d420c15e1919f143aec6aed23b1125f68ddc8e5f5c590f43ce0846b6f07e71b205c9f41e33722911e814794231c4cfd2552d917c4fcb28530d532ec7c2cb5ef9b24d6871fc07cd7049156e5f3ec7753613318769393c21c7ca5321d9f215480f6543302a02d2148a607dff12cdb076c4b0444751c058553c3692c44f1eab3589c28b1bbc11b8e0e3142fe12b530d243ec7c5dc71b3514b96d75c63fcd85900473ab541c7761a31f8b30e0c2b6e8b1712e46432c8b5d25ef15ee9c1ac1be9ab0d1f34db8442f0924e317f7e5854009950a10c1d08294942be92f0e58c0d4c006c9c29236b5f1f465180b7d1288d199c228e63672211142cc23c44c0d008ed439402c8ba5711b5e89f457b9ced313f64a4747a5747b90eb3c6b0c7d7f43771c51f57cc8069275f1ea124fb4667d85490cd62634450d0b1811fb4ab8cc1cbef411074843b6447065ceb1bc4bcc948cd92aa311bb18ee42790c46b109df4fa4232ac8ff049a4132436c9e005188ee551c452dba9b03a1cc7bc269840671911999ac494806711c6c1f5bc4728f9f32174b7e247ff45c290947c645444bf676920d0e6704101df62f0516c576c14eb2e690a6fecb848ca4058321f47219c3ed0a19d0cc71e68c911b830b04b2c888428d549ed1fbe9c2a404058a6f0b1b14964696ea72f1001136341c5ccaf51471cb85c61cb843f00cb164a48278ec7914440b73465eae23d09ae0a98c083f686d0a5ecf2bc421be0a706468fc3c5a1556a11bbd45c8c5a20a15702db2159c13f252cf0998526e427f4b8911c11d882c1de61fc91c17856d46dd249611ddc554544074467d1c7ffa31c75e97c2f09f98fe5c84665ec90b198c9f475cacad109edaa6a41c44035f0e0483aec1afb50b11728c5bac1f7e965f1a59289bc53a64fc32237c964c57379a43010ce90dc6933f96b125161e344af9310b00ba0490c33a8a48516e3772045ab36af522e99e4448ecc3571029a97b3c3b8c54df14b2499cc8dadc0f31527c6a7c8fcc2f991146849dc31f649b52080cd87c1727434506f56408c323056ed071ad77344c00aa1501d1e4a144af4c6bf247385c848fdd225f04baf96e48920c9ef06a77897c5e930fe920a17e2f40ef8efed1c2fd422c586783990dceb5f5c34a1c7471de3ba73457acb9c1153d08cc462e2e82b1beb482144fbde3b3074e4823c60d3103122eb524446833c3310dd4b0cbc37deaea30e35a5a146479fd0515f31a16471fcce951044f89fc1838202904214752c144adb7924ad4233c73a01d5b07e7e8b4c320d93030c11df734004617271602188c425dc24bd1d128e2cc3f3be36d06212a28c78ed369317e9b93fc1491b2bd049af4db42bce54a91b34b731c919de12520f45372422e287b5233a1dd9c23fce14114c64ebec1481e80112c85e3547a39a5a317a77f3dc9029826b0915dc69420e2dbbd18784492c6c045a130cc4d3124812305e701f8854a41179f97720d12e57c07b22c4112e8e73cc3c5e8aeb14299127c3e5df4b30c721ec242c74893f18175d9c406d520711a0c6f7446f7ec32f0802b67cc09fb1d6f1b2707b54849327130ea4b49fc3228f2f91d1354bbc44ce6f6b24c65d3fc4341a2cd17d3f32144a89e9fd1777d514c1dd2aa79027438c8c20b4454d1b1aab92c1a7d70ef120e722242876a0090a674b4cc692cf2790208da87c59ec3b6312d924a1c0d40905122dcacc3c4a8e595b0cbcab5dc3376b6bd1075d3abc433d29a5055f353d40e6375891dcbda3ac7fb97d03132309a6c5190c6e511395dadc31506b8d0691a45b48eeb74d900548490c4f67eebb1f5eb0aa43d2a26a704dbf364c7762be7d1119a3c0c57aa64c117e0ef8fc7216bcb114228027c6071e22902bc327e43e5697850951dbb1c8b5372ff1c26589f48e50c2e9064e85edc18b008cb13d6d0f8426e491230caa4b3c4187cb2bf225f726c46d2340690b564bbdc481ce705017a0898c70d116f10e7af377c33068c7310899d48c83bd1b0700133d70c204bf51b2129e892c3ecc8eb51003d16ec07df60b706f144dec6b8c242d02b0bd30c29e7560520a1c49d47a84828906118b45435ce64bf15d23c2748e811a9108e783d4458e880e92148b029c73e1b0092430b5f64662a6f2318e38c43c22888af101a08681459b901c11b26256dc57bbd3c51e237ecc463bacf2d131018ddc6c99c1dd2175c0124410e8a932263e18cc2679bd470e039dfdc390b050506f9740544557c1b505d432114435bfd7b0b344549c29979611093747d5473c5d5a50eabefad481ff42990dd66de4c8c25dce712b92dd3c107a00fd0ee6c42643905b4832013fbf7c38a1c027138deeee441e8524b10fffbd9c803c921d06c1130d48a2e859102719fd0c2b2c17890002f9c54275ea04b005454534609443350d4f57e5411d9263b240ffbd2c724f7d13146a8fd1427a4ef69191fda2841120b3ed01d5d012c741c895f12042ff4485b32c3718d7c5af4306a451d1aad0509c5dc7ac872287b43c484ef88c90fee5633c1611e46b1bce66bac1de4fefb0126c197c6139f21f023fdb3d464ddf30d18478e6f459b35bf9151a13fac62209fdb1c12793042814cab10ef2ae0843888305d1dc11ec84215b723d1d6b57244173e792708c2817b440c8dc69134ef6e3c79bf27d70a9c1ada44b08512f13cb956fc169240b522e5a90247bc20067200119664359e2f5b0af66d04c1376da8309b0a65542ea8a763167130b14366b06e91a78aefb46391bc4d13788abdc5a5fc7c7042ddbc6c18d7939d1e10a9c2423ec137b24f603b347a2db95308ecb2ed4916600f912805a2641ae6d6db0d628382c8c56ac1b1352f81dc3b9f31b71917661140bee28570533ea6140b53e0230006076e4642fbb590f32844dc26df8641227c86bac8b3604c1053f00d7c4cbfc219061cd730420d81b7f05a6df3cc5a184d750a546cfd47f940a4d23890d9fc350e082712e7f6c8c728dbda904cbbb08c07dbee7d015bdf5ec919c192d1e6d0e1ac48e5a0771d79ee52470e1c15d0281ea08c1c57d74521c4a2bc486d68b7d020b5067458f94ff90683875045e9dab7b1d7439dbc70c59def162f7b7c432e2371d225647b048b50ac7b116f6563431e51cc7209a33a6412d038f50974fe0c40e32992b0f80aba5c87f46ef90a3b6f7cc035566d31f2e276bc3a9b89b301ef3ceb43d0ba79d1384b31940476ca8b12b0c91946494f693134d3a6945620e0b70283773ec3dffcf11090fc685c031fc4db057edd72423ec5e3b17f9723cc091081ff106de002437cdefd706f7806fc85976d4302e5e128c23237e7311cf75d2c298c69cd176923b4c7bb62af120393a5cc76cb75a31cea8c4a44a4a250f22554adf46991ba7f0b23711dc0eb46ad51559642fc4b702187235abeac40030591b1fdafcee43648574916b294adc3a26112d23ca1bdbc4d29f3370fc5822ec278bcf8f24c2e70f411d4713b1b04d9ee40bd736e70d786ae5c6644904500dfc0a6c0a49352912c0710dc60cab18b0805a471c185b5e9b12471aefc32aa31c517070e66c52111d4120b9918fc34dd0bd7241a08bac24ec3ad30e17fd44468dfcf5b1c2a0a9cc2ed4cbcd1572bb0347ed3054b21f04754c0351b21b17e00ab5c8628fec72149029745f3c533304bdacf3409afc1c51d0234a448bdf6eaf02eea36cc913a415303af1dcd47b5898b110893987c816fd93f05f36bf8c290fbd1d19b3d0f94552646a307681ce54610f1dc113877f5747bc193e900123d884029fd65f2111a081c5fc32a730fc72f26c742dd1e511b6fd8ec260ff3eb18d22ef7c857300450fae0beac63832aa90fe7b5fbc134e34590e0dc5a54868ce0b90a4812194519e5b970c608fdc4801678850cd676ee4650e8d330c2696b343c618ee10b9a1120c63a078b1153bcb83417e8bf9d2430475c426b1abd3131a6e89461ea463d0bb78f1d4422f93750710f2d2c377cd6490d9b6be7c8b6c654519e65937c513b50d508c13d62c587846ef009eaa6fc1e117bc514d8d0fec69193df102dc5bf041c32857510059375c29e062bd1f3b4852c470e427707ad9dc8c926766c110c529264400dbb3b0663cb6140aee4bb50f7298c6c8202951101dd270cc24f73b952372df6448e9d850b1e843f4bc5e6f12cd01694a7c44d4a37af1a8d9e7dc576bf7210b8c2611c648ff23924001aae432a7ff4d0e940860460e820251ce69877c7aee0397128c065cc113208db (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_50 : Segment 629145824 921281389 641728736 188923743 :=
  cert 768 16384 0x24f96278c2bc0d9510555354fc00b04e2b22202ded4076e1fe309591c09489dc22d30d25d83343ed819310b8073f0c052aab131e7bf0bdc231fafb70e05f27046386b65308384bb8c750f9ddb00419688c55698a1b1e6562ed477a2e42d034174c2c03aadfa1130c375dc54a410db0a120e9347454f92b133e542f40f0686212602807ac6e0bae110fbf33bec643c206f1e449b3542e2392d70f10e9c241be6e4ab174a587ec33a5b1a11f5f060fc13431bdb200d7a5b48d0375811246cbf04751085fd14fb214cc08f539c90422f3bf476c6d25d13f4aa64c29f44d591a9166d148e6a541510ec5360c8979bb79056feea744ef568bf1d9fbd8ac51a437cb22fe3ff041b0502a5195a295348542033d0421dbd1c9110d93116244b034975017f310e4ddbec31bd074721834f0948dac0f1502eeece1c2c839b771ea039d9c2df0a2d7119350e54636667bd154536e2c6972fe3506139816c7c693d0725405261c7fe45d9709481587479d5ff8d07bc27b041fefcd530f6edc20475d0a8f30a8a1023c0ae176911d9c9e74c04553dd1202b1a08c1f9da2c924ea8164c67645f1f0f38fc2e417b4f3e7214656a5c2fc63b65109ee1f8c5f72423908a6781e453362f231059b861c23e5438d0f507eb4409f3ab1f08973da140079739901128c5e42fd2ac5705fab3abc88b2d8e113c1a18ac5db35a6b1e0af20c42736698915793c33c833b25771c90dab5c07983959088082c94878754691848f1144035fe10708f93392c5d8be6bb19608a13c0ce5e3c702b6e20c48644da9d1aa9e4a6c871f1273123d8f0640baeaa8b16ac1d97c74f95f41032e906fc183d2a6d1225a03cc634e894f11111794c3d6aad1321881fad474f875b11e50eefcc52d828d7112b49dcc2cd5e3e71309245cc92a104671a653a7ac79b040db1b3ad329c3fd759f11235064d463c5b999037bfa8a429a67b6d02088c3d4032297d1199f917dc4b4f674d071f999ec4b9177b10d235e46477c5bc9b0a47144e42bcbc5d72257a6d4c813892cf17c8529dc466f75090a5007234501117e91f8a470bc8a4a5ffd05a57e76c4e73c0c91a87db73478a5f037218e3dfd40d99dbd11bbd838bc8c1e60c524513884434375d6510af73cfc814b3db70be5844bc41ed740504bb705bc581e44371abef4e4441966c1d055fe590c9302cc211f0a9682c298847b70642a5f1c7cfdca41074f3a9b467644fc91e0ff334430733c1d10a87251c01aa682f23516e1646bca5e57046bccb6449c8bbaf094defa8c1ce61a011d9b830bc322c0569022d78f9c8f706ceb08278e40c7780ed8f0b380d94c8c6132a108eec5d241f8cc95b193974dfc02a8fb7d081e231445640e7af030bab72c386e697b20de2e6745deab4ff0a8aaace4313d5d77202b0074c87334f511b9d5586c23ee6af30ed993d7c61dadb030938e969478fcca8d2376438f4472ec3951d4ac576c97b9a9bb0b67d807c11ea24011c2fe473450841f9f06a7fa0ac94c394ad09d0f093c1688276101aa449749077765b0008d519c0ac6585b18a9895745537ff0d209d82d6c47c27b83225bfa35c76b603d50157fbdec7a170b73120d55a94920a6a2f0437f022427e44f410c482fdd449f6ac551ee3f44e43b2a83eb243374a9c1beaac2d1b76dd2dc8dad66131a9da140415e1e3bd1e0ad5cec562bedfd1a673f81417e3b92320d13c96c4003a0ad16d14af24091fd9850d385390483408729124a6be246c8cb165211401d3c4112a5470f6f4fddc53da7bad0d37411dc886da80d10185c11481b013e71d71b4f1c1c06c2990f0f06fc46fa3712f18c58e98474e1033524036da7c01e8e7c919bd71e340d18683f0ebf54b7c453e0c6b198bd1dd488e9f39f080d4791c661a3ff10bcf7cd1c2ada1eab1c141a0fc0bd258751ebc3dac40f9b7c3505f11a1bc655de22908344f1cc44925bf917bd8202c71d7150f04f67700461fd541b1c63017fc267399b31ba032fc45a267465073f15764382f9a890b837df3c434c661f02275a4040afb7a6b0376b4e1c053689c30a32c945c3b3e437b0e6ef693489c85de117671da1c764e4a4b036a997f423d15d491f2304b7c5c76a90d1d2094aac284efd0b118beefe430b729151bcc02d248d9a25290f8959ad47d7ad479206ae21cc57abccdb1b618a0d47951dcc51bc623b54457baf3d153d83b746bce963f24f030f5c23e1d733177ef4a2c7bcb556d012baceb4026f266916841823482c0d3490ca3d28348ad2dea70016eb09c89dac8c71a86115fc1f7efd7102ca9e0643527d8fb18d82af44099590a914e86feac2522d40d2426f4eac88c8c9b11858d70a451c74b95183350e3c6b3fbef11128d002401bd8fa90614c16ac0ed1ffdb1a4347b7c1c87242d07f1ac10488cbb79d0f74cefcc96712ebd1c45be3cc13eabd8925af3a6a429e597d10e0fd8bcc37f2b2c70edac31cc0ddeba4313c44a7d46f2796530cf678534638765c921e2463b42f8bc95f1cd4dda0c4887ebef093b9d1a464ec4bed0d662d1d41602ac0301220dadc7f2e9a8b0fe9412fc4a988b4322dd9f134773228191789a99548c0cdc27114ef282c0c92d2291a6b831ec722340e900c5ad0742baab7d30b4b8f89c23dd0a2b20f38411c0baa4c4f05bd5e34c5f243e6723dbd348c2a48a6591a0c8c95435e308bb234bb0c843300f4af0aa238384858bba991c99e086443b51ab90abfde76c7d18e7cf04e83c49c1f9388370552be7345652da1f09b0e54e4136e5d052580dd0647fa62eff0494f5db42c9c510d0b40264e44601e269173a89db4615991bf1c43d2cac7e70528d17df557bc808ae49115a5dccfc46d6f7ab060e28a741e870d951c46ee2cc01392a370f2ee290c2bdf67d30d1f10d54584cb5a50180a72943288936f0bfc67174578752bb02764986c892aeaa3132ee465c5a886a5d016997f9473117361247ea5fcc00344ccb16987bddc413b0b3914e06033c447caa451b2b64004074d6a4f14711169c15a8abeb0c7e1e9c46dc1244913b902f3463984e1b0c44263e402d11af50918166c46dba198d1331ab41c21ee308709564daf436eeca39051a32dbc6dede341051dd970448a8d4af1431eb2948ed11a551e1ac5684930a49e30f6b672ec41b8cc611d17b2ac4599f4d7f0d16398048e8fb2b51de54cd7c026d101b00e59e6e465bf76070b0f56d2446e0abed1a93d627c91388dbb05055a9ec69393f3710f978cd4904af0ed0e69a998c6c677f0318f2f893c4e3b8295151b347c408675d431aca631f48eae3ce50ce04bccc227e8ca520bde66141cebecbf119fa4c64074ffc811d550774c1e1c70b72386a3bfc617f1fa30c482125c438836351f2952c6c30abce59219b74ec44676ff9d194ace7d473de5a25028425cb433bccfeb1c79921a44fc8376f196f9fe4c182a67b516d24f094251f5a6303ee706e495a602a3100527b8c7e9ca3c908574d71c3a8b7d270e04147ac140c1c0b1bfaddadc290694bb17f752fb43071c73f22c00925c2105354f1c750d39c5ccb1121101703d2463ec795d08a09c4d404f2d96700106a0e47b892ebb1bde847dc5397c1831519d5b0492de17491aa13345c5e1287d31342ea17c60dbe60d13c84a3d47ea41f610a99c883c4c24c2b30d20dac1405f4751921e4d4f1c3f2f512f0490cc2ac491e60eb080905f845d532d73097fba3c477711fe9228abbf7c4f39672310918e2ac15d5e43b13545ead40cb7bd9b1d26c19cc6e79f7f704af0ffa484f05131114a15b5460757ab11a8c7edec5f01b2af059b22efc814c6c3b1683ff964275e3aad24dc2d90c881df24b12424752c6b0432a105fcc5fc454bef5bb10b8daa9c2499025b01e0b268c1434079f23cab6f9c84ecaa8710990c85c6ad34f4d0b9bb2cc439a95a6b08a89557c4383f51718ec2d10c5d56fdb303ac4106c961650d717dfade3c37a1a16716566c0d476094fa7066569dec3f5245851982593bc0e22a3c912e2bb72481c164f11ee74e39c1dabb1ed0a4733d343b8d46f30a3a5c41c497d4d5314296029c85b1a347164a1da4c653cdc79004c811ac0594869704e6ba5a4912259af14e9980cc8e77b20f07ed738941e289b5708b2ca9fc2336993b05dbb06944c4ed62b11feac9fc796078271a504916c468476730f28bc51c958cbf43049ac1aa47210a4b901a24ef0470453eb706cf5ff9c5a730c6f1235bacfc91257c57256b844cc28e372390f19912840fa7e5731ebfd3a1c3040d55901a6861ec1116bd7524281619c7cc7ce7315c23922c83793e0f09926f8ac24a0db1715e5b54743b22bb6519042a07447594a09089708e5c030d7c3f0007be50417a219af113a094242d8aa72f06961812c0277886100a3aaf0c73ef6d6110fc9395c38e1fe971673914bc2126184718cad79cc48a08db7100a9db3c88fe713f12cd86a6c23bb1feb15083c1cc2b85d2090e3640d1c8c191455008506ab423c2080509e063d742b9b16a3177d8acbc21f5aceb0261940846e9e4acb1306b80b4513629651e84ca60c94b3ee411706a284c305f01352270842f4044cd9a30084e60f436e9a36d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_51 : Segment 641728736 188923743 653492448 1876133927 :=
  cert 718 16384 0x1c8da52f40fb5d0e3029d570b45b1746b1110400ccc21496ab51f085c6740931a9f9150e1008c7273c6bf0f99ec85c94fb01e11ba94c29c215687af107921d8c1d0a8ab709c8a682c59d378510d749f3b47dd89e770b82b026c8e2923a7146132ecc9a5c99471230b0da49891be6f046ee8154399da8b92269fa9a465976d4f23eddf6d431fcaf7f0699cbb5466c6156307ad3f55c9915a377219b8077c22b50bb323f2fb18476d34d870abb8045c43efd0c926bf224f48f73a39b0d81bee6c50b6f0ab00c2bd66c5048e8630eb7b7a747d73fa070dc1ae25466d8b7751f79ccd844e823f6f1fdabee1c8363f7f30779aa6247ef3e99d0c528783473a430f91a38106bc910eed7d0381b352c17b8d4f71a37d995c06948d3b0c34668445d0c7f710dd0c90942e2d47590becb7ca481953c65195d4540455a6b99510f386674898b7a371778a65bc8881363917aeade1468e35521152f553e4561e91df03c1832342fcb74ed06188770c7536ced103cf4566c5f6e7549244f0ec0455e96069222604fa42725053106783d1f431fe6b27167a20cfc6539c3f7114d2598c9b4029f909881745c8649eec911136897c7c5381990131ec824774ad5990021b96944f9196cd22fa1277c3978ed4f094cd6b2c2840868b103ad61fc4948c3510243fb00c97d64d19030863e8c918cebcd01756d5bc3e6bf3070f69ec51c5c1a50470bf4fe01c7f2513351b699c50c0fcc7813008ba61543b8441ef1780bda3463e4b2d309659172c25079dcd23283594c0864bf391d747d404717e34c10832d85b46f2526c317c5601846bdcc1910ffcd2204045c85f51b09d68ac30930b3319163236c6f3a495317b3ca49c4c6d83a71a2f770cc0436ac4b0297c5e3c505491b710f10073c017361a91ef22dcbc762c8ab91a5e02e8c89c18c79019e358a412aa359909cd8ab5486e683bd193d39b045ba58a9903b0a420c2caabce71681aa36c2059f3d51db5f9ff4432920e500e35250403cd47190fbf9f8c47d40beed068c918041496b7dd1d5dd027c84ce9da710c819fbc4bd0aa152001af5f478daecdf2534193cc8136edb507079c04427aee54f101d708dc6b9105dd2395afbe48a690d6f19f40155c771b870901fc174bc0cc4e8832153a0e641a0e6e110075dcadc649b702b23739db4c3265e3ab144654c0c567499c9244c166cc66824231094b3f41c69729ff323b931a6c988564c920a5e60d47dad1c7b10af2af3481e89d1703b2cb2548285c6390f259a23c9a3feb791ebc3abe47fcf6caf245ee9d2c64f0a3ad00cafe3cc42c3d5951a6676924078638ab21a7eea5c5a03a0b7018078adc68651de90fe816f1c0abcf80f1058138c414a66a5519a9b918c034567bd217e06f4c4cc8962918f8afc54520a9ad5019218d5405cb73b70000ef39415bcb1a11be691cec8b9322e904e6bc38c3213321f176a85eac351675a924459fc644f5aed57267e4334415f390fb1f5cd45fc00128fd31e391ce84547d9e432204db3f45585a3b509cf797a40b5f039f1d7c7642410818af50c2c6b4dc16e84963128eb44741bcf3ab5190bf0b8458e458cd1292408f42801750b067e4a80c15066a3524e39d4c40dcfc227086af8aa450e3d89b084e9b3fc5c61cb2b0ac07d9f403de751f098a7f1f405f5285d0511a22f468510ccf1b6b229c471a0971502d2fcd4c580db57703021c1244255cd31106ad682c49663ddf01a26fd7429b9e4ed134ecda44080fca411f78196044850a66510f83c31446801a770d0377ab4210c868b17502836c88b453c5147beb5f41f185c290ca8d710c6ed05517254be97445ec7ccf90f830487437da9f6516dea361418057a8b09d1204548492c99d188f7587440dcb4bd225a5dcac78b34f2506229108c18fb33e91af63ef0c849cba7f0b472d70c943349f91f02cac1c8796e8f9074c7cf2c0046bd31231de31446b53f1211341de1bc53ba7f611d7e4c494667df09f0e8f79f9c81fb76f30bc9ef44c2c1352271e24d088c05e8ae890ffd8e71c976d599d22fb87cdc14789e4706d13d67417a96499233a6bbec994a7b5922815643c795b9a930a8c3320c6699481d1895c2c5c3ec4f38f1d1654eb49223631d20d4a44bc88d9aae324de9dcfc12f7565b0fb49facc7edb4d951c01fe3dc37f2f589036d99294578016b512818374449da42ab1df2398cc7677440f164802aa4872fb3691f87eee147f74872301bcac59c833335f51c5e418cc69ba8a5315ec961f4503272ed190974d4c40f6bc8b0bae4768c187f51c10e56e4d9c367206f11d73dd5d40806dca51763b17ac82eee1491fd5ceaac885b4ec9179e3277c4d6b3e7d0a04f675479337b49087e8ff748fe1870b136f835ec6aa8000124b45c7fc35c178551f95d28ac07fcca3322b57a77c6caf2b2d0f6a275e420af8461104df5c647cf06e4521c8c186c4f0a208f02e34b0945c1562b11524e2a0c7bb6872f2422c320490a82e7d083efda74112e56dd05b7c24bc4b01b37105190546c1c683e1d1899d805c0d98d0ff18295da244a5f9df111017b6ac747a32970e163417c39a88c990f88c9b8c67ae3baf0e8dc7934911197ef1963257842dd7b91323ee497dc3681896d1c44efbe43f06f7e3234ea203447a92c432395ced7c8c0e6edf24f51f1e4124ee8c1117c58dd422e17ed3067be5b548d661c151ef1a8ff4894834e5058c72be4335b64af221a4fb8445d65f9b1190e17cc175973170f2d9aa4c786bfddf0a01d3404368700ad1b82b7e0c8a5b38151a552b3a4195a2ce51d43f832c717b696124b2f67f44bc94adf2196f969491a19539069df21bc7aced71916386c9645c65054f1015bfa141029cd370d8bbee14458b45f1018a027ac18ba1b3d022b2096c6b14b84512f82c41c1037184b23ffc064c38c319d70ea8f75e4972037251ee86f19498bb8b711dadb63747f050f490a0b0573c7590e78317623d09427b9b70920316ce5430c6b25522e065a8c1991b45701555216c9939f3eb0e3ff18c43ac14d1118f3f27347ba689ed113992ddc31056381000c03db42641fddf07fb7817c6cf1d1551a90cd5ec4bda5c5104d56ac241e56aab912579b02411a78e292121bf2542e6ef9bd2265c51244b915e1d1530996cc337040cb121bee0d404fcbc8711f44f7e43be3155f1d473604c007c3eed1d3127da4432e787b0a299bf5404391c3b09804a9bc57a7e7cf11247e5e4181c74cf08b3c68bc7b0a643d1c96f5e5c63de020d1a65764bc7baa453102deaf47c7fab9d192261a730454a6a77b058d42e9424bb279323cfa0e043726286106abebab47b09533104e4bf49c0d1952511c99ee0441a359cad24679923c6486c32503944447428f19b77140ca295c4772bf750d2e2a5dc08b482dd147d6cdfc313bee2f114b103d440dc42c114bbdcd9c4be7c89110f3cf6145c40c5a516832090412affc4b02e7619f4585b6f452087c9e941b2392a51131d52e435dd57bb0a8879a2c20a5ed2b1a9b4f4bc9506c6d707e8d1d3c79c3bf491376946fc0d60266f038a6c65c991ab0df2520649540a5fa4771fe22c72c1b01922d0269b9e54331931ab09d5ba354180ea69b05e8e6acc39456d731c6d8d3dc065e32c919bcaaabc955f37032261d60e4812013bf145f5db74613e0f1f0f0bcbf94208edb010a62599ac06852a4d16204d9f46ee4188925f240fac499f219506a000e5427b186770ed9e1554246ba93f16d583a8c43d11d5b25d4b412c690650f506f3ef264764696fb263e9d8fc4ac39f050ac37f6fc033f5d31126494e149128d4070620539bc5d00d09113b93e2ac753c05d914c0dc56c965388790940b02d454d4d0870cfa50944761eb7d5023b6a59c65739cd51115235cc7d50505920d2f9f4c0dba221b085ac20cc6da3546918b3e4dcc1b45f3d50f9309cdc2e40db332365ee3143c8df7d10fc49d84c80ea4d2f05277578c90e2d7bf238336c6408f6606b1554bd51c25847e590f2129d44039f4a7b13884c7e43ae47acf072dc2e6444cb8909225e06f440a1b640f0a3dc38945c0fe72913eb5f3dc3fa752cd0a91e441c20541e6b15ad230140c52323f21f447c3c5ac97cbf03a7a134498f0787722244a43c6275be2724dcc323c7777061515d004ce442f7090f237adfbb488685b2306fc5ae7c96076d310daa05d2c826e4b3d240712f348e1f85f901e2af51c5fc5bd7516fdcf20c61b4e30523a0b3ffc642811ff126b0436c58d717b71d190169c5cec0e3b00ffb62bc5117af8b25410cbf40b42bf5f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_2_52 : Segment 653492448 1876133927 653494692 1 :=
  cert 1 2244 0x6fd38827 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part224_1_0 : Segment 224 895 321 1 :=
  cert 1 97 0x37f (by decide +kernel)

theorem row224 : Covered 224 :=
  ⟨⟨1092, by decide, part224_3_0⟩,
   ⟨653494692, by decide, (join (join (join (join (join part224_2_0 (join part224_2_1 part224_2_2)) (join part224_2_3 (join part224_2_4 part224_2_5))) (join (join part224_2_6 (join part224_2_7 part224_2_8)) (join (join part224_2_9 part224_2_10) (join part224_2_11 part224_2_12)))) (join (join (join part224_2_13 (join part224_2_14 part224_2_15)) (join part224_2_16 (join part224_2_17 part224_2_18))) (join (join part224_2_19 (join part224_2_20 part224_2_21)) (join (join part224_2_22 part224_2_23) (join part224_2_24 part224_2_25))))) (join (join (join (join part224_2_26 (join part224_2_27 part224_2_28)) (join part224_2_29 (join part224_2_30 part224_2_31))) (join (join part224_2_32 (join part224_2_33 part224_2_34)) (join (join part224_2_35 part224_2_36) (join part224_2_37 part224_2_38)))) (join (join (join part224_2_39 (join part224_2_40 part224_2_41)) (join (join part224_2_42 part224_2_43) (join part224_2_44 part224_2_45))) (join (join part224_2_46 (join part224_2_47 part224_2_48)) (join (join part224_2_49 part224_2_50) (join part224_2_51 part224_2_52))))))⟩,
   ⟨321, by decide, part224_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part225_3_0 : Segment 225 895 276 1 :=
  cert 1 51 0x37f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part225_2_0 : Segment 225 897 981 1 :=
  cert 1 756 0x381 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part225_1_0 : Segment 225 899 12419 1 :=
  cert 1 12194 0x383 (by decide +kernel)

theorem row225 : Covered 225 :=
  ⟨⟨276, by decide, part225_3_0⟩,
   ⟨981, by decide, part225_2_0⟩,
   ⟨12419, by decide, part225_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part226_3_0 : Segment 226 899 404 1 :=
  cert 1 178 0x383 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part226_2_0 : Segment 226 901 229602 469205 :=
  cert 14 16384 0x30c7c400033dfd0001486540008a4a500016c594000255af0001868d40004dcc7000125f640001baed000045d3c0000215f000027df400000385 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part226_2_1 : Segment 229602 469205 233140 1 :=
  cert 1 3538 0x728d5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part226_1_0 : Segment 226 903 447 1 :=
  cert 1 221 0x387 (by decide +kernel)

theorem row226 : Covered 226 :=
  ⟨⟨404, by decide, part226_3_0⟩,
   ⟨233140, by decide, (join part226_2_0 part226_2_1)⟩,
   ⟨447, by decide, part226_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part227_3_0 : Segment 227 903 790 1 :=
  cert 1 563 0x387 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part227_2_0 : Segment 227 905 335 1 :=
  cert 1 108 0x389 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part227_1_0 : Segment 227 907 1686 1 :=
  cert 1 1459 0x38b (by decide +kernel)

theorem row227 : Covered 227 :=
  ⟨⟨790, by decide, part227_3_0⟩,
   ⟨335, by decide, part227_2_0⟩,
   ⟨1686, by decide, part227_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part228_3_0 : Segment 228 907 1102 1 :=
  cert 1 874 0x38b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part228_2_0 : Segment 228 909 274 1 :=
  cert 1 46 0x38d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part228_1_0 : Segment 228 911 269 1 :=
  cert 1 41 0x38f (by decide +kernel)

theorem row228 : Covered 228 :=
  ⟨⟨1102, by decide, part228_3_0⟩,
   ⟨274, by decide, part228_2_0⟩,
   ⟨269, by decide, part228_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part229_3_0 : Segment 229 911 4653 1 :=
  cert 1 4424 0x38f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part229_2_0 : Segment 229 913 244 1 :=
  cert 1 15 0x391 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part229_1_0 : Segment 229 915 255 1 :=
  cert 1 26 0x393 (by decide +kernel)

theorem row229 : Covered 229 :=
  ⟨⟨4653, by decide, part229_3_0⟩,
   ⟨244, by decide, part229_2_0⟩,
   ⟨255, by decide, part229_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part230_3_0 : Segment 230 915 6106 1 :=
  cert 1 5876 0x393 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part230_2_0 : Segment 230 917 3676 1 :=
  cert 1 3446 0x395 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part230_1_0 : Segment 230 919 435 1 :=
  cert 1 205 0x397 (by decide +kernel)

theorem row230 : Covered 230 :=
  ⟨⟨6106, by decide, part230_3_0⟩,
   ⟨3676, by decide, part230_2_0⟩,
   ⟨435, by decide, part230_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part231_3_0 : Segment 231 919 2938 1 :=
  cert 1 2707 0x397 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part231_2_0 : Segment 231 921 1058 1 :=
  cert 1 827 0x399 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part231_1_0 : Segment 231 923 3025 1 :=
  cert 1 2794 0x39b (by decide +kernel)

theorem row231 : Covered 231 :=
  ⟨⟨2938, by decide, part231_3_0⟩,
   ⟨1058, by decide, part231_2_0⟩,
   ⟨3025, by decide, part231_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part232_3_0 : Segment 232 923 2226 1 :=
  cert 1 1994 0x39b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part232_2_0 : Segment 232 925 573672 1035683 :=
  cert 35 16384 0x2734900003600c000ec4ad00031b55c001aac3f00045350c00071ce10000fabe4001959f30002df5cc000a30d900054917c001311310004829a40001f1cb00028e814000afd3d0000e9584000623b50001c353c000325ab0003024ac000017f9000239bdc000346d70000340040000c81300018da0c0000040300012cba400001ce70000141340000cadb00002865c0000039d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part232_2_1 : Segment 573672 1035683 580054 1 :=
  cert 1 6382 0xfcda3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part232_1_0 : Segment 232 927 1488 1 :=
  cert 1 1256 0x39f (by decide +kernel)

theorem row232 : Covered 232 :=
  ⟨⟨2226, by decide, part232_3_0⟩,
   ⟨580054, by decide, (join part232_2_0 part232_2_1)⟩,
   ⟨1488, by decide, part232_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part233_3_0 : Segment 233 927 1949 1 :=
  cert 1 1716 0x39f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part233_2_0 : Segment 233 929 665 1 :=
  cert 1 432 0x3a1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part233_1_0 : Segment 233 931 858 1 :=
  cert 1 625 0x3a3 (by decide +kernel)

theorem row233 : Covered 233 :=
  ⟨⟨1949, by decide, part233_3_0⟩,
   ⟨665, by decide, part233_2_0⟩,
   ⟨858, by decide, part233_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part234_3_0 : Segment 234 931 1749 1 :=
  cert 1 1515 0x3a3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part234_2_0 : Segment 234 933 248 1 :=
  cert 1 14 0x3a5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part234_1_0 : Segment 234 935 399 1 :=
  cert 1 165 0x3a7 (by decide +kernel)

theorem row234 : Covered 234 :=
  ⟨⟨1749, by decide, part234_3_0⟩,
   ⟨248, by decide, part234_2_0⟩,
   ⟨399, by decide, part234_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part235_3_0 : Segment 235 935 384 1 :=
  cert 1 149 0x3a7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part235_2_0 : Segment 235 937 277 1 :=
  cert 1 42 0x3a9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part235_1_0 : Segment 235 939 577 1 :=
  cert 1 342 0x3ab (by decide +kernel)

theorem row235 : Covered 235 :=
  ⟨⟨384, by decide, part235_3_0⟩,
   ⟨277, by decide, part235_2_0⟩,
   ⟨577, by decide, part235_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part236_3_0 : Segment 236 939 13089 1 :=
  cert 1 12853 0x3ab (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part236_2_0 : Segment 236 941 474 1 :=
  cert 1 238 0x3ad (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part236_1_0 : Segment 236 943 578 1 :=
  cert 1 342 0x3af (by decide +kernel)

theorem row236 : Covered 236 :=
  ⟨⟨13089, by decide, part236_3_0⟩,
   ⟨474, by decide, part236_2_0⟩,
   ⟨578, by decide, part236_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part237_3_0 : Segment 237 943 275 1 :=
  cert 1 38 0x3af (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part237_2_0 : Segment 237 945 554 1 :=
  cert 1 317 0x3b1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part237_1_0 : Segment 237 947 8711 1 :=
  cert 1 8474 0x3b3 (by decide +kernel)

theorem row237 : Covered 237 :=
  ⟨⟨275, by decide, part237_3_0⟩,
   ⟨554, by decide, part237_2_0⟩,
   ⟨8711, by decide, part237_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part238_3_0 : Segment 238 947 897 1 :=
  cert 1 659 0x3b3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part238_2_0 : Segment 238 949 1406 1 :=
  cert 1 1168 0x3b5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part238_1_0 : Segment 238 951 16622 11039 :=
  cert 1 16384 0x3b7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part238_1_1 : Segment 16622 11039 21220 1 :=
  cert 1 4598 0x2b1f (by decide +kernel)

theorem row238 : Covered 238 :=
  ⟨⟨897, by decide, part238_3_0⟩,
   ⟨1406, by decide, part238_2_0⟩,
   ⟨21220, by decide, (join part238_1_0 part238_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part239_3_0 : Segment 239 951 557 1 :=
  cert 1 318 0x3b7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part239_2_0 : Segment 239 953 311 1 :=
  cert 1 72 0x3b9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part239_1_0 : Segment 239 955 33007 49997 :=
  cert 2 16384 0x2f4ec000003bb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part239_1_1 : Segment 33007 49997 33538 1 :=
  cert 1 531 0xc34d (by decide +kernel)

theorem row239 : Covered 239 :=
  ⟨⟨557, by decide, part239_3_0⟩,
   ⟨311, by decide, part239_2_0⟩,
   ⟨33538, by decide, (join part239_1_0 part239_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part240_3_0 : Segment 240 955 253 1 :=
  cert 1 13 0x3bb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part240_2_0 : Segment 240 957 483 1 :=
  cert 1 243 0x3bd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part240_1_0 : Segment 240 959 619 1 :=
  cert 1 379 0x3bf (by decide +kernel)

theorem row240 : Covered 240 :=
  ⟨⟨253, by decide, part240_3_0⟩,
   ⟨483, by decide, part240_2_0⟩,
   ⟨619, by decide, part240_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part241_3_0 : Segment 241 959 2690 1 :=
  cert 1 2449 0x3bf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part241_2_0 : Segment 241 961 387 1 :=
  cert 1 146 0x3c1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part241_1_0 : Segment 241 963 460 1 :=
  cert 1 219 0x3c3 (by decide +kernel)

theorem row241 : Covered 241 :=
  ⟨⟨2690, by decide, part241_3_0⟩,
   ⟨387, by decide, part241_2_0⟩,
   ⟨460, by decide, part241_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part242_3_0 : Segment 242 963 4244 1 :=
  cert 1 4002 0x3c3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part242_2_0 : Segment 242 965 1390 1 :=
  cert 1 1148 0x3c5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part242_1_0 : Segment 242 967 345 1 :=
  cert 1 103 0x3c7 (by decide +kernel)

theorem row242 : Covered 242 :=
  ⟨⟨4244, by decide, part242_3_0⟩,
   ⟨1390, by decide, part242_2_0⟩,
   ⟨345, by decide, part242_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part243_3_0 : Segment 243 967 292 1 :=
  cert 1 49 0x3c7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part243_2_0 : Segment 243 969 1505 1 :=
  cert 1 1262 0x3c9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part243_1_0 : Segment 243 971 383 1 :=
  cert 1 140 0x3cb (by decide +kernel)

theorem row243 : Covered 243 :=
  ⟨⟨292, by decide, part243_3_0⟩,
   ⟨1505, by decide, part243_2_0⟩,
   ⟨383, by decide, part243_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part244_3_0 : Segment 244 971 16628 33171 :=
  cert 1 16384 0x3cb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part244_3_1 : Segment 16628 33171 23857 1 :=
  cert 1 7229 0x8193 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part244_2_0 : Segment 244 973 342 1 :=
  cert 1 98 0x3cd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part244_1_0 : Segment 244 975 1572 1 :=
  cert 1 1328 0x3cf (by decide +kernel)

theorem row244 : Covered 244 :=
  ⟨⟨23857, by decide, (join part244_3_0 part244_3_1)⟩,
   ⟨342, by decide, part244_2_0⟩,
   ⟨1572, by decide, part244_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part245_3_0 : Segment 245 975 3029 1 :=
  cert 1 2784 0x3cf (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part245_2_0 : Segment 245 977 698 1 :=
  cert 1 453 0x3d1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part245_1_0 : Segment 245 979 752 1 :=
  cert 1 507 0x3d3 (by decide +kernel)

theorem row245 : Covered 245 :=
  ⟨⟨3029, by decide, part245_3_0⟩,
   ⟨698, by decide, part245_2_0⟩,
   ⟨752, by decide, part245_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part246_3_0 : Segment 246 979 526 1 :=
  cert 1 280 0x3d3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part246_2_0 : Segment 246 981 1260 1 :=
  cert 1 1014 0x3d5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part246_1_0 : Segment 246 983 1924 1 :=
  cert 1 1678 0x3d7 (by decide +kernel)

theorem row246 : Covered 246 :=
  ⟨⟨526, by decide, part246_3_0⟩,
   ⟨1260, by decide, part246_2_0⟩,
   ⟨1924, by decide, part246_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part247_3_0 : Segment 247 983 493 1 :=
  cert 1 246 0x3d7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part247_2_0 : Segment 247 985 917 1 :=
  cert 1 670 0x3d9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part247_1_0 : Segment 247 987 254 1 :=
  cert 1 7 0x3db (by decide +kernel)

theorem row247 : Covered 247 :=
  ⟨⟨493, by decide, part247_3_0⟩,
   ⟨917, by decide, part247_2_0⟩,
   ⟨254, by decide, part247_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part248_3_0 : Segment 248 987 2474 1 :=
  cert 1 2226 0x3db (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part248_2_0 : Segment 248 989 279 1 :=
  cert 1 31 0x3dd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part248_1_0 : Segment 248 991 82168 196159 :=
  cert 5 16384 0x15db000071f7c0001688d00000310c000003df (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part248_1_1 : Segment 82168 196159 83188 1 :=
  cert 1 1020 0x2fe3f (by decide +kernel)

theorem row248 : Covered 248 :=
  ⟨⟨2474, by decide, part248_3_0⟩,
   ⟨279, by decide, part248_2_0⟩,
   ⟨83188, by decide, (join part248_1_0 part248_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part249_3_0 : Segment 249 991 525 1 :=
  cert 1 276 0x3df (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part249_2_0 : Segment 249 993 1173 1 :=
  cert 1 924 0x3e1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part249_1_0 : Segment 249 995 3012 1 :=
  cert 1 2763 0x3e3 (by decide +kernel)

theorem row249 : Covered 249 :=
  ⟨⟨525, by decide, part249_3_0⟩,
   ⟨1173, by decide, part249_2_0⟩,
   ⟨3012, by decide, part249_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part250_3_0 : Segment 250 995 319 1 :=
  cert 1 69 0x3e3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part250_2_0 : Segment 250 997 49402 124015 :=
  cert 3 16384 0xf2df000033394000003e5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part250_2_1 : Segment 49402 124015 61285 1 :=
  cert 1 11883 0x1e46f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part250_1_0 : Segment 250 999 49402 193193 :=
  cert 3 16384 0x161ab0000041f4000003e7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part250_1_1 : Segment 49402 193193 62990 1 :=
  cert 1 13588 0x2f2a9 (by decide +kernel)

theorem row250 : Covered 250 :=
  ⟨⟨319, by decide, part250_3_0⟩,
   ⟨61285, by decide, (join part250_2_0 part250_2_1)⟩,
   ⟨62990, by decide, (join part250_1_0 part250_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part251_3_0 : Segment 251 999 1790 1 :=
  cert 1 1539 0x3e7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part251_2_0 : Segment 251 1001 289 1 :=
  cert 1 38 0x3e9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part251_1_0 : Segment 251 1003 4193 1 :=
  cert 1 3942 0x3eb (by decide +kernel)

theorem row251 : Covered 251 :=
  ⟨⟨1790, by decide, part251_3_0⟩,
   ⟨289, by decide, part251_2_0⟩,
   ⟨4193, by decide, part251_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part252_3_0 : Segment 252 1003 8592 1 :=
  cert 1 8340 0x3eb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part252_2_0 : Segment 252 1005 363 1 :=
  cert 1 111 0x3ed (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part252_1_0 : Segment 252 1007 1183 1 :=
  cert 1 931 0x3ef (by decide +kernel)

theorem row252 : Covered 252 :=
  ⟨⟨8592, by decide, part252_3_0⟩,
   ⟨363, by decide, part252_2_0⟩,
   ⟨1183, by decide, part252_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part253_3_0 : Segment 253 1007 4589 1 :=
  cert 1 4336 0x3ef (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part253_2_0 : Segment 253 1009 5098 1 :=
  cert 1 4845 0x3f1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part253_1_0 : Segment 253 1011 5479 1 :=
  cert 1 5226 0x3f3 (by decide +kernel)

theorem row253 : Covered 253 :=
  ⟨⟨4589, by decide, part253_3_0⟩,
   ⟨5098, by decide, part253_2_0⟩,
   ⟨5479, by decide, part253_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part254_3_0 : Segment 254 1011 618 1 :=
  cert 1 364 0x3f3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part254_2_0 : Segment 254 1013 2021 1 :=
  cert 1 1767 0x3f5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part254_1_0 : Segment 254 1015 296 1 :=
  cert 1 42 0x3f7 (by decide +kernel)

theorem row254 : Covered 254 :=
  ⟨⟨618, by decide, part254_3_0⟩,
   ⟨2021, by decide, part254_2_0⟩,
   ⟨296, by decide, part254_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part255_3_0 : Segment 255 1015 426 1 :=
  cert 1 171 0x3f7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part255_2_0 : Segment 255 1017 977 1 :=
  cert 1 722 0x3f9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part255_1_0 : Segment 255 1019 16639 61109 :=
  cert 1 16384 0x3fb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part255_1_1 : Segment 16639 61109 32201 1 :=
  cert 1 15562 0xeeb5 (by decide +kernel)

theorem row255 : Covered 255 :=
  ⟨⟨426, by decide, part255_3_0⟩,
   ⟨977, by decide, part255_2_0⟩,
   ⟨32201, by decide, (join part255_1_0 part255_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part256_3_0 : Segment 256 1019 581 1 :=
  cert 1 325 0x3fb (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part256_2_0 : Segment 256 1021 16640 10437 :=
  cert 1 16384 0x3fd (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part256_2_1 : Segment 16640 10437 23017 1 :=
  cert 1 6377 0x28c5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part256_1_0 : Segment 256 1023 2368 1 :=
  cert 1 2112 0x3ff (by decide +kernel)

theorem row256 : Covered 256 :=
  ⟨⟨581, by decide, part256_3_0⟩,
   ⟨23017, by decide, (join part256_2_0 part256_2_1)⟩,
   ⟨2368, by decide, part256_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part257_3_0 : Segment 257 1023 628 1 :=
  cert 1 371 0x3ff (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part257_2_0 : Segment 257 1025 1527 1 :=
  cert 1 1270 0x401 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part257_1_0 : Segment 257 1027 2616 1 :=
  cert 1 2359 0x403 (by decide +kernel)

theorem row257 : Covered 257 :=
  ⟨⟨628, by decide, part257_3_0⟩,
   ⟨1527, by decide, part257_2_0⟩,
   ⟨2616, by decide, part257_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part258_3_0 : Segment 258 1027 1984 1 :=
  cert 1 1726 0x403 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part258_2_0 : Segment 258 1029 1637 1 :=
  cert 1 1379 0x405 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part258_1_0 : Segment 258 1031 516 1 :=
  cert 1 258 0x407 (by decide +kernel)

theorem row258 : Covered 258 :=
  ⟨⟨1984, by decide, part258_3_0⟩,
   ⟨1637, by decide, part258_2_0⟩,
   ⟨516, by decide, part258_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part259_3_0 : Segment 259 1031 9624 1 :=
  cert 1 9365 0x407 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part259_2_0 : Segment 259 1033 425 1 :=
  cert 1 166 0x409 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part259_1_0 : Segment 259 1035 13557 1 :=
  cert 1 13298 0x40b (by decide +kernel)

theorem row259 : Covered 259 :=
  ⟨⟨9624, by decide, part259_3_0⟩,
   ⟨425, by decide, part259_2_0⟩,
   ⟨13557, by decide, part259_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part260_3_0 : Segment 260 1035 1097 1 :=
  cert 1 837 0x40b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part260_2_0 : Segment 260 1037 114948 17521 :=
  cert 7 16384 0x244590000eeabc000401ef00006e7840001eea700001f9640000040d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part260_2_1 : Segment 114948 17521 127764 1 :=
  cert 1 12816 0x4471 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part260_1_0 : Segment 260 1039 12145 1 :=
  cert 1 11885 0x40f (by decide +kernel)

theorem row260 : Covered 260 :=
  ⟨⟨1097, by decide, part260_3_0⟩,
   ⟨127764, by decide, (join part260_2_0 part260_2_1)⟩,
   ⟨12145, by decide, part260_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part261_3_0 : Segment 261 1039 649 1 :=
  cert 1 388 0x40f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part261_2_0 : Segment 261 1041 832 1 :=
  cert 1 571 0x411 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part261_1_0 : Segment 261 1043 2079 1 :=
  cert 1 1818 0x413 (by decide +kernel)

theorem row261 : Covered 261 :=
  ⟨⟨649, by decide, part261_3_0⟩,
   ⟨832, by decide, part261_2_0⟩,
   ⟨2079, by decide, part261_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part262_3_0 : Segment 262 1043 2082 1 :=
  cert 1 1820 0x413 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part262_2_0 : Segment 262 1045 4063 1 :=
  cert 1 3801 0x415 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part262_1_0 : Segment 262 1047 434 1 :=
  cert 1 172 0x417 (by decide +kernel)

theorem row262 : Covered 262 :=
  ⟨⟨2082, by decide, part262_3_0⟩,
   ⟨4063, by decide, part262_2_0⟩,
   ⟨434, by decide, part262_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part263_3_0 : Segment 263 1047 3010 1 :=
  cert 1 2747 0x417 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part263_2_0 : Segment 263 1049 349 1 :=
  cert 1 86 0x419 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part263_1_0 : Segment 263 1051 707 1 :=
  cert 1 444 0x41b (by decide +kernel)

theorem row263 : Covered 263 :=
  ⟨⟨3010, by decide, part263_3_0⟩,
   ⟨349, by decide, part263_2_0⟩,
   ⟨707, by decide, part263_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part264_3_0 : Segment 264 1051 490 1 :=
  cert 1 226 0x41b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part264_2_0 : Segment 264 1053 565 1 :=
  cert 1 301 0x41d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part264_1_0 : Segment 264 1055 1286 1 :=
  cert 1 1022 0x41f (by decide +kernel)

theorem row264 : Covered 264 :=
  ⟨⟨490, by decide, part264_3_0⟩,
   ⟨565, by decide, part264_2_0⟩,
   ⟨1286, by decide, part264_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part265_3_0 : Segment 265 1055 6144 1 :=
  cert 1 5879 0x41f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part265_2_0 : Segment 265 1057 373 1 :=
  cert 1 108 0x421 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part265_1_0 : Segment 265 1059 229641 330907 :=
  cert 14 16384 0x10bd0400023a0500013da940008dfc70001b1cac00016bf70001807f40003e70d0000c7acc000325a30000348f400014d3100002bb4400000423 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part265_1_1 : Segment 229641 330907 238702 1 :=
  cert 1 9061 0x50c9b (by decide +kernel)

theorem row265 : Covered 265 :=
  ⟨⟨6144, by decide, part265_3_0⟩,
   ⟨373, by decide, part265_2_0⟩,
   ⟨238702, by decide, (join part265_1_0 part265_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part266_3_0 : Segment 266 1059 507 1 :=
  cert 1 241 0x423 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part266_2_0 : Segment 266 1061 8525 1 :=
  cert 1 8259 0x425 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part266_1_0 : Segment 266 1063 2302 1 :=
  cert 1 2036 0x427 (by decide +kernel)

theorem row266 : Covered 266 :=
  ⟨⟨507, by decide, part266_3_0⟩,
   ⟨8525, by decide, part266_2_0⟩,
   ⟨2302, by decide, part266_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part267_3_0 : Segment 267 1063 688 1 :=
  cert 1 421 0x427 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part267_2_0 : Segment 267 1065 1238 1 :=
  cert 1 971 0x429 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part267_1_0 : Segment 267 1067 1838 1 :=
  cert 1 1571 0x42b (by decide +kernel)

theorem row267 : Covered 267 :=
  ⟨⟨688, by decide, part267_3_0⟩,
   ⟨1238, by decide, part267_2_0⟩,
   ⟨1838, by decide, part267_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part268_3_0 : Segment 268 1067 491 1 :=
  cert 1 223 0x42b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part268_2_0 : Segment 268 1069 1923 1 :=
  cert 1 1655 0x42d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part268_1_0 : Segment 268 1071 1155 1 :=
  cert 1 887 0x42f (by decide +kernel)

theorem row268 : Covered 268 :=
  ⟨⟨491, by decide, part268_3_0⟩,
   ⟨1923, by decide, part268_2_0⟩,
   ⟨1155, by decide, part268_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part269_3_0 : Segment 269 1071 4708 1 :=
  cert 1 4439 0x42f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part269_2_0 : Segment 269 1073 7076 1 :=
  cert 1 6807 0x431 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part269_1_0 : Segment 269 1075 537 1 :=
  cert 1 268 0x433 (by decide +kernel)

theorem row269 : Covered 269 :=
  ⟨⟨4708, by decide, part269_3_0⟩,
   ⟨7076, by decide, part269_2_0⟩,
   ⟨537, by decide, part269_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part270_3_0 : Segment 270 1075 4578 1 :=
  cert 1 4308 0x433 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part270_2_0 : Segment 270 1077 320 1 :=
  cert 1 50 0x435 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part270_1_0 : Segment 270 1079 1068 1 :=
  cert 1 798 0x437 (by decide +kernel)

theorem row270 : Covered 270 :=
  ⟨⟨4578, by decide, part270_3_0⟩,
   ⟨320, by decide, part270_2_0⟩,
   ⟨1068, by decide, part270_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part271_3_0 : Segment 271 1079 422 1 :=
  cert 1 151 0x437 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part271_2_0 : Segment 271 1081 962 1 :=
  cert 1 691 0x439 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part271_1_0 : Segment 271 1083 302 1 :=
  cert 1 31 0x43b (by decide +kernel)

theorem row271 : Covered 271 :=
  ⟨⟨422, by decide, part271_3_0⟩,
   ⟨962, by decide, part271_2_0⟩,
   ⟨302, by decide, part271_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part272_3_0 : Segment 272 1083 535 1 :=
  cert 1 263 0x43b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part272_2_0 : Segment 272 1085 986 1 :=
  cert 1 714 0x43d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part272_1_0 : Segment 272 1087 405 1 :=
  cert 1 133 0x43f (by decide +kernel)

theorem row272 : Covered 272 :=
  ⟨⟨535, by decide, part272_3_0⟩,
   ⟨986, by decide, part272_2_0⟩,
   ⟨405, by decide, part272_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part273_3_0 : Segment 273 1087 1540369 3744141 :=
  cert 94 16384 0x3b82c0027985b000232994004a19710007dbdfc003bcf21000a95f740046e67900010a5040027df59000838dfc001dacf9000bb900c00460d0700064aad40022278700115a47c001bb4b1000d01e6400371725000f85f9c003a2611000b56e64001301050005f48440007e1430007bfcc40002baeb0004f8f9c00260967000f327640028255f000b74ffc000f2023000dcde3c0004a23b0004673dc00142e4300023f73c00004381000261fac0027b3ab000aac6ac002a53cd0006ff7fc0009b82b000822eec00046b2500035052400175fd100017601400225cf500050869c0013bd950001eee6c001f938d000118f64000a31dd0003b3b8c0019af550004653f40017bde30005c9424000a59110005b0074000462c100032d8940019031700019b21c00149c6b000402e240000d2d10001834dc0008e41f0003c1c7c00057b410001ee14c000e8709000083fdc000d0def0001ad42c000412f50000e724c0009b96f000161ebc00039c350000f6ea4000333b70000893240003876700003680400011a41000009b640000043f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part273_3_1 : Segment 1540369 3744141 1555686 1 :=
  cert 1 15317 0x39218d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part273_2_0 : Segment 273 1089 876 1 :=
  cert 1 603 0x441 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part273_1_0 : Segment 273 1091 285 1 :=
  cert 1 12 0x443 (by decide +kernel)

theorem row273 : Covered 273 :=
  ⟨⟨1555686, by decide, (join part273_3_0 part273_3_1)⟩,
   ⟨876, by decide, part273_2_0⟩,
   ⟨285, by decide, part273_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part274_3_0 : Segment 274 1091 3834 1 :=
  cert 1 3560 0x443 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part274_2_0 : Segment 274 1093 534 1 :=
  cert 1 260 0x445 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part274_1_0 : Segment 274 1095 1953 1 :=
  cert 1 1679 0x447 (by decide +kernel)

theorem row274 : Covered 274 :=
  ⟨⟨3834, by decide, part274_3_0⟩,
   ⟨534, by decide, part274_2_0⟩,
   ⟨1953, by decide, part274_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part275_3_0 : Segment 275 1095 655 1 :=
  cert 1 380 0x447 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part275_2_0 : Segment 275 1097 4927 1 :=
  cert 1 4652 0x449 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part275_1_0 : Segment 275 1099 10495 1 :=
  cert 1 10220 0x44b (by decide +kernel)

theorem row275 : Covered 275 :=
  ⟨⟨655, by decide, part275_3_0⟩,
   ⟨4927, by decide, part275_2_0⟩,
   ⟨10495, by decide, part275_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part276_3_0 : Segment 276 1099 114964 185409 :=
  cert 7 16384 0x5c6ff0000cb9e40001429500008cb8c0001f22f000002f440000044b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part276_3_1 : Segment 114964 185409 115577 1 :=
  cert 1 613 0x2d441 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part276_2_0 : Segment 276 1101 789 1 :=
  cert 1 513 0x44d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part276_1_0 : Segment 276 1103 942 1 :=
  cert 1 666 0x44f (by decide +kernel)

theorem row276 : Covered 276 :=
  ⟨⟨115577, by decide, (join part276_3_0 part276_3_1)⟩,
   ⟨789, by decide, part276_2_0⟩,
   ⟨942, by decide, part276_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part277_3_0 : Segment 277 1103 1727 1 :=
  cert 1 1450 0x44f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part277_2_0 : Segment 277 1105 800 1 :=
  cert 1 523 0x451 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part277_1_0 : Segment 277 1107 313 1 :=
  cert 1 36 0x453 (by decide +kernel)

theorem row277 : Covered 277 :=
  ⟨⟨1727, by decide, part277_3_0⟩,
   ⟨800, by decide, part277_2_0⟩,
   ⟨313, by decide, part277_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part278_3_0 : Segment 278 1107 5909 1 :=
  cert 1 5631 0x453 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part278_2_0 : Segment 278 1109 454 1 :=
  cert 1 176 0x455 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part278_1_0 : Segment 278 1111 324 1 :=
  cert 1 46 0x457 (by decide +kernel)

theorem row278 : Covered 278 :=
  ⟨⟨5909, by decide, part278_3_0⟩,
   ⟨454, by decide, part278_2_0⟩,
   ⟨324, by decide, part278_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part279_3_0 : Segment 279 1111 751 1 :=
  cert 1 472 0x457 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part279_2_0 : Segment 279 1113 1241 1 :=
  cert 1 962 0x459 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part279_1_0 : Segment 279 1115 16663 64275 :=
  cert 1 16384 0x45b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part279_1_1 : Segment 16663 64275 17334 1 :=
  cert 1 671 0xfb13 (by decide +kernel)

theorem row279 : Covered 279 :=
  ⟨⟨751, by decide, part279_3_0⟩,
   ⟨1241, by decide, part279_2_0⟩,
   ⟨17334, by decide, (join part279_1_0 part279_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part280_3_0 : Segment 280 1115 717 1 :=
  cert 1 437 0x45b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part280_2_0 : Segment 280 1117 576 1 :=
  cert 1 296 0x45d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part280_1_0 : Segment 280 1119 16664 66539 :=
  cert 1 16384 0x45f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part280_1_1 : Segment 16664 66539 27601 1 :=
  cert 1 10937 0x103eb (by decide +kernel)

theorem row280 : Covered 280 :=
  ⟨⟨717, by decide, part280_3_0⟩,
   ⟨576, by decide, part280_2_0⟩,
   ⟨27601, by decide, (join part280_1_0 part280_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part281_3_0 : Segment 281 1119 49433 46035 :=
  cert 3 16384 0x1001300000a1cc0000045f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part281_3_1 : Segment 49433 46035 53303 1 :=
  cert 1 3870 0xb3d3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part281_2_0 : Segment 281 1121 1027 1 :=
  cert 1 746 0x461 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part281_1_0 : Segment 281 1123 397 1 :=
  cert 1 116 0x463 (by decide +kernel)

theorem row281 : Covered 281 :=
  ⟨⟨53303, by decide, (join part281_3_0 part281_3_1)⟩,
   ⟨1027, by decide, part281_2_0⟩,
   ⟨397, by decide, part281_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part282_3_0 : Segment 282 1123 5509 1 :=
  cert 1 5227 0x463 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part282_2_0 : Segment 282 1125 2481 1 :=
  cert 1 2199 0x465 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part282_1_0 : Segment 282 1127 568 1 :=
  cert 1 286 0x467 (by decide +kernel)

theorem row282 : Covered 282 :=
  ⟨⟨5509, by decide, part282_3_0⟩,
   ⟨2481, by decide, part282_2_0⟩,
   ⟨568, by decide, part282_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part283_3_0 : Segment 283 1127 323 1 :=
  cert 1 40 0x467 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part283_2_0 : Segment 283 1129 1884443 6752435 :=
  cert 115 16384 0x1098690009008d4004231ad00072139c0040f41b001522bbc00583a81000d399b40065dd6f000a8468c001159ab0007448f4001c83cb00012a4a4004b4e570005e86e4002ae44b0006a63a40033bb55001454dd4001daa0100162cadc002217ef0001a73e4000cae1b0002ab02c003239c900140998c0030b62d000ece29c002ac317000dde254000b383f00014f8a400134eab0001b24740002d551000f9519c00004447000769c2c0030a0e7000b6afe4000cdb9b00110d25c0009010100079512c002ce5df000dd3244002e584700030441c003636c70003065b4001fadf300041ab7c00044b2f0004873840025294b000d2251400158851000a031740023a9fb000c147e4000823bd00057cde4002f3ea9000b0747c000cb737000bbb4ac0024bb79000998e6c002467290000a1cd400102e450007f57dc0017b30500062601c000cf637000780b64002121830003457140002325f000496bd4001363490002c6824001b110d000108a6c001946ed00025303c00028c6d0001c6f5c0010db610003ae734000e3f3b000281804000397010000133ac0002d563000087b6c000bb9890003aa55c00053b2700030324c0006a3c10000473bc0002cc5d00011e1340006bbe100004d00c0001c5a70000587fc00031a850000aa614000007b500000b9ec00000469 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part283_2_1 : Segment 1884443 6752435 1897522 1 :=
  cert 1 13079 0x6708b3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part283_1_0 : Segment 283 1131 370 1 :=
  cert 1 87 0x46b (by decide +kernel)

theorem row283 : Covered 283 :=
  ⟨⟨323, by decide, part283_3_0⟩,
   ⟨1897522, by decide, (join part283_2_0 part283_2_1)⟩,
   ⟨370, by decide, part283_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part284_3_0 : Segment 284 1131 317 1 :=
  cert 1 33 0x46b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part284_2_0 : Segment 284 1133 327 1 :=
  cert 1 43 0x46d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part284_1_0 : Segment 284 1135 33052 91779 :=
  cert 2 16384 0x103840000046f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part284_1_1 : Segment 33052 91779 37423 1 :=
  cert 1 4371 0x16683 (by decide +kernel)

theorem row284 : Covered 284 :=
  ⟨⟨317, by decide, part284_3_0⟩,
   ⟨327, by decide, part284_2_0⟩,
   ⟨37423, by decide, (join part284_1_0 part284_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part285_3_0 : Segment 285 1135 1743 1 :=
  cert 1 1458 0x46f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part285_2_0 : Segment 285 1137 304 1 :=
  cert 1 19 0x471 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part285_1_0 : Segment 285 1139 456 1 :=
  cert 1 171 0x473 (by decide +kernel)

theorem row285 : Covered 285 :=
  ⟨⟨1743, by decide, part285_3_0⟩,
   ⟨304, by decide, part285_2_0⟩,
   ⟨456, by decide, part285_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part286_3_0 : Segment 286 1139 1383 1 :=
  cert 1 1097 0x473 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part286_2_0 : Segment 286 1141 1079 1 :=
  cert 1 793 0x475 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part286_1_0 : Segment 286 1143 3026 1 :=
  cert 1 2740 0x477 (by decide +kernel)

theorem row286 : Covered 286 :=
  ⟨⟨1383, by decide, part286_3_0⟩,
   ⟨1079, by decide, part286_2_0⟩,
   ⟨3026, by decide, part286_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part287_3_0 : Segment 287 1143 7755 1 :=
  cert 1 7468 0x477 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part287_2_0 : Segment 287 1145 347 1 :=
  cert 1 60 0x479 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part287_1_0 : Segment 287 1147 13167 1 :=
  cert 1 12880 0x47b (by decide +kernel)

theorem row287 : Covered 287 :=
  ⟨⟨7755, by decide, part287_3_0⟩,
   ⟨347, by decide, part287_2_0⟩,
   ⟨13167, by decide, part287_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part288_3_0 : Segment 288 1147 377120 377537 :=
  cert 23 16384 0xc6b9f000538b74000d2f8b00001906c00103ce90003a3524000adb1300023c64400044f3500007bea40009e9290001c5ad40001387d0001e5bf40007e2410000fd6ac0004c1450000d7c840002c2c500008726400009ef700003ac4c0000047b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part288_3_1 : Segment 377120 377537 377350 1 :=
  cert 1 230 0x5c2c1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part288_2_0 : Segment 288 1149 1658 1 :=
  cert 1 1370 0x47d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part288_1_0 : Segment 288 1151 747 1 :=
  cert 1 459 0x47f (by decide +kernel)

theorem row288 : Covered 288 :=
  ⟨⟨377350, by decide, (join part288_3_0 part288_3_1)⟩,
   ⟨1658, by decide, part288_2_0⟩,
   ⟨747, by decide, part288_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part289_3_0 : Segment 289 1151 5839 1 :=
  cert 1 5550 0x47f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part289_2_0 : Segment 289 1153 4593 1 :=
  cert 1 4304 0x481 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part289_1_0 : Segment 289 1155 1416 1 :=
  cert 1 1127 0x483 (by decide +kernel)

theorem row289 : Covered 289 :=
  ⟨⟨5839, by decide, part289_3_0⟩,
   ⟨4593, by decide, part289_2_0⟩,
   ⟨1416, by decide, part289_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_3_0 : Segment 290 1155 12583202 38890675 :=
  cert 768 16384 0x4ebf76c021ba73900be2477402e68b530016e09fc02ea16710039631a401cda61f00a02ed74017fb62100462d97400a52f81003124e7401ff37f9008b30a440292098b0017a30f401400f2f000139acc00025a9f00777ec64006eb475003bf43b4026789ef009ac070401e576ff005353254017cb4b3009de25c4005ea22d0086a7ed40208648900329c4b402b4564d008e8c56401e09e9b00419ebd401d04a1700aa463cc00521b47000069104009f025d00905214401257229005aa6e4c0144c65f0044039cc0288599d0015491ec00169157004f87bec02a1d08d001de17d400d1cc2f006ca72c4020d327f0050744ac00ac9b5700453477c010a928b003085864023054e700909f77401ea808900804973400eee18f000dbad940160c89300a5db09c005062590091e50b40177c70f00826d5bc02171721009492f3c0125e2570067fe7c4019205f3006d21a84012c54bd008d3c99c00fd3dc9008ca895c009a3e8b00031489c0284d8d300841b95c0047efe1002436b240150239100020c3bc01836529005ffb5fc01ff861d00a1b90f40240b25b007a2828401fae987003d4b7cc01f6731700729c3d40021897b005cc57ac01d2641700a2195d40019fccb003f3e78400fb25a3005cb18bc002df6cb001c7d0840094ad09004ac9cc4019d468f0045e57940011006d008c30bf401db3b61002e6676c009ea91f00217c27400023dc9003aa191402303d8100194c5b4012d894b0057bdb24016c0cb70042378f4018a7141002189dac002699ab000feda2c00aabac7001278774008c198b007b9432c0155378300175b51c018cd029003dc55540071ba7d006fb2ffc005d928f0077fe344005606f7006757a8402364d47009656f3c00e77717003f9682402158a6b008023ab400393f850066d050c00011b510001aa75c0055b19700860762c0006af9b00272c8cc0008f1090081fffc4009c374900759e1bc00d98fbf0045712b40123bf7f005191e8c0228ba9d00411aeac024db0050002ab914007e08870086a27140102bb99002eea95c00ead8e10009d838c00a264eb008c94ea40018493100587db140012bd43007e92064011a044d0079b3b3401ad3c050027fd3bc00745ac700646168c0198f3750084be83c00599b1b00421a0540013470b0007d2aec00b1997f008aec3c4022dd683001551f34014d315d00198a0340134c65d0019194cc00e5a131003449fec01274ccd0042955cc001ec6a50045a94dc015ddf0d006e75b34020d7755007f7c8a400cc66c70043e583401c03235002c138f4009c1b030052914140089a11f007a1cd5400ab9acf0039a1e9c020cf8b5007ae373c00db816100071d2fc000e2baf002c187f40030d6ab006d724ec00b82a91001112fcc01f4de690029b49a4005de7e90015b4a9c01d66c410029388dc01242d1b00429797c01b3e4cf00607cd0c0031969b003d4071c01200357002e6b24400087eb900483b82c0116f1d90040bc5c400965be3003c0594401f9683f000a7e18c018027bd004acf3940134ad05006cf665400c9b79d007b409840112644b00047f11c00fcbe5b00743b934007cf42500566fa2c01f1c0d70006780ec019dd80b007bb7a3401105d0900414b30c01befc4b0073981f4013833fb0003a1a14010b21910031f027c011f175d00346d12c0078c3ad0066a4234006b55f3001ad57c40053922700755c954017c872f001bbca2c01db1a4500269c6a4005e5cbf0002dc86c01cc3d37004e1efc4013093470061a3df4002da6fb000c93ccc004db1a30039ab7ec00e85a4f002e0cfdc01571b1f004eeeea4016d4325003d2ec3c0029eced0033c08d401374ebf005b6adcc0058b593005399cfc00167171006d2ffc4009c0db10022fa1bc01321fcd0060bfb6400312cbd001d5474c01a0f4c300541730400b63daf0069782bc0135d7d7000dd0e9400c9432f005023ddc01a6376f001169fe4004752990028324a400284ad5005374ddc018b28af0063d6f3c0081a313000e2a28c01638be9003ea631c004cbbb50027be81c011b2319002e6e77400300217005a4286401016b05003541a54008c0fe3003e7c4bc0199c3c5003b511340003b2a10012c909c009a5229004ce36ac0122a9ed005becadc00c049fd005a04fbc016f7503000de1b5c00a2ab5b003afae3c00edc51500262888400e372790020231b40079e42b0022508b400640b59001868fc4006dab8d0059753f400a7f25100480c3ec00fa421300256d67401272f0500366600400b9f2070052172d400684ee1005e7bb14003e09590019dcfa40058b3370038303e4003d04250018722140056dfb100067fe44014e0535000d136ac00ebea3d0027f90ec000179370020dbcac005cbf490029070640075489d0039bd85c00db55870032219440144438b002be3ddc00f8854b001b224ac00e3905d000e172cc0113acf3000f2f5a4015b261d001cbcd0c006bbdc300379f89400760cef0010fc78c00a5d81d000fd44bc000e72bb00332ea24013c772300167246400fa2337004eaf684009d86d700401b914011418a30013949f40084d7c500396d624003f77cb003b9aaf400366d3f00071515c01071083001c41e8400a542f10012330ec007877770002d07dc00211963002a59d540053cc230015ef99c00c2e67f000290514011f8cc9002720cc401015d6900242a054001eab7b001abfd7c010001e70021807a40074f21900199e82400df71810021d625c0075e7e500406f564009e024f0043a5254011bc92d00223d80c001e30ed0040debbc00ff6fcb002fa2ecc007336a10045594bc00f45787000938094011b7c9f0001fab7c00e53db70036703c400738e1f0014c0fa4001bd15f0027bdc540022f98f0017b7f340013b7a50036c334c008c7a9100191508c00c8a4b700297e8dc002d3705000be0fac003d5c9d00013a0a400297baf0038a346400e980e100354bb9c0010d3d50024a2a24007910c9002ef362c004a11d1002bbfe9400788e1b00337b074008365d7002056db400be19670001eb89400f514c30008bf8dc004f9b5f000128d8c001bfa7300121a05c002a028b0034651d4005aeb31003c13a5400931ec90032136a400285ba70004dd9e400cb370f002e68f2400524ffd00258647c0069682b001cfcd9400b154950030612b40035d74700258606c0042c29900253807c00d5c305001222c3c001648970007e58fc007bcf75000a11f2c004bc0150013881b400bc2ff500299132400bf81ef002a45d3400bc39cb0020139ec00485c2f00345f8b4006aa85d003255e8400b1d8d100002d6940018dda900337939c004da1c5002baed6c0036c4af002d7602c008a3497002e4e22c002815510012d4d2c001f90f1001c5fdec00819907002627c3400267513002bf3b24006f19a90019f70940032ec030005d93ec003dbb89002457d9c003c53ff002536fcc002bc1cd00224551c0092ea390020d6e240031a411000602f6c0068b01300283f39c0014a6910023f5fa4007be977001113f6c002739d5001752a140082d5f1001b31bb4008677d3002929b5c008185090023a5ac40018e6eb001b652fc009e52a10018da13c006d9eb70023cd8ec0028319d001065f44005ca05d0004a07bc008e0cc100138741c006169cd001980bfc00305871001cbe7bc0020a8d9001164024000fa035001b2678400731fff00027bdbc004f1b2d001cb855c00292c550021cb084007ea9590001d7c3400690ef1000aa2724001fd28d0018a426c0012fd5d001d664f400266b4d001bbf1dc00199aad0009693a40014bbf9001e273b40037e7c50016e8b8c0064b06f0012c6a3c005371b9000196d040043697d0011b15e4006ab6510006539e4006e1b0d0010a731c001808a300008bcc400035cef000c3a6bc000cd6c30016567a400594fe100079391400530f750010637b4003c113300096cb1c0030f0f100003f3ec00183dad0000156cc0032fdc900120130c005946e30003f4f4400339be90002d73e40051a0570000fbfe40040f6d5000889f8c0038bc630006cc4940019e61b00023be1c00414d11000b46f7c001c037900095766c00016b9d0004415ec000f29c100114a5fc0007862f00025fdf4000bec090001db4b40002bb89000444d240043c9950004d8314000f96430004acf84001d4c710003a394400146f9d000dd0ec4002342af000e82be400019d0f000bcdf3c000b814900073ef6c001af79b0008caf2c0031df1d00062aa74002b8c730000016f400182d930000e280c0018896f00066b004001feedd0009b8144000d2e47000510fa400262bb500006f12c000e07ff0008574cc001549a30001a453c00077e890002851240013ccc700059e49c0002cc150001b5614001836430000cf27c000b642f00046f44400167c850000e31b40007a52b0001437540000a0c50001db1f4000de38300021007c000c4959000395dd400079b970000f06340009f3f90000153b4000180ef000018a3c00016263000137ae40001da750000a3f4c00038ed9000018c0c0000bfc100000400400000483 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_3_1 : Segment 12583202 38890675 25166114 34654739 :=
  cert 768 16384 0x89d12bc01633043013821b2c01fe4b9300804bb1c00ddb60700ffac394039e66ef01196b04405a288a300b55913c029e4e0900076dbe40197da0d000ca35b40175245f01039fc54045758d90175b2acc036236c900d5d62b40460d06d011f7b1ac031a60c100f11c5c405ceb477007f8598c0407139b015b6419c04eb81dd00283061c0279aa87011fb72f405b8ac8d00262e34c01adc80f0152997dc058d9f9b00dcb523403044e99000b811040394188b0086e0a2c04c2a799004e13394006b60930154d616403491b2d00c6e086403d51e7b016c565b404ab1d990010bb65400d31b0100cf1d9ac02c9aca700a8c516402a1c2af01327215c04257cd1009bbbedc002630d5012df3bdc03c2dcd300a45980c04bb103b01456dcd40006e86b00af34704053eba93007c1b7dc01aa11d301475dc2400f3b4070110e207c007c3b4d005c93dc400b9abd500a9b3e1c001e33e300de6c25c01389e2700d9557d4024d42e3011a9ddfc00dc852500b7b6eec0533242d01174164c0323d0a100a95bcac041f1c87003e39cdc045517a900ee7e7e401e1a5090147da88c04ba00e1012fc8c84048f321f002efcf8c01328275013f6104c003a93eb003c5d01c0419f27d00a8db33403c52e410045aa76c0033c21f006f41734034ab41b004492b340448084101359e224048d5fc500b234bcc032fe0f100fe251440315b21d007adf6440397589901521164c02145409002809ea40080476b0014fcc5c031f2de500c4ced3c02bfaef1000c480c400665e3501380a73c0089460100a113b940411dafd0130d4e940286d83300233aee40060e43f00b163434053641570065033dc03a37df30149ddc8c0453b543007af288402f33a9500567db0400e3bd31015197bac05474f2300ea4ddd402cbf0bd002ffdfbc000562f7014f3d2a4052ade55000a610f40481133b006f9f2ac01f5dd450027fc4d40032c9f101562488c014c430900e19c8f400568a8d00ac6f76c01250a5b0131df7ec03d11e3300ad269bc02fd0bb50079e896c045d80e9000b1b4340238009d0093bb0040212a0ef0009c504c001f2b5b0126e1f8c02127f0300a277b2c026703410088d28540311cd4b012d25554052c06bd00f730e7c041e494f012b64b0c0206d93d013865ba404b81c3b001c3a73c02cea5110091787c4001ccab1013516e440313b13100edf1e7404bd0b470049c5acc032a1b97012b758cc007eaed10131acff404716bc700ea474c4035fa5bb0052051bc02d060b3006141c7402685a27002599d9c01332dbf0137a51dc0438ba070040e6bec037949d10094cda140218e0f5004e7b05c01cc406d007eada44044b5e2b00cc1669c022e67ad006afe79c021243f30095e54140428119f01260b2e4027aeea50035555ac005de1ef012b92f3c038dce7f012317d0c032772bb010829fbc000d704f00247b57c0031485700cd5bd54011da23700a29844c0200ad6b0007286d4041b062b01245944c0199889f00eeaa87c0268f76d00b102e0400d94181007a8b1fc00794bdd0003fe42c028e3a27003d0a4e403318b2f01118d4bc045eb8590132db85403bdffad0099674e4030c869d0068baefc038e48cb00890409400f64e9300bec4194000493fd00979d82c0096c0d300df8fa8c00c753e7008b9a51c04bb1791011afe26c043b6f230004c712c0311d3ad00fe0588c027030890042867940107598f00221334c015e31db00cb2d5440338a419000ec4e1c01d1561900491872404c7e4a10023e61c401c7f28900431bfc4011f5c6f008670bcc00f3754d00805c11c007e9023012ecaf9400fe942500906b7c401ff910d0118d406403b79b4d003bcea9400b5059d0127651e40356ba6d00b8cd064027f1155011ea69a40284a08700e3dccdc03b9137f006fae734041c623900e95c1d400152aa501257905c00443bff00de99d3c02a57d47011be5814033f6307004fcd66400894313005434c8403d2878f00c9e996c011e1d430018437f4010f393501198a39403e22d830040a86bc0326079901185c1b4010ccc8500f360444030c4f2700b07a51c0414c3630093c2be400159a350020d393403702e65005d36ce404938cc100033ea4c036e6f65011275e5c01c7c93b00f746b0c02aaa85300f0d2204036ee7a10062d03840104fa8d0034c459c02d65cb300ab9797c024d90d700c666fec0173dd8d00654a664042d1efb00dadd34c01d7db2d00efba07c00e5c0cf012041d34028e456900ec1590c016fe0910105e1e2c00eb93f9010fb066401dfb3dd000334e2c00889a9d00c5ed19c040b400d007092abc04551619000ceb1ac00d6b4f5005de72dc007b312b00a92b68c004118bf002a0a80c01d1b2810083b254c006279390087733140041d02300c26341402d7506100b67146c01b4af4900a188f9403ad23b10097e8ebc0226a077005a13a1403909a2500dffbacc00c14355008e44a7404327ce100176eaa401c955d900595b04401b3f031005f33c040259bb5900481cdbc012ebc21010658d8c0146b6a5001d316c4021e9b9b00ae57e1c0418a1c100a63861404246f7900fa50f2c026c118b0029c1c2c03c9991500cead23c00bc0e3100955d56401e425c30024f677401c80e4f00cd3c384013d460100e5f1c1c04029007008d165dc00e7ff4700dcaebf402c43a3f0020d229c0025999900b918c6c02973eeb001bd1334012e491f00f32f8ac0368675100faaf0140018481300eeb81cc036056fb0035e99a400b5a7770054b5cb403e7b30d008be68fc02db85e900a2161fc0180713700adc887c02b764a90007a007c03ff987300b8de91403992aed00a37d2740246104900ed2d144037b4ea100d8142cc03488e57000c986bc03cd2601007ed6bf4006fddd500d081d74031e954700299ff140314dc8f006e802d40217739b0054162bc03840d61001335bf403c422c30021796540294bca90100e201403f91f7b00f2c898c02544e01001c4b96c00385f0100e7381c40336f1d700ffc5e040029a12900231c95c01db400d001870864012db08300dd49a04003f79eb0093ac38403e18e2f00811491401e832fb00fa520ec0023aa650011ea3ec00813e91006296ba403322a950026a6744003cfd83001164dd401c3c3d3001ff098c030dfae30088cbf54015e9c470081613fc0300675f004c92b1c001737190083e0e74038c8a8f001ef67040221d4f300ea2b7140309f2d900bbd2d1400078ac500c4da954027ff761005cbfb7402637a89008fc2104030d117f00bedf5a401086cc30029b8bd403b752190046c6f3c01900b2100e21874c037c931b00bcd2e54027761fb002b8073400d2d1c100e58805c02a7c16700e5a3f7c0103ef8d007aebe9402b1984700785275c013d199900251ab340241309500ca0b854033b0dad00b5b857c0289dd5900c3f9d3402a7724f00607d4fc00e34a710064b29cc0293ad4b00258502c014f6a150093c944c01431e7b001dcc6b402306e95001431c240060472d0037f6b6c0095ff6b004cf1824033397eb00586108c00cff0f5003dda87401e1cc37009b69be4032bbe65003dbb684017df5d70088608a4035bd89700844b97c01a149ad004b4f77401a1d8bf002342eec0303ff1d005574b1400c7aadd005fd0f9c00eb1e8d006e4484c014eed810096fafac02f0adb90016728bc02808e6900e3c6d0c036bbec7002e8977c038348570055379d400cd6c590054f0b9400a31ffd00287d17c0335d6a3006dd118c02b795fd003a4b7dc0054ef07007a098d401042d1d00730d82c00f7b41300c085bb40207d31900b553ec401bbbb2300205714c01bd94e7009fb0b6c01c5f293007f2f46c02d74dcb007932a2c0067b83f00856b1e402a012430098d210401ef6be300c19129c0006140700d42464c012036fb007cfdd140258f0a9003d8ccbc020f084f00a29848c01ba8ead0050e80fc005afef1007a6604c02f9ab3d00d4d564c00c12547004e6fe5402337b5d00d12f9e4007cb8fb005eb17840041ca85006c37d1c024e1ba10082ccd44001d8fed006873f94017173ad00a92e4140282739d00222545400aadf2b006ed060400b49bd5004d3a90c0148d511006b0069400ae987d00d0659bc02a398ad00c2a22040075ea4900317dd840211b1c100c3e5874009bb60100ccc3ca402b84d8700a690c7c0002d9a900620817c00c540af00c50236402fe7903003731b3c0323368100a181b1402f6101300313fffc01a33863001fd3d7c01288d3900a5256b4017c8305006e6fa440151a4d5004e1fe5c011ea5c100aa04c2c00361d4f0094b3b0c01c389b500b615e1c024855c700954c17c027df7ab0001b4ef4001137070010049dc00efac930079e756c0185c46b005fea5ac0062c14f0051fdd9c018bb2cd00609577401d870f1002443d4401d9322f0091e141c025fb9990092feddc014a4b09009b5a9dc02ecefcf009c64f7401de9c6d0099c80cc002044f300aa092d40200564b009b65e8c003d93e300bd1fa240065b4a10032dbb94021dba4b0083c288c01c931f10014fc67c02516cb3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_3_2 : Segment 25166114 34654739 37749026 96138311 :=
  cert 768 16384 0x11f697c074e83d90232d66c4065794f9020420a4404510f49021aaf2e40182c0c901e2473040142dcdd0174c6cfc011c89bb013e0003c023bf3f50156cd98c053155a500457e75c01d8639f001e437f407c2e3170000439bc00a1ef8100bfe3b84017e2d65005faa4dc04ef519b0218ce4bc02af018b01cd8602c0051899301254e50c0307b163017dd44d401a9306900bf3665c00d4ac1701518512c00a09e7301b3d615405ae81ef0205ad43c006cb3c100494687c014a13c9010e7c044039e0c2d0036e0aac035bb90d0153b11f4031864af010cf2ac4080b5121015708c8c06dae3f301fc1e2cc01e930d700bf384cc01010b2501a0228b401171c3d00db1707c047a54f900750c5d401c4d46101d114d1c012147d50079dee24051f290500eacaacc03dfba8301d50991408b6820500e29ba9c05174b330052b497402497ecd0123020fc05f6ae9901f7409cc04e9a851010a4eecc07910d6b01a2276c400541cd500f24ef5c044930d90105fdf54008c520b01b8a0dac04cc820501722b47c02fa95f700468d2c401c34107007bfd67c029fe2dd02206d6140652a1430057fcf0c06c18baf008392dc405650db9001fa0c8c0361ea6101448b44c04c9577901632aef4088cff4d0101d2abc064151b5021526cd405a023c5007ee1b2406efa55900b83bd6c07ee011700dfd35ac0113762b000b38b9c079f18dd019494334044ff291010ec4f0c00c4ad1b00293a1c4071aa97500ef23b24084bd4d70045684ac0437ab3d01f544c9c028e8b39018fdd61c0076ebd900f135f3c0012b391014544504024e568b00b06542405b16a77014774fc4000c2d8301d7bda040001d20500aed58d4065c09d1013382f0c08491aab01fcc433c081b231b01a6409dc048311c900dc6beac0535e631006555b0401c8995d01b60bf5c078f21a901815da7c012a5d8d00dcbe55401f607d7012e75d44033936bf012935a5c01430329000df572c036a7d63007077ab4058706290200fc05407a505ed01dcaba04046badf10005e09cc02c24dbf0049e197407fdcc5301c264044060ea2ad0191def5c001be29b00249e774023478eb0110fa33401c7f3ff0142bcec40561b1db006fcab24023c6f41018683bf404f678f301a55c284018c5fc500ad010e4023869350173fe7140283cb79009a58f840237ea0301acaf37c035e648701ac852e407d4b5130087d87b401eebacf00f16135c05d205a901e17293402309d9d001a2bc0c02691e3100f48b07405164857016f0b87405b47b0901301cde402f553c30037d727c0692ede70040b34cc0738575501b504aac05cf6307013dfca5401a7d0bb003b303d401eb7d970142748140419072501fbd2c64021a2819010f2e9bc07c17cbf00e2d897c0346b4fb01b78f014054826df01fed641c03284a45014c86d5c04d26cab01d0927a404704d4d0045879e407f21393015bda12c00c45d490114015ec00cfe193015d636d407c0beeb018e55af404dc46fd0013418440143f4c501133f32405b84e1300c453a3c038f788b001ec5a3c037eea63005c7051c0590852d00bea5bf400a237c10071b78d405a3a9db01d9586c403dbef2301fa3144407b8abbb019c3e52400efcbd3010285b0c051f60030190ec664055d5e870042b324403060c6f00d677b940196366700357956c03a37b7f0029c4d2c01f6890f006ef74640624b5790195a106c028929d500d44a98c04f96edf00083b7ec052459fd006d06e340111efdf001bebc3c014b919b000e29f4c00a7b6f70147631ec05e28191001d1d2cc079a558f0084a354402b7543301885cb2c076733db00da25c0c0308fc5f01d6b1c3404b6866901dec959c070e08bf017f8e21407c06e6d0074e9cdc05990e7901121819c01052bb901ab0450c02a26f8f01e5c107405fb40af0174f99cc04f70097017061c140146f1490199682e404416233008ddd8ac0236a40b00909b25c057251e5002ec22ac02c1207b008ced454011342cb01254063c06691b3b00906d2bc0613a579017de8f6c043e5a970190ff98c00bac47500ef93c7c0638f4c100ddcbde405f2c60100832e05c02f05ee9013b4963c00a934a90016aefa403c74271002b43dc4046e7b3701a8ff46c06c9bb290195c1c9c00e4d95500c12a4bc06d8a88f016d83a740166d0af019add28c0347979501b07c11c0336e49700fe386dc00363e9100681ab240562750700554b4840663a98d01981a0dc012f52ff0173257f40290c3e700e0caba401cfcce1001f864140073964b013444ec400ae252301310211402a07dcb01b8421e406be2a7100694321403350baf0149a47bc00dcfae90173fe65c02cf6c7f006109a3c0581c0ef01650f154040b5f11006f58f1c00d4ed63015b38994011bc62f01194996403a9129d0041b2b24065539590007b999c0381c2c9006641b2c0400fe8b00f68c8d40741efa50031afeec0104995d01d18a35405db376101050c3e40316ffe1019b4ad9400640a91004b1176c0036f86b01896f8ec014a0bab01472acdc0112f05b00f108cbc04438e150148dba2c026504d9000d32604051cc9950168820040415280500ad4ca2c06c1d5a500ce8cbdc04cc050300c15243c038107770179ee474024aba9d00d54a84c01fc9e2501887981c015bf16500131111c0214136300b4fee740618fa0300a817c6400aa12b1013a49ab40328d99f00f80aedc02099c6301c0cf204012e3bbd00d0a215404d2b259019eb61dc00c6cdad014edbdac01b37ddb01cae80ac05351647018c07d740265bb5300077c0d4056436fb001099a2401353de9012e9258400cda145010f8e7e40066ff3d017f30ddc05605fc701183e9e4026fdd790174b44f4014f0da1003535c7401e6f54f0147f454c01282ac9003ad5a4c044fc6b500bee2254000cc345009cd648c06f65adb007570eb405eab74900e71d09c01d29a81001d853540006f37701773996402bb4f5101180ff7c040557e3019d48ae40242d99d0119a6ccc035ec5710088abf24054160cb00ad4c7ac023a8e5b01b81c92c01468fd300848e2ac039a2f6301baeab94054cfa290128ba484064bfe1301059c7140261320300ce7678c00144bd500103e82c04334a07012a824e40480c9070087f80ec05fb843f014108aa406e04bfd017ca1c1400afc6bd00f27e28c04b7e8c100f12866c05705c53000a396ec01aad6e7011f8536c013f89f1018bde0bc0130f6a10195a78c405a4db7f017fe2b4c05eb427b00aa0e65c0030d80900d20f62c05e80ba50020a637c0245ccad01219bedc04026ff101a8f5a04011fa6ad001660ddc01aa8563016d3a09c013a84d50085cd57402afc02b00af321cc02933847005ee375c00f0d1a700271fd5c00ebb29100341e4440305918700307351c00772fb1001ae997c05e38b5301511278402c9f36d0058730040071e50d01237734400f51a8d0001bd03c0511b31f0017cf67402b7d9c70127869d401f2c7a500761e25400e74645000886ec400ef9b6300789931c00a314c1013a9dc84021c2685001dd2a1c0384490d016c5174c061bdcc9004eb8c34036cbc8900b8187ac0366566900ad16ebc03351db900988a1dc04999935004c8fdf4067762d1013731194012a8f7b019cd487c030316a90149e40fc05fbcf13004ea7a84053ed427002f8c69c03ee246d0196d0814042b370b018dc32540258454900feefedc03799b57011ad7984056ae045009e989140247fddb00ef9e73c00ba8d1d007aba88404ee61670071fd9e402a376810129c46ac062caab900e2621ec03e9ddc7019f1a34c04a82bbf0110617ac03b8564f014b6ccdc00894975019877cec00755e790192eccdc0027c8a90176821d400bafa85005be5f5c04a8824500ecfdb840534e3d70180f2b4c043c9737014414fc402f3335500a8e00a404001805005d5c1540036124b00b4254cc0585c72d002cc9edc040260b70069109ec014c07a1000256cf40204187901281814c04da7749006183424053f091300fc2ef6c062e35e500014421c042a5f8d013a2f48400729c6300277b3cc03e3e68f00695c51c05fa1bab005069bfc013e204d00a131dcc038bcbd5012888bc405ac71050071b2c8c007bfcb7003e7e38c01c1bd1301582a61c04c3ad5d00a04f93c05ab5e2500f21d6c405f64e8900779a1fc0326e42d0139128bc05d689cf0113594c40471d68b017250e54056824fd00287ea9405551a1f01441c1e4003dd01d0102721a4019d7cbd000a1a02c0122cb1d007296c6403362a4f01219780c0242ab27018061cb403e90b2b015f2c0f4005f9e55009645a0401aed567010ea8aa4039846ff010dbd89c0563f551008c9485c00455bbd01073058c03fa5a0d0057be7b405d062b5000d5468c00707c2300c863eec04d153e9017d3a4a403ebf94b003ac2fd403991d6500b2cd8a400552527015a40cfc026c49f701076c0f40083f44500cdc524c02e3c6c3013a7717c00ec90cb0019c7b8c04744e7900f319bac040153f30134d55f402a4276b0098cec9c0445b329002f9b64c029b71bb014ca8d140210ca13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_3_3 : Segment 37749026 96138311 40665378 1687197 :=
  cert 178 16384 0x142c323c02253e1d02380990404bd6f6b013e2bd0c04d437e301a6041f402abdb0501b491ddc07272c75008fb860c01a2d68f007e53f1c02c1c5b901037bcdc01a4650900ca59794049fd3e30176ea294077916e901529aa8c05c07a0d01d8255ac009de39500a1dc07c03cf8fa701f90264401e3996100bf17c1c08473955016dc7d1c018bed8f001414f5c059ca3e70050b361405d3ff4700f1264f4093300f501451912407bb511101a6cc09c022756c701235465404c5424d00731b09c051fa6b7005e466b403ec7b19001281c3402e6a24702147d19c066e20670037383140565998900b1b82940866584901686c554030f671101ce3cb44083cdc3101d0c6da4019b4e9100e084d54029db797013fac45c0843d4ef0235712940632313d004c8347402cebdb9014d610ac0225501f004e87b1400f3d1f300d7f2b040869cd4300d0619a4038665a1019303a2c034a86870084f81ac094d052501509f894040cd2450238526ac02d5e1850053bd2ac0949be8d00d79531400733da5010789aac049196f300a1c789c08f7e29f0101ed1ac050ff2cd00e49d85c010cff3100dfcd7bc04cc701d01386f60c045dbbf50046a6edc08e1c51300363906c004a6221020da04cc0374765f012d152b401add3f90127469c40383f21f012a7487402dcba9f00d8145740521b26900de4aa24004b86e900a87a76c019e9ae7013551f84002dc783004e63c8c045153ef00271243c033d54190025b9964080d781f00ee752ac027c18790224a0894000ba6b9008bcf59c08c9cb49017807894014279090105580a403480ebd0026bde34091356c900f8a049c02d8cbb3017d53aec00fd7b8d018b9e474005632d9009ac2604041d8a030210eb3940341a9d901d069aa407f5abc301e49d6dc03731a0302390cab404058f53013e633fc0471cbcb00c23f1f403d1b79f00be80d9c02048baf002ad938c00c39ed7020cfc79400e15dcb00aa9b8a404ea66e301c0ca0540268bc4f012e0d4ec01c40a5d0129124bc021468b1007041474009fce770152f79f405baf447 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_3_4 : Segment 40665378 1687197 40666150 1 :=
  cert 1 772 0x19be9d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_2_0 : Segment 290 1157 1162 1 :=
  cert 1 872 0x485 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part290_1_0 : Segment 290 1159 13852 1 :=
  cert 1 13562 0x487 (by decide +kernel)

theorem row290 : Covered 290 :=
  ⟨⟨40666150, by decide, (join (join part290_3_0 part290_3_1) (join part290_3_2 (join part290_3_3 part290_3_4)))⟩,
   ⟨1162, by decide, part290_2_0⟩,
   ⟨13852, by decide, part290_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part291_3_0 : Segment 291 1159 1439 1 :=
  cert 1 1148 0x487 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part291_2_0 : Segment 291 1161 310 1 :=
  cert 1 19 0x489 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part291_1_0 : Segment 291 1163 6895 1 :=
  cert 1 6604 0x48b (by decide +kernel)

theorem row291 : Covered 291 :=
  ⟨⟨1439, by decide, part291_3_0⟩,
   ⟨310, by decide, part291_2_0⟩,
   ⟨6895, by decide, part291_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part292_3_0 : Segment 292 1163 1296 1 :=
  cert 1 1004 0x48b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part292_2_0 : Segment 292 1165 866 1 :=
  cert 1 574 0x48d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part292_1_0 : Segment 292 1167 1037 1 :=
  cert 1 745 0x48f (by decide +kernel)

theorem row292 : Covered 292 :=
  ⟨⟨1296, by decide, part292_3_0⟩,
   ⟨866, by decide, part292_2_0⟩,
   ⟨1037, by decide, part292_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part293_3_0 : Segment 293 1167 15172 1 :=
  cert 1 14879 0x48f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part293_2_0 : Segment 293 1169 1657 1 :=
  cert 1 1364 0x491 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part293_1_0 : Segment 293 1171 2477 1 :=
  cert 1 2184 0x493 (by decide +kernel)

theorem row293 : Covered 293 :=
  ⟨⟨15172, by decide, part293_3_0⟩,
   ⟨1657, by decide, part293_2_0⟩,
   ⟨2477, by decide, part293_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part294_3_0 : Segment 294 1171 33062 62563 :=
  cert 2 16384 0x4f8c00000493 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part294_3_1 : Segment 33062 62563 33385 1 :=
  cert 1 323 0xf463 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part294_2_0 : Segment 294 1173 2520 1 :=
  cert 1 2226 0x495 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part294_1_0 : Segment 294 1175 366 1 :=
  cert 1 72 0x497 (by decide +kernel)

theorem row294 : Covered 294 :=
  ⟨⟨33385, by decide, (join part294_3_0 part294_3_1)⟩,
   ⟨2520, by decide, part294_2_0⟩,
   ⟨366, by decide, part294_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part295_3_0 : Segment 295 1175 16679 62107 :=
  cert 1 16384 0x497 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part295_3_1 : Segment 16679 62107 32821 1 :=
  cert 1 16142 0xf29b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part295_2_0 : Segment 295 1177 705 1 :=
  cert 1 410 0x499 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part295_1_0 : Segment 295 1179 338 1 :=
  cert 1 43 0x49b (by decide +kernel)

theorem row295 : Covered 295 :=
  ⟨⟨32821, by decide, (join part295_3_0 part295_3_1)⟩,
   ⟨705, by decide, part295_2_0⟩,
   ⟨338, by decide, part295_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part296_3_0 : Segment 296 1179 532 1 :=
  cert 1 236 0x49b (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part296_2_0 : Segment 296 1181 1628 1 :=
  cert 1 1332 0x49d (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part296_1_0 : Segment 296 1183 3902 1 :=
  cert 1 3606 0x49f (by decide +kernel)

theorem row296 : Covered 296 :=
  ⟨⟨532, by decide, part296_3_0⟩,
   ⟨1628, by decide, part296_2_0⟩,
   ⟨3902, by decide, part296_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part297_3_0 : Segment 297 1183 378 1 :=
  cert 1 81 0x49f (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part297_2_0 : Segment 297 1185 1288 1 :=
  cert 1 991 0x4a1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part297_1_0 : Segment 297 1187 16681 63245 :=
  cert 1 16384 0x4a3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part297_1_1 : Segment 16681 63245 31570 1 :=
  cert 1 14889 0xf70d (by decide +kernel)

theorem row297 : Covered 297 :=
  ⟨⟨378, by decide, part297_3_0⟩,
   ⟨1288, by decide, part297_2_0⟩,
   ⟨31570, by decide, (join part297_1_0 part297_1_1)⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part298_3_0 : Segment 298 1187 926 1 :=
  cert 1 628 0x4a3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part298_2_0 : Segment 298 1189 1430 1 :=
  cert 1 1132 0x4a5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part298_1_0 : Segment 298 1191 3321 1 :=
  cert 1 3023 0x4a7 (by decide +kernel)

theorem row298 : Covered 298 :=
  ⟨⟨926, by decide, part298_3_0⟩,
   ⟨1430, by decide, part298_2_0⟩,
   ⟨3321, by decide, part298_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part299_3_0 : Segment 299 1191 444 1 :=
  cert 1 145 0x4a7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part299_2_0 : Segment 299 1193 388 1 :=
  cert 1 89 0x4a9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part299_1_0 : Segment 299 1195 7985 1 :=
  cert 1 7686 0x4ab (by decide +kernel)

theorem row299 : Covered 299 :=
  ⟨⟨444, by decide, part299_3_0⟩,
   ⟨388, by decide, part299_2_0⟩,
   ⟨7985, by decide, part299_1_0⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part300_3_0 : Segment 300 1195 859 1 :=
  cert 1 559 0x4ab (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part300_2_0 : Segment 300 1197 4002 1 :=
  cert 1 3702 0x4ad (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem part300_1_0 : Segment 300 1199 325 1 :=
  cert 1 25 0x4af (by decide +kernel)

theorem row300 : Covered 300 :=
  ⟨⟨859, by decide, part300_3_0⟩,
   ⟨4002, by decide, part300_2_0⟩,
   ⟨325, by decide, part300_1_0⟩⟩

theorem band151 : Span 151 161 :=
  (splice (splice (splice (single row151) (single row152)) (splice (single row153) (splice (single row154) (single row155)))) (splice (splice (single row156) (single row157)) (splice (single row158) (splice (single row159) (single row160)))))

theorem band161 : Span 161 171 :=
  (splice (splice (splice (single row161) (single row162)) (splice (single row163) (splice (single row164) (single row165)))) (splice (splice (single row166) (single row167)) (splice (single row168) (splice (single row169) (single row170)))))

theorem band171 : Span 171 181 :=
  (splice (splice (splice (single row171) (single row172)) (splice (single row173) (splice (single row174) (single row175)))) (splice (splice (single row176) (single row177)) (splice (single row178) (splice (single row179) (single row180)))))

theorem band181 : Span 181 191 :=
  (splice (splice (splice (single row181) (single row182)) (splice (single row183) (splice (single row184) (single row185)))) (splice (splice (single row186) (single row187)) (splice (single row188) (splice (single row189) (single row190)))))

theorem band191 : Span 191 201 :=
  (splice (splice (splice (single row191) (single row192)) (splice (single row193) (splice (single row194) (single row195)))) (splice (splice (single row196) (single row197)) (splice (single row198) (splice (single row199) (single row200)))))

theorem band201 : Span 201 211 :=
  (splice (splice (splice (single row201) (single row202)) (splice (single row203) (splice (single row204) (single row205)))) (splice (splice (single row206) (single row207)) (splice (single row208) (splice (single row209) (single row210)))))

theorem band211 : Span 211 221 :=
  (splice (splice (splice (single row211) (single row212)) (splice (single row213) (splice (single row214) (single row215)))) (splice (splice (single row216) (single row217)) (splice (single row218) (splice (single row219) (single row220)))))

theorem band221 : Span 221 231 :=
  (splice (splice (splice (single row221) (single row222)) (splice (single row223) (splice (single row224) (single row225)))) (splice (splice (single row226) (single row227)) (splice (single row228) (splice (single row229) (single row230)))))

theorem band231 : Span 231 241 :=
  (splice (splice (splice (single row231) (single row232)) (splice (single row233) (splice (single row234) (single row235)))) (splice (splice (single row236) (single row237)) (splice (single row238) (splice (single row239) (single row240)))))

theorem band241 : Span 241 251 :=
  (splice (splice (splice (single row241) (single row242)) (splice (single row243) (splice (single row244) (single row245)))) (splice (splice (single row246) (single row247)) (splice (single row248) (splice (single row249) (single row250)))))

theorem band251 : Span 251 261 :=
  (splice (splice (splice (single row251) (single row252)) (splice (single row253) (splice (single row254) (single row255)))) (splice (splice (single row256) (single row257)) (splice (single row258) (splice (single row259) (single row260)))))

theorem band261 : Span 261 271 :=
  (splice (splice (splice (single row261) (single row262)) (splice (single row263) (splice (single row264) (single row265)))) (splice (splice (single row266) (single row267)) (splice (single row268) (splice (single row269) (single row270)))))

theorem band271 : Span 271 281 :=
  (splice (splice (splice (single row271) (single row272)) (splice (single row273) (splice (single row274) (single row275)))) (splice (splice (single row276) (single row277)) (splice (single row278) (splice (single row279) (single row280)))))

theorem band281 : Span 281 291 :=
  (splice (splice (splice (single row281) (single row282)) (splice (single row283) (splice (single row284) (single row285)))) (splice (splice (single row286) (single row287)) (splice (single row288) (splice (single row289) (single row290)))))

theorem band291 : Span 291 301 :=
  (splice (splice (splice (single row291) (single row292)) (splice (single row293) (splice (single row294) (single row295)))) (splice (splice (single row296) (single row297)) (splice (single row298) (splice (single row299) (single row300)))))

theorem late : Span 151 301 :=
  (splice (splice (splice band151 (splice band161 band171)) (splice (splice band181 band191) (splice band201 band211))) (splice (splice (splice band221 band231) (splice band241 band251)) (splice (splice band261 band271) (splice band281 band291))))

end Expulsion

theorem OMA.solution : OMA.R_oeis_a007063_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro i p hlo hhi _ _ hp hq f h0 hstep
  have h := Expulsion.at_entry (Expulsion.late i hlo (by omega)) hp hq
  obtain ⟨T, _, hz⟩ := Expulsion.cleared h h0 hstep
  refine ⟨1, by decide, fun m => ⟨T, ?_⟩⟩
  intro t ht
  simp [hz t ht, hz (t+1) (by omega)]
