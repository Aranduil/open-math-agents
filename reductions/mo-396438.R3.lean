import OMAStatements.S_mo_396438

-- Reduction mo-396438.R3
-- Credit: @minimumnz
-- Source: https://mathoverflow.net/questions/396438
-- Source sequence: https://oeis.org/A345877
-- Statement by @datdzrgb.
-- Based in part on the inverse digits of @ddanila in mo-396438.R1 and the
-- bounded division windows of @tarnhold in oeis-a345877.R1, credited below.
--
-- Theorem phase_iff gives a quantitative test for a stronger conclusion.
-- Set b = floor((d+1)/2) floor((d+2)/2) and fix any positive period P
-- divisible by d. A single target value with only finitely many hits in
-- one time class forces at least a constant times b^j missing labels up
-- to d^(2j) in EVERY time class, for all sufficiently large j.
--
-- The inverse tree has a time-dependent terminal value. Pad its paths
-- with divisions to align the terminal clock. Count actual divisions to
-- bound collisions of distinct witnesses by 2d, independently of P and j.
-- The two remaining estimates concern ordinary coverage and the additional
-- loss from restricting the observations to one phase.

namespace OMA.R_mo_396438_R3

open OMA.S_mo_396438 Finset


/-- Range coverage. Along a subsequence of scales, a finite prefix misses
o(b^j) labels up to d^(2j), with b = floor((d+1)/2) floor((d+2)/2). -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ C L : ℕ, ∃ j ≥ L, ∃ N : ℕ, C *
    (Icc 1 (d^(2*j)) \ ((Icc 1 N).image (a (d-1)))).card <
      (((d+1)/2)*((d+2)/2))^j

/-- Phase loss. At large scales, among labels in that range already seen
in a finite prefix, all but o(b^j) can be seen in a common time class
modulo d, possibly using a longer prefix. This says nothing about labels
that never occur. The class can depend on the scale and the prefix. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ C : ℕ, ∃ L : ℕ, ∀ j ≥ L, ∀ N : ℕ, ∃ u T : ℕ, C *
    ((Icc 1 (d^(2*j)) ∩ ((Icc 1 N).image (a (d-1)))) \
      (((Icc 1 T).filter (fun n => n%d = u%d)).image (a (d-1)))).card <
      (((d+1)/2)*((d+2)/2))^j

namespace DivideReflect

/-! ### Admissible digits and exact counts -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3831d93ded2f3d925e0429947bbd81752674d95b/reductions/mo-396438.R1.lean (via LTS Wiki)
-- Credit: @ddanila
-- The original one-round count is reused below. The terminal labels may now
-- depend on the arrival time. Only the cardinality of each terminal set matters.
lemma digits (d n : ℕ) (hd : 2 ≤ d) :
    ((range d).filter fun r => (n+r)%d + r < d).card =
      if d % 2 = 0 then d/2 + n%2 else (d+1)/2 := by
  let u := n%d
  have hu : u < d := Nat.mod_lt _ (by omega)
  have he : ((range d).filter fun r => (n+r)%d + r < d) =
      range ((d-u+1)/2) ∪ Ico (d-u) (d-u+(u+1)/2) := by
    ext r
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    rw [← Nat.mod_add_mod]
    change (r < d ∧ (u+r)%d + r < d) ↔ _
    by_cases h : u+r < d
    · rw [Nat.mod_eq_of_lt h]; omega
    by_cases hr : r < d
    · rw [Nat.mod_eq_sub_mod (show u+r ≥ d by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    omega
  rw [he, card_union_of_disjoint, card_range, Nat.card_Ico]
  · split
    · rename_i h
      have par : u%2 = n%2 := Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero h)
      omega
    · omega
  · rw [Finset.disjoint_left]
    simp only [mem_range, mem_Ico]
    omega

lemma digit_unique {d r s x y : ℕ} (hr : r < d) (hs : s < d)
    (h : d*x + (d-1-r) = d*y + (d-1-s)) : r = s ∧ x = y := by
  have aux : ∀ a b : ℕ, a < b → d*a + d ≤ d*b := by
    intro a b hab
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left d hab
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · have := aux x y hxy; omega
  · subst y; omega
  · have := aux y x hxy; omega

lemma count_step (d n c : ℕ) (hd : 2 ≤ d) (F : ℕ → Finset ℕ)
    (hc : ∀ r, r < d → (n+r)%d + r < d → (F r).card = c) :
    (((range d).filter fun r => (n+r)%d + r < d).biUnion fun r =>
      (F r).image fun y => d*y + (d-1-r)).card =
    (if d % 2 = 0 then d/2 + n%2 else (d+1)/2) * c := by
  rw [card_biUnion]
  · rw [← digits d n hd, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [mem_filter,mem_range] at hr
    rw [card_image_of_injective, hc _ hr.1 hr.2]
    exact fun x y h => (digit_unique hr.1 hr.1 h).2
  · intro r hr s hs hne
    simp only [mem_coe,mem_filter,mem_range] at hr hs
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    obtain ⟨y,_,hy⟩ := mem_image.mp hz'
    exact hne (digit_unique hs.1 hr.1 hy).1.symm

lemma bounds (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n) :
    0 < a (d-1) n ∧ a (d-1) n ≤ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [a]
    | succ n =>
      have h := ih (by omega)
      rw [a, Nat.sub_add_cancel (show 1 ≤ d by omega)]
      split
      · rename_i hdiv
        exact ⟨Nat.div_pos (Nat.le_of_dvd h.1 hdiv) (by omega),
          (Nat.div_le_self _ _).trans (by omega)⟩
      · omega

lemma step (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n) :
    a (d-1) (n+1) =
      if d ∣ a (d-1) n then a (d-1) n / d else n+1-a (d-1) n := by
  cases n with
  | zero => omega
  | succ n => rw [a, Nat.sub_add_cancel (show 1 ≤ d by omega)]

lemma counts (d : ℕ) (hd : 2 ≤ d) (B : ℕ → ℕ → Finset ℕ)
    (init : ∀ n, (B 0 n).card = 1)
    (recB : ∀ j n, B (j+1) n = (((range d).filter fun r => (n+r)%d + r < d).biUnion fun r =>
      (B j (n+2*r+1)).image fun y => d*y + (d-1-r))) :
    ∀ k n, (B (2*k) n).card = (((d+1)/2)*((d+2)/2))^k := by
  intro k
  induction k with
  | zero => intro n; simpa using init n
  | succ k ih =>
    intro n
    let C := (((d+1)/2)*((d+2)/2))^k
    let l := if d % 2 = 0 then d/2 + (n+1)%2 else (d+1)/2
    rw [Nat.mul_succ, show 2*k+2 = 2*k+1+1 by omega, recB]
    have hc : ∀ r : ℕ, r < d → (n+r)%d+r < d →
        (B (2*k+1) (n+2*r+1)).card = l*C := by
      intro r _ _
      rw [recB, count_step _ _ C hd (fun s => B (2*k) (n+2*r+1+2*s+1))
        (fun _ _ _ => ih _)]
      unfold l
      rw [show (n+2*r+1)%2=(n+1)%2 by omega]
    rw [count_step _ _ (l*C) hd (fun r => B (2*k+1) (n+2*r+1)) hc, ← mul_assoc, pow_succ']
    unfold l
    split
    · by_cases h : n%2=0
      · rw [show d/2+n%2=(d+1)/2 by omega,
            show d/2+(n+1)%2=(d+2)/2 by omega]
      · rw [show d/2+n%2=(d+2)/2 by omega,
            show d/2+(n+1)%2=(d+1)/2 by omega, mul_comm ((d+2)/2)]
    · unfold C; rw [show (d+2)/2=(d+1)/2 by omega]


/-! ### Counting divisions as well as ordinary time -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3831d93ded2f3d925e0429947bbd81752674d95b/reductions/mo-396438.R1.lean (via LTS Wiki)
-- Credit: @ddanila
-- Strengthen round_trip by counting the precise number of divisions.
lemma round_trip (d r : ℕ) (hd : 2 ≤ d) (hr : r < d)
    (c : ℕ → ℕ) (tick : ∀ l, c (l+1) = c l + if d ∣ a (d-1) l then 1 else 0)
    (n y : ℕ) (hn : 0 < n) (ok : (n+r)%d + r < d)
    (start : a (d-1) n = d*y + (d-1-r) + 1) :
    a (d-1) (n+2*r+1) = y+1 ∧ c (n+2*r+1) = c n + 1 := by
  induction r generalizing n with
  | zero =>
    have h : a (d-1) n = d*(y+1) := by rw [Nat.mul_succ]; omega
    rw [Nat.mul_zero, Nat.add_zero, step d n hd hn, tick, h, if_pos (dvd_mul_right _ _)]
    exact ⟨Nat.mul_div_cancel_left _ (by omega), by rw [if_pos (dvd_mul_right _ _)]⟩
  | succ r ih =>
    have hle := (bounds d n hd hn).2
    have nd : ¬ d ∣ a (d-1) n := by
      intro h
      have hh : d ∣ d*(y+1) := dvd_mul_right _ _
      have hsub := Nat.dvd_sub hh h
      rw [Nat.mul_succ, show d*y+d-a (d-1) n = r+1 by omega] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      omega
    have h1 := step d n hd hn
    rw [if_neg nd] at h1
    have rem : (n+2+r)%d = (n+(r+1))%d + 1 := by
      rw [show n+2+r = n+(r+1)+1 by omega, ← Nat.mod_add_mod,
          Nat.mod_eq_of_lt (by omega)]
    have nd' : ¬ d ∣ a (d-1) (n+1) := by
      intro h
      have hh : d ∣ a (d-1) (n+1)+d*(y+1) := dvd_add h (dvd_mul_right _ _)
      rw [Nat.mul_succ, show a (d-1) (n+1)+ (d*y+d) = n+2+r by omega] at hh
      have := Nat.mod_eq_zero_of_dvd hh
      omega
    have h2 := step d (n+1) hd (by omega)
    rw [if_neg nd'] at h2
    rw [show n+2*(r+1)+1 = n+2+2*r+1 by omega]
    have hc : c (n+2) = c n := by
      rw [show n+2 = n+1+1 by omega, tick, tick n, if_neg nd, if_neg nd']
      simp
    rw [← hc]
    exact ih (by omega) (n+2) (by omega) (by omega) (by change a (d-1) (n+1+1) = _; rw [h2]; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3831d93ded2f3d925e0429947bbd81752674d95b/reductions/oeis-a345877.R1.lean (via LTS Wiki)
-- Credit: @tarnhold
-- Adapt the A345877 division window to the MathOverflow recurrence.
lemma one_tick {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) :
    ∃ n, m ≤ n ∧ n < m + 2*d ∧ d ∣ a (d-1) n := by
  by_contra none
  have avoid {n} (lo : m ≤ n) (hi : n < m + 2*d) : ¬ d ∣ a (d-1) n :=
    fun h => none ⟨n, lo, hi, h⟩
  have rise (k : ℕ) (hk : k < d) : a (d-1) (m + 2*k) = a (d-1) m + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := bounds d (m+2*k) hd (by omega)
      rw [show m + 2*(k+1) = m+2*k+1+1 by omega, step d _ hd (by omega),
        if_neg (avoid (by omega) (by omega)), step d _ hd (by omega),
        if_neg (avoid (by omega) (by omega))]
      have := ih (by omega)
      omega
  let u := a (d-1) m
  have r := Nat.mod_lt u (show 0 < d by omega)
  have e : u % d ≠ 0 := fun h => avoid le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h)
  let k := d - u%d
  apply avoid (n := m+2*k) (by omega) (by omega)
  rw [rise k (by omega)]
  refine ⟨u/d+1, ?_⟩
  rw [Nat.mul_succ]
  have := Nat.div_add_mod u d
  omega

lemma clock_gap {c : ℕ → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (tick : ∀ l, c (l+1) = c l + if d ∣ a (d-1) l then 1 else 0)
    {m : ℕ} (hm : 0 < m) (k : ℕ) {n : ℕ} (le : m + k*(2*d) ≤ n) : c m + k ≤ c n := by
  have mono : Monotone c := monotone_nat_of_le_succ (fun l => by rw [tick]; omega)
  induction k generalizing m with
  | zero => simpa using mono (show m ≤ n by omega)
  | succ k ih =>
    obtain ⟨r, lo, hi, hr⟩ := one_tick hd hm
    rw [Nat.succ_mul] at le
    have h := ih (m := r+1) (by omega) (by omega)
    rw [tick, if_pos hr] at h
    have := mono lo
    omega

/-! ### Move the terminal label to land in any prescribed time class -/

lemma alignment {P s : ℕ} (hs : s < P) (u : ℕ) :
    ∃ h < P, ∀ n : ℕ, n % P = u % P → (n+h) % P = s := by
  have hp : 0 < P := by omega
  have hx := Nat.mod_lt u hp
  by_cases le : u%P ≤ s
  · refine ⟨s-u%P, by omega, ?_⟩
    intro n hn
    rw [← Nat.mod_add_mod, hn, Nat.add_sub_of_le le, Nat.mod_eq_of_lt hs]
  · refine ⟨P+s-u%P, by omega, ?_⟩
    intro n hn
    rw [← Nat.mod_add_mod, hn, Nat.add_sub_of_le (show u%P ≤ P+s by omega),
      Nat.add_mod_left, Nat.mod_eq_of_lt hs]

lemma tower {c : ℕ → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (tick : ∀ l, c (l+1) = c l + if d ∣ a (d-1) l then 1 else 0)
    {n m : ℕ} (hn : 0 < n) (h : ℕ) (eq : a (d-1) n = d^h * m) :
    a (d-1) (n+h) = m ∧ c (n+h) = c n+h := by
  induction h generalizing n with
  | zero => simpa using eq
  | succ h ih =>
    rw [pow_succ', mul_assoc] at eq
    have en : a (d-1) (n+1) = d^h*m := by
      rw [step d n hd hn, eq, if_pos (dvd_mul_right _ _)]
      exact Nat.mul_div_cancel_left _ (by omega)
    have ec : c (n+1) = c n+1 := by rw [tick, eq, if_pos (dvd_mul_right _ _)]
    have hh := ih (n := n+1) (by omega) en
    rw [ec, show n+1+h = n+(h+1) by omega, show c n+1+h = c n+(h+1) by omega] at hh
    exact hh

lemma add_mod {P : ℕ} {n u : ℕ} (eq : n%P = u%P) (k : ℕ) :
    (n+k)%P = (u+k)%P := by
  rw [← Nat.mod_add_mod, eq, Nat.mod_add_mod]

lemma digit_ok {d P : ℕ} (mult : d ∣ P) {n u r : ℕ} (eq : n%P = u%P)
    (ok : (u+r)%d + r < d) : (n+r)%d + r < d := by
  rw [← Nat.mod_mod_of_dvd (n+r) mult, add_mod eq, Nat.mod_mod_of_dvd _ mult]
  exact ok

/-- For a fixed starting phase u and a prescribed arrival phase s, produce
many distinct starting labels. The labels in B are stored minus one.
Each completed path uses at least 2k and fewer than 2k+P divisions. -/
theorem launch {c : ℕ → ℕ} {d P : ℕ} (hd : 2 ≤ d) (mult : d ∣ P)
    (tick : ∀ l, c (l+1) = c l + if d ∣ a (d-1) l then 1 else 0)
    {m s : ℕ} (hm : 0 < m) (hs : s < P) (k u : ℕ) :
    ∃ B : Finset ℕ, B.card = (((d+1)/2)*((d+2)/2))^k ∧
      ∀ x ∈ B, x < d^(2*k+P) * m ∧
        ∀ n, 0 < n → n%P = u%P → a (d-1) n = x+1 →
          ∃ t, n+2*k ≤ t ∧ t ≤ n + 2*k*(2*d) + P ∧ a (d-1) t = m ∧
            t%P = s ∧ c n + 2*k ≤ c t ∧ c t < c n + 2*k + P := by
  classical
  choose h lh land using alignment hs
  let B : ℕ → ℕ → Finset ℕ := Nat.rec (motive := fun _ => ℕ → Finset ℕ)
    (fun w => {d^(h w) * m - 1}) (fun _ F w =>
      ((range d).filter fun r => (w+r)%d + r < d).biUnion fun r =>
        (F (w+2*r+1)).image fun y => d*y + (d-1-r))
  have recB (j w) : B (j+1) w = (((range d).filter fun r => (w+r)%d + r < d).biUnion
      fun r => (B j (w+2*r+1)).image fun y => d*y + (d-1-r)) := rfl
  have init (w) : B 0 w = {d^(h w) * m - 1} := rfl
  have size := counts d hd B (fun w => by rw [init]; simp) recB k u
  refine ⟨B (2*k) u, size, ?_⟩
  clear size
  generalize 2*k = j
  induction j generalizing u with
  | zero =>
    intro x hx
    rw [init, mem_singleton] at hx
    have lu := lh u
    have pos : 0 < d^(h u)*m := by
      have : 0 < d := by omega
      positivity
    have cmp := Nat.mul_le_mul_right m
      (Nat.pow_le_pow_right (show 0 < d by omega) lu.le)
    refine ⟨by rw [zero_add]; omega, ?_⟩
    intro n hn ph eq
    obtain ⟨val, cc⟩ := tower hd tick hn (h u)
      (show a (d-1) n = d^h u * m by omega)
    exact ⟨n+h u, by omega, by omega, val, land _ _ ph, by omega, by omega⟩
  | succ j ih =>
    intro x hx
    rw [recB, mem_biUnion] at hx
    obtain ⟨r, hr, mem⟩ := hx
    simp only [mem_filter, mem_range] at hr
    obtain ⟨y, hy, rfl⟩ := mem_image.mp mem
    obtain ⟨small, go⟩ := ih _ y hy
    constructor
    · rw [show j+1+P = j+P+1 by omega, pow_succ', mul_assoc]
      have hle := Nat.mul_le_mul_left d (show y+1 ≤ d^(j+P)*m from small)
      rw [Nat.mul_succ] at hle
      omega
    · intro n hn ph eq
      obtain ⟨val, cc⟩ :=
        round_trip d r hd hr.1 c tick n y hn (digit_ok mult ph hr.2) eq
      obtain ⟨t, l, b, aeq, ts, cm, cx⟩ :=
        go _ (by omega) (by simpa only [add_assoc] using add_mod ph (2*r+1)) val
      refine ⟨t, by omega, ?_, aeq, ts, by omega, by omega⟩
      rw [Nat.succ_mul]
      omega

/-! ### Distinct observed labels and multiplicities of terminal hits -/

lemma mod_jump {x y r : ℕ} (lt : x < y) (eq : x%r = y%r) : x+r ≤ y := by
  have a := Nat.div_add_mod x r
  have b := Nat.div_add_mod y r
  have h : x/r < y/r := by
    by_contra! rev
    have := Nat.mul_le_mul_left r rev
    omega
  have hm := Nat.mul_le_mul_left r (show x/r+1 ≤ y/r from h)
  rw [Nat.mul_succ] at hm
  omega

lemma phase_jump {x y P r : ℕ} (lt : x < y) (eq : x%P = y%P)
    (code : (x/P)%r = (y/P)%r) : x+P*r ≤ y := by
  have a := Nat.div_add_mod x P
  have b := Nat.div_add_mod y P
  have h : x/P < y/P := by
    by_contra! rev
    have := Nat.mul_le_mul_left P rev
    omega
  have hm := Nat.mul_le_mul_left P (mod_jump h code)
  rw [Nat.mul_add] at hm
  omega

lemma no_collision {c : ℕ → ℕ} {d : ℕ} (hd : 2 ≤ d)
    (tick : ∀ l, c (l+1) = c l + if d ∣ a (d-1) l then 1 else 0)
    {P u j t : ℕ} {x y : ℕ}
    (hx : 0 < x ∧ x%P = u%P ∧ c x + j ≤ c t ∧ c t < c x+j+P)
    (hy : 0 < y ∧ y%P = u%P ∧ c y + j ≤ c t ∧ c t < c y+j+P)
    (code : (x/P)%(2*d) = (y/P)%(2*d)) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · have := clock_gap hd tick hx.1 P
      (phase_jump h (hx.2.1.trans hy.2.1.symm) code)
    omega
  · exact h
  · have := clock_gap hd tick hy.1 P
      (phase_jump h (hy.2.1.trans hx.2.1.symm) code.symm)
    omega

/-- Finite inequality. Observe distinct labels in one chosen phase u up to time N.
Every missing terminal visit costs an entire family of inverse labels. A visit
is charged by at most 2d distinct launch labels, independently of k and P. -/
theorem deficit {d P m s : ℕ} (hd : 2 ≤ d) (mult : d ∣ P) (hm : 0 < m)
    (hs : s < P) (k u N X : ℕ) (width : d^(2*k+P)*m ≤ X) :
    (((d+1)/2)*((d+2)/2))^k ≤
      (Icc 1 X \ (((Icc 1 N).filter (fun n => n%P = u%P)).image (a (d-1)))).card +
      ((Icc (2*k+1) (N+2*k*(2*d)+P)).filter
        (fun t => a (d-1) t = m ∧ t%P = s)).card * (2*d) := by
  let c := fun t => ∑ l ∈ range t, if d ∣ a (d-1) l then 1 else (0 : ℕ)
  have tick : ∀ l, c (l+1) = c l + if d ∣ a (d-1) l then 1 else 0 :=
    fun l => sum_range_succ _ l
  obtain ⟨B, size, spec⟩ := launch hd mult tick hm hs k u
  let A := ((Icc 1 N).filter (fun n => n%P = u%P)).image (a (d-1))
  let H := (Icc (2*k+1) (N+2*k*(2*d)+P)).filter (fun t => a (d-1) t = m ∧ t%P = s)
  let F := B.image Nat.succ
  have sf : F.card = (((d+1)/2)*((d+2)/2))^k :=
    (card_image_of_injective B Nat.succ_injective).trans size
  have sub : F ⊆ Icc 1 X := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have := (spec z hz).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have costs (x) (hx : x ∈ F ∩ A) :
      ∃ n t, a (d-1) n = x ∧ t ∈ H ∧
        0 < n ∧ n%P = u%P ∧ c n + 2*k ≤ c t ∧ c t < c n + 2*k + P := by
    obtain ⟨hf, ha⟩ := mem_inter.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hf
    obtain ⟨n, hn, val⟩ := mem_image.mp ha
    obtain ⟨rn, ph⟩ := mem_filter.mp hn
    obtain ⟨lo, hi⟩ := mem_Icc.mp rn
    obtain ⟨t, b, e, eq, ts, cl, cu⟩ := (spec _ hz).2 n lo ph val
    exact ⟨n, t, val, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, eq, ts⟩,
      lo, ph, cl, cu⟩
  have hits : (F ∩ A).card ≤ H.card * (2*d) := by
    classical
    choose! n t hn ht gap using costs
    let code := fun x => (t x, (n x/P)%(2*d))
    have bnd : (F ∩ A).card ≤ (H ×ˢ range (2*d)).card := by
      refine card_le_card_of_injOn code ?_ ?_
      · exact fun x hx => mem_product.mpr
          ⟨ht x hx, mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      intro x hx y hy eq
      have same : t x = t y := congrArg Prod.fst eq
      have part : (n x/P)%(2*d) = (n y/P)%(2*d) := congrArg Prod.snd eq
      have g := gap x hx
      rw [same] at g
      have e := no_collision hd tick g (gap y hy) part
      exact (hn x hx).symm.trans ((congrArg (a (d-1)) e).trans (hn y hy))
    simpa only [card_product, card_range] using bnd
  have miss : (F \ A).card ≤ (Icc 1 X \ A).card :=
    card_le_card (fun _ h => mem_sdiff.mpr ⟨sub (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
  rw [← sf, ← card_sdiff_add_card_inter F A]
  exact Nat.add_le_add miss hits

/-! ### A sharp scale for the number of missed labels -/

lemma enlarge {d : ℕ} (hd : 2 ≤ d) (m P k : ℕ) :
    d^(2*k+P) * m ≤ d^(2*(k+(P+m))) := by
  have hm : m ≤ d^m :=
    (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_left hd m)
  refine (Nat.mul_le_mul_left _ hm).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- If a prescribed phase sees a target only boundedly often, then at
every sufficiently large scale every phase misses many labels. -/
theorem missing {d P m s : ℕ} (hd : 2 ≤ d) (mult : d ∣ P) (hm : 0 < m)
    (hs : s < P) {L : ℕ}
    (none : ∀ t > L, a (d-1) t = m → t%P ≠ s)
    (j N u : ℕ) (hj : L + (P+m) ≤ j) :
    (((d+1)/2)*((d+2)/2))^j ≤ (((d+1)/2)*((d+2)/2))^(P+m) *
      (Icc 1 (d^(2*j)) \ (((Icc 1 N).filter (fun n => n%P = u%P)).image (a (d-1)))).card := by
  let k := j - (P+m)
  have eq : j = k + (P+m) := by omega
  have w : d^(2*k+P) * m ≤ d^(2*j) := by rw [eq]; exact enlarge hd _ _ _
  have con := deficit hd mult hm hs k u N _ w
  have zero : ((Icc (2*k+1) (N+2*k*(2*d)+P)).filter
      (fun t => a (d-1) t = m ∧ t%P = s)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨r, v, ts⟩ := mem_filter.mp ht
    have := (mem_Icc.mp r).1
    exact none t (by omega) v ts
  rw [zero, card_empty, zero_mul, add_zero] at con
  have h := Nat.mul_le_mul_left ((((d+1)/2)*((d+2)/2))^(P+m)) con
  rw [← pow_add, add_comm (P+m) k, ← eq] at h
  exact h

/-- Near-complete coverage in a single, freely chosen time class on a subsequence
of scales is *equivalent* to infinite recurrence in every time class mod P. -/
theorem phase_iff {d P : ℕ} (hd : 2 ≤ d) (hp : 0 < P) (mult : d ∣ P) :
    (∀ m : ℕ, 0 < m → ∀ s < P,
      {n : ℕ | 0 < n ∧ a (d-1) n = m ∧ n%P = s}.Infinite) ↔
    ∀ C L : ℕ, ∃ j ≥ L, ∃ N u : ℕ, C *
      (Icc 1 (d^(2*j)) \ (((Icc 1 N).filter (fun n => n%P = u%P)).image (a (d-1)))).card <
        (((d+1)/2)*((d+2)/2))^j := by
  constructor
  · intro hit C L
    let D := Icc 1 (d^(2*L))
    have seen (x) (hx : x ∈ D) : ∃ n, 0 < n ∧ a (d-1) n = x ∧ n%P = 0 :=
      (hit x (mem_Icc.mp hx).1 0 hp).nonempty
    choose! f hf using seen
    refine ⟨L, le_rfl, D.sup f, 0, ?_⟩
    have hsub : D ⊆ (((Icc 1 (D.sup f)).filter (fun n => n%P = 0%P)).image (a (d-1))) := by
      intro x hx
      obtain ⟨pos, eq, ph⟩ := hf x hx
      exact mem_image.mpr ⟨f x, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨pos, le_sup hx⟩, by simpa using ph⟩, eq⟩
    rw [sdiff_eq_empty_iff_subset.mpr hsub, card_empty, mul_zero]
    exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  · intro few m hm s hs
    apply Set.infinite_of_forall_exists_gt
    intro L
    by_contra neg
    have none : ∀ t > L, a (d-1) t = m → t%P ≠ s := by
      intro t ht e r
      exact neg ⟨t, ⟨by omega, e, r⟩, ht⟩
    obtain ⟨j, hj, N, u, lt⟩ := few ((((d+1)/2)*((d+2)/2))^(P+m)) (L+(P+m))
    exact lt.not_ge (missing hd mult hm hs none j N u hj)

lemma two_losses (D A B : Finset ℕ) {C k : ℕ}
    (cover : 2*C * (D \ A).card < k)
    (mix : 2*C * ((D ∩ A) \ B).card < k) :
    C * (D \ B).card < k := by
  have sub : D \ B ⊆ (D \ A) ∪ ((D ∩ A) \ B) := by
    intro x hx
    obtain ⟨hd, hb⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hd,h⟩, hb⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hd, h⟩)
  have h := Nat.mul_le_mul_left C ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at cover mix
  omega

end DivideReflect

theorem main : H1 → H2 → type_of% @OMA.S_mo_396438.main := by
  intro cover mix i hi m hm
  let d := i+1
  have hd : 2 ≤ d := by omega
  have every : ∀ y : ℕ, 0 < y → ∀ s < d,
      {n : ℕ | 0 < n ∧ a (d-1) n = y ∧ n%d = s}.Infinite := by
    apply (DivideReflect.phase_iff hd (by omega : 0 < d) (dvd_refl d)).2
    intro C L
    obtain ⟨L', mix'⟩ := mix d hd (2*C)
    obtain ⟨j, hj, N, hN⟩ := cover d hd (2*C) (max L L')
    obtain ⟨u, T, hT⟩ := mix' j (by omega) N
    exact ⟨j, by omega, T, u, DivideReflect.two_losses _ _ _ hN hT⟩
  exact (every m hm 0 (by omega)).mono (fun _ h => ⟨h.1, h.2.1⟩)

end OMA.R_mo_396438_R3
