import OMAStatements.S_oeis_a242513


/-!
# The axial maximizer for shortest knight paths

Fred Lunnon's A242511 specifies the endpoint (2n−3,(n+1) mod 2) and gives
its count. His MAGMA supplement evaluates individual points. We compare this
endpoint to the entire ball using the eight-move recursion.

Let A and B denote pairs of signed unit and double displacements along an
axial face. At horizontal deficit three the counting kernel is
n A^(n−1) B + choose(n,3) A^(n−3) B^3. The kernel A²B has successive
parity-compatible coefficients 1,2,2,2,1. Applying it to a symmetric
distribution decreasing away from the center preserves this property.
Thus the deficit-three row is largest at the central eligible ordinate.

Let H be the central coefficient of A^(n−3). Every other relevant axial
or diagonal row has at most 8(n+choose(n,2))H paths to any square.
The distinguished row has maximum at least 3 choose(n,3)H, which suffices
for n ≥ 12. The octagon reachability proof locates all shortest paths on
these rows; a memoized evaluation checks the smaller radii.

* Fred Lunnon, https://oeis.org/A242511 and https://oeis.org/A242513
* Fred Lunnon, https://oeis.org/A242591/a242591.a.txt (May 2014).
-/

namespace KnightCount
open OMA.S_oeis_a242513

/-- Two available displacements along a face of the knight's octagon. -/
private def spread (w : ℤ) (f : ℤ → ℕ) (q : ℤ) := f (q-w) + f (q+w)

private def impulse (q : ℤ) : ℕ := if q=0 then 1 else 0

private def wave (w : ℤ) (a b : ℕ) : ℤ → ℕ :=
  (spread 1)^[a] ((spread w)^[b] impulse)

private theorem stepA (w : ℤ) (a b : ℕ) :
    wave w (a+1) b = spread 1 (wave w a b) := by
  simp only [wave,Function.iterate_succ_apply']

private theorem stepB (w : ℤ) (a b : ℕ) :
    wave w a (b+1) = spread w (wave w a b) := by
  induction a with
  | zero => simp [wave,Function.iterate_succ_apply']
  | succ a ih =>
    rw [stepA,stepA,ih]
    funext q
    simp only [spread]
    ring_nf

private def term (w : ℤ) (n k : ℕ) (q : ℤ) := n.choose k * wave w (n-k) k q

private theorem first (w : ℤ) (n : ℕ) (q : ℤ) :
    term w (n+1) 0 q = spread 1 (term w n 0) q := by
  simp [term,stepA,spread]

private theorem next (w : ℤ) (n k : ℕ) (q : ℤ) :
    term w (n+1) (k+1) q =
      spread 1 (term w n (k+1)) q + spread w (term w n k) q := by
  by_cases hl : n < k
  · simp [term,spread,Nat.choose_eq_zero_of_lt hl,
      Nat.choose_eq_zero_of_lt (show n+1 < k+1 by omega),
      Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]
  by_cases he : n=k
  · subst n
    simp [term,spread,stepB]
  · have ha : n-k=(n-(k+1))+1 := by omega
    rw [term,Nat.choose_succ_succ,Nat.add_sub_add_right]
    conv_lhs =>
      rw [add_mul]
      lhs
      rw [stepB]
    conv_lhs =>
      rhs
      rw [ha,stepA]
    simp only [spread,term]
    ring

/-- Deficit from a supporting line; the other coordinate records position
along that line. The four pairs have deficits 0, u, c, c+u respectively. -/
private def row (u c w : ℤ) : ℕ → ℤ → ℤ → ℕ
  | 0,d,q => if d=0 then impulse q else 0
  | n+1,d,q => spread 1 (row u c w n d) q + spread w (row u c w n (d-u)) q +
      spread w (row u c w n (d-c)) q + spread 1 (row u c w n (d-(c+u))) q

private theorem row_neg {u c w d : ℤ} (hu : 0 ≤ u) (hc : 0 ≤ c) (hd : d < 0)
    (n : ℕ) (q : ℤ) : row u c w n d q=0 := by
  induction n generalizing d q with
  | zero => simp [row,show d≠0 by omega]
  | succ n ih =>
    simp only [row,spread,ih hd,ih (show d-u<0 by omega),ih (show d-c<0 by omega),
      ih (show d-(c+u)<0 by omega),Nat.zero_add]

private theorem axis_eq (n : ℕ) (x y : ℤ) : ways n x y = row 1 3 2 n (2*(n:ℤ)-x) y := by
  induction n generalizing x y with
  | zero => simp [ways,row,impulse]; split_ifs <;> omega
  | succ n ih =>
    simp only [ways,row,spread,ih,Nat.cast_succ]
    ring_nf

private theorem diag_eq (n : ℕ) (x y : ℤ) :
    ways n x y = row 2 4 3 n (3*(n:ℤ)-(x+y)) (x-y) := by
  induction n generalizing x y with
  | zero => simp [ways,row,impulse]; split_ifs <;> omega
  | succ n ih =>
    simp only [ways,row,spread,ih,Nat.cast_succ]
    ring_nf

private theorem axis_rows (n : ℕ) (q : ℤ) :
    row 1 3 2 n 0 q=term 2 n 0 q ∧ row 1 3 2 n 1 q=term 2 n 1 q ∧
    row 1 3 2 n 2 q=term 2 n 2 q ∧ row 1 3 2 n 3 q=term 2 n 3 q+term 2 n 1 q := by
  induction n generalizing q with
  | zero => norm_num [row,term,wave]
  | succ n ih =>
    have f0 (q : ℤ) := (ih q).1
    have f1 (q : ℤ) := (ih q).2.1
    have f2 (q : ℤ) := (ih q).2.2.1
    have f3 (q : ℤ) := (ih q).2.2.2
    have z (d q : ℤ) (hd : d<0) := row_neg (w := 2) (by decide : (0:ℤ)≤1) (by decide : (0:ℤ)≤3) hd n q
    simp only [row,first,next,spread]
    norm_num only [Int.reduceSub,Int.reduceAdd] at *
    simp only [f0,f1,f2,f3,z _ _ (by decide : (-1:ℤ)<0),z _ _ (by decide : (-2:ℤ)<0),
      z _ _ (by decide : (-3:ℤ)<0),z _ _ (by decide : (-4:ℤ)<0)]
    omega

private theorem diag_rows (n : ℕ) (q : ℤ) :
    row 2 4 3 n 0 q=term 3 n 0 q ∧ row 2 4 3 n 1 q=0 ∧
    row 2 4 3 n 2 q=term 3 n 1 q ∧ row 2 4 3 n 3 q=0 ∧
    row 2 4 3 n 4 q=term 3 n 2 q+term 3 n 1 q := by
  induction n generalizing q with
  | zero => norm_num [row,term,wave]
  | succ n ih =>
    have f0 (q : ℤ) := (ih q).1
    have f1 (q : ℤ) := (ih q).2.1
    have f2 (q : ℤ) := (ih q).2.2.1
    have f3 (q : ℤ) := (ih q).2.2.2.1
    have f4 (q : ℤ) := (ih q).2.2.2.2
    have z (d q : ℤ) (hd : d<0) := row_neg (w := 3) (by decide : (0:ℤ)≤2) (by decide : (0:ℤ)≤4) hd n q
    simp only [row,first,next,spread]
    norm_num only [Int.reduceSub,Int.reduceAdd] at *
    simp only [f0,f1,f2,f3,f4,z _ _ (by decide : (-1:ℤ)<0),z _ _ (by decide : (-2:ℤ)<0),
      z _ _ (by decide : (-3:ℤ)<0),z _ _ (by decide : (-4:ℤ)<0),
      z _ _ (by decide : (-5:ℤ)<0),z _ _ (by decide : (-6:ℤ)<0)]
    simp only [true_and,Nat.add_zero]
    omega

/-- Symmetry together with monotonicity on each of the two parity classes. -/
private def Peak (f : ℤ → ℕ) : Prop :=
  (∀ q, f (-q)=f q) ∧ (∀ q, 0 ≤ q → f (q+2) ≤ f q)

private theorem decline {f : ℤ → ℕ} (h : Peak f) {q : ℤ} (hq : 0 ≤ q) (k : ℕ) :
    f (q+2*(k:ℤ)) ≤ f q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := h.2 (q+2*(k:ℤ)) (by omega)
    have he : q+2*((k+1:ℕ):ℤ)=q+2*(k:ℤ)+2 := by push_cast; ring
    rw [he]; exact ht.trans ih

private theorem compareEnds {f : ℤ → ℕ} (h : Peak f) (r q : ℤ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) : f (q+r+2) ≤ f (q-r) := by
  by_cases hz : r ≤ q
  · have ht := decline h (q := q-r) (by omega) (r+1).toNat
    convert ht using 2; omega
  · have ht := decline h (q := r-q) (by omega) (q+1).toNat
    have he : f (q-r)=f (r-q) := by rw [← h.1 (r-q)]; congr 1; omega
    rw [he]
    convert ht using 2; omega

private theorem symSpread {f : ℤ → ℕ} (hf : ∀ q, f (-q)=f q) (w q : ℤ) :
    spread w f (-q) = spread w f q := by
  simp only [spread]
  rw [show -q-w = -(q+w) by ring,show -q+w = -(q-w) by ring,hf,hf,add_comm]

private theorem peakA {f : ℤ → ℕ} (h : Peak f) : Peak (spread 1 f) := by
  refine ⟨symSpread h.1 1,?_⟩
  intro q hq
  have ht := compareEnds h 1 q (by decide) hq
  simp only [spread]
  rw [show q+2-1=q+1 by ring,show q+2+1=q+1+2 by ring]
  omega

/-- The kernel of two unit spreads and one double spread has coefficients
1,2,2,2,1. Its consecutive differences telescope to pairs at radii 2 and 4. -/
private theorem peakBlock {f : ℤ → ℕ} (h : Peak f) :
    Peak (spread 2 (spread 1 (spread 1 f))) := by
  refine ⟨symSpread (symSpread (symSpread h.1 1) 1) 2,?_⟩
  intro q hq
  have ha := compareEnds h 4 q (by decide) hq
  have hb := compareEnds h 2 q (by decide) hq
  simp only [spread]
  ring_nf at *
  omega

private theorem peak_unit (w : ℤ) (n : ℕ) : Peak (wave w n 0) := by
  induction n with
  | zero =>
    change Peak impulse
    constructor
    · intro q; simp [impulse]
    · intro q hq; simp [impulse,show q+2≠0 by omega]
  | succ n ih => rw [stepA]; exact peakA ih

private theorem peak_axis (a b : ℕ) (hab : 2*b ≤ a) : Peak (wave 2 a b) := by
  induction b generalizing a with
  | zero => exact peak_unit 2 a
  | succ b ih =>
    obtain ⟨a,rfl⟩ : ∃ t, a=t+2 := ⟨a-2,by omega⟩
    rw [stepB,stepA,stepA]
    exact peakBlock (ih a (by omega))

private theorem wave_parity (w : ℤ) (a b : ℕ) (q : ℤ)
    (hp : (q-((a:ℤ)+w*(b:ℤ)))%2 ≠ 0) : wave w a b q=0 := by
  induction a generalizing q with
  | zero =>
    induction b generalizing q with
    | zero =>
      change impulse q=0
      simp [impulse,show q≠0 by rintro rfl; simp at hp]
    | succ b ih =>
      rw [stepB,spread]
      push_cast at hp
      rw [ih (q-w) (by push_cast; ring_nf at hp ⊢; omega),
        ih (q+w) (by push_cast; ring_nf at hp ⊢; omega)]
  | succ a ih =>
    rw [stepA,spread]
    push_cast at hp
    rw [ih (q-1) (by omega),ih (q+1) (by omega)]

private theorem center {f : ℤ → ℕ} (h : Peak f) (p : ℤ)
    (hf : ∀ q, (q-p)%2 ≠ 0 → f q=0) (q : ℤ) : f q ≤ f (p%2) := by
  suffices hh : ∀ z : ℤ, 0 ≤ z → f z ≤ f (p%2) by
    by_cases hz : 0 ≤ q
    · exact hh q hz
    · rw [← h.1 q]; exact hh (-q) (by omega)
  intro z hz
  by_cases hp : (z-p)%2=0
  · have ht := decline h (q := p%2) (by omega) ((z-p%2)/2).toNat
    convert ht using 2; omega
  · rw [hf z hp]; omega


private def H (k : ℕ) := wave 2 k 0 ((k:ℤ)%2)

private theorem extra (w : ℤ) (k d b : ℕ) (q : ℤ) :
    wave w (k+d) b q ≤ 2^(d+b)*H k := by
  induction b generalizing q with
  | zero =>
    induction d generalizing q with
    | zero =>
      have hh := center (peak_unit 2 k) (k:ℤ)
        (fun z hz => wave_parity 2 k 0 z (by simpa using hz)) q
      simpa [H,wave] using hh
    | succ d ih =>
      rw [← Nat.add_assoc,stepA,spread]
      have hh := ih (q-1); have hh' := ih (q+1)
      simp only [Nat.add_zero,pow_succ] at *
      nlinarith
  | succ b ih =>
    rw [stepB,spread]
    have hh := ih (q-w); have hh' := ih (q+w)
    rw [←Nat.add_assoc,pow_succ]
    nlinarith

private theorem small_term (w : ℤ) (k j : ℕ) (hj : j ≤ 3) (q : ℤ) :
    term w (k+3) j q ≤ (k+3).choose j * (8*H k) := by
  have ht := extra w k (3-j) j q
  rw [Nat.sub_add_cancel hj] at ht
  simp only [term]
  rw [show k+3-j=k+(3-j) by omega]
  exact Nat.mul_le_mul_left _ ht

private theorem axis_best (n j : ℕ) (hj : 2*j ≤ n-j) (ho : j%2=1) (q : ℤ) :
    term 2 n j q ≤ term 2 n j (ordinate n) := by
  have hh := center (peak_axis (n-j) j hj) ((n-j:ℕ)+2*(j:ℤ))
    (wave_parity 2 (n-j) j) q
  have he : (((n-j:ℕ):ℤ)+2*(j:ℤ))%2=ordinate n := by unfold ordinate; omega
  rw [he] at hh
  exact Nat.mul_le_mul_left _ hh

private theorem central_row (n : ℕ) (hn : 12 ≤ n) (q : ℤ) :
    row 1 3 2 n 3 q ≤ axisMax n := by
  unfold axisMax
  rw [axis_eq,show 2*(n:ℤ)-(2*(n:ℤ)-3)=3 by ring]
  rw [(axis_rows _ _).2.2.2,(axis_rows _ _).2.2.2]
  exact add_le_add (axis_best n 3 (by omega) (by decide) q)
    (axis_best n 1 (by omega) (by decide) q)

private theorem three (k : ℕ) :
    3*H k ≤ wave 2 k 3 ((k:ℤ)%2+2) := by
  rw [stepB 2 k 2,stepB 2 k 1,stepB 2 k 0]
  simp only [spread,H]
  ring_nf
  omega

private theorem target_lo (k : ℕ) (hk : 12 ≤ k+3) :
    (k+3).choose 3 * (3*H k) ≤ axisMax (k+3) := by
  have hh := central_row (k+3) hk ((k:ℤ)%2+2)
  rw [(axis_rows _ _).2.2.2] at hh
  have ht := Nat.mul_le_mul_left ((k+3).choose 3) (three k)
  have he : k+3-3=k := by omega
  simp only [term,he] at hh
  omega

private theorem binom_dom (n : ℕ) (hn : 12 ≤ n) :
    8*(n+n.choose 2) ≤ 3*n.choose 3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+12 := ⟨n-12,by omega⟩
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (k+12) 2
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (k+12) 3
  norm_num [Nat.descFactorial,Nat.factorial] at h2 h3
  rw [show k+12-2=k+10 by omega] at h3
  nlinarith [Nat.zero_le (k^3),Nat.zero_le (k^2)]

private theorem low_axis (k j : ℕ) (hk : 12 ≤ k+3) (hj : j ≤ 2) (q : ℤ) :
    term 2 (k+3) j q ≤ axisMax (k+3) := by
  apply le_trans (small_term 2 k j (by omega) q)
  apply le_trans _ (target_lo k hk)
  have hdom := binom_dom (k+3) hk
  have hcoef : (k+3).choose j ≤ k+3+(k+3).choose 2 := by
    interval_cases j <;> simp; omega
  calc
    _ = (8*(k+3).choose j)*H k := by ring
    _ ≤ (3*(k+3).choose 3)*H k := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem low_diag (k : ℕ) (hk : 12 ≤ k+3) (q : ℤ) :
    term 3 (k+3) 2 q + term 3 (k+3) 1 q ≤ axisMax (k+3) := by
  apply le_trans (add_le_add (small_term 3 k 2 (by decide) q) (small_term 3 k 1 (by decide) q))
  apply le_trans _ (target_lo k hk)
  rw [Nat.choose_one_right]
  calc
    _ = (8*((k+3)+(k+3).choose 2))*H k := by ring
    _ ≤ (3*(k+3).choose 3)*H k := Nat.mul_le_mul_right _ (binom_dom (k+3) hk)
    _ = _ := by ring

theorem layers (n : ℕ) (hn : 12 ≤ n) (x y : ℤ) (_hy : 0 ≤ y) (_hx : y ≤ x)
    (hout : 2*(n:ℤ)-3 ≤ x ∨ 3*(n:ℤ)-4 ≤ x+y) : ways n x y ≤ axisMax n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  rcases hout with ax|dg
  · rw [axis_eq]
    generalize hd : 2*((k+3:ℕ):ℤ)-x=d
    by_cases hz : d<0
    · rw [row_neg (by decide) (by decide) hz]; omega
    have hh : d ≤ 3 := by omega
    obtain ⟨h0,h1,h2,_⟩ := axis_rows (k+3) y
    interval_cases d
    · rw [h0]; exact low_axis k 0 hn (by decide) y
    · rw [h1]; exact low_axis k 1 hn (by decide) y
    · rw [h2]; exact low_axis k 2 hn (by decide) y
    · exact central_row (k+3) hn y
  · rw [diag_eq]
    generalize hd : 3*((k+3:ℕ):ℤ)-(x+y)=d
    by_cases hz : d<0
    · rw [row_neg (by decide) (by decide) hz]; omega
    have hh : d ≤ 4 := by omega
    obtain ⟨h0,h1,h2,h3,h4⟩ := diag_rows (k+3) (x-y)
    have ht := low_diag k hn (x-y)
    have hbase : term 3 (k+3) 0 (x-y)=term 2 (k+3) 0 (x-y) := rfl
    interval_cases d
    · rw [h0,hbase]; exact low_axis k 0 hn (by decide) (x-y)
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
    · rwa [h4]


end KnightCount

namespace KnightShell
open OMA.S_oeis_a242513

private theorem reflX (n : ℕ) (x y : ℤ) : ways n (-x) y = ways n x y := by
  induction n generalizing x y with
  | zero => simp [ways]
  | succ n ih =>
    simp only [ways, show -x - 2 = -(x+2) by omega, show -x - 1 = -(x+1) by omega,
      show -x + 1 = -(x-1) by omega, show -x + 2 = -(x-2) by omega, ih]
    omega

private theorem swapXY (n : ℕ) (x y : ℤ) : ways n y x = ways n x y := by
  induction n generalizing x y with
  | zero => simp [ways, and_comm]
  | succ n ih =>
    unfold ways
    conv_lhs => simp only [ih (x-1) (y-2), ih (x+1) (y-2), ih (x-2) (y-1),
      ih (x+2) (y-1), ih (x-2) (y+1), ih (x+2) (y+1), ih (x-1) (y+2), ih (x+1) (y+2)]
    omega

private theorem reflY (n : ℕ) (x y : ℤ) : ways n x (-y) = ways n x y := by
  rw [swapXY n (-y) x, reflX, swapXY n x y]

private theorem canon (n : ℕ) (x y : ℤ) :
    ways n x y = ways n (max |x| |y|) (min |x| |y|) := by
  have hx : ways n x y = ways n |x| y := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,reflX]
  have hy : ways n |x| y = ways n |x| |y| := by
    rcases le_or_gt 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,reflY]
  rw [hx, hy]
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,min_eq_left h,swapXY]
  · rw [max_eq_left h,min_eq_right h]

private theorem bounds {n : ℕ} {x y : ℤ} (hp : 0 < ways n x y) :
    x ≤ 2*(n:ℤ) ∧ y ≤ 2*(n:ℤ) ∧ (x+y)%2=(n:ℤ)%2 := by
  induction n generalizing x y with
  | zero =>
    simp only [ways] at hp
    split at hp <;> simp_all
  | succ n ih =>
    have addpos (u v : ℕ) : 0<u+v ↔ 0<u ∨ 0<v := by omega
    simp only [ways, addpos] at hp
    push_cast
    rcases hp with ((((((h|h)|h)|h)|h)|h)|h)|h <;> have hh := ih h <;> omega


-- Normalize each recursive call to its representative in the first
-- octant. This lets the kernel reuse previously evaluated positions.
private def getN (f : ℕ → ℕ) (i : ℕ) :=
  i.casesOn (motive := fun _ => ℕ) (f 0) (fun j => f j.succ)

private def lookup (f : ℤ → ℤ → ℕ) (x y : ℤ) :=
  getN (fun i => getN (fun j => f i j) (min x.natAbs y.natAbs)) (max x.natAbs y.natAbs)

private def addMoves (f : ℤ → ℤ → ℕ) (x y : ℤ) : ℕ :=
  f (x-2) (y-1) + f (x-2) (y+1) + f (x-1) (y-2) + f (x-1) (y+2) +
  f (x+1) (y-2) + f (x+1) (y+2) + f (x+2) (y-1) + f (x+2) (y+1)

private def tableZ (n : ℕ) : ℤ → ℤ → ℕ :=
  n.rec (motive := fun _ => ℤ → ℤ → ℕ) (ways 0)
    (fun m f x y => if 2*(m+1:ℕ) < x then 0 else addMoves (lookup f) x y)

private theorem table_eq (n : ℕ) : ways n = tableZ n := by
  have eq (f : ℕ → ℕ) (x : ℕ) : getN f x = f x := by cases x <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : lookup (tableZ n) = ways n := by
      funext x y
      rw [← ih,lookup,eq,eq]
      simpa only [Nat.cast_max, Nat.cast_min, Int.natCast_natAbs] using (canon n x y).symm
    funext x y
    change _ = if 2*(n+1:ℕ) < x then 0 else addMoves (lookup (tableZ n)) x y
    rw [e]
    split
    · by_contra h
      have := (bounds (Nat.pos_of_ne_zero h)).1
      omega
    · rfl

private theorem reach3 (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x) (hh : x ≤ 6)
    (hs : x+y ≤ 9) (hc : (x+y)%2=1) : 0 < ways 3 x y := by
  have h : ∀ i < 7, ∀ j < 7, j ≤ i → i+j ≤ 9 → (i+j)%2 = 1 →
      0 < tableZ 3 (i:ℕ) (j:ℕ) := by decide +kernel
  lift x to ℕ using (by omega)
  lift y to ℕ using hy
  rw [table_eq]
  exact h x (by omega) y (by omega) (by omega) (by omega) (by omega)

private theorem full {n : ℕ} (hn : 3 ≤ n) (x y : ℤ) (hy : 0 ≤ y) (hx : y ≤ x)
    (hh : x ≤ 2*(n:ℤ)) (hs : x+y ≤ 3*(n:ℤ)) (hc : (x+y)%2=(n:ℤ)%2) :
    0 < ways n x y := by
  induction n, hn using Nat.le_induction generalizing x y with
  | base => exact reach3 x y hy hx (by omega) (by omega) (by omega)
  | succ n hn ih =>
    let a := x-2
    let b := y-1
    have ha : |a| ≤ 2*(n:ℤ) := by dsimp [a]; rw [abs_le]; omega
    have hb : |b| ≤ 2*(n:ℤ) := by dsimp [b]; rw [abs_le]; omega
    have hab : |a|+|b| ≤ 3*(n:ℤ) := by
      dsimp [a,b]; simp only [abs,max_def]; split <;> split <;> omega
    have hp : (max |a| |b| + min |a| |b|)%2 = (n:ℤ)%2 := by
      rw [max_add_min]; dsimp [a,b]; simp only [abs,max_def]; split <;> split <;> omega
    have hm := ih (max |a| |b|) (min |a| |b|) (le_min (abs_nonneg _) (abs_nonneg _))
      (by exact le_trans (min_le_left _ _) (le_max_left _ _)) (max_le ha hb) (by rwa [max_add_min]) hp
    rw [← canon] at hm
    dsimp [a,b] at hm
    simp only [ways]; omega

private theorem inc (n : ℕ) : axisMax n ≤ axisMax (n+1) := by
  unfold axisMax
  rw [ways]
  push_cast
  have ha : 2*((n:ℤ)+1)-3-2=2*(n:ℤ)-3 := by omega
  rw [ha]
  have ho : ordinate (n+1)-1=ordinate n ∨ ordinate (n+1)+1=ordinate n := by
    unfold ordinate; omega
  rcases ho with h|h <;> rw [h] <;> omega

private theorem monotoneMax : Monotone axisMax := monotone_nat_of_le_succ inc

private theorem smallMax {m : ℕ} (hm : m ≤ 11) {x y : ℤ} (hs : Shortest m x y)
    (hy : 0 ≤ y) (hx : y ≤ x) : ways m x y ≤ axisMax (max 5 m) := by
  have h : ∀ n < 12, ∀ i < 2*n+1, ∀ j < i+1, (n < 2 ∨ tableZ (n-2) (i:ℕ) (j:ℕ) = 0) →
      tableZ n i j ≤ tableZ (max 5 n) (2*((max 5 n:ℕ):ℤ)-3) (ordinate (max 5 n)) := by
    decide +kernel
  have hb := (bounds hs.1).1
  lift x to ℕ using (by omega)
  lift y to ℕ using hy
  unfold axisMax
  rw [table_eq,table_eq]
  refine h m (by omega) x (by omega) y (by omega) ?_
  by_cases ht : m < 2
  · exact Or.inl ht
  · exact Or.inr (by rw [← table_eq]; exact hs.2 _ (by omega))

theorem finish (layers : ∀ (n : ℕ), 12 ≤ n → ∀ x y : ℤ, 0 ≤ y → y ≤ x →
    (2*(n:ℤ)-3 ≤ x ∨ 3*(n:ℤ)-4 ≤ x+y) → ways n x y ≤ axisMax n) :
    type_of% @OMA.S_oeis_a242513.main := by
  intro n hn
  have seed : 0 < axisMax 5 := by
    unfold axisMax; rw [table_eq]; decide +kernel
  have pos : 0 < axisMax n := lt_of_lt_of_le seed (monotoneMax hn)
  constructor
  · refine ⟨pos,?_⟩
    intro m hm
    by_contra h
    have hm' := bounds (show 0 < ways m (2*(n:ℤ)-3) (ordinate n) by omega)
    have hn' := (bounds pos).2.2
    omega
  · intro m hm x y sh
    let X := max |x| |y|
    let Y := min |x| |y|
    have Hy : 0 ≤ Y := le_min (abs_nonneg _) (abs_nonneg _)
    have Hx : Y ≤ X := min_le_max
    have sh' : Shortest m X Y :=
      ⟨by rw [← canon]; exact sh.1, fun j hj => by rw [← canon]; exact sh.2 _ hj⟩
    rw [canon]; change ways m X Y ≤ _
    by_cases sm : m ≤ 11
    · exact (smallMax sm sh' Hy Hx).trans (monotoneMax (by omega))
    · apply le_trans _ (monotoneMax hm)
      apply layers m (by omega) X Y Hy Hx
      by_contra! h
      have hpar := (bounds sh'.1).2.2
      have hp := full (n:=m-2) (by omega) X Y Hy Hx (by omega) (by omega) (by omega)
      have hz := sh'.2 (m-2) (by omega)
      omega

end KnightShell

theorem OMA.solution : type_of% @OMA.S_oeis_a242513.main :=
  KnightShell.finish KnightCount.layers
