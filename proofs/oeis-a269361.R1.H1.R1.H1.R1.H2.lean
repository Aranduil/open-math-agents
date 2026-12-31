import OMAReductions.R_oeis_a269361_R1_H1_R1_H1_R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A269361
/-!
We prove connectivity for every odd integer congruent to 1 modulo 4.
The key is an exact quotient of two fibbinary numbers for (b+4)/b
when one of these two odd numbers is a multiple of 3 and b is large.
A finite permutation of signed carries permits a change of the carry by 1
in the interior. The proof does not assume the conjectured general
classification of fibbinary quotients.

Prior work by @IvanTrendafilov in PR 324556 uses the same carry
permutation for the ancestor descent problem. Here every step replaces
n by a third of n or one of its neighbors n ± 4. The theorem shortPath
quantifies the resulting distances, including explicit short paths for
all the starting values. No primality or exception assumption is used.
-/

namespace FourApart
open OMA.S_oeis_a269361

def code (b r : ℤ) : Prop :=
  ∃ x y : ℕ, IsFibbinary x ∧ IsFibbinary y ∧ b*y-(b+4)*x = r

def band (b r : ℤ) : Prop := -b < 3*r ∧ 3*r < b+4

def T (b r : ℤ) : ℤ :=
  if r % 2 = 0 then r/2 else if (r+b+4)%4 = 0 then (r+b+4)/4 else (r-b)/4

lemma branch (b r : ℤ) (odd : b%2 = 1) :
    2*T b r = r ∨ 4*T b r = r+b+4 ∨ 4*T b r = r-b := by
  unfold T
  split
  · left;omega
  · right;split
    · left;omega
    · right;omega

lemma inside (b r : ℤ) (odd : b%2 = 1) (h : band b r) : band b (T b r) := by
  unfold band at *
  rcases branch b r odd with e|e|e <;> omega

lemma unique (b : ℤ) (good : b%6 = 3 ∨ b%6 = 5) {x y : ℤ}
    (hx : band b x) (hy : band b y) (eq : T b x = T b y) : x=y := by
  have odd : b%2 = 1 := by omega
  unfold band at hx hy
  rcases branch b x odd with ex|ex|ex <;>
    rcases branch b y odd with ey|ey|ey <;> omega

lemma putOne {x : ℕ} (hx : IsFibbinary x) : IsFibbinary (4*x+1) := by
  have div : (4*x+1)/2 = 2*x := by omega
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_succ,div]
    simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ (4*x+1) (i+1),div]
    exact (FibGraph.fibDouble x).mpr hx i

lemma double {b r : ℤ} (h : code b r) : code b (2*r) := by
  obtain ⟨x,y,u,v,rfl⟩ := h
  refine ⟨2*x,2*y,(FibGraph.fibDouble x).mpr u,(FibGraph.fibDouble y).mpr v,?_⟩
  push_cast
  ring

lemma back {b r : ℤ} (odd : b%2 = 1) (h : code b (T b r)) : code b r := by
  rcases branch b r odd with e|e|e
  · simpa only [e] using double h
  · obtain ⟨x,y,u,v,h⟩ := h
    refine ⟨4*x+1,4*y,putOne u,(FibGraph.fibShift 2 y).mpr v,?_⟩
    push_cast
    linear_combination 4*h + e
  · obtain ⟨x,y,u,v,h⟩ := h
    refine ⟨4*x,4*y+1,(FibGraph.fibShift 2 x).mpr u,putOne v,?_⟩
    push_cast
    linear_combination 4*h + e

/-- Non-representable carries form a forward invariant subset. Since T is
injective on a finite band, that subset is also backward invariant. -/
lemma forward {b r : ℤ} (_large : 200 ≤ b) (good : b%6 = 3 ∨ b%6 = 5)
    (hr : band b r) (h : code b r) : code b (T b r) := by
  have odd : b%2 = 1 := by omega
  let s : Set ℤ := {i | band b i ∧ ¬ code b i}
  have fp : s.Finite := by
    apply (Set.finite_Icc (-b) (b+4)).subset
    rintro i ⟨hi,_⟩
    unfold band at hi
    exact ⟨by omega,by omega⟩
  have maps : Set.MapsTo (T b) s s := by
    rintro i ⟨hi,hh⟩
    exact ⟨inside b i odd hi,fun p => hh (back odd p)⟩
  have inj : Set.InjOn (T b) s := fun _ hi _ hj e => unique b good hi.1 hj.1 e
  have onto := ((fp.injOn_iff_bijOn_of_mapsTo maps).mp inj).2.2
  by_contra bad
  obtain ⟨j,hj,eq⟩ := onto (show T b r ∈ s from ⟨inside b r odd hr,bad⟩)
  have je := unique b good hj.1 hr eq
  exact hj.2 (je.symm ▸ h)

/-- Encode both low digits as 1 and then use reversibility of the
two ordinary halving steps. This subtracts one from the carry. -/
lemma decrement {b r : ℤ} (large : 200 ≤ b) (good : b%6 = 3 ∨ b%6 = 5)
    (hr : band b (4*r)) (h : code b (r+1)) : code b r := by
  have f : code b (4*r) := by
    obtain ⟨x,y,u,v,eq⟩ := h
    refine ⟨4*x+1,4*y+1,putOne u,putOne v,?_⟩
    push_cast
    linear_combination 4*eq
  have g := forward large good hr f
  have k := forward large good (inside _ _ (by omega) hr) g
  rwa [show T b (T b (4*r)) = r by
    rw [show T b (4*r)=2*r by unfold T;split <;> omega]
    unfold T;split <;> omega] at k

lemma descend {b x y : ℤ} (large : 200 ≤ b) (good : b%6 = 3 ∨ b%6 = 5)
    (lo : -b < 12*x) (hi : 12*y < b+4)
    (xy : x ≤ y) (h : code b y) : code b x := by
  obtain ⟨n,rfl⟩ := Int.le.dest xy
  clear xy
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast at *
    apply ih (by omega)
    apply decrement large good
    · unfold band;omega
    · rwa [show x+(n:ℤ)+1=x+(n+1:ℤ) by ring]

/-- From zero we first reach a small negative carry. Select the
residue of b modulo 16 so that two doublings and an isolated digit
lift this to a positive carry of size at most fifteen. -/
lemma one {b : ℤ} (large : 200 ≤ b) (good : b%6 = 3 ∨ b%6 = 5) :
    code b 1 := by
  have z : code b 0 := ⟨0,0,by intro i;simp,by intro i;simp,by simp⟩
  have neg := descend (x:= -(b/16)) large good (by omega) (by omega) (by omega) z
  have jump : code b (b%16) := by
    obtain ⟨x,y,u,v,eq⟩ := double (double neg)
    refine ⟨4*x,4*y+1,(FibGraph.fibShift 2 x).mpr u,putOne v,?_⟩
    push_cast
    have be : b%16 = b-16*(b/16) := by omega
    rw [be]
    linear_combination 4*eq
  exact descend large good (by omega) (by omega) (by omega) jump

theorem fourApart (n : ℕ) (large : 200 ≤ n) (good : n%6 = 3 ∨ n%6 = 5) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ IsFibbinary u ∧ IsFibbinary v ∧ (n+4)*u=n*v := by
  obtain ⟨x,y,hx,hy,eq⟩ := one (b:=n) (by omega) (by omega)
  refine ⟨4*x+1,4*y+1,by omega,by omega,putOne hx,putOne hy,?_⟩
  have e : ((n:ℤ)+4)*(4*x+1)=n*(4*(y:ℤ)+1) := by linear_combination -4*eq
  exact_mod_cast e

/-- There is a path of at most k edges from 1 to y. -/
def near : ℕ → ℕ → Prop
  | 0, y => y = 1
  | k+1, y => y = 1 ∨ ∃ x, near k x ∧ 0 < y ∧ IsFibbinary (x*y)

lemma grow {k y : ℕ} (h : near k y) : near (k+1) y := by
  induction k generalizing y with
  | zero => exact Or.inl h
  | succ k ih =>
    rcases h with h|⟨x,h,p,t⟩
    · exact Or.inl h
    · exact Or.inr ⟨x,ih h,p,t⟩

lemma extend {k l y : ℕ} (h : near k y) (le : k ≤ l) : near l y := by
  induction l,le using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact grow ih

lemma path {k y : ℕ} (h : near k y) :
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 y := by
  induction k generalizing y with
  | zero =>
    change y=1 at h
    rw [h]
  | succ k ih =>
    rcases h with rfl|⟨x,h,p,t⟩
    · exact .refl
    · exact (ih h).tail ⟨p,t⟩

lemma step {k x y : ℕ} (h : near k x) (p : 0 < y) (t : IsFibbinary (x*y)) :
    near (k+1) y := Or.inr ⟨x,h,p,t⟩

-- The next two lemmas are from the proof of the graph dilation principle.
-- Credit for separated and common_copies to @jiyongparkphysics, PR 182356.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a269361.R1.H1.R1.lean
lemma separated {lo hi s : ℕ} (hlo : IsFibbinary lo) (hhi : IsFibbinary hi)
    (hsize : lo < 2^s) : IsFibbinary (2^(s+1)*hi + lo) := by
  have hlt : lo < 2^(s+1) :=
    hsize.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro i
  simp only [Nat.testBit_two_pow_mul_add _ hlt]
  rcases lt_trichotomy i s with h | h | h
  · simpa only [if_pos (show i < s+1 by omega), if_pos (show i+1 < s+1 by omega)] using hlo i
  · subst i
    simp [Nat.testBit_lt_two_pow hsize]
  · simpa only [if_neg (show ¬ i < s+1 by omega), if_neg (show ¬ i+1 < s+1 by omega),
      show i+1-(s+1) = i-(s+1)+1 by omega] using hhi (i-(s+1))

/-- A multiple of each odd divisor repeats both given legal blocks without overlap. -/
lemma common_copies (x y d : ℕ) (hx : IsFibbinary x) (hy : IsFibbinary y) (hd : Odd d) :
    ∃ q : ℕ, 0 < q ∧ IsFibbinary ((d*q)*x) ∧ IsFibbinary ((d*q)*y) := by
  let s := max x y
  let r : ℕ → ℕ := Nat.rec 0 (fun _ a => 2^(s+1)*a+1)
  have zero : r 0 = 0 := rfl
  have step (n : ℕ) : r (n+1) = 2^(s+1)*r n+1 := rfl
  have add (i j : ℕ) : r (i+j) = r i + (2^(s+1))^i * r j := by
    induction i with
    | zero => simp [zero]
    | succ i ih => rw [Nat.succ_add, step, step, ih, pow_succ]; ring
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iio d).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => r k % d) (fun _ => Nat.mod_lt _ hd.pos)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  have same : r i ≡ r (i+(k+1)) [MOD d] := by simpa [Nat.ModEq, Nat.add_assoc] using he
  rw [add] at same
  have dv := same.dvd'
  simp only [Nat.add_sub_cancel_left] at dv
  obtain ⟨q, hq⟩ := ((hd.coprime_two_right.pow_right (s+1)).pow_right i).dvd_of_dvd_mul_left dv
  have hqpos : 0 < q := by
    have hr : 0 < r (k+1) := by rw [step]; omega
    rw [hq] at hr
    exact Nat.pos_of_mul_pos_left hr
  have copies (b : ℕ) (hf : IsFibbinary b) (hsize : b < 2^s) (n : ℕ) : IsFibbinary (r n*b) := by
    induction n with
    | zero => intro i; simp [zero]
    | succ n ih =>
      simpa only [step, add_mul, one_mul, mul_assoc] using separated hf ih hsize
  have bound := Nat.lt_pow_self (n := s) (by decide : 1 < 2)
  exact ⟨q, hqpos, hq ▸ copies x hx ((le_max_left _ _).trans_lt bound) (k+1),
    hq ▸ copies y hy ((le_max_right _ _).trans_lt bound) (k+1)⟩

/-- If X/Y is a quotient of fibbinary numbers, we can walk from
any odd multiple of X to the corresponding multiple of Y in two steps. -/
lemma transfer {x y d u v k : ℕ} (dx : near k (d*x))
    (odd : Odd x) (pos : 0 < y) (od : Odd d)
    (vp : 0 < v) (hu : IsFibbinary u) (hv : IsFibbinary v) (e : x*u=y*v) :
    near (k+2) (d*y) := by
  obtain ⟨q,hq,fu,fv⟩ := common_copies u v (d*x) hu hv (od.mul odd)
  have h1 : near (k+1) (q*v) := step dx (by positivity) (by rwa [← mul_assoc])
  apply step h1 (Nat.mul_pos od.pos pos)
  convert fu using 1
  calc
    q*v*(d*y) = d*q*(y*v) := by ring
    _ = d*q*(x*u) := by rw [e]
    _ = d*x*q*u := by ring

def norm (n : ℕ) : ℕ := if n%4=1 then n else 3*n

/-- Each base 16384 digit stores ((u-1)/4) + 128*((w-1)/4).
Check the three edges 1, u, w, norm n for consecutive odd n. -/
def certify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, n, c =>
    let u := 4*(c%128)+1
    let w := 4*((c/128)%128)+1
    let v := w*u
    let z := w*norm n
    decide (u &&& (2*u) = 0) && decide (v &&& (2*v) = 0) &&
      decide (z &&& (2*z) = 0) && certify j (n+2) (c/16384)

lemma certificates (j n c : ℕ) (h : certify j n c = true) (x : ℕ)
    (lo : n ≤ x) (hi : x < n+2*j) (oe : x%2 = n%2) (xp : 0 < x) :
    near 3 (norm x) := by
  induction j generalizing n c with
  | zero => omega
  | succ j ih =>
    by_cases eq : x=n
    · subst x
      simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
      let u := 4*(c%128)+1
      let w := 4*((c/128)%128)+1
      have u1 : near 1 u := step (by exact rfl : near 0 1) (by unfold u;omega)
        (by rw [one_mul];exact FibGraph.fibOfMask h.1.1.1)
      have w2 : near 2 w := step u1 (by unfold w;omega)
        (by rw [mul_comm];exact FibGraph.fibOfMask h.1.1.2)
      exact step w2 (by unfold norm;split <;> omega) (FibGraph.fibOfMask h.1.2)
    · simp only [certify, Bool.and_eq_true] at h
      have hc := h.2
      exact ih (n+2) (c/16384) hc (by omega) (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma small (x : ℕ) (od : Odd x) (lo : x ≤ 204) : near 3 (norm x) := by
  have o := Nat.odd_iff.mp od
  exact certificates 102 1
    986735150782175985254488541753885179993693399386337785886712520222244054044159716458546042310387132913602047436783054162996484072501814480952856916999457123838266217753383556963317160207739649527063601126583405566549188937160269578909539709001680402373096665514406613332123496505057270509102435401944671187003867621386931301128198775499814688353030752974363075485199440630364114844142119355590494226644285856244105576101600821248
    (by decide +kernel) x (by omega) (by omega) o (by omega)

lemma reduceByThree {n : ℕ} (od : Odd n) (large : 204 < n) :
    ∃ m : ℕ, Odd m ∧ 3*m ≤ n+4 ∧
      (3*m=n ∨ 3*m+4=n ∨ 3*m=n+4) := by
  have h := Nat.odd_iff.mp od
  rcases (show n%6 = 1 ∨ n%6 = 3 ∨ n%6 = 5 by omega) with r|r|r
  · exact ⟨(n-4)/3,Nat.odd_iff.mpr (by omega),by omega,by omega⟩
  · exact ⟨n/3,Nat.odd_iff.mpr (by omega),by omega,by omega⟩
  · exact ⟨(n+4)/3,Nat.odd_iff.mpr (by omega),by omega,by omega⟩

lemma link {n m : ℕ} (od : Odd n) (large : 204 < n)
    (e : 3*m = n ∨ 3*m+4 = n ∨ 3*m = n+4) :
    ∃ u v : ℕ, 0 < v ∧ IsFibbinary u ∧ IsFibbinary v ∧ (3*m)*u=n*v := by
  have h := Nat.odd_iff.mp od
  rcases e with e|e|e
  · exact ⟨1,1,by decide,FibGraph.fibOfMask (by decide),FibGraph.fibOfMask (by decide),
      by omega⟩
  · obtain ⟨u,v,up,_,hu,hv,t⟩ := fourApart (3*m) (by omega) (by omega)
    rw [e] at t
    exact ⟨v,u,up,hv,hu,t.symm⟩
  · obtain ⟨u,v,_,vp,hu,hv,t⟩ := fourApart n (by omega) (by omega)
    rw [← e] at t
    exact ⟨u,v,vp,hu,hv,t⟩

lemma nine {k m : ℕ} (om : Odd m) (h : near k m) : near (k+2) (3*(3*m)) := by
  have h' : near k (m*1) := by simpa using h
  have t := transfer (x:=1) (d:=m) (y:=9) (u:=9) (v:=1) h'
    (by decide) (by decide) om (by decide)
    (FibGraph.fibOfMask (by decide)) (FibGraph.fibOfMask (by decide)) (by decide)
  rwa [show 3*(3*m)=m*9 by omega]

/-- A logarithmic distance bound. The extra unit of budget for
residue three lets the cost alternate between two and four. -/
theorem shortPath (j n : ℕ) (od : Odd n) (sz : n ≤ 2+202*3^j) :
    near (3*j+3+(if n%4=1 then 0 else 1)) (norm n) := by
  induction j generalizing n with
  | zero =>
    apply extend (small n od (by norm_num at sz;omega))
    omega
  | succ j ih =>
    by_cases s : n ≤ 204
    · exact extend (small n od s) (by omega)
    have large := Nat.lt_of_not_ge s
    obtain ⟨m,om,ms,e⟩ := reduceByThree od large
    have mo := Nat.odd_iff.mp om
    have no := Nat.odd_iff.mp od
    rw [pow_succ] at sz
    have mid := ih m om (by omega)
    obtain ⟨u,v,vp,hu,hv,eq⟩ := link od large e
    have three : Odd 3 := by decide
    by_cases hn : n%4=1
    · have hm : m%4 ≠ 1 := by omega
      simp only [norm,if_neg hm] at mid
      simp only [norm,if_pos hn]
      have hs : near (3*j+3+1) (1*(3*m)) := by simpa using mid
      have t := transfer hs (three.mul om) od.pos (by decide : Odd 1) vp hu hv eq
      rw [one_mul] at t
      exact extend t (by omega)
    · have hm : m%4 = 1 := by omega
      simp only [norm,if_pos hm] at mid
      simp only [norm,if_neg hn]
      have t := transfer (nine om mid) (three.mul om) od.pos three vp hu hv eq
      exact extend t (by omega)

theorem connected (n : ℕ) (od : Odd n) :
    Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) 1 (norm n) :=
  path (shortPath n n od (by have := Nat.lt_pow_self (n:=n) (by decide : 1 < 3);omega))

end FourApart

theorem OMA.solution : OMA.R_oeis_a269361_R1_H1_R1_H1_R1.H2 := by
  intro n _ _ hr _
  simpa only [FourApart.norm,if_pos hr] using FourApart.connected n (Nat.odd_iff.mpr (by omega))
