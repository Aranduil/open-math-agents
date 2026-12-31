import OMAStatements.S_mo_364324

open Real

private abbrev V := ℕ × ℕ
private abbrev nearV (x y : ℝ) (N : ℕ) (p : V) :=
  N < x*p.1 ∧ |x*p.1-y*p.2| < 1/100
private abbrev neighbors (p q : V) := p.1*q.2=p.2*q.1+1

private lemma cop {p q : V} (h : neighbors p q) :
    p.1.gcd p.2=1 ∧ q.1.gcd q.2=1 := by
  have d (g : ℕ) (a : g ∣ p.1*q.2) (b : g ∣ p.2*q.1) : g=1 := by
    rw [h] at a
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right b).mp a)
  exact ⟨d _ (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _),
    d _ (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)⟩

private lemma independent (m : ℕ) (hm : 0 < m) (s t : ℤ) :
    (m:ℝ) ≠ s*√2+t*√3 := by
  intro h
  by_cases e : s=0
  · rw [e,Int.cast_zero,zero_mul,zero_add] at h
    have ht : (t:ℝ) ≠ 0 := by intro a;rw [a,zero_mul] at h;exact (by positivity : (0:ℝ) < m).ne' h
    have irr : Irrational (√3) := by simpa using Nat.prime_three.irrational_sqrt
    apply irr
    exact ⟨(m:ℚ)/t,by push_cast;rw [div_eq_iff ht,h,mul_comm]⟩
  apply irrational_sqrt_two
  refine ⟨((m:ℚ)^2+2*s^2-3*t^2)/(2*m*s),?_⟩
  push_cast
  rw [div_eq_iff (by exact_mod_cast (show (2:ℤ)*m*s ≠ 0 by positivity))]
  have w := congrArg (fun z : ℝ => z^2) (show (m:ℝ)-s*√2=t*√3 by linarith)
  linear_combination w - (s:ℝ)^2 * sq_sqrt (by norm_num : (0:ℝ) ≤ 2) +
    (t:ℝ)^2 * sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

-- If there are no more solutions above N, the floor of the larger
-- scaled coordinate approximates the first within (-0.45,0.01).
private lemma roundV (m N : ℕ) (x y : ℝ) (hx : x*√2=m) (hy : y*√3=m)
    (bound : ∀ n : ℕ,0 < n → Nat.gcd ⌊(n:ℝ)*√2⌋₊ ⌊(n:ℝ)*√3⌋₊=m → n ≤ N)
    (p : V) (h : nearV x y N p) (g : Nat.gcd p.1 p.2=1) :
    x*p.1-9/20 < (⌊max (x*p.1) (y*p.2)⌋₊:ℝ) ∧
    (⌊max (x*p.1) (y*p.2)⌋₊:ℝ) ≤ x*p.1+1/100 := by
  let z := max (x*p.1) (y*p.2)
  let n := ⌊z⌋₊+1
  have a : x*p.1 ≤ z := le_max_left _ _
  have b : y*p.2 ≤ z := le_max_right _ _
  obtain ⟨l,r⟩ := abs_lt.mp h.2
  have u := Nat.floor_le (show 0 ≤ z from (Nat.cast_nonneg N).trans (h.1.le.trans a))
  have v : z < (n:ℝ) := by simpa [n] using Nat.lt_floor_add_one z
  refine ⟨?_,u.trans (max_le (by linarith) (by linarith))⟩
  change x*p.1-9/20 < (⌊z⌋₊:ℝ)
  by_contra! bad
  have w : (n:ℝ) ≤ x*p.1+11/20 := by unfold n;push_cast;linarith
  have floor (i : ℕ) (t d : ℝ) (dt : d*t=m) (ht : 0 < t) (ut : t < 7/4)
      (lo : d*i ≤ z) (hi : (n:ℝ) ≤ d*i+14/25) : ⌊(n:ℝ)*t⌋₊=m*i := by
    rw [Nat.floor_eq_iff (by positivity),Nat.cast_mul,← dt]
    constructor <;> nlinarith [mul_lt_mul_of_pos_right (lo.trans_lt v) ht,
      mul_le_mul_of_nonneg_right hi ht.le]
  have fn := floor p.1 _ _ hx (by positivity)
    (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) a (by linarith)
  have gn := floor p.2 _ _ hy (by positivity)
    (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]) b (by linarith)
  have gt : N < n := by exact_mod_cast h.1.trans (a.trans_lt v)
  exact gt.not_ge (bound n (by omega) (by rw [fn,gn,Nat.gcd_mul_left,g,mul_one]))

-- The two columns (a,3b) and (2b,a) have determinant one and lie
-- on opposite sides of the target line. Their errors tend to zero.
private lemma seedV (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (e : 2*x^2=3*y^2) (N : ℕ) :
    ∃ p q : V,neighbors p q ∧ nearV x y N p ∧ nearV x y N q ∧
      y*p.2 ≤ x*p.1 ∧ x*q.1 ≤ y*q.2 := by
  have pell (k : ℕ) : ∃ a b : ℕ,k ≤ b ∧ a*a=6*b*b+1 := by
    induction k with
    | zero => exact ⟨1,0,by decide,by decide⟩
    | succ k ih =>
      obtain ⟨a,b,hb,h⟩ := ih
      exact ⟨5*a+12*b,2*a+5*b,by nlinarith,by nlinarith⟩
  let M := (N:ℝ)+100*(x^2+y^2)
  obtain ⟨k,hk⟩ := exists_nat_gt (M / min x y)
  obtain ⟨a,b,hb,h⟩ := pell k
  have ab : b ≤ a := by nlinarith
  have big : M < min x y*b := by
    rw [mul_comm,← div_lt_iff₀ (lt_min hx hy)]
    exact hk.trans_le (by exact_mod_cast hb)
  have bx := big.trans_le (mul_le_mul_of_nonneg_right (min_le_left x y) (by positivity))
  have ax := bx.trans_le (mul_le_mul_of_nonneg_left (show (b:ℝ) ≤ a by exact_mod_cast ab) hx.le)
  have ay := big.trans_le (mul_le_mul_of_nonneg_right (min_le_right x y) (by positivity)
    |>.trans (mul_le_mul_of_nonneg_left (show (b:ℝ) ≤ a by exact_mod_cast ab) hy.le))
  have small (u v t : ℝ) (ht : 0 < t) (hu : M < u) (hv : 0 ≤ v)
      (hb : 100*t^2 ≤ M) (w : u^2-v^2=t^2) : v ≤ u ∧ u-v < 1/100 := by
    have a : v ≤ u := by nlinarith
    refine ⟨a,?_⟩
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ u-v-1/100 by linarith) (show 0 ≤ u+v by linarith)]
  have r : (a:ℝ)*a=6*b*b+1 := by exact_mod_cast h
  have p := small (x*a) (y*(3*b)) x hx ax (by positivity)
    (by unfold M;nlinarith) (by linear_combination x^2*r+3*(b:ℝ)^2*e)
  have q := small (y*a) (x*(2*b)) y hy ay (by positivity)
    (by unfold M;nlinarith) (by linear_combination y^2*r-2*(b:ℝ)^2*e)
  refine ⟨(a,3*b),(2*b,a),by unfold neighbors;dsimp;nlinarith,?_⟩
  unfold nearV
  simp only [Nat.cast_mul,Nat.cast_ofNat,abs_lt]
  unfold M at bx ax
  refine ⟨⟨by nlinarith,by constructor <;> linarith [p.1,p.2]⟩,
    ⟨by nlinarith,by constructor <;> linarith [q.1,q.2]⟩,p.1,q.1⟩

-- The rounding errors are small enough to force additivity on
-- neighbouring pairs. Inserting their sum repeatedly therefore
-- gives one fixed integer linear form at arbitrarily large points.
private lemma propagate (x y : ℝ) (N : ℕ) (f : V → ℤ)
    (rule : ∀ p,nearV x y N p → p.1.gcd p.2=1 →
      x*p.1-9/20 < (f p:ℝ) ∧ (f p:ℝ) ≤ x*p.1+1/100)
    (p q : V) (d : neighbors p q) (hp : nearV x y N p) (hq : nearV x y N q)
    (l : y*p.2 ≤ x*p.1) (u : x*q.1 ≤ y*q.2) :
    ∃ s t : ℤ,∀ k : ℕ,∃ a : V,k ≤ a.1 ∧ nearV x y N a ∧ a.1.gcd a.2=1 ∧
      f a=s*a.1+t*a.2 := by
  let s := f p*q.2-f q*p.2
  let t := f q*p.1-f p*q.1
  let hit (a : V) := nearV x y N a ∧ f a=s*a.1+t*a.2
  have e : (p.1:ℤ)*q.2=p.2*q.1+1 := by exact_mod_cast d
  have p0 : hit p := ⟨hp,by unfold s t;linear_combination -f p*e⟩
  have q0 : hit q := ⟨hq,by unfold s t;linear_combination -f q*e⟩
  refine ⟨s,t,fun k => ?_⟩
  suffices ∃ a b : V,neighbors a b ∧ hit a ∧ hit b ∧ y*a.2 ≤ x*a.1 ∧
      x*b.1 ≤ y*b.2 ∧ k ≤ max a.1 b.1 by
    obtain ⟨a,b,h,ha,hb,_,_,hk⟩ := this
    rcases le_max_iff.mp hk with v|v
    · exact ⟨a,v,ha.1,(cop h).1,ha.2⟩
    exact ⟨b,v,hb.1,(cop h).2,hb.2⟩
  induction k with
  | zero => exact ⟨p,q,d,p0,q0,l,u,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨a,b,h,ha,hb,lo,hi,hk⟩ := ih
    have da : neighbors a (a+b) := by unfold neighbors at *;simp only [Prod.fst_add,Prod.snd_add];nlinarith
    have db : neighbors (a+b) b := by unfold neighbors at *;simp only [Prod.fst_add,Prod.snd_add];nlinarith
    obtain ⟨va,wa⟩ := ha.1
    obtain ⟨vb,wb⟩ := hb.1
    have c : nearV x y N (a+b) := by
      rw [abs_lt] at wa wb
      simp only [nearV,Prod.fst_add,Prod.snd_add,Nat.cast_add,abs_lt]
      constructor
      · linarith
      constructor <;> linarith
    have add : f (a+b)=f a+f b := by
      have i := rule a ha.1 (cop h).1
      have j := rule b hb.1 (cop h).2
      have v := rule _ c (cop da).2
      simp only [Prod.fst_add,Nat.cast_add] at v
      have m : ((f (a+b):ℝ)-f a-f b) < 1 := by linarith
      have n : ((f a:ℝ)+f b-f (a+b)) < 1 := by linarith
      norm_cast at m n
      omega
    have ab : hit (a+b) := ⟨c,by rw [add,ha.2,hb.2];simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add];ring⟩
    have pos (v : V) (hv : N < x*v.1) : 0 < v.1 := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hv
      exact (Nat.cast_nonneg N).not_gt hv
    have g : k+1 ≤ (a+b).1 := by rw [Prod.fst_add];have := pos a va;have := pos b vb;omega
    rcases le_total (y*(a+b).2) (x*(a+b).1) with w|w
    · exact ⟨a+b,b,db,ab,hb,w,hi,g.trans (le_max_left _ _)⟩
    exact ⟨a,a+b,da,ha,ab,lo,w,g.trans (le_max_right _ _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_364324.main := by
  intro m hm hf
  obtain ⟨N,hN⟩ := Set.Finite.bddAbove hf
  let x := (m:ℝ)/√2
  let y := (m:ℝ)/√3
  have hx : 0 < x := by unfold x;positivity
  have hy : 0 < y := by unfold y;positivity
  have a : x*√2=m := div_mul_cancel₀ _ (by positivity)
  have b : y*√3=m := div_mul_cancel₀ _ (by positivity)
  have e : 2*x^2=3*y^2 := by
    linear_combination (x*√2+y*√3)*(a-b) - x^2*sq_sqrt (by norm_num : (0:ℝ) ≤ 2) +
      y^2*sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  let f (p : V) : ℤ := ⌊max (x*p.1) (y*p.2)⌋₊
  have r (p : V) (h : nearV x y N p) (g : p.1.gcd p.2=1) :
      x*p.1-9/20 < (f p:ℝ) ∧ (f p:ℝ) ≤ x*p.1+1/100 := by
    simp only [f,Int.cast_natCast]
    exact roundV m N x y a b (fun n hn he => hN ⟨hn,he⟩) p h g
  obtain ⟨p,q,d,hp,hq,l,u⟩ := seedV x y hx hy e N
  obtain ⟨s,t,H⟩ := propagate x y N f r p q d hp hq l u
  let c := x*y-s*y-t*x
  have ne : c ≠ 0 := by
    intro hz
    apply independent m hm s t
    apply mul_left_cancel₀ (show (m:ℝ) ≠ 0 by positivity)
    have eq : x*y=s*y+t*x := by unfold c at hz;linarith
    calc
      (m:ℝ)*m=(x*√2)*(y*√3) := by rw [a,b]
      _ = x*y*√2*√3 := by ring
      _ = s*√2*(y*√3)+t*√3*(x*√2) := by rw [eq];ring
      _ = _ := by rw [a,b];ring
  obtain ⟨k,hk⟩ := exists_nat_gt ((y+|(t:ℝ)|)/|c|)
  obtain ⟨v,hv,h,g,w⟩ := H k
  have gt : y+|(t:ℝ)| < |c*v.1| := by
    rw [abs_mul,show |(v.1:ℝ)|=(v.1:ℝ) from abs_of_nonneg (Nat.cast_nonneg _),mul_comm,← div_lt_iff₀ (abs_pos.mpr ne)]
    exact hk.trans_le (by exact_mod_cast hv)
  have eq : c*v.1=y*(x*v.1-f v)+t*(y*v.2-x*v.1) := by
    rw [w]
    unfold c
    push_cast
    ring
  rw [eq] at gt
  have e₁ : |x*v.1-f v| ≤ 1 := by
    obtain ⟨i,j⟩ := r v h g
    rw [abs_le];constructor <;> linarith
  have e₂ : |y*v.2-x*v.1| ≤ 1 := by rw [abs_sub_comm];linarith [h.2]
  refine gt.not_ge ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos hy]
  simpa using add_le_add (mul_le_mul_of_nonneg_left e₁ hy.le) (mul_le_mul_of_nonneg_left e₂ (abs_nonneg (t:ℝ)))
