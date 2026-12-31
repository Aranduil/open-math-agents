import OMAStatements.S_oeis_a351376

-- Reduction oeis-a351376.R1 of A351376: Least nonnegative integer m such that n = x^3 + y^3 - (z^5 + m^5) for some nonnegative integers x,y,z with z <= m.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
Sun's two cubes minus two fifth powers problem.

For every positive n, let c = gcd(n,6). SunLadder.rough proves that
for any r, M > 0, some H coprime to M makes the following true for all
positive multiples h of H. The number (ch)^15 n has r representations
using the same two fifth powers, with strictly ordered positive cube
pairs and distinct sums. SunLadder.patterns arranges these simultaneously
along a translate of any finite list of offsets, with prescribed targets
and multiplicities, even fixing the translation modulo M.

The symmetric rational starting point builds on @jh005479-sudo, LTS
PR 162433, with an extra fifth power chosen by congruences. To get
multiplicity without reintroducing excluded primes, we approach infinity
on the cubic simultaneously over the reals and finitely many local
fields. An elementary parity argument supplies the infinite orbit.

The two open arithmetic issues are descent at primes 2 and 3 already
dividing the input, and a uniform bound for one numerator in an
arithmetic progression. SunLadder.small_sum turns that bound into
integrality at the carefully chosen scales, using both cube variables.
-/

namespace SunLadder

/-- The sum and difference of cube roots obey s³+3sd² = 4C.
This homogeneous tangent identity keeps the level and doubles the
denominator up to an odd factor. -/
lemma tangent (a b l K : ℚ) (h : a^3 + 3*a*b^2 = K*l^3) :
    (8*a*b^3)^3 + 3*(8*a*b^3)*|3*a^4+6*a^2*b^2-b^4|^2 =
    K*(2*l*b*(3*a^2+b^2))^3 := by
  rw [sq_abs]
  linear_combination (8*b^3*(3*a^2+b^2)^3) * h

lemma levels (A L : ℤ) (K : ℚ) (ha : 0 < A) (he : Even A)
    (seed : (A : ℚ)^3 + 3*A = K * (L : ℚ)^3) (i : ℕ) :
    ∃ a b h : ℤ, 0 < a ∧ Even a ∧ 0 < b ∧ Odd b ∧ 0 < h ∧ Odd h ∧
    (a : ℚ)^3 + 3*a*b^2 = K * ((L : ℚ)*2^i*h)^3 := by
  induction i with
  | zero =>
    refine ⟨A,1,1,ha,he,by decide,by decide,by decide,by decide,?_⟩
    simpa using seed
  | succ i ih =>
    obtain ⟨a,b,h,pa,ea,pb,ob,ph,oh,q⟩ := ih
    have e3 : Even (3*a^4 + 6*a^2*b^2) :=
      ((ea.pow_of_ne_zero (by decide : 4 ≠ 0)).mul_left 3).add
        (((by decide : Even (6 : ℤ)).mul_right _).mul_right _)
    have od := e3.sub_odd (ob.pow (n:=4))
    have oa : Odd |3*a^4+6*a^2*b^2-b^4| := by
      rcases le_total 0 (3*a^4+6*a^2*b^2-b^4) with hp|hn
      · rwa [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn]
        exact od.neg
    refine ⟨8*a*b^3, |3*a^4+6*a^2*b^2-b^4|, h*b*(3*a^2+b^2), by positivity,
      (ea.mul_left _).mul_right _, abs_pos.mpr (by intro z; rw [z] at od; norm_num [Int.odd_iff] at od), oa, by positivity,
      (oh.mul ob).mul (((ea.pow_of_ne_zero (by decide : 2 ≠ 0)).mul_left _).add_odd ob.pow), ?_⟩
    push_cast
    convert tangent a b ((L:ℚ)*2^i*h) K q using 1
    ring

lemma different {i j : ℕ} (lt : i < j) {b h B H L : ℤ}
    (ph : 0 < h) (pH : 0 < H)
    (oh : Odd h) (oB : Odd B) (pL : 0 < L) :
    (b : ℚ) / ((L:ℚ)*2^i*h) ≠ (B:ℚ)/((L:ℚ)*2^j*H) := by
  intro e
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
  rw [hk, pow_add] at e
  have eq : (b:ℚ)*H*2^(k+1) = (B:ℚ)*h := by
    apply mul_left_cancel₀ (by positivity : (L:ℚ)*2^i ≠ 0)
    have z := (div_eq_div_iff (by positivity) (by positivity)).mp e
    linear_combination z
  have eq' : b*H*2^(k+1)=B*h := by exact_mod_cast eq
  have h1 : Even (B*h) := eq' ▸ ((even_two (α:=ℤ)).pow_of_ne_zero (Nat.succ_ne_zero k)).mul_left _
  have h2 := oB.mul oh
  rw [Int.even_iff] at h1
  rw [Int.odd_iff] at h2
  omega

lemma distinct_sums (A L : ℤ) (K : ℚ) (ha : 0 < A) (he : Even A) (hl : 0 < L)
    (seed : (A : ℚ)^3 + 3*A = K * (L : ℚ)^3) :
    ∃ s d : ℕ → ℚ, Function.Injective s ∧ ∀ i, 0 < s i ∧ 0 < d i ∧
      (s i)^3 + 3*s i*(d i)^2 = K := by
  choose a b h good using levels A L K ha he seed
  let l (i : ℕ) : ℚ := L * 2^i * h i
  have pl (i : ℕ) : 0 < l i := by
    have hp := (good i).2.2.2.2.1
    dsimp [l]
    positivity
  let s (i : ℕ) : ℚ := a i / l i
  let d (i : ℕ) : ℚ := b i / l i
  have gd (i : ℕ) : 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K := by
    obtain ⟨pa,_,pb,_,_,_,q⟩ := good i
    have hp := pl i
    dsimp [s,d]
    refine ⟨by positivity,by positivity,?_⟩
    change _ = K * (l i)^3 at q
    field_simp
    linear_combination q
  have dis (i j : ℕ) (hij : i < j) : d i ≠ d j := by
    obtain ⟨_,_,_,_,ph,oh,_⟩ := good i
    obtain ⟨_,_,_,oB,pH,_,_⟩ := good j
    exact different hij ph pH oh oB hl
  refine ⟨s,d,?_,gd⟩
  intro i j eq
  obtain ⟨pi,qi,hi⟩ := gd i
  obtain ⟨_,qj,hj⟩ := gd j
  rw [← eq] at hj
  have hs : d i ^ 2 = d j ^ 2 := by
    apply mul_left_cancel₀ (by positivity : 3*s i ≠ 0)
    linear_combination hi - hj
  have de : d i = d j := by nlinarith
  exact le_antisymm (le_of_not_gt fun h => dis _ _ h de.symm)
    (le_of_not_gt fun h => dis _ _ h de)
end SunLadder

namespace SunLadder

/-- Join (s,d) to (t,−f), then reflect the third intersection.
The new sum is below s−t and the new difference exceeds d. -/
lemma chord {K s d t f : ℚ} (pos : 0 < K) (pt : 0 < t) (le : t < s)
    (pd : 0 ≤ d) (pf : 0 < f)
    (one : s^3+3*s*d^2=K) (two : t^3+3*t*f^2=K) :
    ∃ S D : ℚ, 0 < S ∧ S < s-t ∧ d < D ∧ S^3+3*S*D^2=K ∧
      t*(d+f) ≤ (D-d)*(s-t) ∧
      (D-d)*(s-t) ≤ t*(d+f)+2*((s-t)/(d+f))*s*(s-t) := by
  let c := (s-t)/(d+f)
  have dp : 0 < d+f := by positivity
  have st : 0 < s-t := by linarith
  have cp : 0 < c := div_pos st dp
  have ce : c*(d+f)=s-t := div_mul_cancel₀ _ dp.ne'
  let m := s-c*d
  have me : m-c*f=t := by dsimp [m]; linarith
  have mp : 0 < m := by nlinarith
  let D := d + t/c + 2*c*m/(c^2+3)
  let S := m-c*D
  have dg : d < D := by dsimp [D]; exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (by positivity)) (by positivity)
  have ds : c*(D-d)=t+2*c^2*m/(c^2+3) := by
    dsimp [D]
    field_simp
    ring
  have sl : S < s-t := by
    have : 0 < 2*c^2*m/(c^2+3) := by positivity
    dsimp [S]
    have mm : m=s-c*d := rfl
    nlinarith [mul_nonneg cp.le pd]
  let A := c*(c^2+3)
  let B := 3*m*(c^2+1)
  let C := 3*c*m^2
  have sum : A*(D+f-d)=B := by
    dsimp [A,B,D]
    rw [← me]
    field_simp
    ring
  have R : A*(d^2-d*f+f^2) + B*(d-f) + C = 0 := by
    apply mul_left_cancel₀ dp.ne'
    rw [mul_zero]
    have E : (m+c*d)^3+3*(m+c*d)*d^2=K := by
      rwa [show m+c*d=s by dsimp [m]; ring]
    rw [← me] at two
    dsimp [A,B,C]
    linear_combination E - two
  have R' : A*(d^2-d*D+D^2) + B*(d-D) + C = 0 := by
    linear_combination R + (D-f)*sum
  have eq : S^3+3*S*D^2=K := by
    have E : (m+c*d)^3+3*(m+c*d)*d^2=K := by
      rwa [show m+c*d=s by dsimp [m]; ring]
    dsimp [A,B,C] at R'
    dsimp [S]
    linear_combination E - (d+D)*R'
  have sp : 0 < S := by
    by_contra! n
    nlinarith [mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg S),
      mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg D)]
  refine ⟨S,D,sp,sl,dg,eq,?_,?_⟩
  · have hx : t ≤ c*(D-d) := by rw [ds]; exact le_add_of_nonneg_right (by positivity)
    rw [← ce]
    nlinarith only [mul_le_mul_of_nonneg_right hx dp.le]
  have sm : m ≤ s := sub_le_self _ (mul_nonneg cp.le pd)
  have h : 2*c^2*m/(c^2+3) ≤ 2*c^2*s := by
    apply (div_le_iff₀ (by positivity : 0 < c^2+3)).mpr
    apply le_trans (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 2*c^2))
    exact le_mul_of_one_le_right (by have : 0 < s := pt.trans le; positivity)
      (by nlinarith [sq_nonneg c])
  change _ ≤ _ + 2*c*s*(s-t)
  rw [← ce]
  nlinarith only [mul_le_mul_of_nonneg_right (ds.le.trans (add_le_add le_rfl h)) dp.le]
end SunLadder

namespace SunLadder
open Finset

lemma bounded_s {K s d : ℚ} (hk : 0 < K) (ps : 0 < s) (e : s^3 + 3*s*d^2=K) :
    s < K+1 := by
  have h : s^3 ≤ K := by nlinarith [mul_nonneg ps.le (sq_nonneg d)]
  by_contra! n
  have a1 : 1 ≤ s := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ a1 (n:=2)) ps.le]

lemma close_smaller {K : ℚ} (hk : 0 < K) (s d : ℕ → ℚ) (inj : Function.Injective s)
    (good : ∀ i, 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K)
    (q : ℚ) (pq : 0 < q) :
    ∃ t f : ℚ, 0 < t ∧ t < q ∧ 0 < f ∧ t^3+3*t*f^2=K := by
  let N := ⌊(K+1)/q⌋₊
  let ix (i : ℕ) := ⌊s i / q⌋₊
  have ips (i : ℕ) : 0 < s i := (good i).1
  have lim (i : ℕ) : ix i ≤ N := by
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (bounded_s hk (ips i) (good i).2.2).le pq.le
  have mp : Set.MapsTo ix (range (N+2)) (range (N+1)) := by
    intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (lim i))
  obtain ⟨i,_,j,_,ij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp) mp
  have get (i j : ℕ) (eq : ix i = ix j) (lt : s j < s i) :
      ∃ t f : ℚ, 0 < t ∧ t < q ∧ 0 < f ∧ t^3+3*t*f^2=K := by
    have hl : (ix j:ℚ) ≤ s j/q := Nat.floor_le (div_pos (ips j) pq).le
    have hu : s i/q < (ix i:ℚ) + 1 := Nat.lt_floor_add_one _
    rw [eq] at hu
    have r := (div_lt_iff₀ pq).mp hu
    have t := (le_div_iff₀ pq).mp hl
    obtain ⟨S,D,ps,sl,dg,E,_⟩ := chord hk (ips j) lt (good i).2.1.le (good j).2.1
      (good i).2.2 (good j).2.2
    exact ⟨S,D,ps,by linarith,(good i).2.1.trans dg,E⟩
  rcases lt_or_gt_of_ne (inj.ne ij) with v|v
  · exact get j i eq.symm v
  · exact get i j eq v

lemma enormous {K : ℚ} (hk : 0 < K) (s d : ℕ → ℚ) (inj : Function.Injective s)
    (good : ∀ i, 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K)
    {q R : ℚ} (pq : 0 < q) (pr : 0 < R) :
    ∃ t f : ℚ, 0 < t ∧ t < q ∧ R < f ∧ t^3+3*t*f^2=K := by
  let B := (K+1)^2+3*R^2
  have pb : 0 < B := by dsimp [B]; positivity
  obtain ⟨t,f,pt,lt,pf,e⟩ := close_smaller hk s d inj good
    (min q (K/B)) (lt_min pq (div_pos hk pb))
  obtain ⟨l,r⟩ := lt_min_iff.mp lt
  refine ⟨t,f,pt,l,?_,e⟩
  by_contra! n
  have su := bounded_s hk pt e
  have b : t^2+3*f^2 ≤ B := by dsimp [B]; nlinarith
  have ht := (lt_div_iff₀ pb).mp r
  nlinarith [mul_le_mul_of_nonneg_left b pt.le]
end SunLadder

open Filter Topology
namespace SunLadder

lemma clear_line {K x y t : ℚ} (nt : t ≠ 0) (h : x^3+3*x*t^2=K*y^3) :
    (x/t)^3+3*(x/t)=K*(y/t)^3 := by
  field_simp
  linear_combination h

/-- Work in coordinates a=s/d and b=1/d. The point (0,0) is the
direction at infinity. A tangent sends both a→0 and a→∞ to a→0. -/
lemma project_tangent {K a b : ℚ} (ha : a ≠ 0)
    (h : a^3+3*a=K*b^3) (hne : 3*a^4+6*a^2-1 ≠ 0) :
    let F := 3*a^4+6*a^2-1
    let A := 8*a/F
    let B := 2*b*(3*a^2+1)/F
    A ≠ 0 ∧ A^3+3*A=K*B^3 := by
  dsimp
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) ha) hne,?_⟩
  apply clear_line hne
  linear_combination 8*(3*a^2+1)^3*h

lemma project_chord {K a b x y : ℚ} (hk : K ≠ 0)
    (h : a^3+3*a=K*b^3) (g : x^3+3*x=K*y^3)
    (nx : x ≠ 0) (sep : a^2 ≠ x^2) :
    let u := a^2*x+x-2*a-K*b^2*y
    let v := x^2*a+a-2*x-K*y^2*b
    let A := (v*a-u*x)/(u+v)
    let B := (v*b-u*y)/(u+v)
    u+v ≠ 0 → A ≠ 0 ∧ A^3+3*A=K*B^3 := by
  intro u v A B hn
  have he : A^3+3*A=K*B^3 := by
    dsimp [A,B]
    field_simp
    have hU : a^2*x+x-2*a-K*b^2*y=u := rfl
    have hV : x^2*a+a-2*x-K*y^2*b=v := rfl
    linear_combination v^3*h - u^3*g - 3*v^2*u*hU + 3*u^2*v*hV
  refine ⟨?_,he⟩
  intro ze
  have bz : B=0 := by
    rw [ze] at he
    simpa [hk] using he.symm
  have ax := (div_eq_zero_iff.mp ze).resolve_right hn
  have byy := (div_eq_zero_iff.mp bz).resolve_right hn
  have vn : v ≠ 0 := by
    intro vz
    have uz : u=0 := by simpa [vz,nx] using ax
    exact hn (by rw [vz,uz,zero_add])
  have det : a*y=x*b := by
    apply mul_left_cancel₀ vn
    linear_combination y*ax - x*byy
  apply sep
  apply mul_left_cancel₀ (by positivity : 3*x ≠ 0)
  have nza : a ≠ 0 := by
    intro az
    have hz : b=0 := by rw [az] at h;simpa [hk] using h.symm
    simp [u,v,az,hz] at ax
    exact nx (by nlinarith)
  apply mul_left_cancel₀ nza
  have cub := congrArg (fun z : ℚ => z^3) det
  linear_combination a^3*g - x^3*h + K*cub
end SunLadder

open Filter Topology
namespace SunLadder

variable {F : Type} [NormedField F] [CharZero F]
  {ι : Type} {l : Filter ι} {x y : ι → ℚ}

lemma second_zero {K : ℚ} (hk : K ≠ 0)
    (eqn : ∀ i, (x i)^3+3*x i=K*(y i)^3)
    (hx : Tendsto (fun i => (x i : F)) l (𝓝 0)) :
    Tendsto (fun i => (y i : F)) l (𝓝 0) := by
  have kn : (K:F) ≠ 0 := by exact_mod_cast hk
  have t : Tendsto (fun i => (y i:F)^3) l (𝓝 0) := by
    have E : (fun i => (y i:F)^3) =
        fun i => ((x i:F)^3+3*(x i:F))/(K:F) := by
      funext i
      rw [eq_div_iff kn,mul_comm]
      exact_mod_cast (eqn i).symm
    rw [E]
    simpa using ((hx.pow 3).add (hx.const_mul 3)).div_const (K:F)
  rw [tendsto_zero_iff_norm_tendsto_zero] at t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [t.eventually_lt_const (by positivity : 0 < ε^3)] with i hi
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 3 he.le (by rwa [← norm_pow])

lemma tangent_zero (hx : Tendsto (fun i => (x i : F)) l (𝓝 0)) :
    Tendsto (fun i => ((8*x i/(3*(x i)^4+6*(x i)^2-1):ℚ):F)) l (𝓝 0) := by
  push_cast
  have hd := (((hx.pow 4).const_mul 3).add ((hx.pow 2).const_mul 6)).sub_const 1
  simpa using! (hx.const_mul 8).div hd (by norm_num)

lemma tangent_large (nz : ∀ i, x i ≠ 0)
    (hx : Tendsto (fun i => ‖(x i : F)‖) l atTop) :
    Tendsto (fun i => ((8*x i/(3*(x i)^4+6*(x i)^2-1):ℚ):F)) l (𝓝 0) := by
  have h : Tendsto (fun i => (x i : F)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def] using! hx.inv_tendsto_atTop
  have same : (fun i => ((8*x i/(3*(x i)^4+6*(x i)^2-1):ℚ):F)) =
      fun i => (8*((x i:F)⁻¹)^3)/(3+6*((x i:F)⁻¹)^2-((x i:F)⁻¹)^4) := by
    funext i
    push_cast
    have hi : (x i:F) ≠ 0 := by exact_mod_cast nz i
    rw [show 3+6*((x i:F)⁻¹)^2-((x i:F)⁻¹)^4 =
          (3*(x i:F)^4+6*(x i:F)^2-1)/(x i:F)^4 by field_simp]
    rw [div_div_eq_mul_div]
    congr 1
    field_simp
  rw [same]
  have hd := (((h.pow 2).const_mul 6).const_add 3).sub (h.pow 4)
  simpa using! ((h.pow 3).const_mul 8).div hd (by norm_num)

end SunLadder

open Filter Topology
namespace SunLadder
variable {F : Type} [NormedField F] [CharZero F]

lemma pairs_close {K : ℚ} (hk : K ≠ 0) (x y : ℕ → ℚ) (nx : ∀ i, x i ≠ 0)
    (eqn : ∀ i, (x i)^3+3*x i=K*(y i)^3) {a b : F}
    (hx : Tendsto (fun i => (x i : F)) atTop (𝓝 a))
    (hy : Tendsto (fun i => (y i : F)) atTop (𝓝 b))
    {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop,
      let u := x i ^ 2*x j+x j-2*x i-K*y i ^ 2*y j
      let v := x j ^ 2*x i+x i-2*x j-K*y j ^ 2*y i
      u+v ≠ 0 ∧ ‖(((v*x i-u*x j)/(u+v):ℚ):F)‖ < δ := by
  let U (z w : F × F) := z.1^2*w.1+w.1-2*z.1-(K:F)*z.2^2*w.2
  let H (z w : F × F) := (U w z*z.1-U z w*w.1)/(U z w+U w z)
  let z (i : ℕ) : F × F := (x i,y i)
  let L : F × F := (a,b)
  have hz : Tendsto z atTop (𝓝 L) := hx.prodMk_nhds hy
  have hu : Continuous (fun p : (F × F) × (F × F) => U p.1 p.2) := by
    unfold U
    fun_prop
  have hv : Continuous (fun p : (F × F) × (F × F) => U p.2 p.1) := by
    unfold U
    fun_prop
  have ctl (p : (F × F) × (F × F)) (hn : U p.1 p.2 + U p.2 p.1 ≠ 0)
      (sm : ‖H p.1 p.2‖ < δ) :
      ∀ᶠ q in 𝓝 p, U q.1 q.2 + U q.2 q.1 ≠ 0 ∧ ‖H q.1 q.2‖ < δ := by
    have hh : ContinuousAt (fun q : (F × F) × (F × F) => H q.1 q.2) p :=
      ((hv.continuousAt.mul (continuous_fst.fst.continuousAt)).sub
        (hu.continuousAt.mul (continuous_snd.fst.continuousAt))).div
          (hu.continuousAt.add hv.continuousAt) hn
    exact ((hu.add hv).continuousAt.tendsto.eventually_ne hn).and
      (hh.norm.tendsto.eventually_lt_const sm)
  have hk' : (K:F) ≠ 0 := by exact_mod_cast hk
  have he : a^3+3*a=(K:F)*b^3 := by
    have lim := (hy.pow 3).const_mul (K:F)
    have lim' := (hx.pow 3).add (hx.const_mul 3)
    apply tendsto_nhds_unique lim'
    apply lim.congr
    intro i
    exact_mod_cast (eqn i).symm
  have outer : ∀ᶠ i in atTop, U (z i) L + U L (z i) ≠ 0 ∧ ‖H (z i) L‖ < δ := by
    by_cases ha : a=0
    · have hb : b=0 := by rw [ha] at he;simpa [hk'] using he.symm
      have ht := hx.norm
      rw [ha,norm_zero] at ht
      filter_upwards [ht.eventually_lt_const pd] with i hi
      have nz : (x i:F) ≠ 0 := by exact_mod_cast nx i
      have h0 : U (z i) L = -2*(x i:F) := by simp [U,z,L,ha,hb]
      have h1 : U L (z i) = (x i:F) := by simp [U,z,L,ha,hb]
      have h2 : U (z i) L + U L (z i) = -(x i:F) := by rw [h0,h1];ring
      have h3 : H (z i) L = -(x i:F) := by
        dsimp only [H]; rw [h2,h1]
        simp [L,ha,z]
        field_simp
      rw [h2,h3,norm_neg]
      exact ⟨neg_ne_zero.mpr nz,hi⟩
    · have h0 : U L L = -4*a := by dsimp [U,L];linear_combination he
      have sn : U L L + U L L ≠ 0 := by
        rw [h0,show -4*a + -4*a = -8*a by ring]
        exact mul_ne_zero (by norm_num) ha
      have sm : ‖H L L‖ < δ := by simpa [H] using pd
      exact (hz.prodMk_nhds tendsto_const_nhds).eventually (ctl (L,L) sn sm)
  filter_upwards [outer] with i hi
  filter_upwards [(tendsto_const_nhds.prodMk_nhds hz).eventually (ctl (z i,L) hi.1 hi.2)] with j hj
  have hn := hj.1
  have sm := hj.2
  dsimp [H,U,z] at hn sm
  dsimp
  refine ⟨?_,?_⟩
  · exact_mod_cast hn
  · push_cast; exact sm
end SunLadder

open Filter Topology
namespace SunLadder
variable {F : Type} [NormedField F] [CharZero F] [ProperSpace F]

lemma subseq_pair {K : ℚ} (hk : K ≠ 0) (x y : ℕ → ℚ)
    (eqn : ∀ i, (x i)^3+3*x i=K*(y i)^3) :
    Tendsto (fun i => ‖(x i:F)‖) atTop atTop ∨
    ∃ (φ : ℕ → ℕ) (a b : F), StrictMono φ ∧
      Tendsto (fun i => (x (φ i):F)) atTop (𝓝 a) ∧
      Tendsto (fun i => (y (φ i):F)) atTop (𝓝 b) := by
  by_cases hu : Tendsto (fun i => ‖(x i:F)‖) atTop atTop
  · exact Or.inl hu
  right
  rw [tendsto_atTop] at hu
  push Not at hu
  obtain ⟨B,hB⟩ := hu
  have fr : ∃ᶠ i in atTop, ‖(x i:F)‖ < B := by
    exact hB
  obtain ⟨ψ,sp,hs⟩ := extraction_of_frequently_atTop fr
  obtain ⟨a,_,θ,st,lim⟩ := (isCompact_closedBall (0:F) B).tendsto_subseq
    (x:=fun i => (x (ψ i):F)) (fun i => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (hs i).le)
  let χ := ψ ∘ θ
  have hx : Tendsto (fun i => (x (χ i):F)) atTop (𝓝 a) := lim
  have kn : (K:F) ≠ 0 := by exact_mod_cast hk
  have pp : Tendsto (fun i => (y (χ i):F)^3) atTop (𝓝 ((a^3+3*a)/(K:F))) := by
    apply (((hx.pow 3).add (hx.const_mul 3)).div_const (K:F)).congr
    intro i
    rw [div_eq_iff kn, mul_comm _ (K:F)]
    exact_mod_cast eqn (χ i)
  obtain ⟨R,mx⟩ := pp.norm.bddAbove_range
  have rb (i : ℕ) : ‖(y (χ i):F)‖ ≤ R+1 := by
    have g : ‖(y (χ i):F)^3‖ ≤ R := mx (Set.mem_range_self i)
    rw [norm_pow] at g
    have p := norm_nonneg (y (χ i):F)
    by_cases lb : 1 ≤ ‖(y (χ i):F)‖
    · nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ lb (n:=2)) p]
    · linarith [show 0 ≤ ‖(y (χ i):F)‖^3 by positivity]
  obtain ⟨b,_,γ,sg,hy⟩ := (isCompact_closedBall (0:F) (R+1)).tendsto_subseq
    (x:=fun i => (y (χ i):F)) (fun i => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact rb i)
  exact ⟨χ ∘ γ,a,b,(sp.comp st).comp sg,hx.comp sg.tendsto_atTop,hy⟩
end SunLadder

open Filter Topology
namespace SunLadder
variable {ι : Type} (F : ι → Type) [∀ i, NormedField (F i)]
  [∀ i, CharZero (F i)] [∀ i, ProperSpace (F i)]

/-- Extend any previous set of places by one. Real convergence rules
out a repeated point or an exactly reflected pair. -/
lemma add_place (S : Finset ι) (p : ι) {K : ℚ} (hk : K ≠ 0)
    (x y : ℕ → ℚ) (nx : ∀ i, x i ≠ 0)
    (eqn : ∀ i, (x i)^3+3*x i=K*(y i)^3)
    (xr : Tendsto (fun i => (x i:ℝ)) atTop (𝓝 0))
    (xs : ∀ j ∈ S, Tendsto (fun i => (x i:F j)) atTop (𝓝 0))
    {δ : ℝ} (pd : 0 < δ) :
    ∃ a b : ℚ, a ≠ 0 ∧ a^3+3*a=K*b^3 ∧ ‖(a:ℝ)‖ < δ ∧
      ‖(a:F p)‖ < δ ∧ ∀ j ∈ S, ‖(a:F j)‖ < δ := by
  classical
  rcases subseq_pair (F:=F p) hk x y eqn with hu|⟨φ,a,b,mono,ax,by'⟩
  · let t (i : ℕ) := 3*(x i)^4+6*(x i)^2-1
    let z (i : ℕ) := 8*x i/t i
    have nz : ∀ᶠ i in atTop, t i ≠ 0 := by
      have lim : Tendsto (fun i => (t i:ℝ)) atTop (𝓝 (-1)) := by
        dsimp [t]
        push_cast
        simpa using (((xr.pow 4).const_mul 3).add ((xr.pow 2).const_mul 6)).sub_const 1
      filter_upwards [lim.eventually_ne (by norm_num : (-1:ℝ) ≠ 0)] with i h
      exact_mod_cast h
    have r : ∀ᶠ i in atTop, ‖(z i:ℝ)‖ < δ :=
      (tangent_zero xr).norm.eventually_lt_const (by simpa using pd)
    have u : ∀ᶠ i in atTop, ‖(z i:F p)‖ < δ :=
      (tangent_large nx hu).norm.eventually_lt_const (by simpa using pd)
    have all : ∀ᶠ i in atTop, ∀ j ∈ S, ‖(z i:F j)‖ < δ := by
      apply (eventually_all_finite S.finite_toSet).mpr
      intro j hj
      exact (tangent_zero (xs j hj)).norm.eventually_lt_const (by simpa using pd)
    obtain ⟨i,h1,h2,h3,h4⟩ := (nz.and (r.and (u.and all))).exists
    have g := project_tangent (nx i) (eqn i) h1
    exact ⟨z i,2*y i*(3*(x i)^2+1)/t i,g.1,g.2,h2,h3,h4⟩
  · let X := x ∘ φ
    let Y := y ∘ φ
    have nz (i : ℕ) : X i ≠ 0 := nx _
    have gh (i : ℕ) : (X i)^3+3*X i=K*(Y i)^3 := eqn _
    have cr : Tendsto (fun i => (X i:ℝ)) atTop (𝓝 0) := xr.comp mono.tendsto_atTop
    let f := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
    let W (i j : ℕ) := X i ^ 2*X j+X j-2*X i-K*Y i ^ 2*Y j
    let A (q : ℕ × ℕ) :=
      (W q.2 q.1*X q.1-W q.1 q.2*X q.2)/(W q.1 q.2+W q.2 q.1)
    have r : ∀ᶠ q in f, W q.1 q.2+W q.2 q.1 ≠ 0 ∧ ‖(A q:ℝ)‖ < δ :=
      eventually_curry_iff.mpr (pairs_close hk X Y nz gh cr (second_zero hk gh cr) pd)
    have u : ∀ᶠ q in f, ‖(A q:F p)‖ < δ := by
      apply eventually_curry_iff.mpr
      filter_upwards [pairs_close hk X Y nz gh ax by' pd] with i h
      filter_upwards [h] with j hj
      exact hj.2
    have all : ∀ᶠ q in f, ∀ j ∈ S, ‖(A q:F j)‖ < δ := by
      apply (eventually_all_finite S.finite_toSet).mpr
      intro j hj
      have lim : Tendsto (fun i => (X i:F j)) atTop (𝓝 0) :=
        (xs j hj).comp mono.tendsto_atTop
      apply eventually_curry_iff.mpr
      filter_upwards [pairs_close hk X Y nz gh lim (second_zero hk gh lim) pd] with i h
      filter_upwards [h] with l hl
      exact hl.2
    have dif : ∀ᶠ q in f, (X q.1)^2 ≠ (X q.2)^2 := by
      apply eventually_curry_iff.mpr
      filter_upwards with i
      have ni : (X i:ℝ) ≠ 0 := by exact_mod_cast nz i
      filter_upwards [(cr.pow 2).eventually_ne (by rw [zero_pow (by decide : 2 ≠ 0)];exact (pow_ne_zero 2 ni).symm : (0:ℝ)^2 ≠ (X i:ℝ)^2)] with j h
      exact_mod_cast Ne.symm h
    obtain ⟨i,h⟩ := (eventually_curry_iff.mp (dif.and (r.and (u.and all)))).exists
    obtain ⟨j,ne,⟨h1,h2⟩,h3,h4⟩ := h.exists
    have gg := project_chord hk (gh i) (gh j) (nz j) ne h1
    exact ⟨A (i,j),(W j i*Y i-W i j*Y j)/(W i j+W j i),gg.1,gg.2,h2,h3,h4⟩
end SunLadder

open Filter Topology
namespace SunLadder

lemma smaller_norms {F : Type} [NormedField F] {x : ℕ → F}
    (h : ∀ i, ‖x i‖ < 1/((i:ℝ)+1)) : Tendsto x atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have a : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply squeeze_zero (fun i => norm_nonneg _) (fun i => (h i).le)
  simp only [one_div]
  exact a.inv_tendsto_atTop

/-- Normalize a supply of distinct rational sums to points tending to
(0,0) at the real place. -/
lemma real_small {K : ℚ} (hk : 0 < K) (s d : ℕ → ℚ) (inj : Function.Injective s)
    (good : ∀ i, 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K) :
    ∃ x y : ℕ → ℚ, (∀ i, x i ≠ 0) ∧ (∀ i, (x i)^3+3*x i=K*(y i)^3) ∧
      Tendsto (fun i => (x i:ℝ)) atTop (𝓝 0) := by
  choose t f ok using fun i : ℕ => enormous hk s d inj good
    (by norm_num : (0:ℚ)<1) (by positivity : 0 < (i:ℚ)+1)
  refine ⟨fun i => t i / f i,fun i => 1/f i,?_,?_,?_⟩
  · intro i
    obtain ⟨pt,_,pf,_⟩ := ok i
    exact (div_pos pt (by linarith : 0 < f i)).ne'
  · intro i
    obtain ⟨pt,_,pf,h⟩ := ok i
    apply clear_line (ne_of_gt (by linarith : 0 < f i))
    simpa using h
  · apply smaller_norms
    intro i
    obtain ⟨pt,tl,fl,_⟩ := ok i
    have pf : 0 < f i := by linarith
    rw [Real.norm_eq_abs,abs_of_pos (by exact_mod_cast div_pos pt pf)]
    have h : t i / f i < 1 / ((i:ℚ)+1) := by gcongr
    dsimp only
    have hh : ((t i / f i : ℚ):ℝ) < ((1/((i:ℚ)+1):ℚ):ℝ) := Rat.cast_lt.mpr h
    simpa using hh

/-- Approach the direction at infinity simultaneously over the reals and
over a finite list of proper normed fields. -/
theorem finite_places {ι : Type} (F : ι → Type) [∀ i, NormedField (F i)]
    [∀ i, CharZero (F i)] [∀ i, ProperSpace (F i)] (P : Finset ι)
    {K : ℚ} (hk : 0 < K) (s d : ℕ → ℚ) (inj : Function.Injective s)
    (good : ∀ i, 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K) :
    ∃ x y : ℕ → ℚ, (∀ i, x i ≠ 0) ∧ (∀ i, (x i)^3+3*x i=K*(y i)^3) ∧
      Tendsto (fun i => (x i:ℝ)) atTop (𝓝 0) ∧
      ∀ j ∈ P, Tendsto (fun i => (x i:F j)) atTop (𝓝 0) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    obtain ⟨x,y,nx,eqn,hx⟩ := real_small hk s d inj good
    exact ⟨x,y,nx,eqn,hx,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨x,y,nx,eqn,hx,hs⟩ := ih
    choose a b dat using fun i : ℕ =>
      add_place F S p hk.ne' x y nx eqn hx hs (by positivity : 0 < 1/((i:ℝ)+1))
    refine ⟨a,b,fun i => (dat i).1,fun i => (dat i).2.1,smaller_norms (fun i => (dat i).2.2.1),?_⟩
    intro j hj
    apply smaller_norms
    intro i
    rcases Finset.mem_insert.mp hj with e|m
    · subst j; exact (dat i).2.2.2.1
    · exact (dat i).2.2.2.2 j m
end SunLadder

open Filter Topology
namespace SunLadder

/-- Reflect back into the positive arc. Keep the two limits in their
original order, even though the projective coordinates change sign. -/
lemma return_limit {F : Type} [NormedField F] [CharZero F]
    {K a b : ℚ} (pa : 0 < a) (pb : 0 < b) {x y : ℕ → ℚ}
    (hx : Tendsto (fun i => (x i:F)) atTop (𝓝 0))
    (hy : Tendsto (fun i => (y i:F)) atTop (𝓝 0)) :
    let u := fun i => a^2*x i+x i-2*a-K*b^2*y i
    let v := fun i => (x i)^2*a+a-2*x i-K*(y i)^2*b
    let A := fun i => (v i*a-u i*x i)/(u i+v i)
    let B := fun i => (v i*b-u i*y i)/(u i+v i)
    Tendsto (fun i => (u i:F)) atTop (𝓝 (-2*(a:F))) ∧
    Tendsto (fun i => ((u i+v i:ℚ):F)) atTop (𝓝 (-(a:F))) ∧
    Tendsto (fun i => (B i:F)) atTop (𝓝 (-(b:F))) ∧
    Tendsto (fun i => (((A i-1)/(2*B i):ℚ):F)) atTop (𝓝 (((a+1)/(2*b):ℚ):F)) ∧
    Tendsto (fun i => (((A i+1)/(2*B i):ℚ):F)) atTop (𝓝 (((a-1)/(2*b):ℚ):F)) := by
  intro u v A B
  have an : (a:F) ≠ 0 := by exact_mod_cast pa.ne'
  have bn : (b:F) ≠ 0 := by exact_mod_cast pb.ne'
  have vlim : Tendsto (fun i => (v i:F)) atTop (𝓝 (a:F)) := by
    dsimp [v];push_cast
    simpa using! ((((hx.pow 2).mul_const (a:F)).add_const (a:F)).sub
       (hx.const_mul 2)).sub (((hy.pow 2).const_mul (K:F)).mul_const (b:F))
  have ulim : Tendsto (fun i => (u i:F)) atTop (𝓝 (-2*(a:F))) := by
    dsimp [u];push_cast
    simpa using! ((((hx.const_mul ((a:F)^2)).add hx).sub_const (2*(a:F))).sub
      (hy.const_mul ((K:F)*(b:F)^2)))
  have L : Tendsto (fun i => ((u i+v i:ℚ):F)) atTop (𝓝 (-(a:F))) := by
    push_cast
    rw [show -(a:F)= -2*(a:F)+(a:F) by ring]
    exact ulim.add vlim
  have LA : Tendsto (fun i => (A i:F)) atTop (𝓝 (-(a:F))) := by
    have h := (((vlim.mul_const (a:F)).sub (ulim.mul hx)).div L (neg_ne_zero.mpr an))
    dsimp [A]
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,show (a:F)*a-(-2*a: F)*0 = (a:F)*a by ring,
      show (a:F)*a / -(a:F) = -a by field_simp] at h ⊢
    exact h
  have LB : Tendsto (fun i => (B i:F)) atTop (𝓝 (-(b:F))) := by
    have h := (((vlim.mul_const (b:F)).sub (ulim.mul hy)).div L (neg_ne_zero.mpr an))
    dsimp [B]
    simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,show (a:F)*b-(-2*a: F)*0 = (a:F)*b by ring,
      show (a:F)*b / -(a:F) = -b by field_simp] at h ⊢
    exact h
  refine ⟨ulim,L,LB,?_,?_⟩
  · push_cast
    rw [show ((a:F)+1)/(2*(b:F))=(-a-1:F)/(2*(-b:F)) by field_simp;ring]
    exact (LA.sub_const 1).div (LB.const_mul 2) (by simp [bn])
  · push_cast
    rw [show ((a:F)-1)/(2*(b:F))=(-a+1:F)/(2*(-b:F)) by field_simp;ring]
    exact (LA.add_const 1).div (LB.const_mul 2) (by simp [bn])
end SunLadder

open Filter Topology
namespace SunLadder

lemma normalized_cubes {K A B : ℚ} (bn : B ≠ 0) (hc : A^3+3*A=K*B^3) :
    4*(((A-1)/(2*B))^3+((A+1)/(2*B))^3)=K := by
  rw [show 4*(((A-1)/(2*B))^3+((A+1)/(2*B))^3)=(A^3+3*A)/B^3 by ring,hc]
  field_simp

lemma return_eq {K a b x y : ℚ} (hk : K ≠ 0)
    (h : a^3+3*a=K*b^3) (g : x^3+3*x=K*y^3)
    (na : a ≠ 0) (nb : b ≠ 0) (nx : x ≠ 0) (sep : a^2 ≠ x^2) :
    let u := a^2*x+x-2*a-K*b^2*y
    let v := x^2*a+a-2*x-K*y^2*b
    let A := (v*a-u*x)/(u+v)
    let B := (v*b-u*y)/(u+v)
    let X := (A-1)/(2*B)
    let Y := (A+1)/(2*B)
    u ≠ 0 → u+v ≠ 0 → B ≠ 0 → 4*(X^3+Y^3)=K ∧ X+Y ≠ a/b := by
  intro u v A B X Y un uv bn
  have hc : A^3+3*A=K*B^3 := (project_chord hk h g nx sep uv).2
  constructor
  · exact normalized_cubes bn hc
  intro e
  have e1 : b*A=a*B := by
    dsimp [X,Y] at e
    field_simp at e
    linarith
  have det : a*y=x*b := by
    dsimp [A,B] at e1
    field_simp at e1
    apply mul_left_cancel₀ un
    linear_combination e1
  apply sep
  apply mul_left_cancel₀ (by positivity : 3*x ≠ 0)
  apply mul_left_cancel₀ na
  have cub := congrArg (fun z : ℚ => z^3) det
  linear_combination a^3*g - x^3*h + K*cub

/-- Approach the chosen positive pair by other such pairs on its cubic. -/
theorem neighbors {ι : Type} (F : ι → Type) [∀ i, NormedField (F i)]
    [∀ i, CharZero (F i)] [∀ i, ProperSpace (F i)] (P : Finset ι)
    {K a b : ℚ} (hk : 0 < K) (ha : 1 < a) (hb : 0 < b)
    (h : a^3+3*a=K*b^3) (s d : ℕ → ℚ) (inj : Function.Injective s)
    (good : ∀ i, 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K) :
    ∃ X Y : ℕ → ℚ,
      (∀ᶠ i in atTop, 0 < Y i ∧ Y i < X i ∧ 4*((X i)^3+(Y i)^3)=K ∧ X i+Y i ≠ a/b) ∧
      Tendsto (fun i => ((X i + Y i : ℚ):ℝ)) atTop (𝓝 ((a/b:ℚ):ℝ)) ∧
      ∀ j ∈ P, Tendsto (fun i => (X i:F j)) atTop (𝓝 (((a+1)/(2*b):ℚ):F j)) ∧
        Tendsto (fun i => (Y i:F j)) atTop (𝓝 (((a-1)/(2*b):ℚ):F j)) := by
  obtain ⟨x,y,nx,eqn,hx,hs⟩ := finite_places F P hk s d inj good
  let u := fun i => a^2*x i+x i-2*a-K*b^2*y i
  let v := fun i => (x i)^2*a+a-2*x i-K*(y i)^2*b
  let A := fun i => (v i*a-u i*x i)/(u i+v i)
  let B := fun i => (v i*b-u i*y i)/(u i+v i)
  let X := fun i => (A i-1)/(2*B i)
  let Y := fun i => (A i+1)/(2*B i)
  have pa : 0 < a := lt_trans zero_lt_one ha
  obtain ⟨lu,ls,lb,lx,ly⟩ :=
    return_limit (K:=K) pa hb hx (second_zero hk.ne' eqn hx)
  refine ⟨X,Y,?_,?_,?_⟩
  · have l0 : (0:ℝ) < (((a-1)/(2*b):ℚ):ℝ) := by
      exact_mod_cast div_pos (sub_pos.mpr ha) (by positivity : (0:ℚ) < 2*b)
    have l1 : (((a-1)/(2*b):ℚ):ℝ) < (((a+1)/(2*b):ℚ):ℝ) := by
      exact Rat.cast_lt.mpr (div_lt_div_of_pos_right (by linarith) (by positivity))
    have ar : (0:ℝ) < a := by exact_mod_cast pa
    have br : (0:ℝ) < b := by exact_mod_cast hb
    obtain ⟨c,cl,cu⟩ := exists_between l1
    filter_upwards [ly.eventually_const_lt l0, ly.eventually_lt_const cl, lx.eventually_const_lt cu,
       lu.eventually_ne (by exact mul_ne_zero (by norm_num) ar.ne'),
       ls.eventually_ne (neg_ne_zero.mpr ar.ne'),lb.eventually_ne (neg_ne_zero.mpr br.ne'),
       (hx.pow 2).eventually_ne (by simpa only [zero_pow (by decide : 2 ≠ 0)] using (pow_pos ar 2).ne : (0:ℝ)^2 ≠ (a:ℝ)^2)]
        with i p q1 q2 un uv bn sep
    have ss : a^2 ≠ (x i)^2 := by exact_mod_cast Ne.symm sep
    refine ⟨Rat.cast_pos.mp p,Rat.cast_lt.mp (q1.trans q2),?_⟩
    apply return_eq hk.ne' h (eqn i) pa.ne' hb.ne' (nx i) ss
    · exact Rat.cast_ne_zero.mp un
    · exact Rat.cast_ne_zero.mp uv
    · exact Rat.cast_ne_zero.mp bn
  · have e : a/b = (a+1)/(2*b)+(a-1)/(2*b) := by ring
    rw [e]
    simp only [Rat.cast_add]
    exact lx.add ly
  · intro j hj
    exact (return_limit (K:=K) pa hb (hs j hj)
      (second_zero hk.ne' eqn (hs j hj))).2.2.2
end SunLadder

open Filter Topology
namespace SunLadder

lemma outside {p : ℕ} [hp : Fact p.Prime] {x : ℕ → ℚ} {a : ℚ}
    (seed : ¬p ∣ a.den) (t : Tendsto (fun i => (x i:ℚ_[p])) atTop (𝓝 (a:ℚ_[p]))) :
    ∀ᶠ i in atTop, ¬p ∣ (x i).den := by
  filter_upwards [(Metric.tendsto_nhds.mp t 1 zero_lt_one)] with i h
  rw [dist_eq_norm] at h
  have h1 : ‖(x i:ℚ_[p])‖ ≤ 1 := by
    rw [← sub_add_cancel (x i:ℚ_[p]) (a:ℚ_[p])]
    exact (Padic.nonarchimedean _ _).trans (max_le h.le (Padic.norm_rat_le_one seed))
  have hu := PadicInt.isUnit_iff.mp (PadicInt.isUnit_den (x i) h1)
  rw [PadicInt.norm_def,PadicInt.coe_natCast,Padic.norm_natCast_eq_one_iff] at hu
  exact hp.out.coprime_iff_not_dvd.mp hu

/-- A sequence approaching a value it avoids yields arbitrarily many
distinct values satisfying any eventual condition. -/
lemma take_values {x : ℕ → ℚ} {a : ℚ} {P : ℕ → Prop}
    (hl : Tendsto (fun i => (x i:ℝ)) atTop (𝓝 (a:ℝ)))
    (ok : ∀ᶠ i in atTop, P i ∧ x i ≠ a) (r : ℕ) :
    ∃ f : Fin r → ℕ, Function.Injective (fun j => x (f j)) ∧
      ∀ j, P (f j) ∧ x (f j) ≠ a := by
  induction r with
  | zero => exact ⟨Fin.elim0,Function.injective_of_subsingleton _,fun j => j.elim0⟩
  | succ r ih =>
    obtain ⟨f,hf,gf⟩ := ih
    have avoid : ∀ᶠ i in atTop, ∀ j, x i ≠ x (f j) := by
      apply eventually_all.mpr
      intro j
      have ne : (a:ℝ) ≠ x (f j) := by exact_mod_cast (gf j).2.symm
      filter_upwards [hl.eventually_ne ne] with i hi
      exact_mod_cast hi
    obtain ⟨i,hi,hne⟩ := (ok.and avoid).exists
    refine ⟨Fin.cons i f,?_,?_⟩
    · intro j k
      refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun k => ?_) k <;>
        simp [hne,fun j => (hne j).symm, hf.eq_iff]
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [hi, gf]
end SunLadder

open Filter Topology
namespace SunLadder

/-- The prime divisors of M can all be avoided in the denominators, provided
we start at a seed integral there. -/
theorem local_family {K a b : ℚ} (hk : 0 < K) (ha : 1 < a) (hb : 0 < b)
    (h : a^3+3*a=K*b^3) (s d : ℕ → ℚ) (inj : Function.Injective s)
    (good : ∀ i, 0 < s i ∧ 0 < d i ∧ (s i)^3 + 3*s i*(d i)^2 = K)
    (M r : ℕ) (hm : 0 < M)
    (cx : M.Coprime ((a+1)/(2*b)).den) (cy : M.Coprime ((a-1)/(2*b)).den) :
    ∃ X Y : Fin r → ℚ, Function.Injective (fun i => X i + Y i) ∧
      ∀ i, 0 < Y i ∧ Y i < X i ∧ 4*((X i)^3+(Y i)^3)=K ∧
        M.Coprime (X i).den ∧ M.Coprime (Y i).den := by
  let : ∀ j : ↥M.primeFactors, Fact j.val.Prime := fun j =>
    ⟨Nat.prime_of_mem_primeFactors j.property⟩
  let F (j : ↥M.primeFactors) := ℚ_[j.val]
  obtain ⟨X,Y,g,l,t⟩ := neighbors F M.primeFactors.attach hk ha hb h s d inj good
  have all : ∀ᶠ i in atTop, ∀ j : ↥M.primeFactors, ¬j.val ∣ (X i).den ∧ ¬j.val ∣ (Y i).den := by
    apply eventually_all.mpr
    intro j
    have jp := Nat.prime_of_mem_primeFactors j.property
    have jd := Nat.dvd_of_mem_primeFactors j.property
    obtain ⟨xt,yt⟩ := t j (Finset.mem_attach _ _)
    exact (outside (jp.coprime_iff_not_dvd.mp (cx.of_dvd_left jd)) xt).and
      (outside (jp.coprime_iff_not_dvd.mp (cy.of_dvd_left jd)) yt)
  let P (i : ℕ) := 0 < Y i ∧ Y i < X i ∧ 4*((X i)^3+(Y i)^3)=K ∧
      M.Coprime (X i).den ∧ M.Coprime (Y i).den
  have ok : ∀ᶠ i in atTop, P i ∧ X i + Y i ≠ a/b := by
    filter_upwards [g,all] with i hi ai
    refine ⟨⟨hi.1,hi.2.1,hi.2.2.1,Nat.coprime_of_dvd ?_,Nat.coprime_of_dvd ?_⟩,hi.2.2.2⟩
    · exact fun j jp jd => (ai ⟨j,Nat.mem_primeFactors.mpr ⟨jp,jd,hm.ne'⟩⟩).1
    · exact fun j jp jd => (ai ⟨j,Nat.mem_primeFactors.mpr ⟨jp,jd,hm.ne'⟩⟩).2
  obtain ⟨f,fi,fo⟩ := take_values (x:=fun i => X i + Y i) l ok r
  exact ⟨fun i => X (f i), fun i => Y (f i), fi, fun i => (fo i).1⟩

end SunLadder

namespace SunLadder
lemma unit_288 (r : ℕ) (two : ¬2 ∣ r) (three : ¬3 ∣ r) :
    r^25 ≡ r [MOD 288] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 9)).mp
  constructor
  · have tr : ∀ i : Fin 32, ¬2 ∣ i.val → i.val^25 % 32 = i.val := by decide
    exact (Nat.pow_mod r 25 32).trans (tr ⟨r%32,Nat.mod_lt _ (by decide)⟩
      (show ¬2 ∣ r%32 by omega))
  · have tr : ∀ i : Fin 9, ¬3 ∣ i.val → i.val^25 % 9 = i.val := by decide
    exact (Nat.pow_mod r 25 9).trans (tr ⟨r%9,Nat.mod_lt _ (by decide)⟩
      (show ¬3 ∣ r%9 by omega))

lemma constants (n : ℕ) :
    ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ 0 < g ∧
      g * a^4 * b = 48 ∧ a*b = n.gcd 6 ∧
      g.Coprime n ∧ ¬2 ∣ g+287*n ∧ ¬3 ∣ g+287*n := by
  have eqg : n.gcd 6 = (n % 6).gcd 6 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 6 n]
  by_cases e : 2 ∣ n <;> by_cases f : 3 ∣ n
  · refine ⟨2,3,1,by decide,by decide,by decide,by decide,?_,Nat.coprime_one_left _,by omega,by omega⟩
    rw [eqg,show n%6=0 by omega];decide
  · refine ⟨2,1,3,by decide,by decide,by decide,by decide,?_,Nat.prime_three.coprime_iff_not_dvd.mpr f,by omega,by omega⟩
    rcases (by omega : n%6=2 ∨ n%6=4) with q|q <;> rw [eqg,q] <;> decide
  · refine ⟨1,3,16,by decide,by decide,by decide,by decide,?_,?_,by omega,by omega⟩
    · rw [eqg,show n%6=3 by omega];decide
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr e).pow_left 4
  · refine ⟨1,1,48,by decide,by decide,by decide,by decide,?_,?_,by omega,by omega⟩
    · rcases (by omega : n%6=1 ∨ n%6=5) with q|q <;> rw [eqg,q] <;> decide
    · exact ((Nat.prime_two.coprime_iff_not_dvd.mpr e).pow_left 4).mul_left
        (Nat.prime_three.coprime_iff_not_dvd.mpr f)

end SunLadder

namespace SunLadder

lemma choose_fifth (n M : ℕ) (hn : 0 < n) (hm : 0 < M) :
    ∃ a b g z T : ℕ, 0 < a ∧ 0 < b ∧ 0 < g ∧ 0 < T ∧
      g*a^4*b=48 ∧ a*b=n.gcd 6 ∧ n+z^5=g*T ∧ M.Coprime T := by
  obtain ⟨a,b,g,pa,pb,pg,c1,c2,cn,v2,v3⟩ := constants n
  let r := g + 287*n
  let W := ∏ p ∈ M.primeFactors.filter (fun p => ¬p ∣ 288*n), p
  have cp : W.Coprime (288*n) := by
    apply Nat.Coprime.prod_left
    intro p j
    obtain ⟨j,np⟩ := Finset.mem_filter.mp j
    exact (Nat.prime_of_mem_primeFactors j).coprime_iff_not_dvd.mpr np
  obtain ⟨z,h0,hz⟩ := Nat.chineseRemainder cp 0 (r^5)
  have md : n+z^5 ≡ g [MOD 288] := by
    have t : z^5 ≡ r^25 [MOD 288] := by
      rw [show r^25=(r^5)^5 by ring]
      exact (hz.of_dvd (dvd_mul_right _ _)).pow 5
    have s := (t.trans (unit_288 r v2 v3)).add_left n
    rw [show n+r=g+288*n by dsimp [r];ring] at s
    exact s.trans (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _))
  have dv : 6*g ∣ 288 := ⟨a^4*b,by rw [show 6*g*(a^4*b)=6*(g*a^4*b) by ring,c1]⟩
  have gd : g ∣ 288 := (dvd_mul_left _ _).trans dv
  obtain ⟨T,hT⟩ := (md.dvd_iff gd).mpr (dvd_refl _)
  have pt : 0 < T := Nat.pos_of_mul_pos_left (hT ▸ Nat.add_pos_left hn (z^5) : 0 < g*T)
  have ct : T ≡ 1 [MOD 6] := by
    have h := md.of_dvd dv
    rw [hT,mul_comm 6 g] at h
    exact Nat.ModEq.mul_left_cancel' pg.ne' (show g*T ≡ g*1 [MOD g*6] by simpa using h)
  refine ⟨a,b,g,z,T,pa,pb,pg,pt,c1,c2,hT,Nat.coprime_of_dvd ?_⟩
  intro p jp pd tp
  have nt : p ∣ n+z^5 := hT.symm ▸ dvd_mul_of_dvd_right tp g
  by_cases px : p ∣ 288*n
  · rcases jp.dvd_mul.mp px with sm|pn
    · have p6 : p ∣ 6 :=
        jp.dvd_of_dvd_pow (show p ∣ 6^5 from sm.trans (by decide : 288 ∣ 6^5))
      exact jp.not_dvd_one ((ct.dvd_iff p6).mp tp)
    · have pz := jp.dvd_of_dvd_pow ((Nat.dvd_add_right pn).mp nt)
      have pr := jp.dvd_of_dvd_pow ((hz.dvd_iff (dvd_mul_of_dvd_right pn 288)).mp pz)
      have dg : p ∣ g := (Nat.dvd_add_left (dvd_mul_of_dvd_right pn 287)).mp pr
      exact jp.not_dvd_one (cn.gcd_eq_one ▸ Nat.dvd_gcd dg pn)
  · have pw : p ∣ W := Finset.dvd_prod_of_mem (fun i => i) (Finset.mem_filter.mpr
       ⟨Nat.mem_primeFactors.mpr ⟨jp,pd,hm.ne'⟩,px⟩)
    have pz := pw.trans (Nat.modEq_zero_iff_dvd.mp h0)
    have pn := (Nat.dvd_add_left (dvd_pow pz (by decide : 5 ≠ 0))).mp nt
    exact px (dvd_mul_of_dvd_right pn 288)
end SunLadder

namespace SunLadder
open Finset

lemma clear_one {x : ℚ} (hx : 0 < x) {q : ℕ} (dv : x.den ∣ q) :
    ∃ X : ℕ, (X:ℚ) = (q:ℚ)^5*x := by
  obtain ⟨k,hk⟩ := dv
  refine ⟨q^4*k*x.num.toNat,?_⟩
  have nat : (x.num.toNat:ℚ)=x.num := by
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hx).le)
  push_cast
  rw [nat,← x.den_mul_eq_num,hk]
  push_cast
  ring

end SunLadder

namespace SunLadder

lemma clear_den {q : ℚ} {w M : ℕ} (hw : M.Coprime w)
    (t : ℤ) (ht : q=(t:ℚ)/w) : M.Coprime q.den := by
  apply hw.of_dvd_right
  have h := Rat.den_dvd t (w:ℤ)
  rw [Rat.divInt_eq_div,Int.cast_natCast,← ht] at h
  exact_mod_cast h

lemma start_level {K R : ℚ} (pr : 0 < R)
    (A D : ℤ) (ha : 1 < A) (ea : Even A) (pd : 0 < D)
    (seed : (A:ℚ)^3+3*A = K*((D:ℚ)/R)^3) :
    ∃ s d : ℕ → ℚ, Function.Injective s ∧ ∀ i, 0 < s i ∧ 0 < d i ∧
      (s i)^3 + 3*s i*(d i)^2 = K := by
  have h : (A:ℚ)^3+3*A = K/R^3*(D:ℚ)^3 := by rw [seed]; ring
  obtain ⟨s,d,inj,g⟩ := distinct_sums A D (K/R^3) (by omega) ea pd h
  refine ⟨fun i => R*s i, fun i => R*d i, ?_,?_⟩
  · intro i j ij
    exact inj (mul_left_cancel₀ pr.ne' ij)
  intro i
  obtain ⟨ps,pd,eq⟩ := g i
  refine ⟨mul_pos pr ps,mul_pos pr pd,?_⟩
  rw [eq_div_iff (by positivity)] at eq
  linear_combination eq

/-- Clear all denominators at one time. An additional CRT can force
the clearing factor to be congruent to 1 modulo M. -/
theorem clear_family (n z m r M : ℕ) (X Y : Fin r → ℚ)
    (inj : Function.Injective (fun i => X i + Y i))
    (h : ∀ i, 0 < Y i ∧ Y i < X i ∧
      4*((X i)^3+(Y i)^3)=4*((n:ℚ)+z^5+m^5) ∧
      M.Coprime (X i).den ∧ M.Coprime (Y i).den) :
    ∃ H : ℕ, 0 < H ∧ M.Coprime H ∧ ∀ q : ℕ, 0 < q → H ∣ q →
    ∃ x y : Fin r → ℕ, Function.Injective (fun i => x i + y i) ∧
      ∀ i, 0 < y i ∧ y i < x i ∧ q^15*(n+z^5+m^5)=(x i)^3+(y i)^3 := by
  let den (i : Fin r) := (X i).den * (Y i).den
  refine ⟨∏ i, den i, Finset.prod_pos fun i _ => Nat.mul_pos (X i).den_pos (Y i).den_pos,
    Nat.Coprime.prod_right fun i _ => (h i).2.2.2.1.mul_right (h i).2.2.2.2,?_⟩
  intro q pq dv
  have di (i : Fin r) : (X i).den * (Y i).den ∣ q :=
    (Finset.dvd_prod_of_mem den (Finset.mem_univ i)).trans dv
  choose x hx using fun i => clear_one ((h i).1.trans (h i).2.1)
    ((dvd_mul_right _ _).trans (di i))
  choose y hy using fun i => clear_one (h i).1
    ((dvd_mul_left _ _).trans (di i))
  have sc : 0 < (q:ℚ)^5 := by positivity
  refine ⟨x,y,?_,?_⟩
  · intro i j eq
    apply inj
    apply mul_left_cancel₀ sc.ne'
    rw [mul_add,mul_add,← hx,← hy,← hx,← hy]
    exact_mod_cast eq
  intro i
  obtain ⟨py,xy,E,_,_⟩ := h i
  have vy : 0 < (y i:ℚ) := (hy i).symm ▸ mul_pos sc py
  have cmp : (y i:ℚ) < x i := by rw [hx,hy]; exact mul_lt_mul_of_pos_left xy sc
  refine ⟨by exact_mod_cast vy,by exact_mod_cast cmp,?_⟩
  apply Nat.cast_injective (R:=ℚ)
  push_cast
  rw [hx,hy]
  linear_combination -((q:ℚ)^15/4)*E

end SunLadder

namespace SunLadder

lemma seed_eq (n z m u D c : ℕ) (pc : 0 < c)
    (em : m=4*u^3) (e : (n+z^5)*D^2=48*u^5) :
    let K : ℚ := 4*((c:ℚ)^15*n+((c:ℚ)^3*z)^5+((c:ℚ)^3*m)^5)
    let A : ℕ := 8*u^5*D
    (A:ℚ)^3+3*A=K*((D:ℚ)/(2*c^5))^3 := by
  intro K A
  have eq : ((n:ℚ)+z^5)*D^2=48*u^5 := by exact_mod_cast e
  have rhs : K*((D:ℚ)/(2*c^5))^3 = ((n:ℚ)+z^5+(4*(u:ℚ)^3)^5)*D^3/2 := by
    dsimp [K];rw [em];push_cast
    field_simp
    ring
  rw [rhs]
  dsimp [A];push_cast
  linear_combination -((D:ℚ)/2)*eq

lemma seed_den {M T c D : ℕ} (A : ℤ) (w : ℕ)
    (pd : 0 < D) (pt : 0 < T)
    (ec : c^5*T^2=w*D) (cp : M.Coprime T) :
    M.Coprime ((A:ℚ)/(2*((D:ℚ)/(2*c^5)))).den := by
  have e : (c:ℚ)^5*T^2=w*(D:ℚ) := by exact_mod_cast ec
  apply clear_den (cp.pow_right 2) (A*w)
  push_cast
  field_simp
  linear_combination A*e

/-- For c = gcd(n,6), infinitely many choices of a multiplier h coprime
to any prescribed M give arbitrary common-fifth multiplicity at (ch)^15 n.
In fact every positive multiple of H works, with M coprime to H. -/
theorem rough (n M r : ℕ) (hn : 0 < n) (hm : 0 < M) :
    let c := n.gcd 6
    ∃ z m H : ℕ, 0 < H ∧ M.Coprime H ∧ ∀ q : ℕ, 0 < q → H ∣ q →
    ∃ x y : Fin r → ℕ, Function.Injective (fun i => x i + y i) ∧
      ∀ i, 0 < y i ∧ y i < x i ∧
        q^15*(c^15*n+(c^3*z)^5+(c^3*m)^5)=(x i)^3+(y i)^3 := by
  intro c
  obtain ⟨a,b,g,z,T,pa,pb,_,pt,ec,ab,nt,cp⟩ := choose_fifth n M hn hm
  change a*b=c at ab
  have pc : 0 < c := ab ▸ Nat.mul_pos pa pb
  let u := b*T
  let D := a^2*b^3*T^2
  let m := 4*u^3
  let A := 8*u^5*D
  let R : ℚ := 2*(c:ℚ)^5
  let K : ℚ := 4*((c:ℚ)^15*n+((c:ℚ)^3*z)^5+((c:ℚ)^3*m)^5)
  have pu : 0 < u := Nat.mul_pos pb pt
  have pd : 0 < D := by dsimp [D]; positivity
  have pr : 0 < R := by dsimp [R];positivity
  have pk : 0 < K := by dsimp [K];positivity
  have ha : 1 < A := by
    have p : 0 < u^5*D := by positivity
    dsimp [A];rw [mul_assoc];omega
  have ea : Even (A:ℤ) := by
    dsimp [A]
    exact ((by decide : Even (8:ℤ)).mul_right _).mul_right _
  have L : (n+z^5)*D^2=48*u^5 := by
    dsimp [D,u];rw [nt,← ec];ring
  have e : (A:ℚ)^3+3*A=K*((D:ℚ)/R)^3 := seed_eq n z m u D c pc rfl L
  obtain ⟨s,d,inj,good⟩ := start_level pr (A:ℤ) (D:ℤ) (by exact_mod_cast ha) ea
     (by exact_mod_cast pd) (by push_cast;exact e)
  have w : c^5*T^2=a^3*b^2*D := by dsimp [D];rw [← ab];ring
  have pos : 0 < (D:ℚ)/R := by positivity
  obtain ⟨X,Y,fi,ok⟩ := local_family pk (by exact_mod_cast ha : (1:ℚ)<A) pos e
    s d inj good M r hm
    (by simpa [R] using seed_den ((A:ℤ)+1) _ pd pt w cp)
    (by simpa [R] using seed_den ((A:ℤ)-1) _ pd pt w cp)
  refine ⟨z,m,?_⟩
  apply clear_family (c^15*n) (c^3*z) (c^3*m) r M X Y fi
  intro i
  push_cast
  exact ok i

end SunLadder

namespace SunLadder

/-- A translated finite pattern of requirements that each contain
multiples of a number coprime to any prescribed modulus. -/
lemma scheduling (P : ℕ → ℕ → Prop)
    (h : ∀ i M : ℕ, 0 < M → ∃ H : ℕ, 0 < H ∧ M.Coprime H ∧
      ∀ q : ℕ, 0 < q → H ∣ q → P i q)
    (a : ℕ → ℕ) (l M t : ℕ) (hm : 0 < M) :
    ∃ A D : ℕ, 0 < D ∧ ∀ q : ℕ, 0 < q → q ≡ A [MOD D] →
      q ≡ t [MOD M] ∧ ∀ i : ℕ, i < l → P i (q+a i) := by
  induction l with
  | zero => exact ⟨t,M,hm,fun _ _ e => ⟨e,fun _ j => by omega⟩⟩
  | succ l ih =>
    obtain ⟨A,D,pd,u⟩ := ih
    obtain ⟨H,ph,co,ok⟩ := h l D pd
    have d : a l ≤ H*(a l) := Nat.le_mul_of_pos_left _ ph
    obtain ⟨B,e,f⟩ := Nat.chineseRemainder co A (H*(a l)-a l)
    refine ⟨B,D*H,Nat.mul_pos pd ph,?_⟩
    intro q pq eq
    have g := u q pq ((eq.of_dvd (dvd_mul_right D H)).trans e)
    refine ⟨g.1,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
    · exact g.2 i hl
    apply ok _ (by positivity)
    have r := ((eq.of_dvd (dvd_mul_left H D)).trans f).add_right (a i)
    rw [Nat.sub_add_cancel d] at r
    exact (r.dvd_iff (dvd_refl _)).mpr (dvd_mul_right _ _)

/-- Consecutive scales can be prescribed simultaneously. The targets
and multiplicities may even vary independently across the block. -/
theorem patterns (n r a : ℕ → ℕ) (hn : ∀ i, 0 < n i) (l M t : ℕ) (hm : 0 < M) :
    ∃ A D : ℕ, 0 < D ∧ ∀ q : ℕ, 0 < q → q ≡ A [MOD D] →
      q ≡ t [MOD M] ∧ ∀ i : ℕ, i < l →
        let c := (n i).gcd 6
        ∃ (z m : ℕ) (x y : Fin (r i) → ℕ),
          Function.Injective (fun j => x j + y j) ∧
          ∀ j, 0 < y j ∧ y j < x j ∧
            (q+a i)^15*(c^15*n i+z^5+m^5)=(x j)^3+(y j)^3 := by
  let P (i h : ℕ) :=
    ∃ (z m : ℕ) (x y : Fin (r i) → ℕ),
      Function.Injective (fun j => x j + y j) ∧
      ∀ j, 0 < y j ∧ y j < x j ∧
        h^15*((n i).gcd 6^15*n i+z^5+m^5)=(x j)^3+(y j)^3
  apply scheduling P _ a l M t hm
  intro i B pb
  obtain ⟨z,m,H,ph,c,u⟩ := rough (n i) B (r i) (hn i) pb
  exact ⟨H,ph,c,fun q pq dv =>
    ⟨(n i).gcd 6^3*z,(n i).gcd 6^3*m,u q pq dv⟩⟩
end SunLadder

namespace SunLadder

lemma bound_num {x y C a b h : ℕ} (pc : 0 < C) (ph : 0 < h)
    (sol : h^15*C=x^3+y^3) (sum : b*(x+y)=a*h^5) :
    b ≤ a := by
  have s : h^5 ≤ x+y := by
    by_contra! lt
    have u : (x+y)^3 < (h^5)^3 := Nat.pow_lt_pow_left lt (by decide)
    have e : h^15 ≤ x^3+y^3 := sol ▸ Nat.le_mul_of_pos_right _ pc
    rw [←pow_mul] at u
    norm_num at u
    nlinarith only [e,u,Nat.zero_le (x^2*y),Nat.zero_le (x*y^2)]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < h^5)
  rw [← sum];gcongr

lemma pair_div {t x y : ℕ} (odd : t.Coprime 2) (su : t ∣ x+y) (pr : t^2 ∣ x*y) :
    t ∣ x ∧ t ∣ y := by
  wlog lt : y ≤ x generalizing x y
  · exact (this (by rwa [add_comm]) (by rwa [mul_comm]) (by omega)).symm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lt
  have du : t^2 ∣ u^2 := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_right pr 4)).mp
    rw [show u^2+4*((y+u)*y)=(y+u+y)^2 by ring]
    exact pow_dvd_pow_of_dvd su 2
  have tu := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp du
  have dy : t ∣ y := by
    apply odd.dvd_of_dvd_mul_left
    apply (Nat.dvd_add_left tu).mp
    rwa [show 2*y+u=y+u+y by ring]
  exact ⟨dvd_add dy tu,dy⟩

/-- On avoiding small primes, a single small numerator for the normalized
sum forces both normalized cube variables to be integral. -/
lemma small_sum {x y C a b h B : ℕ} (pc : 0 < C) (ph : 0 < h)
    (free : h.Coprime ((3*B).factorial)) (pb : 0 < b) (ab : a ≤ B)
    (sol : h^15*C=x^3+y^3) (sum : b*(x+y)=a*h^5) :
    h^5 ∣ x ∧ h^5 ∣ y := by
  have ba := bound_num pc ph sol sum
  have cb : (h^5).Coprime b := (free.pow_left 5).of_dvd_right
    (Nat.dvd_factorial pb (by omega))
  have dv : h^5 ∣ x+y := cb.dvd_of_dvd_mul_left (sum.symm ▸ dvd_mul_left _ a)
  obtain ⟨s,es⟩ := dv
  have sa : b*s=a := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h^5)
    rw [es] at sum
    rw [mul_comm a] at sum
    rw [← sum];ring
  have ps : 0 < s := Nat.pos_of_mul_pos_left (sa.symm ▸ (lt_of_lt_of_le pb ba) : 0 < b*s)
  have sb : s ≤ B := (Nat.le_mul_of_pos_left _ pb).trans (sa ▸ ab)
  have sc : ((h^5)^2).Coprime (3*s) :=
    ((free.pow_left 5).pow_left 2).of_dvd_right
      (Nat.dvd_factorial (by positivity) (by omega))
  have e : x^3+y^3+3*(x+y)*x*y=(x+y)^3 := by ring
  rw [← sol,es,show 15=5*3 by decide,pow_mul,mul_pow] at e
  have dxy : (h^5)^2 ∣ 3*s*(x*y) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < h^5)
    rw [show h^5*(h^5)^2 = (h^5)^3 by ring,
        show h^5*(3*s*(x*y))=3*(h^5*s)*x*y by ring]
    exact (Nat.dvd_add_right (dvd_mul_right ((h^5)^3) C)).mp (e.symm ▸ dvd_mul_right _ _)
  have q := sc.dvd_of_dvd_mul_left dxy
  have t2 : (h^5).Coprime 2 :=
    (free.pow_left 5).of_dvd_right (Nat.dvd_factorial (by decide) (by omega))
  exact pair_div t2 ⟨s,es⟩ q

end SunLadder

namespace SunLadder

lemma normalize {n : ℕ} {p : ℕ} (hp : p.Prime) (h6 : p ∣ 6)
    (h : p ∣ (n.gcd 6)^15*n) : p^16 ∣ (n.gcd 6)^15*n := by
  have pn : p ∣ n := by
    rcases hp.dvd_mul.mp h with y|y
    · exact (hp.dvd_of_dvd_pow y).trans (Nat.gcd_dvd_left n 6)
    · exact y
  rw [show 16=15+1 by decide,pow_succ]
  exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd (Nat.dvd_gcd pn h6) 15) pn

lemma recover {N z m x y a b h B : ℕ} (pn : 0 < N) (ph : 0 < h)
    (free : h.Coprime ((3*B).factorial)) (pb : 0 < b) (ab : a ≤ B)
    (sol : h^15*(N+z^5+m^5)=x^3+y^3) (sum : b*(x+y)=a*h^5) :
    ∃ m x y z : ℕ, z ≤ m ∧ N+z^5+m^5=x^3+y^3 := by
  obtain ⟨⟨X,xh⟩,⟨Y,yh⟩⟩ := small_sum (by positivity) ph free pb ab sol sum
  have s : N+z^5+m^5=X^3+Y^3 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < h^15)
    rw [sol,xh,yh];ring
  rcases le_total z m with le|le
  · exact ⟨m,X,Y,z,le,s⟩
  · exact ⟨z,X,Y,m,le,by rw [add_right_comm];exact s⟩

end SunLadder

namespace OMA.R_oeis_a351376_R1
open SunLadder

/-- Descent at the two exceptional primes, only for inputs already
divisible by the prime being removed. -/
def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ∣ 6 → p ∣ n → 0 < n →
    (∃ m x y z : ℕ, z ≤ m ∧ p^15*n+z^5+m^5=x^3+y^3) →
    ∃ m x y z : ℕ, z ≤ m ∧ n+z^5+m^5=x^3+y^3

/-- Uniform numerator bound. At the normalized levels, does sufficiently
high multiplicity throughout a sufficiently long arithmetic progression
force a single normalized sum of bounded numerator somewhere on it?
Only B must be independent of the stride. The final pair may use new
fifth powers and need not belong to the original families. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → (2 ∣ N → 2^16 ∣ N) → (3 ∣ N → 3^16 ∣ N) →
    ∃ B : ℕ, ∀ d : ℕ, 0 < d → ∃ l r : ℕ, 2 ≤ l ∧ 2 ≤ r ∧
      ∀ q : ℕ, 0 < q →
      (∀ i : ℕ, i < l → ∃ (z m : ℕ) (x y : Fin r → ℕ),
        Function.Injective (fun j => x j+y j) ∧
        ∀ j, 0 < y j ∧ y j < x j ∧
          (q+d*i)^15*(N+z^5+m^5)=(x j)^3+(y j)^3) →
      ∃ i z m x y a b : ℕ, i < l ∧ 0 < b ∧ a ≤ B ∧
        (q+d*i)^15*(N+z^5+m^5)=x^3+y^3 ∧ b*(x+y)=a*(q+d*i)^5

lemma scaled (hh : H2) {n : ℕ} (hn : 0 < n) :
    ∃ m x y z : ℕ, z ≤ m ∧ (n.gcd 6)^15*n+z^5+m^5=x^3+y^3 := by
  let N := (n.gcd 6)^15*n
  have pg := Nat.gcd_pos_of_pos_left 6 hn
  have pn : 0 < N := by dsimp [N];positivity
  obtain ⟨B,t⟩ := hh N pn (SunLadder.normalize Nat.prime_two (by decide))
     (SunLadder.normalize Nat.prime_three (by decide))
  let d := (3*B).factorial
  have pd : 0 < d := Nat.factorial_pos _
  obtain ⟨l,r,_,_,u⟩ := t d pd
  obtain ⟨A,D,pos,s⟩ := patterns (fun _ => n) (fun _ => r)
     (fun i => d*i) (fun _ => hn) l d 1 pd
  have pq : 0 < A+D := by omega
  obtain ⟨e,w⟩ := s (A+D) pq (Nat.add_modEq_right)
  obtain ⟨i,z,m,x,y,a,b,_,pb,ab,sol,sum⟩ := u (A+D) pq w
  have free : (A+D+d*i).Coprime d := by
    have md : A+D+d*i ≡ 1 [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr e
    exact Nat.coprime_of_mul_modEq_one 1 (by simpa)
  exact recover pn (by positivity) free pb ab sol sum

/-- Both requested statements would follow from the conjecture.
The bound in H2 can then be the sum at scale one. -/
theorem necessary (h : type_of% @OMA.S_oeis_a351376.main) : H1 ∧ H2 := by
  refine ⟨fun _ n _ _ _ _ _ => h n,?_⟩
  intro N _ _ _
  obtain ⟨m,x,y,z,_,e⟩ := h N
  refine ⟨x+y,fun d _ => ⟨2,2,le_rfl,le_rfl,?_⟩⟩
  intro q _ _
  refine ⟨0,z,m,q^5*x,q^5*y,x+y,1,by decide,by decide,le_rfl,?_,?_⟩
  · rw [e];ring
  · ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351376.main := by
  intro down bound n
  by_cases z : n=0
  · exact ⟨0,0,0,0,le_rfl,by simp [z]⟩
  have hn := Nat.pos_of_ne_zero z
  have lifted := scaled bound hn
  have gd := Nat.gcd_dvd_left n 6
  have cases : n.gcd 6 = 1 ∨ n.gcd 6 = 2 ∨ n.gcd 6 = 3 ∨ n.gcd 6 = 6 := by
    have pg := Nat.gcd_pos_of_pos_left 6 hn
    have dv := Nat.gcd_dvd_right n 6
    have le := Nat.le_of_dvd (by decide : 0 < 6) dv
    interval_cases a : n.gcd 6 <;> omega
  rcases cases with e|e|e|e <;> rw [e] at lifted gd
  · simpa using lifted
  · exact down 2 n Nat.prime_two (by decide) gd hn lifted
  · exact down 3 n Nat.prime_three (by decide) gd hn lifted
  · apply down 3 n Nat.prime_three (by decide) (dvd_trans (by decide : 3 ∣ 6) gd) hn
    apply down 2 (3^15*n) Nat.prime_two (by decide)
      (dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 6) gd) _) (by positivity)
    rwa [show 2^15*(3^15*n)=6^15*n by ring]

end OMA.R_oeis_a351376_R1
