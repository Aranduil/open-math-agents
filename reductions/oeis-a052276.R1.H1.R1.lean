import OMAReductions.R_oeis_a052276_R1

-- Reduction oeis-a052276.R1.H1.R1 of step oeis-a052276.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a052276_R1_H1_R1

open Finset

-- A smoothed moment and an independent estimate for small nonzero
-- values. With F(x)=x+3x^2+3x^3, the normalizing identity is
-- (1+3x)^3 = 1+9F(x). The triangle on the third of a turn is chosen
-- so that all nonzero multiples of three have zero weight.
--
-- H1 asks only for unbounded excess over 2n on a subsequence of
-- heights. H2 is an upper bound on a two-dimensional sum. Its summand
-- is zero on every exact match. See integral_identity and select_pairs
-- for the precise link. Neither estimate is assumed pointwise in a
-- right hand side of a cubic equation.

def H1 : Prop :=
  ∀ M : ℝ, ∃ n : ℕ,
    let J := Icc (-((3:ℤ)^n / 2)) ((3:ℤ)^n / 2)
    let F : ℤ → ℤ := fun x => x+3*x^2+3*x^3
    2*(n:ℝ) + M < 18 * (∫ t : ℝ in 0..1/3, (1/3-t) *
      ((∑ x ∈ J, Complex.exp (↑(2*Real.pi*(F x:ℝ)*t) * Complex.I))^3).re)

def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    let J := Icc (-((3:ℤ)^n / 2)) ((3:ℤ)^n / 2)
    let F : ℤ → ℤ := fun x => x+3*x^2+3*x^3
    (∑ a ∈ J, ∑ b ∈ J,
      let v := F a + F b
      let t : ℤ := Nat.nthRoot 3 (v.natAbs/3)
      let d := v + F (if v ≤ 0 then t else -1-t)
      if (3:ℤ) ∣ d then (0:ℝ) else 1/(d:ℝ)^2) ≤
      (8*Real.pi^2/27)*(n:ℝ) + C

-- Elementary restrictions on the actual points. Neither tangent
-- section through the small known points gives a parametrization.
-- The parent lemma cube_residues is due to @hafidh561 in R1.

lemma residue_one (x : ℤ) (h : x^3 % 9 = 1) : ∃ a : ℤ, x = 1 + 3*a := by
  have hx := Int.emod_nonneg x (by decide : (9:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 9)
  have hc : (x%9)^3%9 = 1 := by
    have e : (x%9)^3%9 = x^3%9 := (Int.mod_modEq x 9).pow 3
    exact e.trans h
  refine ⟨x/3,?_⟩
  generalize hn : x%9 = r at hx hu hc
  interval_cases r <;> norm_num at hc <;> omega

lemma shifted (x : ℤ) : (1+3*x)^3 = 1+9*(x+3*x^2+3*x^3) := by ring

lemma normalize {x y z : ℤ} (h : x^3+y^3+z^3=3) :
    ∃ a b c : ℤ, x = 1+3*a ∧ y = 1+3*b ∧ z = 1+3*c ∧
      (a+3*a^2+3*a^3)+(b+3*b^2+3*b^3)+(c+3*c^2+3*c^3)=0 := by
  obtain ⟨hx,hy,hz⟩ := OMA.R_oeis_a052276_R1.cube_residues h
  obtain ⟨a,rfl⟩ := residue_one x hx
  obtain ⟨b,rfl⟩ := residue_one y hy
  obtain ⟨c,rfl⟩ := residue_one z hz
  refine ⟨a,b,c,rfl,rfl,rfl,?_⟩
  simp only [shifted] at h
  omega

lemma recover (a b c : ℤ)
    (h : (a+3*a^2+3*a^3)+(b+3*b^2+3*b^3)+(c+3*c^2+3*c^3)=0) :
    (1+3*a)^3+(1+3*b)^3+(1+3*c)^3=3 := by
  simp only [shifted]
  omega

lemma tangent_pos {a b c : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : a+b+c=0) (h' : a^2+b^2+c^2 + 3*a*b*c=0) :
    a=1 ∧ b=1 ∧ c= -2 := by
  have hc : c = -(a+b) := by omega
  rw [hc] at h'
  have e : 3*a^2*(b-1) + 3*b^2*(a-1) + (a-b)^2 = 0 := by
    linear_combination -h'
  have ha' : 1 ≤ a^2 := by nlinarith
  have hb' : 1 ≤ b^2 := by nlinarith
  have p := mul_le_mul_of_nonneg_right ha' (show 0 ≤ b-1 by omega)
  have q := mul_le_mul_of_nonneg_right hb' (show 0 ≤ a-1 by omega)
  have hf : a + b ≤ 2 := by nlinarith only [e,p,q,sq_nonneg (a-b)]
  omega

lemma tangent_cases {a b c : ℤ} (h : a+b+c=0)
    (h' : a^2+b^2+c^2+3*a*b*c=0) :
    (a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c= -2) ∨
    (a=1 ∧ b= -2 ∧ c=1) ∨ (a= -2 ∧ b=1 ∧ c=1) := by
  by_cases he : 0 ≤ a*b*c
  · have ha : a^2 ≤ 0 := by nlinarith [sq_nonneg b,sq_nonneg c]
    have hb : b^2 ≤ 0 := by nlinarith [sq_nonneg a,sq_nonneg c]
    have := sq_eq_zero_iff.mp (ha.antisymm (sq_nonneg _))
    have := sq_eq_zero_iff.mp (hb.antisymm (sq_nonneg _))
    omega
  rcases mul_neg_iff.mp (lt_of_not_ge he) with ⟨hab,hc⟩|⟨hab,hc⟩
  · rcases mul_pos_iff.mp hab with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact Or.inr (Or.inl (tangent_pos ha hb h h'))
    · omega
  · rcases mul_neg_iff.mp hab with ⟨ha,hb⟩|⟨ha,hb⟩
    · have := tangent_pos (c:=b) ha hc (by omega) (by linear_combination h')
      omega
    · have := tangent_pos (c:=a) hb hc (by omega) (by linear_combination h')
      omega

lemma tangent_complete {x y z : ℤ} (h : x^3+y^3+z^3=3) (hs : x+y+z=3) :
    (x=1 ∧ y=1 ∧ z=1) ∨ (x=4 ∧ y=4 ∧ z= -5) ∨
    (x=4 ∧ y= -5 ∧ z=4) ∨ (x= -5 ∧ y=4 ∧ z=4) := by
  obtain ⟨a,b,c,rfl,rfl,rfl,hF⟩ := normalize h
  have h0 : a+b+c=0 := by omega
  have he : a^2+b^2+c^2+3*a*b*c=0 := by
    have hc : c= -(a+b) := by omega
    rw [hc] at hF ⊢
    linarith only [hF]
  rcases tangent_cases h0 he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

lemma tiny_factor (s : ℤ) (hd : s ∣ 62464)
    (h : s%25=8) (hs : |s| ≤ 250) : s=8 := by
  have hk : -10 ≤ s/25 := by rw [abs_le] at hs; omega
  have hk' : s/25 ≤ 9 := by rw [abs_le] at hs; omega
  have he : s = 8+25*(s/25) := by omega
  rw [he] at hd ⊢
  generalize hq : s/25 = k at hk hk' hd ⊢
  revert hd
  interval_cases k <;> decide

lemma small_factor (s : ℤ) (hd : s ∣ 62464) (h : s%25=8) :
    s=8 ∨ s=7808 := by
  by_cases hs : |s| ≤ 250
  · exact Or.inl (tiny_factor s hd h hs)
  obtain ⟨w,hw⟩ := hd
  have hw' : w ∣ 62464 := ⟨s,hw.trans (mul_comm _ _)⟩
  have hl : |w| ≤ 250 := by
    by_contra! hl
    have hb := mul_le_mul (show 251 ≤ |s| by omega) (show 251 ≤ |w| by omega)
      (by decide : (0:ℤ) ≤ 251) (abs_nonneg _)
    rw [← abs_mul,← hw] at hb
    norm_num at hb
  have hmod : (8*w)%25 = 62464%25 := by
    rw [hw,Int.mul_emod s w,h,Int.mul_emod 8 w]
    rfl
  have hr : w%25=8 := by omega
  have ht := tiny_factor w hw' hr hl
  rw [ht] at hw
  omega

lemma second_tangent {x y z : ℤ} (h : x^3+y^3+z^3=3) (hs : 16*(x+y)+25*z=3) :
    x=4 ∧ y=4 ∧ z= -5 := by
  let t := (z+5)/16
  let s := x+y
  let d := x-y
  have hz : z= -5+16*t := by unfold t; omega
  have ht : s=8-25*t := by unfold s; omega
  have e : 3*s*d^2+s^3+4*z^3=12 := by
    unfold s d
    linear_combination 4*h
  rw [hz,ht] at e
  have e' : s*d^2=(120-253*t)*t^2 := by
    rw [ht]
    linarith only [e]
  have hd : s ∣ 62464 := by
    refine ⟨15625*d^2-625*253*t^2+976*(16-s),?_⟩
    rw [ht] at e' ⊢
    linear_combination -15625*e'
  rcases small_factor s hd (by omega) with h8|h8
  · have ht' : t=0 := by omega
    rw [ht',h8] at e'
    have he : d^2=0 := by linarith
    have := sq_eq_zero_iff.mp he
    unfold s d at *
    omega
  · have ht' : t= -312 := by omega
    rw [ht',h8] at e'
    have he : d^2=985608 := by linarith
    have hb : d ≤ -993 ∨ -992 ≤ d ∧ d ≤ 992 ∨ 993 ≤ d := by omega
    rcases hb with h1|⟨h1,h2⟩|h1
    · nlinarith only [he,h1]
    · nlinarith only [he,h1,h2]
    · nlinarith only [he,h1]

-- Complete residue boxes can be counted exactly, since each of two
-- coordinates determines the third once the other is fixed. The issue
-- is the distribution in much shorter intervals.

lemma unit_factor (e : ℕ) (u : ZMod (3^e)) : IsUnit (1+3*u) := by
  let n := 1+3*u.val
  have hn : Nat.Coprime n 3 := by
    apply Nat.Coprime.symm
    apply (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
    unfold n
    omega
  have hu := (ZMod.isUnit_iff_coprime n (3^e)).mpr (hn.pow_right e)
  unfold n at hu
  push_cast at hu
  simpa using hu

lemma gap {R : Type*} [CommRing R] (x y : R) :
    (x+3*x^2+3*x^3) - (y+3*y^2+3*y^3) =
      (1+3*(x+y+x^2+x*y+y^2))*(x-y) := by ring

lemma full (e : ℕ) :
    Function.Bijective (fun x : ZMod (3^e) => x+3*x^2+3*x^3) := by
  suffices h : Function.Injective (fun x : ZMod (3^e) => x+3*x^2+3*x^3) from
    ⟨h, Finite.injective_iff_surjective.mp h⟩
  intro x y he
  apply sub_eq_zero.mp
  apply (unit_factor e (x+y+x^2+x*y+y^2)).mul_left_cancel
  rw [mul_zero,← gap]
  exact sub_eq_zero.mpr he

lemma unique_third (e : ℕ) (x y : ZMod (3^e)) :
    ∃! z : ZMod (3^e), (x+3*x^2+3*x^3)+(y+3*y^2+3*y^3)+(z+3*z^2+3*z^3)=0 := by
  obtain ⟨z,hz⟩ := (full e).2 (-((x+3*x^2+3*x^3)+(y+3*y^2+3*y^3)))
  dsimp only at hz
  refine ⟨z,by dsimp only; rw [hz,add_neg_cancel],?_⟩
  intro w hw
  apply (full e).1
  dsimp only
  rw [hz]
  linear_combination hw

lemma local_count (e : ℕ) :
    ((univ : Finset (ZMod (3^e) × ZMod (3^e) × ZMod (3^e))).filter fun p =>
      (p.1+3*p.1^2+3*p.1^3) + (p.2.1+3*p.2.1^2+3*p.2.1^3) +
      (p.2.2+3*p.2.2^2+3*p.2.2^3) = 0).card = (3^e)^2 := by
  have hn : (univ : Finset (ZMod (3^e) × ZMod (3^e))).card = (3^e)^2 := by
    rw [card_univ,Fintype.card_prod,ZMod.card,pow_two]
  refine Eq.trans ?_ hn
  refine card_bij (fun p _ => (p.1,p.2.1)) (fun _ _ => mem_univ _) ?_ ?_
  · rintro ⟨x,y,z⟩ hp ⟨x',y',w⟩ hq he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h := (unique_third e x y).unique (mem_filter.mp hp).2 (mem_filter.mp hq).2
    change z = w at h
    subst w; rfl
  · rintro ⟨x,y⟩ _
    obtain ⟨z,hz,_⟩ := unique_third e x y
    exact ⟨(x,y,z),mem_filter.mpr ⟨mem_univ _,hz⟩,rfl⟩

-- Divisor parametrization of the pairs in the second estimate. For a
-- fixed v, try divisors 2+3s of 9v+2. Each s allows at most one unordered
-- pair because the square of the difference is then determined.
lemma pair_constraints (a b : ℤ) :
    let s := a+b
    let v := (a+3*a^2+3*a^3)+(b+3*b^2+3*b^3)
    (2+3*s) ∣ 9*v+2 ∧
      4*v = 4*s+6*s^2+3*s^3 + 3*(2+3*s)*(a-b)^2 := by
  dsimp only
  constructor
  · exact ⟨(1+3*a)^2-(1+3*a)*(1+3*b)+(1+3*b)^2,by ring⟩
  · ring

lemma pair_unique (a b c d : ℤ) (hs : a+b=c+d)
    (hv : (a+3*a^2+3*a^3)+(b+3*b^2+3*b^3)=(c+3*c^2+3*c^3)+(d+3*d^2+3*d^3)) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h := (pair_constraints a b).2
  have h' := (pair_constraints c d).2
  rw [hs,hv] at h
  have ht : 3*(2+3*(c+d))≠0 := by omega
  have he : (a-b)^2=(c-d)^2 := mul_left_cancel₀ ht (add_left_cancel (h.symm.trans h'))
  have hp : ((a-b)-(c-d))*((a-b)+(c-d))=0 := by linear_combination he
  rcases mul_eq_zero.mp hp with hp|hp <;> omega

-- Pair reduction. For a residual r, single out points with 4|r| ≤ c^2.
-- At most one c works for fixed a and b. All other points of residual
-- size ≤ s^2 number O(s^3), uniformly in the ambient box. Sum the
-- reciprocal squares over dyadic s to obtain an absolute constant.

lemma small_F {B x : ℤ} (hB : 0 < B) (hx : |2*x| < B) :
    |x+3*x^2+3*x^3| < B^3 := by
  have hb : |1+3*x| < 2*B := by
    rw [abs_lt] at hx ⊢
    omega
  have h3 : |(1+3*x)^3| < (2*B)^3 := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ hb (abs_nonneg _) (by decide)
  rw [shifted,abs_lt] at h3
  rw [abs_lt]
  constructor <;> linarith [show 0 < B^3 by positivity]

lemma lower_linear (x : ℤ) : 4*x^2 ≤ (1+3*x)^2 := by
  rcases (show x ≤ -1 ∨ 0 ≤ x by omega) with h|h
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x+1 ≤ 0 by omega) (show 5*x+1 ≤ 0 by omega)]
  · nlinarith

lemma separation (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3) {x y : ℤ}
    (hne : x ≠ y) : x^2+y^2 ≤ 2*|F x - F y| := by
  rw [hF,hF,gap,abs_mul]
  have h : x^2+y^2 ≤ 2*(1+3*(x+y+x^2+x*y+y^2)) := by
    linarith only [lower_linear x, lower_linear y, sq_nonneg (2+3*x+3*y),sq_nonneg x,sq_nonneg y]
  have h1 : (1:ℤ) ≤ |x-y| := by rw [le_abs]; omega
  have h2 := le_abs_self (1+3*(x+y+x^2+x*y+y^2))
  have hh := mul_le_mul_of_nonneg_left h1 (abs_nonneg (1+3*(x+y+x^2+x*y+y^2)))
  linarith only [h,hh,h2]

lemma near_unique (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3) {u x y : ℤ}
    (hx : 4*|F x+u| ≤ x^2) (hy : 4*|F y+u| ≤ y^2) : x=y := by
  by_contra hn
  have hh := separation F hF hn
  have h1 : |F x-F y| ≤ |F x+u|+|F y+u| := by
    simpa only [add_sub_add_right_eq_sub] using abs_sub (F x+u) (F y+u)
  have h2 : 0 < x^2+y^2 := by
    by_cases hx' : x=0
    · subst x
      have : y ≠ 0 := Ne.symm hn
      positivity
    · positivity
  linarith only [h1,hx,hy,h2,hh]

lemma noncancel (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    (a b : ℤ) : 2*(a^2+b^2) ≤ |9*(F a+F b)+2| := by
  let G := (1+3*a)^2-(1+3*a)*(1+3*b)+(1+3*b)^2
  have he : 9*(F a+F b)+2 = (2+3*(a+b))*G := by
    unfold G
    rw [hF,hF]
    ring
  rw [he,abs_mul]
  have h1 : 2*(a^2+b^2) ≤ G := by
    unfold G
    linarith only [lower_linear a,lower_linear b,sq_nonneg ((1+3*a)-(1+3*b))]
  have h2 : (1:ℤ) ≤ |2+3*(a+b)| := by rw [le_abs]; omega
  have hp := mul_le_mul_of_nonneg_right h2 (abs_nonneg G)
  linarith only [h1,hp,le_abs_self G]

lemma close_coord {x r s : ℤ} (hs : 1 ≤ s)
    (hr : |r| ≤ s^2) (hf : x^2 < 4*|r|) : x ∈ Icc (-(2*s)) (2*s) := by
  rw [mem_Icc]
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

lemma other_coord (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    {a b c s : ℤ} (hs : 1 ≤ s)
    (hr : |F a+F b+F c| ≤ s^2)
    (hf : c^2 < 4*|F a+F b+F c|) : b ∈ Icc (-(30*s^2)) (30*s^2) := by
  have hc := mem_Icc.mp (close_coord hs hr hf)
  have hcl : |c| ≤ 2*s := abs_le.mpr hc
  have hcc : |F c| < (5*s)^3 := by
    rw [hF]
    apply small_F (by omega)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    omega
  have hh := noncancel F hF a b
  have hb : 2*b^2 ≤ 9*(s^2+(5*s)^3)+2 := by
    have h0 : |F a + F b| ≤ s^2+(5*s)^3 := by
      rw [abs_le] at hr ⊢
      rw [abs_lt] at hcc
      omega
    rw [abs_le] at h0
    have ha : 0 ≤ a^2 := sq_nonneg _
    have hh' : |9*(F a+F b)+2| ≤ 9*(s^2+(5*s)^3)+2 := by rw [abs_le];omega
    omega
  have h1 : s^2 ≤ s^4 := pow_le_pow_right₀ hs (by decide)
  have h2 : s^3 ≤ s^4 := pow_le_pow_right₀ hs (by decide)
  have h3 : 1 ≤ s^4 := one_le_pow₀ hs
  have hb' : b^2 ≤ (30*s^2)^2 := by linarith only [h1,h2,h3,hb]
  rw [mem_Icc]
  constructor <;> by_contra! h <;> nlinarith [sq_nonneg s]

lemma last_coord (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    {a b c s : ℤ} (hs : 1 ≤ s)
    (hr : |F a+F b+F c| ≤ s^2)
    (ha : a^2 < 4*|F a+F b+F c|) (hc : c^2 < 4*|F a+F b+F c|) :
    b ∈ Icc (-(6*s)) (6*s) := by
  have hh (x : ℤ) (hx : x^2 < 4*|F a+F b+F c|) : |F x| < (5*s)^3 := by
    have := mem_Icc.mp (close_coord hs hr hx)
    rw [hF]
    exact small_F (by omega) (by rw [abs_lt];omega)
  have h1 := abs_lt.mp (hh a ha)
  have h2 := abs_lt.mp (hh c hc)
  rw [abs_le] at hr
  have h3 : s^2 ≤ s^3 := pow_le_pow_right₀ hs (by decide)
  have h4 : 1 ≤ s^3 := one_le_pow₀ hs
  have hb : |1+3*b| ≤ 15*s := by
    by_contra! hn
    have hx := pow_lt_pow_left₀ hn (show 0 ≤ 15*s by omega) (by decide : 3 ≠ 0)
    rw [← abs_pow,shifted,← hF] at hx
    rcases le_total 0 (1+9*F b) with he|he
    · rw [abs_of_nonneg he] at hx
      linarith only [h1,h2,hr,h3,h4,hx]
    · rw [abs_of_nonpos he] at hx
      linarith only [h1,h2,hr,h3,h4,hx]
  rw [mem_Icc]
  rw [abs_le] at hb
  omega

lemma off_card (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    (r : ℤ × ℤ × ℤ → ℤ) (hr : ∀ p, r p = F p.1 + F p.2.1 + F p.2.2)
    (s : ℤ) (hs : 1 ≤ s) (T : Finset (ℤ × ℤ × ℤ))
    (hT : ∀ p ∈ T, |r p| ≤ s^2 ∧ p.2.2^2 < 4*|r p|) :
    (T.card:ℤ) ≤ 640*s^3 := by
  let P := fun p : ℤ × ℤ × ℤ => 4*|r p| ≤ p.1^2
  let J := Icc (-(2*s)) (2*s)
  let L := Icc (-(6*s)) (6*s)
  let W := Icc (-(30*s^2)) (30*s^2)
  have h₁ : (T.filter P).card ≤ (W ×ˢ J).card := by
    refine card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · intro p hp
      obtain ⟨h,h'⟩ := hT p (mem_filter.mp hp).1
      rw [hr] at h h'
      exact mem_product.mpr ⟨other_coord F hF hs h h',close_coord hs h h'⟩
    · rintro ⟨a,b,c⟩ hp ⟨d,e,f⟩ hq he
      change (b,c) = (e,f) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have i := (mem_filter.mp hp).2
      have j := (mem_filter.mp hq).2
      simp only [P,hr,add_assoc] at i j
      rw [near_unique F hF i j]
  have h₂ : (T.filter (fun p => ¬ P p)).card ≤ (J ×ˢ (L ×ˢ J)).card := by
    apply card_le_card
    intro p hp
    obtain ⟨h,h'⟩ := hT p (mem_filter.mp hp).1
    have ha : p.1^2 < 4*|r p| := lt_of_not_ge (mem_filter.mp hp).2
    rw [hr] at h h' ha
    exact mem_product.mpr ⟨close_coord hs h ha,
        mem_product.mpr ⟨last_coord F hF hs h ha h',close_coord hs h h'⟩⟩
  have h₃ : T.card ≤ W.card*J.card+J.card*(L.card*J.card) := by
    rw [← card_filter_add_card_filter_not P]
    simp only [card_product] at h₁ h₂
    exact Nat.add_le_add h₁ h₂
  have hJ : (J.card:ℤ) ≤ 5*s := by unfold J; rw [Int.card_Icc];omega
  have hL : (L.card:ℤ) ≤ 13*s := by unfold L; rw [Int.card_Icc];omega
  have hW : (W.card:ℤ) ≤ 61*s^2 := by
    have : 1 ≤ s^2 := one_le_pow₀ hs
    unfold W
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ (W.card:ℤ)*J.card+J.card*(L.card*J.card) := by exact_mod_cast h₃
    _ ≤ 61*s^2*(5*s)+(5*s)*(13*s*(5*s)) := by gcongr
    _ ≤ _ := by ring_nf; nlinarith [show 0 ≤ s^3 by positivity]

lemma off_weight (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    (r : ℤ × ℤ × ℤ → ℤ) (hr : ∀ p, r p = F p.1 + F p.2.1 + F p.2.2)
    (w : ℤ → ℝ) (hw : ∀ x, w x ≤ 1/(x:ℝ)^2)
    (T : Finset (ℤ × ℤ × ℤ)) (hT : ∀ p ∈ T, p.2.2^2 < 4*|r p|) :
    ∑ p ∈ T, w (r p) ≤ 11000 := by
  have part (s : ℤ) (hs : 1 ≤ s) (A : Finset (ℤ × ℤ × ℤ))
      (hA : ∀ p ∈ A, s^2 ≤ |r p| ∧ |r p| ≤ (2*s)^2 ∧ p.2.2^2 < 4*|r p|) :
      ∑ p ∈ A, w (r p) ≤ 5120/(s:ℝ) := by
    have hc : (A.card:ℝ) ≤ 640*(2*(s:ℝ))^3 := by
      exact_mod_cast off_card F hF r hr (2*s) (by omega) A (fun p hp => (hA p hp).2)
    have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
    calc
      _ ≤ ∑ _p ∈ A, 1/((s:ℝ)^2)^2 := by
        refine sum_le_sum fun p hp => (hw _).trans ?_
        have hx : (s:ℝ)^2 ≤ |(r p:ℝ)| := by exact_mod_cast (hA p hp).1
        rw [← sq_abs (r p:ℝ)]
        gcongr
      _ = (A.card:ℝ) * (1/((s:ℝ)^2)^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 640*(2*(s:ℝ))^3 * (1/((s:ℝ)^2)^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; ring
  have bound (n : ℕ) : ∀ U ⊆ T, (∀ p ∈ U, |r p| ≤ ((2:ℤ)^n)^2) →
      ∑ p ∈ U, w (r p) ≤ 11000-10240/(2:ℝ)^n := by
    induction n with
    | zero =>
      intro U hu h
      have hc : (U.card:ℝ) ≤ 640 := by
        have h' := off_card F hF r hr 1 (by decide) U (fun p hp =>
          ⟨by simpa using h p hp, hT p (hu hp)⟩)
        norm_num at h'
        exact_mod_cast h'
      calc
        _ ≤ ∑ _p ∈ U, (1:ℝ) := by
          apply sum_le_sum
          intro p hp
          have h1 := hT p (hu hp)
          have h2 : (1:ℤ) ≤ |r p| := by have := sq_nonneg p.2.2; omega
          have h3 : (1:ℝ) ≤ |(r p:ℝ)| := by exact_mod_cast h2
          exact (hw _).trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
            (by rw [← sq_abs];exact one_le_pow₀ h3) |>.trans (by norm_num))
        _ ≤ _ := by simp; linarith
    | succ n ih =>
      intro U hu h
      let P := fun p => |r p| ≤ ((2:ℤ)^n)^2
      have ha := ih (U.filter P) ((filter_subset _ _).trans hu) (fun p hp => (mem_filter.mp hp).2)
      have hb := part (2^n) (one_le_pow₀ (by decide)) (U.filter (fun p => ¬P p)) (by
        intro p hp
        obtain ⟨hp',hp''⟩ := mem_filter.mp hp
        exact ⟨le_of_not_ge hp'',by rw [← pow_succ']; exact h p hp', hT p (hu hp')⟩)
      push_cast at hb
      rw [← sum_filter_add_sum_filter_not U P]
      refine (add_le_add ha hb).trans ?_
      rw [pow_succ]
      apply le_of_eq
      field_simp
      ring
  let n := ∑ p ∈ T, (r p).natAbs
  have hh (p) (hp : p ∈ T) : |r p| ≤ ((2:ℤ)^n)^2 := by
    have h1 : (r p).natAbs ≤ n := single_le_sum (f:=fun p => (r p).natAbs) (fun _ _ => Nat.zero_le _) hp
    have h2 : n < (2:ℕ)^n := Nat.lt_pow_self (by decide)
    have h3 := (h1.trans h2.le).trans (Nat.le_self_pow (by decide : 2 ≠ 0) (2^n))
    rw [← Int.natCast_natAbs]
    exact_mod_cast h3
  exact (bound n T (Subset.refl _) hh).trans (sub_le_self _ (by positivity))

lemma root_calc (v b : ℤ) (hb : 0 ≤ b) (h : 3*b^3 ≤ |v|)
    (h' : |v| < 3*(b+1)^3) : (Nat.nthRoot 3 (v.natAbs/3) : ℤ) = b := by
  let k := b.toNat
  have he : (k:ℤ) = b := Int.toNat_of_nonneg hb
  rw [← he,← Int.natCast_natAbs] at h h'
  have h1 : 3*k^3 ≤ v.natAbs := by exact_mod_cast h
  have h2 : v.natAbs < 3*(k+1)^3 := by exact_mod_cast h'
  have h3 : k ≤ Nat.nthRoot 3 (v.natAbs/3) :=
    (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by omega)
  have h4 : Nat.nthRoot 3 (v.natAbs/3) < k+1 :=
    (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr (by omega)
  omega

lemma accurate_root (v c : ℤ) (h : 4*|v+(c+3*c^2+3*c^3)| ≤ c^2) :
    let t : ℤ := Nat.nthRoot 3 (v.natAbs/3)
    c = if v ≤ 0 then t else -1-t := by
  intro t
  have hh := le_abs_self (v+(c+3*c^2+3*c^3))
  have hh' := neg_le_abs (v+(c+3*c^2+3*c^3))
  have h1 : 3*c^3 ≤ -v := by
    rcases (show c ≤ -1 ∨ 0 ≤ c by omega) with hn|hn
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show c+1 ≤ 0 by omega) (show c ≤ 0 by omega)]
    · nlinarith
  have h2 : -v < 3*(c+1)^3 := by
    nlinarith [sq_nonneg (23*c+16)]
  by_cases hc : 0 ≤ c
  · have hv : v ≤ 0 := by linarith only [h1,show 0 ≤ c^3 by positivity]
    rw [if_pos hv]
    exact (root_calc v c hc (by rw [abs_of_nonpos hv];exact h1)
        (by rw [abs_of_nonpos hv];exact h2)).symm
  · have hn : c+1 ≤ 0 := by omega
    have hv : 0 < v := by nlinarith only [h2,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c+1)) hn]
    have he : t = -c-1 := by
      apply root_calc v _ (by omega)
      · rw [abs_of_pos hv]
        linarith only [h2]
      · rw [abs_of_pos hv]
        have hm : -v > 3*c^3 := by
          have hc' : c ≤ -1 := by omega
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (show c+1 ≤ 0 by omega) (show c ≤ 0 by omega)]
        linarith only [hm]
    rw [if_neg (by omega : ¬v ≤ 0)]
    omega

lemma select_pairs (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    (r : ℤ × ℤ × ℤ → ℤ) (hr : ∀ p, r p = F p.1 + F p.2.1 + F p.2.2)
    (w : ℤ → ℝ) (hw : ∀ x, w x ≤ 1/(x:ℝ)^2) (h0 : ∀ x, 0 ≤ w x)
    (I : Finset ℤ) :
    let g := fun a b =>
      let v := F a + F b
      let t : ℤ := Nat.nthRoot 3 (v.natAbs/3)
      if v ≤ 0 then t else -1-t
    (∑ p ∈ I ×ˢ (I ×ˢ I), w (r p)) ≤
      (∑ a ∈ I, ∑ b ∈ I, w (F a + F b + F (g a b))) + 11000 := by
  intro g
  let P := fun p : ℤ × ℤ × ℤ => 4*|r p| ≤ p.2.2^2
  let T := I ×ˢ (I ×ˢ I)
  have hg (a b c : ℤ) (h : P (a,b,c)) : c = g a b := by
    apply accurate_root (F a+F b) c
    rw [← hF c]
    simpa only [P,hr] using h
  let π₁ := fun p : ℤ × ℤ × ℤ => (p.1,p.2.1)
  let V := fun u : ℤ × ℤ => w (F u.1 + F u.2 + F (g u.1 u.2))
  have sub : (T.filter P).image π₁ ⊆ I ×ˢ I := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    have h := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨h.1,(mem_product.mp h.2).1⟩
  have inj : Set.InjOn π₁ ↑(T.filter P) := by
    rintro ⟨a,b,c⟩ hp ⟨d,e,f⟩ hq h
    change (a,b)=(d,e) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [hg a b c (mem_filter.mp hp).2,hg a b f (mem_filter.mp hq).2]
  rw [← sum_filter_add_sum_filter_not T P]
  refine add_le_add ?_ (off_weight F hF r hr w hw _ (fun p hp => lt_of_not_ge (mem_filter.mp hp).2))
  calc
    _ = ∑ u ∈ (T.filter P).image π₁, V u := by
      rw [sum_image inj]
      refine sum_congr rfl ?_
      rintro ⟨a,b,c⟩ h
      simp only [V,π₁,hr,hg a b c (mem_filter.mp h).2]
    _ ≤ ∑ u ∈ I ×ˢ I, V u := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => h0 _)
    _ = _ := by rw [sum_product]

-- The selected frequency weight integrates to one at zero. At all
-- other frequencies it gives the explicit inverse-square kernel.

open Real MeasureTheory
lemma third_cos (n : ℤ) :
    Real.cos (2*π*n*(1/3)) = if 3∣n then 1 else -(1/2:ℝ) := by
  have h : Real.cos (2*π/3) = -(1/2:ℝ) := by
    rw [show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  split
  next hd =>
    obtain ⟨r,rfl⟩ := hd
    push_cast
    rw [show 2*π*(3*(r:ℝ))*(1/3) = r*(2*π) by ring,Real.cos_int_mul_two_pi]
  next hn =>
    obtain ⟨r,hr⟩ : ∃ r : ℤ, n=1+3*r ∨ n= -1+3*r := by
      refine ⟨(n+1)/3,?_⟩
      omega
    rcases hr with rfl|rfl
    · push_cast
      rw [show 2*π*(1+3*(r:ℝ))*(1/3)=2*π/3+r*(2*π) by ring,
        Real.cos_add_int_mul_two_pi,h]
    · push_cast
      rw [show 2*π*(-1+3*(r:ℝ))*(1/3)= -(2*π/3)+r*(2*π) by ring,
        Real.cos_add_int_mul_two_pi,Real.cos_neg,h]

lemma integrate_wave (u : ℝ) (hu : u ≠ 0) :
    (∫ t : ℝ in 0..1/3, (1/3-t)*Real.cos (u*t)) =
      (1-Real.cos (u*(1/3)))/u^2 := by
  let G := fun t : ℝ => (1/3-t)*Real.sin (u*t)/u - Real.cos (u*t)/u^2
  have hG (t : ℝ) : HasDerivAt G ((1/3-t)*Real.cos (u*t)) t := by
    have h := (hasDerivAt_id' t).const_mul u
    have hh := (((hasDerivAt_const t (1/3:ℝ)).sub (hasDerivAt_id' t)).mul h.sin).div_const u
    convert hh.sub (h.cos.div_const (u^2)) using 1
    <;> first | rfl | (simp only [Pi.sub_apply]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G]
  ring

lemma kernel (n : ℤ) :
    18 * (∫ t : ℝ in 0..1/3, (1/3-t)*Real.cos (2*π*n*t)) =
      (if n=0 then (1:ℝ) else 0) +
      27/(4*π^2) * (if 3∣n then 0 else 1/(n:ℝ)^2) := by
  by_cases hn : n=0
  · subst n
    simp only [Int.cast_zero,mul_zero,zero_mul,Real.cos_zero,mul_one,ite_true,dvd_zero]
    rw [intervalIntegral.integral_sub (f:=fun _t : ℝ => (1/3:ℝ)) (g:=fun t : ℝ => t)
        (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const,integral_id]
    norm_num
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    rw [integrate_wave _ (by positivity),third_cos,if_neg hn]
    split <;> field_simp <;> ring

lemma waves_product (a b c : ℤ) (t : ℝ) :
    let f := fun n : ℤ => Complex.exp (↑(2*π*(n:ℝ)*t) * Complex.I)
    (f a * f b * f c).re = Real.cos (2*π*((a+b+c:ℤ):ℝ)*t) := by
  intro f
  unfold f
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

lemma waves_cube (I : Finset ℤ) (F : ℤ → ℤ) (t : ℝ) :
    ((∑ x ∈ I, Complex.exp (↑(2*π*(F x:ℝ)*t) * Complex.I))^3).re =
      ∑ p ∈ I ×ˢ (I ×ˢ I), Real.cos (2*π*((F p.1+F p.2.1+F p.2.2:ℤ):ℝ)*t) := by
  let f := fun x : ℤ => Complex.exp (↑(2*π*(F x:ℝ)*t) * Complex.I)
  have e : (∑ x ∈ I, f x)^3 = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, f a * f b * f c := by
    rw [pow_succ,sq,sum_mul,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun c _ => mul_right_comm _ _ _
  change ((∑ x ∈ I, f x)^3).re = _
  rw [e]
  simp only [Complex.re_sum,sum_product]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => waves_product (F a) (F b) (F c) t

lemma integral_identity (I : Finset ℤ) (F : ℤ → ℤ)
    (r : ℤ × ℤ × ℤ → ℤ) (hr : ∀ p, r p = F p.1 + F p.2.1 + F p.2.2)
    (w : ℤ → ℝ) (hw : ∀ n, w n = if 3∣n then 0 else 1/(n:ℝ)^2) :
    18 * (∫ t : ℝ in 0..1/3, (1/3-t) *
      ((∑ x ∈ I, Complex.exp (↑(2*π*(F x:ℝ)*t) * Complex.I))^3).re) =
      (((I ×ˢ (I ×ˢ I)).filter fun p => r p=0).card:ℝ) +
        27/(4*π^2) * ∑ p ∈ I ×ˢ (I ×ˢ I), w (r p) := by
  let T := I ×ˢ (I ×ˢ I)
  let G := fun p t => (1/3-t)*Real.cos (2*π*(r p:ℝ)*t)
  have h (t : ℝ) : (1/3-t) *
      ((∑ x ∈ I, Complex.exp (↑(2*π*(F x:ℝ)*t) * Complex.I))^3).re = ∑ p ∈ T, G p t := by
    rw [waves_cube,mul_sum]
    exact sum_congr rfl fun p _ => by simp only [G,hr]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (f:=G) (by
    intro p _
    apply Continuous.intervalIntegrable
    unfold G
    fun_prop),mul_sum]
  unfold G
  simp_rw [kernel,← hw]
  rw [sum_add_distrib,← mul_sum,card_filter]
  push_cast
  rfl

lemma weighted_bound (hB : H2)
    (F : ℤ → ℤ) (hF : ∀ x, F x = x+3*x^2+3*x^3)
    (r : ℤ × ℤ × ℤ → ℤ) (hr : ∀ p, r p = F p.1 + F p.2.1 + F p.2.2)
    (w : ℤ → ℝ) (hw : ∀ n, w n = if 3∣n then 0 else 1/(n:ℝ)^2) :
    ∃ D : ℝ, ∀ n : ℕ,
      let J := Icc (-((3:ℤ)^n / 2)) ((3:ℤ)^n / 2)
      27/(4*Real.pi^2) * (∑ p ∈ J ×ˢ (J ×ˢ J), w (r p)) ≤ 2*(n:ℝ) + D := by
  obtain ⟨C,hC⟩ := hB
  refine ⟨27/(4*Real.pi^2)*(C+11000),?_⟩
  intro n J
  have h1 (x : ℤ) : w x ≤ 1/(x:ℝ)^2 := by rw [hw]; split <;> first | exact le_rfl | positivity
  have h2 (x : ℤ) : 0 ≤ w x := by rw [hw]; split <;> first | exact le_rfl | positivity
  have h3 := select_pairs F hF r hr w h1 h2 J
  dsimp only at h3
  have h4 : (∑ p ∈ J ×ˢ (J ×ˢ J), w (r p)) ≤
      (8*Real.pi^2/27)*(n:ℝ)+C+11000 := by
    apply h3.trans
    apply add_le_add_left
    simp only [hw,hF]
    exact hC n
  refine (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (27:ℝ)/(4*Real.pi^2))).trans ?_
  apply le_of_eq
  field_simp
  ring

lemma bound_count {I : Finset ℤ}
    (hf : {p : ℤ × ℤ × ℤ | p.1^3+p.2.1^3+p.2.2^3 = 3}.Finite) :
    ((I ×ˢ (I ×ˢ I)).filter fun p => (1+3*p.1)^3+(1+3*p.2.1)^3+(1+3*p.2.2)^3 = 3).card ≤
      hf.toFinset.card := by
  refine card_le_card_of_injOn (fun p => (1+3*p.1,1+3*p.2.1,1+3*p.2.2)) ?_ ?_
  · intro p hp
    exact (hf.mem_toFinset).mpr (mem_filter.mp hp).2
  · rintro ⟨a,b,c⟩ _ ⟨u,v,w⟩ _ he
    simp only [Prod.mk.injEq] at he ⊢
    omega

lemma conclude (ha : H1) (hb : H2) :
    {p : ℤ × ℤ × ℤ | p.1^3+p.2.1^3+p.2.2^3 = 3}.Infinite := by
  intro hf
  let F := fun x : ℤ => x+3*x^2+3*x^3
  let r := fun p : ℤ × ℤ × ℤ => F p.1 + F p.2.1 + F p.2.2
  let w := fun n : ℤ => if 3∣n then (0:ℝ) else 1/(n:ℝ)^2
  obtain ⟨D,hD⟩ := weighted_bound hb F (fun _ => rfl) r (fun _ => rfl) w (fun _ => rfl)
  obtain ⟨n,hn⟩ := ha ((hf.toFinset.card:ℝ)+D)
  let I := Icc (-((3:ℤ)^n / 2)) ((3:ℤ)^n / 2)
  have hcnt : (((I ×ˢ (I ×ˢ I)).filter fun p => r p=0).card:ℝ) ≤ hf.toFinset.card := by
    exact_mod_cast (card_le_card (show ((I ×ˢ (I ×ˢ I)).filter fun p => r p=0) ⊆
      ((I ×ˢ (I ×ˢ I)).filter fun p => (1+3*p.1)^3+(1+3*p.2.1)^3+(1+3*p.2.2)^3 = 3) from
      fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
        recover _ _ _ (mem_filter.mp hp).2⟩)).trans (bound_count hf)
  have he := integral_identity I F r (fun _ => rfl) w (fun _ => rfl)
  have hlt : 2*(n:ℝ)+((hf.toFinset.card:ℝ)+D) < 18 *
      (∫ t : ℝ in 0..1/3, (1/3-t) *
        ((∑ x ∈ I, Complex.exp (↑(2*π*(F x:ℝ)*t) * Complex.I))^3).re) := hn
  rw [he] at hlt
  have hfinal := add_le_add hcnt (hD n)
  exact (not_le.mpr hlt) (hfinal.trans (by linarith))

theorem main : H1 → H2 → OMA.R_oeis_a052276_R1.H1 := by
  intro ha hb
  exact conclude ha hb

end OMA.R_oeis_a052276_R1_H1_R1

