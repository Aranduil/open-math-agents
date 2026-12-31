import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib
/-!
# Fourteen projected levels in a bounded opposite-sided chart

Translate the common centre to zero and write -G for the common product.
A spare x maps to x-G/x. On squared ratios this is (r-1)^2/r.
Six targets with all twelve spare levels bounded cannot form a single
chain outside the unique rational cycle. A bounded branch would give
a simultaneous square test on two numbers smaller than 37.
-/
open Finset
open scoped Classical
namespace BoundedSpares


lemma step {x y : ℚ} (hx : 0 < x) (eq : y*x = (x-1)^2) :
    (y.den:ℤ) = x.num * x.den ∧ y.num = (x.num - x.den)^2 := by
  have n := Rat.num_pos.mpr hx
  have d : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have r : IsCoprime x.num x.den := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    change Nat.gcd x.num.natAbs (x.den:ℤ).natAbs = 1
    simpa only [Int.natAbs_natCast] using x.reduced
  have l : IsCoprime (x.num - x.den) x.num := by
    simpa [sub_eq_add_neg,add_comm] using r.symm.neg_left.add_mul_left_left 1
  have m : IsCoprime (x.num - x.den) (x.den:ℤ) := by
    simpa [sub_eq_add_neg] using r.add_mul_left_left (-1)
  have p := l.mul_right m
  have c : Nat.Coprime ((x.num - x.den)^2).natAbs (x.num * x.den).natAbs := by
    exact Int.isCoprime_iff_gcd_eq_one.mp (show IsCoprime ((x.num-x.den)^2) (x.num*x.den) by
      rw [sq]; exact p.mul_left p)
  have displayed : y = (((x.num - x.den)^2 : ℤ) : ℚ) / ((x.num * x.den : ℤ) : ℚ) := by
    rw [eq_div_iff (show ((x.num * x.den : ℤ) : ℚ) ≠ 0 by exact_mod_cast (mul_pos n d).ne')]
    push_cast
    rw [← x.mul_den_eq_num]
    linear_combination (x.den:ℚ)^2 * eq
  rw [displayed]
  exact ⟨Rat.den_div_eq_of_coprime (mul_pos n d) c, Rat.num_div_eq_of_coprime (mul_pos n d) c⟩

lemma exception {x y : ℚ} (hx : 0 < x) (eq : y*x = (x-1)^2)
    (a : x ≠ 1/2) (b : x ≠ 2) : y ≠ 1/2 ∧ y ≠ 2 := by
  constructor
  · intro bad
    rw [bad] at eq
    have z : (x-1/2)*(x-2)=0 := by linarith
    exact (mul_ne_zero (sub_ne_zero.mpr a) (sub_ne_zero.mpr b)) z
  · intro bad
    have e := (step hx eq).1
    rw [bad, show ((2:ℚ).den:ℤ) = 1 by decide] at e
    have n := Rat.num_pos.mpr hx
    have d : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
    have m : x.num = 1 := by nlinarith
    rw [m,one_mul] at e
    have unit : x = 1 := by
      rw [← x.num_div_den,m,show x.den = 1 by omega]
      norm_num
    rw [bad,unit] at eq
    norm_num at eq


abbrev Pair := ℤ × ℤ

def data (x : ℚ) : Pair := (x.num,x.den)
def nextP (p : Pair) : Pair := ((p.1-p.2)^2,p.1*p.2)
def ht (p : Pair) : ℤ := p.1+p.2

lemma advance {x y : ℚ} (hx : 0 < x) (eq : y*x=(x-1)^2) : data y=nextP (data x) :=
  Prod.ext (step hx eq).2 (step hx eq).1

lemma estimate (p : Pair) : (ht p)^2 ≤ 4*ht (nextP p) := by
  simp only [ht,nextP]
  nlinarith [sq_nonneg (p.1-p.2)]

lemma shrink (p : Pair) (k n : ℤ) (pk : ht (nextP p) ≤ k) (bound : 4*k < (n+1)^2) (nn : 0≤n) :
    ht p ≤ n := by
  by_contra! bad
  have cmp : n+1 ≤ ht p := bad
  nlinarith [estimate p]

def special (p : Pair) : Prop := p.1=p.2 ∨ p.1=2*p.2 ∨ p.2=2*p.1
instance (p : Pair) : Decidable (special p) := by unfold special;infer_instance

def two (p : Pair) := nextP (nextP p)
def three (p : Pair) := nextP (two p)
def five (p : Pair) := two (three p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma short_table : ∀ a b : Fin 17,
    let p := ((a.val:ℤ),(b.val:ℤ))
    0 < p.1 → 0 < p.2 → ¬special p → 426888 < ht (five p) ∧
      ((2*a.val*b.val).sqrt^2=2*a.val*b.val → 426888 < ht (three p)) := by
  decide +kernel

lemma high (x : ℚ) (hx : 0 < x) (ne : x≠1) (n₁ : x≠1/2) (n₂ : x≠2) :
    426888 < ht (five (data x)) ∧
    (IsSquare (2*x) → 426888 < ht (three (data x))) := by
  have n := Rat.num_pos.mpr hx
  have d : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
  by_cases large : 16 < ht (data x)
  · have lower : 426888 < ht (three (data x)) := by
      by_contra! bad
      have a := shrink _ _ 1306 bad (by decide) (by decide)
      have b := shrink _ _ 72 a (by decide) (by decide)
      exact large.not_ge (shrink _ _ 16 b (by decide) (by decide))
    refine ⟨?_,fun _ => lower⟩
    by_contra! bad
    have a := shrink _ _ 1306 bad (by decide) (by decide)
    have b := shrink _ _ 72 a (by decide) (by decide)
    exact lower.not_ge (le_trans b (by decide))
  have lim : x.num + x.den ≤ 16 := le_of_not_gt large
  let a : Fin 17 := ⟨x.num.natAbs,by omega⟩
  let b : Fin 17 := ⟨x.den,by omega⟩
  have pa : (a.val:ℤ)=x.num := by dsimp only [a];omega
  have pb : (b.val:ℤ)=(x.den:ℤ) := rfl
  have res := short_table a b
  dsimp only at res
  rw [pa,pb] at res
  have ns : ¬special (data x) := by
    simp only [special,data]
    have e := x.mul_den_eq_num
    rintro (h|h|h)
    · apply ne
      apply mul_right_cancel₀ (show (x.den:ℚ)≠0 by positivity)
      rw [e,h,one_mul,Int.cast_natCast]
    · apply n₂
      apply mul_right_cancel₀ (show (x.den:ℚ)≠0 by positivity)
      rw [e,h]
      push_cast
      rfl
    · apply n₁
      apply mul_right_cancel₀ (show (x.den:ℚ)≠0 by positivity)
      rw [e]
      have h' : (x.den:ℚ)=2*x.num := by exact_mod_cast h
      linarith
  obtain ⟨big,low⟩ := res n d ns
  refine ⟨big,fun sq => low ?_⟩
  have qq : IsSquare ((↑(2*a.val*b.val) : ℚ)) := by
    have e : ((↑(2*a.val*b.val) : ℚ))=2*x*(x.den:ℚ)^2 := by
      have px : (a.val:ℚ)=x.num := by exact_mod_cast pa
      push_cast
      rw [px,← x.mul_den_eq_num]
      dsimp only [b]
      ring
    rw [e]
    exact sq.mul (IsSquare.sq _)
  obtain ⟨z,h⟩ := Rat.isSquare_natCast_iff.mp qq
  rw [h,← pow_two,Nat.sqrt_eq']

def discr (a b : ℕ) := (4*((a:ℤ)^2-(b:ℤ)^2)^2 + (a:ℤ)^2*(b:ℤ)^2).toNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma no_table : ∀ a b : Fin 37, 0 < a.val → 0 < b.val → a≠b →
    (discr a.val b.val).sqrt^2 ≠ discr a.val b.val := by
  decide +kernel

lemma no_branch (x y u : ℚ) (hx : 0<x) (hy : 0<y) (hu : 0<u)
    (h₁ : u*x=(x-1)^2) (h₂ : u⁻¹*y=(y-1)^2) (small : ht (data u)≤426888) : False := by
  have px := Rat.num_pos.mpr hx
  have pd : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have pu := Rat.num_pos.mpr hu
  obtain ⟨e,f⟩ := step hx h₁
  obtain ⟨i,j⟩ := step hy h₂
  rw [Rat.den_inv_of_ne_zero hu.ne'] at i
  have k : (u⁻¹).num=(u.den:ℤ) := by
    rw [Rat.num_inv,Int.sign_eq_one_iff_pos.mpr pu,one_mul]
  rw [k] at j
  have pos : (u.num.natAbs:ℤ)=u.num := by omega
  rw [pos] at i
  have prod : x.num.natAbs*x.den=(y.num-y.den).natAbs^2 := by
    have h := congrArg Int.natAbs (e.symm.trans j)
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] using h
  have g : IsUnit (gcd x.num.natAbs x.den) := by
    change IsUnit (Nat.gcd _ _)
    rw [x.reduced]
    exact isUnit_one
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow g prod
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (b:=x.num.natAbs) (a:=x.den)
    (by rw [gcd_comm];exact g) ((mul_comm _ _).trans prod)
  have aa : x.num=(a:ℤ)^2 := by
    have ap : (x.num.natAbs:ℤ)=x.num := by omega
    rw [← ap,ha]
    push_cast
    rfl
  have bb : (x.den:ℤ)=(b:ℤ)^2 := by exact_mod_cast hb
  have large : x.num+x.den ≤ 1306 := shrink (data x) 426888 1306 (by
    rw [← advance hx h₁]
    exact small) (by decide) (by decide)
  have lt₁ : (a:ℤ)<37 := by nlinarith
  have lt₂ : (b:ℤ)<37 := by nlinarith
  have hne : a≠b := by
    intro eq
    rw [eq] at aa
    rw [f,aa,bb,sub_self] at pu
    norm_num at pu
  have test := no_table ⟨a,by omega⟩ ⟨b,by omega⟩
    (by change 0<a;by_contra! bad;have : a=0 := Nat.eq_zero_of_le_zero bad;subst a;norm_num at aa;omega)
    (by change 0<b;by_contra! bad;have : b=0 := Nat.eq_zero_of_le_zero bad;subst b;norm_num at bb)
    (fun eq => hne (congrArg Fin.val eq))
  have eq : discr a b=(y.num+y.den).natAbs^2 := by
    have h : 4*((a:ℤ)^2-(b:ℤ)^2)^2+(a:ℤ)^2*(b:ℤ)^2=(y.num+y.den)^2 := by
      rw [← aa,← bb,← e,← f,i,j]
      ring
    rw [discr,h]
    have q := Int.natAbs_pow (y.num+y.den) 2
    have := sq_nonneg (y.num+y.den)
    omega
  apply test
  change (discr a b).sqrt^2=discr a b
  rw [eq,Nat.sqrt_eq']

open Function

lemma chain (f : ℚ → ℚ) (score : ℚ → ℤ) (A : ℚ → Pair) (U : Finset ℚ)
    (unique : ∀ x ∈ U, f x ∉ U → ∀ y ∈ U, f y ∉ U → x=y)
    (inj : ∀ x ∈ U, ∀ y ∈ U, f x ∈ U → f x=f y → x=y)
    (moves : ∀ x ∈ U, f x ∈ U →
      nextP (A x) = A (f x) ∧ score x<score (f x) ∧ ht (A x)≤426888)
    (n : ℕ) (size : n+1≤U.card) :
    ∃ x ∈ U, (n=0 ∨ f x∈U) ∧ ∃ y ∈ U, nextP^[n] (A x)=A y ∧
      ∀ p, nextP p=A x → ht p≤426888 → ht (nextP^[n] p)≤426888 := by
  induction n generalizing U with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp size
    exact ⟨x,hx,Or.inl rfl,x,hx,rfl,fun _ _ h => h⟩
  | succ n ih =>
    obtain ⟨z,hz,top⟩ := exists_max_image U score (card_pos.mp (by omega))
    have out : f z ∉ U := fun h => (moves z hz h).2.1.not_ge (top _ h)
    have inner (x) (hx : x ∈ U.erase z) : f x ∈ U := by
      by_contra h
      exact (mem_erase.mp hx).1 (unique x (mem_erase.mp hx).2 h z hz out)
    have to_z (x) (hx : x ∈ U.erase z) (h : f x ∉ U.erase z) : f x=z :=
      Classical.byContradiction fun ne => h (mem_erase.mpr ⟨ne,inner x hx⟩)
    obtain ⟨x,hx,_,y,hy,eq,_⟩ := ih (U.erase z)
      (fun x hx bad y hy bad' => inj x (mem_erase.mp hx).2 y (mem_erase.mp hy).2
        (inner _ hx) ((to_z x hx bad).trans (to_z y hy bad').symm))
      (fun x hx y hy h => inj x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 (mem_erase.mp h).2)
      (fun x hx h => moves x (mem_erase.mp hx).2 (mem_erase.mp h).2)
      (by rw [card_erase_of_mem hz];omega)
    have endStep := moves y (mem_erase.mp hy).2 (inner y hy)
    refine ⟨x,(mem_erase.mp hx).2,Or.inr (inner _ hx),f y,inner y hy,?_,?_⟩
    · rw [iterate_succ_apply',eq,endStep.1]
    · intro p hp _
      rw [iterate_succ_apply,hp,eq]
      exact endStep.2.2

def ratio (G x : ℚ) := x^2/G

lemma jump (G x y : ℚ) (g : 0<G) (e : x*(y-x)= -G) :
    0<ratio G x ∧ ratio G y*ratio G x=(ratio G x-1)^2 := by
  have nz := left_ne_zero_of_mul (e.trans_ne (neg_ne_zero.mpr g.ne'))
  unfold ratio
  refine ⟨div_pos (sq_pos_of_ne_zero nz) g,?_⟩
  field_simp
  linear_combination (y*x+x^2-G)*e

lemma rise {x y : ℚ} (pos : 0<x) (ne : x≠1/2) (ne' : x≠2)
    (eq : y*x=(x-1)^2) : ht (data x) < ht (data y) ∨ x=1 := by
  rw [advance pos eq]
  have p := Rat.num_pos.mpr pos
  have d : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  by_cases a : 4 < ht (data x)
  · left
    nlinarith [estimate (data x)]
  have lim : x.num+x.den ≤ 4 := le_of_not_gt a
  have h : x.num=x.den ∨ x.num=2*x.den ∨ 2*x.num=x.den ∨
      x.num=3 ∧ x.den=1 ∨ x.num=1 ∧ x.den=3 := by omega
  rcases h with h|h|h|⟨h,k⟩|⟨h,k⟩
  · right
    rw [← x.num_div_den,h]
    push_cast
    exact div_self (by positivity)
  · exfalso
    apply ne'
    rw [← x.num_div_den,h]
    push_cast
    field_simp
  · exfalso
    apply ne
    have f : 2*(x.num:ℚ)=x.den := by exact_mod_cast h
    rw [← x.num_div_den]
    field_simp
    linarith
  · left
    norm_num [ht,nextP,data,h,k]
  · left
    norm_num [ht,nextP,data,h,k]

lemma no_two {x y : ℚ} (hx : 0 < x) (eq : y*x = (x-1)^2) : y ≠ 2 := by
  intro bad
  have e := (step hx eq).1
  rw [bad, show ((2:ℚ).den:ℤ) = 1 by decide] at e
  have n := Rat.num_pos.mpr hx
  have d : 0 < (x.den:ℤ) := by exact_mod_cast x.den_pos
  have m : x.num = 1 := by nlinarith
  rw [m,one_mul] at e
  have unit : x = 1 := by
    rw [← x.num_div_den,m,show x.den = 1 by omega]
    norm_num
  rw [bad,unit] at eq
  norm_num at eq

lemma reciprocal (G x y : ℚ) (g : 0<G) (e : x*y= -G) :
    ratio G y = (ratio G x)⁻¹ := by
  have nz := left_ne_zero_of_mul (e.trans_ne (neg_ne_zero.mpr g.ne'))
  unfold ratio
  field_simp
  linear_combination (x*y-G)*e

set_option maxHeartbeats 1400000 in
lemma double_escape (C : Finset ℚ) (L G : ℚ) (size : C.card=6) (g : 0<G)
    (pred : ∀ t ∈ C, ∃ x : ℚ, x*(t-L-x)= -G)
    (bound : ∀ t ∈ C, ∀ x : ℚ, x*(t-L-x)= -G → ht (data (ratio G x))≤426888) :
    ∃ x ∈ C, (∀ t ∈ C, (x-L)*(t-x) ≠ -G) ∧
      ∃ y ∈ C, x ≠ y ∧ (∀ t ∈ C, (y-L)*(t-y) ≠ -G) := by
  let R := fun x => ratio G (x-L)
  let U := C.filter fun x => R x ≠ 1/2
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset C
  let f := fun x => if x=L then z else x-G/(x-L)
  have prior (t) (ht : t ∈ C) : ∃ x, 0<x ∧ R t*x=(x-1)^2 ∧
      BoundedSpares.ht (data x)≤426888 := by
    obtain ⟨x,e⟩ := pred t ht
    have j := jump G x (t-L) g e
    exact ⟨ratio G x,j.1,j.2,bound t ht x e⟩
  have nt (x) (hx : x ∈ C) : R x≠2 := by
    obtain ⟨_,pos,e,_⟩ := prior x hx
    exact no_two pos e
  have edge (x) (h : f x ∈ C) : (x-L)*(f x-L-(x-L))= -G := by
    have e : x≠L := fun q => hz (by simpa [f,q] using h)
    rw [show f x=x-G/(x-L) by simp [f,e]]
    field_simp
    ring
  have back (x) (hx : x ∈ U) (out : f x ∉ U) : ∀ t ∈ C, (x-L)*(t-x) ≠ -G := by
    intro t ht e
    have nz := left_ne_zero_of_mul (e.trans_ne (neg_ne_zero.mpr g.ne'))
    have fxt : f x=t := by
      rw [show f x=x-G/(x-L) by simp [f,sub_ne_zero.mp nz]]
      field_simp
      linarith only [e]
    apply out
    rw [fxt]
    have j := jump G (x-L) (t-L) g (by rwa [show t-L-(x-L)=t-x by ring])
    exact mem_filter.mpr ⟨ht,(exception j.1 j.2 (mem_filter.mp hx).2
      (nt x (mem_filter.mp hx).1)).1⟩
  by_contra fail
  have unique (x) (hx : x∈U) (out : f x∉U) (y) (hy : y∈U) (oy : f y∉U) : x=y := by
    by_contra ne
    exact fail ⟨x,(mem_filter.mp hx).1,back x hx out,y,(mem_filter.mp hy).1,ne,back y hy oy⟩
  have inj (x) (hx : x∈U) (y) (hy : y∈U) (h : f x∈U) (eq : f x=f y) : x=y := by
    by_contra ne
    have h' := (mem_filter.mp h).1
    have e := edge x h'
    have e' := edge y (eq ▸ h')
    rw [← eq] at e'
    have m : (x-y)*(f x-L-(x-L)-(y-L))=0 := by linear_combination e-e'
    have n := (mul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr ne)
    have recip : R y=(R x)⁻¹ := reciprocal G (x-L) (y-L) g (by
      rw [← show f x-L-(x-L)=y-L by linarith only [n]]
      exact e)
    obtain ⟨a,pa,ea,_⟩ := prior x (mem_filter.mp hx).1
    obtain ⟨b,pb,eb,_⟩ := prior y (mem_filter.mp hy).1
    rw [recip] at eb
    exact no_branch a b (R x) pa pb (jump G (x-L) _ g e).1 ea eb (bound _ h' _ e)
  let A := fun x => data (R x)
  let score := fun x => if R x=0 then (426889:ℤ) else ht (A x)
  have moves (x) (hx : x∈U) (h : f x∈U) :
      nextP (A x) = A (f x) ∧ score x < score (f x) ∧ ht (A x)≤426888 := by
    have h' := (mem_filter.mp h).1
    have e := edge x h'
    obtain ⟨p,j⟩ := jump G (x-L) _ g e
    change 0<R x at p
    change R (f x)*R x=(R x-1)^2 at j
    have b := bound _ h' _ e
    refine ⟨(advance p j).symm,?_,b⟩
    unfold score
    rw [if_neg p.ne']
    split
    · exact lt_of_le_of_lt b (by decide)
    · rename_i ne
      rcases rise p (mem_filter.mp hx).2 (nt _ (mem_filter.mp hx).1) j with lt|one
      · exact lt
      · rw [one] at j
        exact False.elim (ne (by linarith))
  have endcase (n : ℕ) (card : n+1≤U.card) (hn : n≠0) :
      ∃ p, 426888 < ht (five (data p)) ∧
        (IsSquare (2*p) → 426888 < ht (three (data p))) ∧
        ht (nextP^[n] (data p))≤426888 ∧ ∃ w : ℚ, p=ratio G w := by
    obtain ⟨x,hx,hf,_,_,_,close⟩ := chain f score A U unique inj moves n card
    have fx := (mem_filter.mp (hf.resolve_left hn)).1
    obtain ⟨w,e⟩ := pred x (mem_filter.mp hx).1
    have k := jump G w (x-L) g e
    let p := ratio G w
    have h : 0<R x := (jump G (x-L) _ g (edge x fx)).1
    have e' : R x * p=(p-1)^2 := k.2
    have ex : p ≠ 1 := by intro bad;rw [bad] at e';linarith
    have ex₁ : p≠1/2 := by
      intro eq
      rw [eq] at e'
      exact (mem_filter.mp hx).2 (by linarith)
    have ex₂ : p≠2 := by
      intro eq
      rw [eq] at e'
      exact (mem_filter.mp hx).2 (by linarith)
    have big := high p k.1 ex ex₁ ex₂
    exact ⟨p,big.1,big.2,close _ (advance k.1 e').symm (bound _ (mem_filter.mp hx).1 _ e),w,rfl⟩
  by_cases special : ∃ t∈C, R t=1/2
  · obtain ⟨t,_,cy⟩ := special
    have small : C ⊆ U ∪ {t,2*L-t} := by
      intro x hx
      by_cases ex : R x = 1/2
      · have eq : (x-L)^2/G=(t-L)^2/G := ex.trans cy.symm
        have q := (div_left_inj' g.ne').mp eq
        have roots : (x-t)*(x-(2*L-t))=0 := by linear_combination q
        exact mem_union_right _ (by simpa [sub_eq_zero] using mul_eq_zero.mp roots)
      exact mem_union_left _ (mem_filter.mpr ⟨hx,ex⟩)
    have le := (card_le_card small).trans (card_union_le _ _)
    have ub := card_insert_le t ({2*L-t}:Finset ℚ)
    rw [card_singleton] at ub
    obtain ⟨p,_,hi,lo,w,eq⟩ := endcase 3 (by omega) (by decide)
    apply (hi _).not_ge lo
    have hg : (t-L)^2/G=1/2 := cy
    have q : 2*(t-L)^2=G := by field_simp at hg;linarith
    rw [eq,ratio,← q]
    have nz : t-L ≠ 0 := fun bad => by rw [bad] at q;norm_num at q;linarith
    exact ⟨w/(t-L),by field_simp⟩
  · have eq : U=C := filter_true_of_mem (by
      intro t ht' h
      exact special ⟨t,ht',h⟩)
    obtain ⟨p,hi,_,lo,_⟩ := endcase 5 (by rw [eq,size]) (by decide)
    exact hi.not_ge lo

lemma height_of_div (x : ℚ) (hx : 0<x) (a b : ℤ)
    (eq : x=(a:ℚ)/b) (le : a.natAbs+b.natAbs≤426888) : ht (data x)≤426888 := by
  have n : a≠0 := fun bad => by rw [eq,bad] at hx;norm_num at hx
  have d : b≠0 := fun bad => by rw [eq,bad] at hx;norm_num at hx
  have den (y : ℚ) (u v : ℤ) (h : y=(u:ℚ)/v) (nv : v≠0) : y.den ≤ v.natAbs := by
    rw [h,← Rat.divInt_eq_div]
    have dv := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd u v)
    rw [Int.natAbs_natCast] at dv
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr nv) dv
  have lo := den x a b eq d
  have hi := den x⁻¹ b a (by rw [eq,inv_div]) n
  rw [Rat.den_inv_of_ne_zero hx.ne'] at hi
  unfold ht data
  dsimp only
  omega

lemma disjointFibres (C W : Finset ℚ) (L D : ℚ) (nz : D ≠ 0) :
    (↑C : Set ℚ).PairwiseDisjoint (fun t => W.filter fun x => (x-L)*(t-x)=D) := by
  intro a _ b _ ab
  apply disjoint_left.mpr
  intro x ha hb
  have ea := (mem_filter.mp ha).2
  have eb := (mem_filter.mp hb).2
  have m : x-L ≠ 0 := left_ne_zero_of_mul (ea.trans_ne nz)
  exact ab (sub_left_injective (mul_left_cancel₀ m (ea.trans eb.symm)))


set_option maxHeartbeats 1000000 in
theorem fourteen (C W : Finset ℚ) (L G : ℚ)
    (size : C.card=6) (sub : C⊆W) (g : 0<G)
    (integers : ∀ x∈W, ∃ m : ℤ, x=m)
    (width : ∀ x∈W, ∀ y∈W, x-y ≤ 426888)
    (pairs : ∀ t∈C, ∃ x∈W, ∃ y∈W, x+y=t+L ∧ (x-L)*(y-L)= -G) :
    14 ≤ W.card := by
  have prior (t) (ht : t ∈ C) : ∃ x : ℚ, x*(t-L-x)= -G := by
    obtain ⟨x,_,y,_,s,p⟩ := pairs t ht
    exact ⟨x-L,by rw [show t-L-(x-L)=y-L by linarith only [s],p]⟩
  have bound (t) (ht : t ∈ C) (w : ℚ) (e : w*(t-L-w)= -G) :
      BoundedSpares.ht (data (ratio G w))≤426888 := by
    obtain ⟨x,hx,y,hy,s,p⟩ := pairs t ht
    have fac : (w-(x-L))*(w-(y-L))=0 := by linear_combination -e + p - w*s
    have mem : w+L ∈ W ∧ t-w ∈ W := by
      rcases mul_eq_zero.mp fac with l|l
      · rw [show w+L=x by linarith only [l],show t-w=y by linarith only [s,l]]
        exact ⟨hx,hy⟩
      · rw [show w+L=y by linarith only [l],show t-w=x by linarith only [s,l]]
        exact ⟨hy,hx⟩
    obtain ⟨i,hi⟩ := integers t (sub ht)
    obtain ⟨j,hj⟩ := integers _ mem.1
    obtain ⟨k,hk⟩ := integers _ mem.2
    let a := i-k
    let b := j-i
    have aa : (a:ℚ)=w := by unfold a;push_cast;linarith only [hi,hk]
    have bb : (b:ℚ)= -(t-L-w) := by unfold b;push_cast;linarith only [hj,hi]
    have sign : 0<a*b := by
      have eq : 0 < (a:ℚ)*b := by rw [aa,bb,mul_neg,e,neg_neg];exact g
      exact_mod_cast eq
    have eq : ratio G w=(a:ℚ)/b := by
      rw [aa,bb,ratio]
      have nz := right_ne_zero_of_mul (e.trans_ne (neg_ne_zero.mpr g.ne'))
      field_simp
      linear_combination w*e
    have first : a+b≤426888 := by
      have h : (a:ℚ)+b≤426888 := by
        rw [aa,bb]
        linarith only [width _ mem.1 _ mem.2]
      exact_mod_cast h
    have second : -(a+b)≤426888 := by
      have h : -((a:ℚ)+b)≤426888 := by
        rw [aa,bb]
        linarith only [width _ mem.2 _ mem.1]
      exact_mod_cast h
    apply height_of_div _ (jump G w (t-L) g e).1 a b eq
    rcases mul_pos_iff.mp sign with ⟨_,_⟩|⟨_,_⟩ <;> omega
  obtain ⟨z,hz,off,v,hv,ne,off'⟩ := double_escape C L G size g prior bound
  let F := fun t => W.filter fun x => (x-L)*(t-x)= -G
  have enough (t) (ht : t ∈ C) : 2 ≤ (F t).card := by
    obtain ⟨x,hx,y,hy,add,prod⟩ := pairs t ht
    have diff : x ≠ y := by
      intro h
      rw [h] at prod
      exact (neg_neg_of_pos g).not_ge (prod ▸ mul_self_nonneg (y-L))
    have both : ({x,y} : Finset ℚ) ⊆ F t := by
      apply insert_subset
      · exact mem_filter.mpr ⟨hx,by rw [show t-x = y-L by linarith,prod]⟩
      · apply singleton_subset_iff.mpr
        exact mem_filter.mpr ⟨hy,by rw [show t-y = x-L by linarith,mul_comm,prod]⟩
    simpa only [card_pair diff] using card_le_card both
  have cover : C.biUnion F ⊆ (W.erase z).erase v := by
    intro x hx
    obtain ⟨t,ht,hf⟩ := mem_biUnion.mp hx
    obtain ⟨hw,eq⟩ := mem_filter.mp hf
    exact mem_erase.mpr ⟨fun e => off' t ht (e ▸ eq),
      mem_erase.mpr ⟨fun e => off t ht (e ▸ eq),hw⟩⟩
  have ub := card_le_card cover
  rw [card_biUnion (disjointFibres C W L (-G) (neg_ne_zero.mpr g.ne')),
    card_erase_of_mem (mem_erase.mpr ⟨ne.symm,sub hv⟩),card_erase_of_mem (sub hz)] at ub
  have h := (sum_le_sum enough).trans ub
  simp [size] at h
  omega

end BoundedSpares

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro C W L D size sub neg integers width pairs
  apply BoundedSpares.fourteen C W L (-D) size sub (neg_pos.mpr neg) integers width
  rwa [neg_neg]
