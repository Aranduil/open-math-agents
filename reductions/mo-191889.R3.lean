import OMAStatements.S_mo_191889
import Mathlib

/-!
按平方自由部分 b 和余因子 k 分区。小参数部分沿用上游 R1 的两张表。
在中间区间用 b³ 上的四次根确定格，大参数区间按 k 固定高斯因子。
分解、同余和取到性来自先前草稿。Lucas 下降和高斯整数引理改编自
open-math-agents reductions/mo-191889.R1.H3.R1.lean，分区接口来自
ZedingZhang 的 reductions/mo-191889.R1.lean。
数学依据为 Elkies 和 Goel 的 On Powerful Integers Expressible as Sums
of Two Coprime Fourth Powers，https://antsmath.org/ANTSXV/papers/ANTS-XV_elkies-goel.pdf 。
-/

namespace OMA.R_mo_191889_R3
open OMA.S_mo_191889

def H1 : Prop :=
  ∀ b z x y : ℕ, 1 < b → b ≤ 10000 → b ∉ ({4721, 4777, 6497, 6577, 9881} : Finset ℕ) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → b ∣ z →
    0 < x → x ≤ y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b*z^2 → b*z^2 < 3088257489493360278725196965477359217 → False

def H2 : Prop :=
  ∀ b z x y : ℕ, b ∈ ({4721, 4777, 6497, 6577, 9881} : Finset ℕ) →
    Squarefree b → (∀ p ∈ b.primeFactors, p % 8 = 1) → b ∣ z →
    0 < x → x ≤ y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b*z^2 → b*z^2 < 3088257489493360278725196965477359217 → False


def H3 : Prop := ∀ b : ℕ, 10001 ≤ b → b ≤ 200000000 →
  ∀ k x y : ℕ, Squarefree b → b % 16 = 1 → (∀ p : ℕ, p.Prime → p ∣ b → p % 8 = 1) →
    0 < x → x ≤ y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3*k^2 → x^4+y^4 < 3088257489493360278725196965477359217 → False

def H4 : Prop := ∀ k : ℕ, 17 ≤ k → k ≤ 621314 →
  ∀ b x y : ℕ, 200000000 < b → b % 16 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ k → p % 8 = 1) →
    0 < x → x ≤ y → y ≤ 1325648472 → x.Coprime y →
    x^4 + y^4 = b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False


theorem powerful_of_sq_cube {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IsPowerful (a ^ 2 * b ^ 3) := by
  refine ⟨by positivity, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
      (pow_dvd_pow b (by decide : 2 ≤ 3))) _

theorem witness :
    3088257489493360278725196965477359217 ∈
      {n : ℕ | IsPowerful n ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ n = x ^ 4 + y ^ 4} := by
  refine ⟨?_, 427511122, 1322049209, by decide, by decide, by decide, by decide⟩
  exact powerful_of_sq_cube (a := 25071676161582497) (b := 17) (by decide) (by decide)

theorem decompose {n : ℕ} (hn : IsPowerful n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  obtain ⟨b, z, hb, hz, he, hs⟩ := Nat.sq_mul_squarefree_of_pos hn.1
  have hdiv : b ∣ z := by
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hz.ne']
    intro p hp
    obtain ⟨hp, hd, -⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow (n := 2) ?_, hz.ne'⟩
    apply hs.dvd_of_squarefree_of_mul_dvd_mul_left
    rw [← sq, he]
    apply hn.2 p hp
    rw [← he]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨a, rfl⟩ := hdiv
  refine ⟨a, b, Nat.pos_of_ne_zero (fun h => ?_), hb, hs, ?_⟩
  · simp [h] at hz
  · rw [← he]
    ring

theorem prime_constraint {x y p : ℕ} (hc : x.Coprime y)
    (hw : IsPowerful (x ^ 4 + y ^ 4)) (hp : p.Prime) (hd : p ∣ x ^ 4 + y ^ 4) :
    p % 8 = 1 ∧ 17 ≤ p := by
  have hy : ¬p ∣ y := by
    intro h
    have hx : p ∣ x := hp.dvd_of_dvd_pow ((Nat.dvd_add_left
      (dvd_pow h (by decide : 4 ≠ 0))).mp hd)
    exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx h : p ∣ 1)
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h4 : 4 ∣ x ^ 4 + y ^ 4 := hw.2 2 hp hd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, Nat.pow_mod y] at h4
    have hx4 := Nat.mod_lt x (by decide : 0 < 4)
    have hy4 := Nat.mod_lt y (by decide : 0 < 4)
    have : y % 4 = 1 ∨ y % 4 = 3 := by omega
    rcases this with h | h <;> rw [h] at h4 <;> interval_cases x % 4 <;> norm_num at h4
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  have : Fact p.Prime := ⟨hp⟩
  have hy0 : (y : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff y p).mp hy
  have he : (x : ZMod p) ^ 4 + (y : ZMod p) ^ 4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hd
  let t : ZMod p := x / (y : ZMod p)
  have ht : t ^ 4 = -1 := by
    rw [show t = _ from rfl, div_pow, div_eq_iff (pow_ne_zero 4 hy0), neg_one_mul]
    exact eq_neg_iff_add_eq_zero.mpr he
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht
  have ho : orderOf t = 2 ^ (2 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [show 2 ^ 2 = 4 by decide, ht]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by decide, ht, neg_one_sq]
  have hd8 := ZMod.orderOf_dvd_card_sub_one ht0
  rw [ho] at hd8
  change 8 ∣ p - 1 at hd8
  have hp9 : p ≠ 9 := by rintro rfl; norm_num at hp
  have := hp.two_le
  omega

theorem divisor_mod_eight {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 1) : n % 8 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    have hm := h p hp hd
    obtain ⟨m, rfl⟩ := hd
    have hm' : 0 < m := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
    have hlt : m < p * m := lt_mul_of_one_lt_left hm' hp.one_lt
    rw [Nat.mul_mod, hm, ih m hlt hm' (fun q hq hqm => h q hq (dvd_mul_of_dvd_right hqm _))]

theorem twist_mod_sixteen {x y a b : ℕ} (ha : a % 8 = 1) (hb : b % 8 = 1)
    (he : x ^ 4 + y ^ 4 = a ^ 2 * b ^ 3) : b % 16 = 1 := by
  have hf (t : ℕ) : t ^ 4 % 16 = 0 ∨ t ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt t (by decide : 0 < 16)
    interval_cases t % 16 <;> decide
  have hs := congrArg (· % 16) he
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod a, Nat.pow_mod b] at hs
  have ha' : a % 16 = 1 ∨ a % 16 = 9 := by omega
  have hb' : b % 16 = 1 ∨ b % 16 = 9 := by omega
  rcases hb' with h | h
  · exact h
  rw [h] at hs
  rcases ha' with h' | h' <;> rw [h'] at hs <;> have := hf x <;> have := hf y <;> omega

private theorem not_four {x y : ℕ} (hc : x.Coprime y) : ¬ 4 ∣ x^4+y^4 := by
  intro h
  have tab : ∀ i j : Fin 4, (i.val^4+j.val^4)%4 = 0 →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide
  have congr := ((Nat.mod_modEq x 4).pow 4).add ((Nat.mod_modEq y 4).pow 4)
  have h0 : ((x%4)^4+(y%4)^4)%4 = 0 := congr.trans h.modEq_zero_nat
  obtain ⟨hx,hy⟩ := tab ⟨x%4, Nat.mod_lt _ (by decide)⟩ ⟨y%4, Nat.mod_lt _ (by decide)⟩ h0
  change (x%4)%2 = 0 at hx
  change (y%4)%2 = 0 at hy
  rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 4)] at hx
  rw [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy
  have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  rw [show x.gcd y = 1 from hc] at hd
  norm_num at hd
private theorem gunit_fourth (u : GaussianIntˣ) : (u:GaussianInt)^4=1 := by
  have h := (Zsqrtd.norm_eq_one_iff' (show (-1:ℤ)≤0 by decide) (u:GaussianInt)).mpr u.isUnit
  generalize eq : (u:GaussianInt)=v at h ⊢
  obtain ⟨a,b⟩ := v
  change a*a-(-1)*b*b=1 at h
  have al : -1≤a := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ -a-2 by omega) (show 0≤ -a+2 by omega)]
  have ah : a≤1 := by by_contra! e; nlinarith [sq_nonneg b, mul_nonneg (show 0≤ a-2 by omega) (show 0≤ a+2 by omega)]
  have bl : -1≤b := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ -b-2 by omega) (show 0≤ -b+2 by omega)]
  have bh : b≤1 := by by_contra! e; nlinarith [sq_nonneg a, mul_nonneg (show 0≤ b-2 by omega) (show 0≤ b+2 by omega)]
  interval_cases a <;> interval_cases b <;> norm_num at h <;> decide

private theorem quartic_coprime {x y b z : ℕ} (hc : x.Coprime y) (hb : Odd b)
    (he : x^4+y^4=b*z^2) :
    let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
    IsCoprime a (star a) := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  let i : GaussianInt := ⟨0,1⟩
  change IsCoprime a (star a)
  have hz : Odd z := by
    rcases Nat.even_or_odd z with ev|od
    · have h4 : 2^2 ∣ z^2 := pow_dvd_pow_of_dvd (even_iff_two_dvd.mp ev) 2
      exact (not_four hc (he ▸ dvd_mul_of_dvd_right h4 b)).elim
    · exact od
  have plus : a+star a=2*(x:GaussianInt)^2 := by
    ext <;> simp [a,star,pow_two]
    ring
  have minus : (-i)*(a-star a)=2*(y:GaussianInt)^2 := by
    ext <;> simp [a,i,star,pow_two]
    ring
  have prod : a*star a=((b*z^2:ℕ):GaussianInt) := by
    rw [← he,Zsqrtd.natCast_val]
    ext <;> simp [a,star] <;> ring
  have cps := ((hc.pow_left 2).pow_right 2).isCoprime.map (Int.castRingHom GaussianInt)
  have oddN := Nat.coprime_two_left.mpr (hb.mul (hz.pow (n:=2)))
  have cp2 := oddN.isCoprime.map (Int.castRingHom GaussianInt)
  simp only [Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast] at cps
  change IsCoprime (2:GaussianInt) ((b*z^2:ℕ):GaussianInt) at cp2
  apply IsRelPrime.isCoprime
  intro d da dc
  have dx := plus ▸ dvd_add da dc
  have dy := minus ▸ dvd_mul_of_dvd_right (dvd_sub da dc) (-i)
  have d2 : d ∣ 2 := by
    obtain ⟨j,k,eq⟩ := cps
    have ds := dvd_add (dvd_mul_of_dvd_left dx j) (dvd_mul_of_dvd_left dy k)
    convert ds using 1
    linear_combination -2*eq
  exact cp2.isRelPrime d2 (prod ▸ dvd_mul_of_dvd_left da _)

private theorem quartic_norm (x y : ℕ) :
    (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt).norm = ((x^4+y^4 : ℕ):ℤ) := by
  simp [Zsqrtd.norm]
  ring

/-- A scalar square in a primitive Gaussian norm can be removed as a Gaussian square. -/
private theorem strip_norm_square {a : GaussianInt} {b z : ℕ}
    (cp : IsCoprime a (star a)) (hz : 0<z) (he : a.norm=(b:ℤ)*(z:ℤ)^2) :
    ∃ B W : GaussianInt, a=B*W^2 ∧ B.norm=b ∧ W.norm=z := by
  have prod : a*star a=(b:GaussianInt)*(z:GaussianInt)^2 := by
    rw [← Zsqrtd.norm_eq_mul_conj, he]
    push_cast
    rfl
  have scalar : (z:GaussianInt)^2 ∣ a*star a := prod ▸ dvd_mul_left _ _
  obtain ⟨d,e,da,ec,hde⟩ := exists_dvd_and_dvd_of_dvd_mul
    ((dvd_pow_self (z:GaussianInt) (by decide : 2≠0)).trans scalar)
  have sd : star d ∣ star a := map_dvd (starRingEnd GaussianInt) da
  have se : star e ∣ a := by
    have h := map_dvd (starRingEnd GaussianInt) ec
    simpa only [starRingEnd_apply,star_star] using h
  have rev : (z:GaussianInt)=star e*star d := by
    simpa only [star_natCast,star_mul] using congrArg star hde
  have cpd := cp.of_isCoprime_of_dvd_left da
  have cpe := cp.of_isCoprime_of_dvd_left se
  have dse : d ∣ star e :=
    (cpd.of_isCoprime_of_dvd_right sd).dvd_of_dvd_mul_right
      (rev ▸ hde.symm ▸ dvd_mul_right d e)
  have sed : star e ∣ d :=
    (cpe.of_isCoprime_of_dvd_right ec).dvd_of_dvd_mul_right
      (hde ▸ rev.symm ▸ dvd_mul_right (star e) (star d))
  have en : d.norm=e.norm := by
    simpa using Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ)≤0)
      (associated_of_dvd_dvd dse sed)
  have normZ := congrArg Zsqrtd.norm hde
  rw [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,←en] at normZ
  have dn : d.norm=(z:ℤ) := (sq_eq_sq₀ (GaussianInt.norm_nonneg d) (by positivity)).mp
    (by simpa [pow_two] using normZ.symm)
  have d2 : d^2 ∣ a := cpd.pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd (hde ▸ dvd_mul_right d e) 2).trans scalar)
  obtain ⟨B,hab⟩ := d2
  have n := congrArg Zsqrtd.norm hab
  simp only [Zsqrtd.norm_mul,pow_two,dn,he] at n
  have bn : B.norm=(b:ℤ) := by
    have zz : (z:ℤ)*(z:ℤ)≠0 := by positivity
    exact mul_right_cancel₀ zz (by linear_combination -n)
  exact ⟨B,d,hab.trans (mul_comm _ _),bn,dn⟩

private theorem cube_of_norm {a : GaussianInt} {b : ℕ} (hc : IsCoprime a (star a))
    (hn : a.norm=(b:ℤ)^3) : ∃ B : GaussianInt, a=B^3 ∧ B.norm=b := by
  have prod : a*star a=(b:GaussianInt)^3 := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    push_cast
    rfl
  obtain ⟨d,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' hc prod
  let B := d*(u:GaussianInt)^3
  have cube : a=B^3 := by
    rw [←hu]
    dsimp [B]
    rw [mul_pow]
    have e := gunit_fourth u
    calc d^3*(u:GaussianInt) = d^3*(((u:GaussianInt)^4)^2*(u:GaussianInt)) := by rw [e]; ring
         _ = d^3*((u:GaussianInt)^3)^3 := by ring
  refine ⟨B,cube,(Odd.strictMono_pow (by decide : Odd 3)).injective ?_⟩
  rw [← hn,cube]
  simp [pow_succ]

/-- The condition b ∣ z gives the stronger factorization with Gaussian exponents 3 and 2. -/
theorem powerful_descent {b k x y : ℕ} (hb : Odd b) (hk : 0<k) (hc : x.Coprime y)
    (he : x^4+y^4=b^3*k^2) :
    ∃ B W : GaussianInt, (⟨(x:ℤ)^2,(y:ℤ)^2⟩ : GaussianInt)=B^3*W^2 ∧
      B.norm=b ∧ W.norm=k := by
  let a : GaussianInt := ⟨(x:ℤ)^2,(y:ℤ)^2⟩
  have cp : IsCoprime a (star a) :=
    quartic_coprime hc hb (he.trans (by ring : b^3*k^2=b*(b*k)^2))
  have hn : a.norm=((b^3:ℕ):ℤ)*(k:ℤ)^2 := by
    rw [quartic_norm,he]
    push_cast
    rfl
  obtain ⟨D,W,eq,dn,wn⟩ := strip_norm_square cp hk hn
  have da : D ∣ a := eq ▸ dvd_mul_right _ _
  have dc : star D ∣ star a := map_dvd (starRingEnd GaussianInt) da
  obtain ⟨B,cube,bn⟩ := cube_of_norm
    ((cp.of_isCoprime_of_dvd_left da).of_isCoprime_of_dvd_right dc) (by simpa using dn)
  exact ⟨B,W,eq.trans (by rw [cube]),bn,wn⟩

private theorem gaussian_cube {x y b : ℕ} (hc : x.Coprime y) (hodd : Odd b)
    (he : x^4+y^4=b^3) :
    ∃ m n : ℤ, (x:ℤ)^2=m*(m^2-3*n^2) ∧ (y:ℤ)^2=n*(3*m^2-n^2) ∧
      m^2+n^2=(b:ℤ) := by
  obtain ⟨B,fac,hn⟩ := cube_of_norm
    (quartic_coprime (z:=b) hc hodd (he.trans (by ring))) (by rw [quartic_norm,he]; push_cast; rfl)
  obtain ⟨m,n⟩ := B
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  refine ⟨m,n,by linear_combination ex,by linear_combination ey,?_⟩
  simpa [Zsqrtd.norm,pow_two] using hn

private theorem square_class {m c X : ℕ} (hm : 0 < m) (he : m*c=X^2) (hd : m.gcd c ∣ 3) :
    ∃ u : ℕ, m=u^2 ∨ m=3*u^2 := by
  let g := m.gcd c
  have hp : 0 < g := Nat.gcd_pos_of_pos_left c hm
  have dm := Nat.gcd_dvd_left m c
  have dc := Nat.gcd_dvd_right m c
  have mm : m/g*g=m := Nat.div_mul_cancel dm
  have cc : c/g*g=c := Nat.div_mul_cancel dc
  have dvd : g^2 ∣ X^2 := by rw [←he,pow_two]; exact Nat.mul_dvd_mul dm dc
  obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dvd
  have eq : m/g*(c/g)=v^2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g^2 from pow_pos hp _)
    calc m/g*(c/g)*g^2 = (m/g*g)*(c/g*g) := by ring
         _ = X^2 := by rw [mm,cc,he]
         _ = v^2*g^2 := by rw [hv];ring
  have cp : (m/g).Coprime (c/g) := Nat.coprime_div_gcd_div_gcd hp
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (m/g) (c/g)) by change IsUnit ((m/g).gcd (c/g)); rw [cp]; exact isUnit_one) eq
  have gor : g=1 ∨ g=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
  rw [hu] at mm
  exact ⟨u, gor.elim (fun e => Or.inl (by simpa [e] using mm.symm))
    (fun e => Or.inr (by simpa [e,Nat.mul_comm] using mm.symm))⟩

private theorem coefficient {m n : ℤ} (cp : m.natAbs.Coprime n.natAbs) :
    m.natAbs.gcd (m^2-3*n^2).natAbs ∣ 3 := by
  let g := m.natAbs.gcd (m^2-3*n^2).natAbs
  have gm : g ∣ m.natAbs := Nat.gcd_dvd_left _ _
  have gf : g ∣ (m^2-3*n^2).natAbs := Nat.gcd_dvd_right _ _
  have mg : (g:ℤ) ∣ m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr gm)
  have fg : (g:ℤ) ∣ m^2-3*n^2 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr gf)
  have d : (g:ℤ) ∣ 3*n^2 := by
    have sub := dvd_sub (dvd_pow mg (by decide : 2≠0)) fg
    simpa only [sub_sub_cancel] using sub
  have dn : g ∣ 3*n.natAbs^2 := by
    have h := Int.dvd_natAbs.mpr d
    simpa only [Int.natAbs_mul,Int.natAbs_pow,show (3 : ℤ).natAbs = 3 by decide, Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat] using (Int.natCast_dvd_natCast.mp h)
  have cg : g.Coprime (n.natAbs^2) := (cp.coprime_dvd_left gm).pow_right 2
  exact cg.dvd_of_dvd_mul_right dn

private theorem coordinates_coprime {x y : ℕ} {m n : ℤ} (hc : x.Coprime y)
    (ex : (x:ℤ)^2=m*(m^2-3*n^2)) (ey : (y:ℤ)^2=n*(3*m^2-n^2)) :
    m.natAbs.Coprime n.natAbs := by
  apply Nat.coprime_of_dvd
  intro p pr pm pn
  have hx := congrArg Int.natAbs ex
  have hy := congrArg Int.natAbs ey
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hx hy
  have px := pr.dvd_of_dvd_pow (show p ∣ x^2 by rw [hx]; exact dvd_mul_of_dvd_left pm _)
  have py := pr.dvd_of_dvd_pow (show p ∣ y^2 by rw [hy]; exact dvd_mul_of_dvd_left pn _)
  exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt px py) hc

/-- Squaring a natural absolute value recovers the original integer square. -/
private theorem absSquare (a : ℤ) : (a.natAbs:ℤ)^2=a^2 := by
  rw [Int.natCast_natAbs,←abs_pow,abs_of_nonneg (sq_nonneg _)]

private theorem smaller_square {A B X : ℕ} (h : A≤B)
    (he : X^2=A*((A:ℤ)^2-3*(B:ℤ)^2).natAbs) :
    X^2=A*(3*B^2-A^2) := by
  have le : A^2≤3*B^2 := by have := Nat.pow_le_pow_left h 2; omega
  have e : (A:ℤ)^2-3*(B:ℤ)^2 = -((3*B^2-A^2 : ℕ):ℤ) := by
    rw [Nat.cast_sub le];push_cast;ring
  simpa only [e,Int.natAbs_neg,Int.natAbs_natCast] using he

/-- The prime 3 has odd valuation in three times a nonzero square. -/
private theorem not_three_square_sum {a b c : ℕ} (hc : 0<c) (h : a^2+b^2=3*c^2) : False := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : 3*c^2≠0 := by positivity
  have hm : 3 ∈ (3*c^2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_right _ _,hn⟩
  have even := Nat.eq_sq_add_sq_iff.mp ⟨a,b,h.symm⟩ 3 hm (by decide)
  rw [padicValNat.mul (by decide) (by positivity),padicValNat.pow (p:=3) c 2,
    padicValNat_self] at even
  rcases even with ⟨q,hq⟩
  omega

private theorem unscale {X d c : ℕ} (hd : 0<d) (h : X^2=d^2*c) : ∃ w : ℕ, w^2=c := by
  have dvd : d^2 ∣ X^2 := h ▸ dvd_mul_right _ _
  obtain ⟨w,eq⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dvd
  rw [eq,mul_pow] at h
  exact ⟨w,Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) h⟩

/-- Congruences modulo 16 and 9 control parity and the prime 3. -/
private theorem primitive_residues {u v z : ℕ} (cp : u.Coprime v)
    (he : z^2+3*u^4=v^4) : u%2=0 ∧ v%2=1 ∧ z%2=1 ∧ ¬3∣v := by
  have red (p : ℕ) : ((z%p)^2+3*(u%p)^4)%p=(v%p)^4%p := by
    have h := ((Nat.mod_modEq z p).pow 2).add (((Nat.mod_modEq u p).pow 4).mul_left 3)
    exact h.trans (he ▸ ((Nat.mod_modEq v p).pow 4).symm)
  have tab : ∀ i j k : Fin 16, (i.val^2+3*j.val^4)%16=k.val^4%16 →
      j.val%2=0 ∧ i.val%2=k.val%2 := by decide +kernel
  have h := tab ⟨z%16,Nat.mod_lt _ (by decide)⟩ ⟨u%16,Nat.mod_lt _ (by decide)⟩
    ⟨v%16,Nat.mod_lt _ (by decide)⟩ (red 16)
  change (u%16)%2=0 ∧ (z%16)%2=(v%16)%2 at h
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] at h
  have vo : v%2=1 := by
    by_contra hn
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
      (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero (by omega))) cp
  refine ⟨h.1,vo,h.2.trans vo,?_⟩
  intro dv
  have t : ∀ i j k : Fin 9, (i.val^2+3*j.val^4)%9=k.val^4%9 →
      k.val%3=0 → j.val%3=0 := by decide +kernel
  have e := t ⟨z%9,Nat.mod_lt _ (by decide)⟩ ⟨u%9,Nat.mod_lt _ (by decide)⟩
    ⟨v%9,Nat.mod_lt _ (by decide)⟩ (red 9)
  change (v%9)%3=0 → (u%9)%3=0 at e
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at e
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (Nat.dvd_of_mod_eq_zero (e (Nat.mod_eq_zero_of_dvd dv))) dv) cp

private theorem square_pair {a b t : ℕ} (hab : a.Coprime b) (he : a*b=t^2) :
    ∃ m n : ℕ, a=m^2 ∧ b=n^2 := by
  have first {x y : ℕ} (hc : x.Coprime y) (h : x*y=t^2) : ∃ s : ℕ, x=s^2 := by
    exact exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd x y) by change IsUnit (x.gcd y); rw [hc]; exact isUnit_one) h
  obtain ⟨m,hm⟩ := first hab he
  obtain ⟨n,hn⟩ := first hab.symm ((mul_comm b a).trans he)
  exact ⟨m,n,hm,hn⟩

/-- Split (v²+z)/2 and (v²-z)/2 into one square and three times a square. -/
private theorem split_quartic {u v z : ℕ} (up : 0<u) (cp : u.Coprime v)
    (he : z^2+3*u^4=v^4) :
    ∃ a c : ℕ, 0<a ∧ 0<c ∧ v^2=a^2+3*c^2 ∧ u^2=2*a*c := by
  obtain ⟨ue,vo,zo,h3⟩ := primitive_residues cp he
  obtain ⟨h,uh⟩ := Nat.dvd_of_mod_eq_zero ue
  have zv : z<v^2 := by
    by_contra! hn
    have le := Nat.pow_le_pow_left hn 2
    rw [show (v^2)^2=v^4 by ring] at le
    have := pow_pos up 4
    omega
  have vodd : v^2%2=1 := by rw [Nat.pow_mod,vo]
  let F := (v^2+z)/2
  let G := (v^2-z)/2
  have sum : F+G=v^2 := by dsimp [F,G]; omega
  have diff : G+z=F := by dsimp [F,G]; omega
  have gp : 0<G := by dsimp [G]; omega
  have fp : 0<F := by omega
  have prod : F*G=3*(2*h^2)^2 := by
    have hq : (F+G)^2=z^2+3*(2*h)^4 := by rw [sum,←uh,he]; ring
    rw [←diff] at hq ⊢
    nlinarith only [hq]
  have cop : F.Coprime G := by
    apply Nat.coprime_of_dvd
    intro p pr df dg
    have dv : p∣v := pr.dvd_of_dvd_pow (sum ▸ dvd_add df dg)
    have dz : p∣z := (Nat.dvd_add_iff_right dg).mpr (diff ▸ df)
    have d3 : p∣3*u^4 := (Nat.dvd_add_iff_right (dvd_pow dz (by decide : 2≠0))).mpr
      (he ▸ dvd_pow dv (by decide : 4≠0))
    rcases pr.dvd_mul.mp d3 with q|q
    · have e := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp q
      exact h3 (e ▸ dv)
    · exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pr.dvd_of_dvd_pow q) dv) cp
  have split (A B : ℕ) (ap : 0<A) (bp : 0<B) (ab : A.Coprime B)
      (su : A+B=v^2) (mul : A*B=3*(2*h^2)^2) (d : 3∣B) :
      ∃ a c : ℕ, 0<a ∧ 0<c ∧ v^2=a^2+3*c^2 ∧ u^2=2*a*c := by
    obtain ⟨D,bd⟩ := d
    have ac := ab.coprime_dvd_right (bd ▸ dvd_mul_left D 3)
    have sq : A*D=(2*h^2)^2 := by rw [bd] at mul; nlinarith only [mul]
    obtain ⟨a,c,aa,cc⟩ := square_pair ac sq
    have eq : a*c=2*h^2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow,←aa,←cc]; exact sq)
    refine ⟨a,c,by by_contra! hn; simp [aa,show a=0 by omega] at ap,
      by by_contra! hn; simp [bd,cc,show c=0 by omega] at bp,?_,?_⟩
    · rw [←su,aa,bd,cc]
    · rw [uh,show 2*a*c=2*(a*c) by ring,eq]; ring
  have d : 3∣F*G := prod ▸ dvd_mul_right _ _
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp d with f|g
  · exact split G F gp fp cop.symm ((add_comm G F).trans sum) ((mul_comm G F).trans prod) f
  · exact split F G fp gp cop sum prod g

/-- Reduce the slope (v+a)/c to A/B. Its denominator is a square. The
numerator must also be a square because the other square class would make
three times a nonzero square a sum of two squares. -/
private theorem descend_slope {u v a c : ℕ} (ap : 0<a) (cp : 0<c)
    (vv : v^2=a^2+3*c^2) (uu : u^2=2*a*c) :
    ∃ s t w : ℕ, 0<t ∧ t.Coprime s ∧ s<v ∧ w^2+3*t^4=s^4 := by
  let p := v+a
  let g := p.gcd c
  let A := p/g
  let B := c/g
  have pp : 0<p := by dsimp [p]; omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left c pp
  have dp : g∣p := Nat.gcd_dvd_left p c
  have dc : g∣c := Nat.gcd_dvd_right p c
  have ga : g*A=p := Nat.mul_div_cancel' dp
  have gb : g*B=c := Nat.mul_div_cancel' dc
  have AP : 0<A := Nat.div_pos (Nat.le_of_dvd pp dp) gp
  have BP : 0<B := Nat.div_pos (Nat.le_of_dvd cp dc) gp
  have ab : A.Coprime B := Nat.coprime_div_gcd_div_gcd gp
  have ident : (g*A)^2=3*(g*B)^2+2*a*p := by
    rw [ga,gb]; dsimp only [p]; nlinarith only [vv]
  have ge : 3*B^2 ≤ A^2 := by
    by_contra! lt
    have neg := Nat.mul_lt_mul_of_pos_left lt (pow_pos gp 2)
    nlinarith only [neg,ident,Nat.zero_le (2*a*p)]
  let D := A^2-3*B^2
  have sub : 3*B^2+D=A^2 := Nat.add_sub_of_le ge
  have gd : g^2*D=2*a*p := by
    have eq := congrArg (fun n => g^2*n) sub
    nlinarith only [eq,ident]
  have raw : (u*p)^2=(g^2)^2*(A*B*D) := by
    calc (u*p)^2 = (2*a*p)*(p*c) := by rw [mul_pow,uu]; ring
         _ = (g^2*D)*((g*A)*(g*B)) := by rw [gd,ga,gb]
         _ = _ := by ring
  obtain ⟨w,hw⟩ := unscale (pow_pos gp 2) raw
  have bd : B.Coprime D := by
    apply Nat.coprime_of_dvd
    intro l pr lb ld
    have h : l∣A^2 := sub ▸ dvd_add (dvd_mul_of_dvd_right (dvd_pow lb (by decide : 2≠0)) 3) ld
    exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pr.dvd_of_dvd_pow h) lb) ab
  obtain ⟨t,w',tb,hw'⟩ := square_pair (ab.symm.mul_right bd)
    (show B*(A*D)=w^2 by rw [hw]; ring)
  have tp : 0<t := by by_contra! hn; simp [tb,show t=0 by omega] at BP
  have gcd3 : A.gcd D ∣ 3 := by
    let d := A.gcd D
    have da : d∣A := Nat.gcd_dvd_left _ _
    have dd : d∣D := Nat.gcd_dvd_right _ _
    have d3 : d∣3*B^2 := (Nat.dvd_add_iff_left dd).mpr (sub ▸ dvd_pow da (by decide : 2≠0))
    exact ((ab.coprime_dvd_left da).pow_right 2).dvd_of_dvd_mul_right d3
  obtain ⟨s,hs|hs⟩ := square_class AP hw' gcd3
  · have sp : 0<s := by by_contra! hn; simp [hs,show s=0 by omega] at AP
    obtain ⟨w0,eq⟩ := unscale sp (show w'^2=s^2*D by rw [←hw',hs])
    have av : a<v := by
      by_contra! va
      have bad := Nat.pow_le_pow_left va 2
      have pos := pow_pos cp 2
      omega
    have below : s<v := by
      have bound : A≤p := Nat.div_le_self _ _
      change A≤v+a at bound
      by_contra! vs
      have square := Nat.pow_le_pow_left vs 2
      have tw : 2≤v := by omega
      have two := Nat.mul_le_mul_right v tw
      rw [←pow_two] at two
      omega
    have cop : t.Coprime s := ab.symm.coprime_dvd_left
      (tb ▸ dvd_pow_self t (by decide : 2≠0)) |>.coprime_dvd_right
      (hs ▸ dvd_pow_self s (by decide : 2≠0))
    refine ⟨s,t,w0,tp,cop,below,?_⟩
    rw [hs,tb] at sub
    rw [eq]
    nlinarith only [sub]
  · have sp : 0<s := by by_contra! hn; simp [hs,show s=0 by omega] at AP
    have Dform : D=3*(3*s^4-t^4) := by
      dsimp only [D]; rw [hs,tb,Nat.mul_sub]; congr 1 <;> ring
    obtain ⟨j,eq⟩ := unscale (show 0<3*s by positivity)
      (show w'^2=(3*s)^2*(3*s^4-t^4) by rw [←hw',hs,Dform]; ring)
    have small : t^4 ≤ 3*s^4 := by rw [hs,tb] at ge; nlinarith only [ge]
    have add := Nat.sub_add_cancel small
    exact (not_three_square_sum (pow_pos sp 2)
      (show j^2+(t^2)^2=3*(s^2)^2 by rw [eq]; nlinarith only [add])).elim

private theorem no_primitive_quartic (v : ℕ) :
    ∀ u z : ℕ, 0<u → u.Coprime v → z^2+3*u^4=v^4 → False := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro u z up cp he
    obtain ⟨a,c,ap,cpos,vv,uu⟩ := split_quartic up cp he
    obtain ⟨s,t,w,tp,cop,lt,eq⟩ := descend_slope ap cpos vv uu
    exact ih s lt t w tp cop eq

/-- Infinite descent excludes z² + 3u⁴ = v⁴ for every positive u. -/
theorem quartic_three {u v z : ℕ} (up : 0<u) (he : z^2+3*u^4=v^4) : False := by
  let g := u.gcd v
  let U := u/g
  let V := v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ up
  have du : g∣u := Nat.gcd_dvd_left _ _
  have gu : g*U=u := Nat.mul_div_cancel' du
  have gv : g*V=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have eq : z^2+g^4*(3*U^4)=g^4*V^4 := by
    rw [←gu,←gv] at he
    nlinarith only [he]
  have le : 3*U^4≤V^4 := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h (pow_pos gp 4)
    omega
  have sq : z^2=(g^2)^2*(V^4-3*U^4) := by
    rw [show (g^2)^2=g^4 by ring,Nat.mul_sub]; omega
  obtain ⟨w,hw⟩ := unscale (pow_pos gp 2) sq
  exact no_primitive_quartic V U w (Nat.div_pos (Nat.le_of_dvd up du) gp)
    (Nat.coprime_div_gcd_div_gcd gp) (by omega)

/-- If the smaller Gaussian coordinate is a square, the local obstruction at
3 suffices. If it is three times a square, coprimality makes the other
coordinate a square, giving precisely Z² + 3u⁴ = v⁴. -/
private theorem small_magnitude {u v s t X : ℕ} (up : 0<u)
    (vp : 0<v) (ss : s=1 ∨ s=3) (tt : t=1 ∨ t=3)
    (cp : (s*u^2).Coprime (t*v^2)) (le : s*u^2 ≤ t*v^2)
    (h : X^2=(s*u^2)*(3*(t*v^2)^2-(s*u^2)^2)) : False := by
  rcases ss with rfl|rfl
  · simp only [one_mul] at h le
    obtain ⟨w,hw⟩ := unscale up h
    have posT : 0<t := by omega
    have posN : 0<t*v^2 := by positivity
    have ll : (u^2)^2≤3*(t*v^2)^2 := by have := Nat.pow_le_pow_left le 2; omega
    exact not_three_square_sum posN (show w^2+(u^2)^2=3*(t*v^2)^2 by omega)
  · rcases tt with rfl|rfl
    · simp only [one_mul] at h le
      have f : 3*(v^2)^2-(3*u^2)^2 = 3*(v^4-3*u^4) := by
        rw [Nat.mul_sub]
        congr 1 <;> ring
      have hx : X^2=(3*u)^2*(v^4-3*u^4) := by rw [h,f];ring
      obtain ⟨w,hw⟩ := unscale (show 0<3*u by positivity) hx
      have ll := Nat.pow_le_pow_left le 2
      have u4 : (3*u^2)^2 = 9*u^4 := by ring
      have v4 : (v^2)^2=v^4 := by ring
      rw [u4,v4] at ll
      exact quartic_three up (show w^2+3*u^4=v^4 by omega)
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (dvd_mul_right _ _) (dvd_mul_right _ _)) cp

/-- The Gaussian cube descent excludes every odd cube. -/
private theorem cube_excluded_odd {b x y : ℕ}
    (hodd : Odd b) (hx : 0<x) (hy : 0<y) (hc : x.Coprime y) (he : x^4+y^4=b^3) : False := by
  obtain ⟨m,n,ex,ey,_⟩ := gaussian_cube hc hodd he
  let A := m.natAbs
  let B := n.natAbs
  have xx : x^2=A*(m^2-3*n^2).natAbs := by
    simpa only [A,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs ex
  have yy : y^2=B*(n^2-3*m^2).natAbs := by
    have e : (n^2-3*m^2).natAbs=(3*m^2-n^2).natAbs := by rw [←neg_sub (3*m^2) (n^2),Int.natAbs_neg]
    simpa only [B,e,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs ey
  have ap : 0<A := by
    by_contra! h
    have ha : A=0 := by omega
    simp [ha] at xx
    omega
  have bp : 0<B := by
    by_contra! h
    have hn : B=0 := by omega
    simp [hn] at yy
    omega
  have cp := coordinates_coprime hc ex ey
  obtain ⟨u,hu⟩ := square_class ap xx.symm (coefficient cp)
  obtain ⟨v,hv⟩ := square_class bp yy.symm (coefficient cp.symm)
  have pos {M t : ℕ} (h : M=t^2 ∨ M=3*t^2) (hM : 0<M) : 0<t := by
    by_contra! small
    have z : t=0 := by omega
    simp [z] at h
    omega
  have up := pos hu ap
  have vp := pos hv bp
  have repr {M t : ℕ} (h : M=t^2 ∨ M=3*t^2) :
      ∃ s : ℕ, (s=1 ∨ s=3) ∧ M=s*t^2 := by
    rcases h with e|e
    · exact ⟨1,Or.inl rfl,by simpa using e⟩
    · exact ⟨3,Or.inr rfl,e⟩
  obtain ⟨s,ss,es⟩ := repr hu
  obtain ⟨t,tt,et⟩ := repr hv
  rw [←absSquare m,←absSquare n] at xx yy
  rcases le_total A B with le|le
  · have e := smaller_square le xx
    rw [es,et] at e le
    exact small_magnitude up vp ss tt (by rwa [←es,←et]) le e
  · have e := smaller_square le yy
    rw [es,et] at e le
    exact small_magnitude vp up tt ss (by rw [←es,←et]; exact cp.symm) le e

/-- Lucas's theorem. A sum of two coprime positive fourth powers cannot be a cube. -/
theorem lucas_no_cubes {b x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hc : x.Coprime y) (he : x^4+y^4=b^3) : False := by
  rcases Nat.even_or_odd b with even|odd
  · have h2 : 2 ∣ b := even_iff_two_dvd.mp even
    have d4 : 4 ∣ b^3 := (pow_dvd_pow_of_dvd h2 2).trans (pow_dvd_pow b (by decide : 2≤3))
    exact not_four hc (he ▸ d4)
  · exact cube_excluded_odd odd hx hy hc he


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_191889.main := by
  intro sm exc med big
  refine ⟨witness, ?_⟩
  rintro n ⟨hw, x, y, hx, hy, hc, he⟩
  by_contra! hn
  obtain ⟨k,b,hk,hb,sf,eq⟩ := decompose hw
  have hm : n = b^3*k^2 := eq.trans (mul_comm ..)
  have step (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) (cop : u.Coprime v)
      (e : n = u^4+v^4) : False := by
    have eq' := e.symm.trans hm
    have hv := hu.trans_le huv
    have vmax : v ≤ 1325648472 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 1325648473 ≤ v by omega) 4
      omega
    have pr : ∀ p : ℕ, p.Prime → p ∣ b*k → p%8=1 ∧ 17 ≤ p := by
      intro p hp hd
      exact prime_constraint cop (e ▸ hw) hp (eq'.symm ▸ hd.trans
        (mul_dvd_mul (dvd_pow_self b (by decide : 3≠0)) (dvd_pow_self k (by decide : 2≠0))))
    have pb p hp hd := (pr p hp (dvd_mul_of_dvd_left hd k)).1
    have pk p hp hd := (pr p hp (dvd_mul_of_dvd_right hd b)).1
    have b16 := twist_mod_sixteen (divisor_mod_eight hk pk) (divisor_mod_eight hb pb) (e.symm.trans eq)
    have blo : 1 < b := by
      by_contra! h
      obtain rfl : b = 1 := by omega
      simp only [one_pow,one_mul] at eq'
      exact not_fermat_42 (a := (u:ℤ)) (b := (v:ℤ)) (c := (k:ℤ))
        (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne') (by exact_mod_cast eq')
    by_cases lo : b ≤ 10000
    · have res p (hp : p ∈ b.primeFactors) :=
        pb p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
      have ht : n = b*(b*k)^2 := by rw [hm];ring
      by_cases hexc : b ∈ ({4721,4777,6497,6577,9881} : Finset ℕ)
      · exact exc b (b*k) u v hexc sf res (dvd_mul_right ..) hu huv vmax cop
          (e.symm.trans ht) (ht ▸ hn)
      exact sm b (b*k) u v blo lo hexc sf res (dvd_mul_right ..) hu huv vmax cop
          (e.symm.trans ht) (ht ▸ hn)
    by_cases mid : b ≤ 200000000
    · exact med b (by omega) mid k u v sf b16 pb hu huv vmax cop eq' (e ▸ hn)
    have hne : k ≠ 1 := by
      rintro rfl
      simp only [one_pow,mul_one] at eq'
      exact lucas_no_cubes hu hv cop eq'
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
    have kmin := (pr p hp (dvd_mul_of_dvd_right hd b)).2.trans (Nat.le_of_dvd hk hd)
    have kmax : k ≤ 621314 := by
      by_contra! h
      have : 200000001^3*621315^2 ≤ b^3*k^2 := by gcongr <;> omega
      omega
    exact big k kmin kmax b u v (by omega) b16 pk hu huv vmax cop eq' (hm ▸ hn)
  rcases le_total x y with h|h
  · exact step x y hx h hc he
  · exact step y x hy h hc.symm (he.trans (add_comm ..))

end OMA.R_mo_191889_R3
