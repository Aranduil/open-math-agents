import OMAStatements.S_oeis_a198444

-- Reduction oeis-a198444.R1 of A198444: Values x for record minima of the positive distance d between the square of an integer y and the fifth power of a positive integer
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a198444_R1

/- The finite calculation below covers x < 549976.
At or above that threshold a violation would give y² = x⁵ + d with 0 < d < 657099024.
A square d gives a product of two integers differing by 2√d.
For nonsquare d we work in ℤ[√d], using a short basis vector in the
lattice a ≡ b y (mod x). No coprimality of x and y is required. -/

/-- Diagonal quintics for square gaps. The coefficients are coprime,
and their ratio cannot be a rational fifth power. Since g divides 2*k
and t*w = g^2, the family of coefficient pairs is finite. -/
def H1 : Prop :=
  ∀ k g t w : ℕ, 0 < k → k ≤ 25633 → 0 < g → g ∣ 2*k → t*w=g^2 → t.Coprime w →
    (¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ t*r^5=w*s^5) →
    ∀ m n : ℕ, 0 < m → 0 < n → t ∣ m^5 → w ∣ n^5 →
      t*n^5 = w*m^5 + 2*k*g → m*n < 549976

/-- Integral binary quintics with bounded data and value minus one.
The four recurrences determine the last four coefficients. The minor
implies (c*g - h*f)^2 = d*f^2 + c^5, so g also has only finitely many
possibilities. The remaining variables v,b are the two arguments. -/
def H2 : Prop :=
  ∀ d T c h l f g i j k m : ℤ,
    0 < d → d < 657099024 → ¬ IsSquare d →
    0 < T → (T-1)^2 < d → d ≤ T^2 →
    c ≠ 0 → |c| ≤ T → 0 ≤ h → h < |c| → h^2-c*l=d →
    0 < f → d*f^2 ≤ 2048*T^5 → g^2-f*i=c^3 →
    c*i = 2*h*g-l*f → c*j = 2*h*i-l*g → c*k = 2*h*j-l*i → c*m = 2*h*k-l*j →
    (∀ z w : ℤ, w ≠ 0 →
      f*z^5 - 5*g*z^4*w + 10*i*z^3*w^2 - 10*j*z^2*w^3 + 5*k*z*w^4 - m*w^5 ≠ 0) →
    ∀ v b : ℤ, 0 < b →
      f*v^5 - 5*g*v^4*b + 10*i*v^3*b^2 - 10*j*v^2*b^3 + 5*k*v*b^4 - m*b^5 = -1 →
      c*v^2 - 2*h*v*b + l*b^2 < 549976

/- Write (y-k,y+k) = g(u,v). Distribute x between the coprime
parts u and v, so the two factors left over multiply to g². -/
lemma split_product (x g u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hcop : u.Coprime v) (h : x^5 = g^2 * (u*v)) :
    ∃ m n t w : ℕ, m*n = x ∧ t*w = g^2 ∧ m^5 = u*t ∧ n^5 = v*w := by
  let m := Nat.gcd x u
  obtain ⟨n,hn⟩ := Nat.gcd_dvd_left x u
  change x = m*n at hn
  have hd : u ∣ x^5 := by rw [h]; exact dvd_mul_of_dvd_right (dvd_mul_right u v) _
  have hm : u ∣ m^5 := by
    have hh : Nat.gcd (x^5) u ∣ (Nat.gcd x u)^5 := gcd_pow_left_dvd_pow_gcd
    rwa [Nat.gcd_eq_right hd] at hh
  have hc : v.Coprime (m^5) :=
    (hcop.symm.of_dvd_right (Nat.gcd_dvd_right x u)).pow_right _
  have hnv : v ∣ n^5 := by
    apply hc.dvd_of_dvd_mul_left
    rw [← mul_pow, ← hn, h]
    exact dvd_mul_of_dvd_right (dvd_mul_left v u) _
  obtain ⟨t,ht⟩ := hm
  obtain ⟨w,hw⟩ := hnv
  refine ⟨m,n,t,w,hn.symm,?_,ht,hw⟩
  apply mul_right_cancel₀ (show u*v ≠ 0 by positivity)
  rw [← h,hn,mul_pow,ht,hw]
  ring

/- If the diagonal coefficient ratio is a rational fifth power,
the reduced factors themselves must be fifth powers. -/
lemma fifth_ratio {u v r s : ℕ} (h : u.Coprime v)
    (hr : 0 < r) (e : u*r^5=v*s^5) : ∃ p q : ℕ, u=p^5 ∧ v=q^5 := by
  let g := Nat.gcd r s
  let q := r / g
  let p := s / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  have hr' : q*g=r := Nat.div_mul_cancel (Nat.gcd_dvd_left r s)
  have hs' : p*g=s := Nat.div_mul_cancel (Nat.gcd_dvd_right r s)
  have he : u*q^5=v*p^5 := by
    apply mul_right_cancel₀ (show g^5 ≠ 0 by positivity)
    rw [mul_assoc,mul_assoc,← mul_pow,← mul_pow,hr',hs']
    exact e
  have hc : q.Coprime p := Nat.coprime_div_gcd_div_gcd hg
  have hc' : (q^5).Coprime (p^5) := (hc.pow_right _).pow_left _
  have h1 : u ∣ p^5 := h.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  have h2 : p^5 ∣ u := hc'.symm.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _)
  have h3 : v ∣ q^5 := h.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right _ _)
  have h4 : q^5 ∣ v := hc'.dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_left _ _)
  exact ⟨p,q,Nat.dvd_antisymm h1 h2,Nat.dvd_antisymm h3 h4⟩

/- In that case g times the difference of fifth powers is at most
51266. The larger base is at most 16, too small to reach the tail. -/
lemma ratio_impossible {x k g p q : ℕ} (hx : 549976 ≤ x)
    (hk : 0 < k) (hk' : k ≤ 25633) (hg : 0 < g)
    (he : g*q^5=g*p^5+2*k) (hn : x^5=g^2*(p^5*q^5)) : False := by
  have hpq : p < q := by
    by_contra! h
    have : g*q^5 ≤ g*p^5 := by gcongr
    omega
  have h1 : g*q^4 ≤ 2*k := by
    have h2 : p^5 + q^4 ≤ q^5 := by
      calc
        p^5 + q^4 = p*p^4 + q^4 := by ring
        _ ≤ p*q^4 + q^4 := by gcongr
        _ = (p+1)*q^4 := by ring
        _ ≤ q*q^4 := Nat.mul_le_mul_right _ hpq
        _ = q^5 := by ring
    have h3 := Nat.mul_le_mul_left g h2
    rw [mul_add] at h3
    omega
  have hq : q ≤ 16 := by
    by_contra! h
    have hhi : 1 * 17^4 ≤ g*q^4 := by gcongr <;> omega
    omega
  have hg' : g ≤ 51266 := by
    have : g*1^4 ≤ g*q^4 := by gcongr; omega
    norm_num at this
    omega
  have hh : (549976:ℕ)^5 ≤ 51266^2*(16^5*16^5) := by
    calc
      _ ≤ x^5 := by gcongr
      _ = _ := hn
      _ ≤ _ := by gcongr; omega
  norm_num at hh

lemma diagonal_primitive (h1 : H1) (k g t w m n : ℕ) (hk : 0 < k) (hk' : k ≤ 25633)
    (hg : 0 < g) (hgd : g ∣ 2*k) (htw : t*w=g^2)
    (hr : ¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ t*r^5=w*s^5)
    (hm : 0 < m) (hn : 0 < n) (ht : t ∣ m^5) (hw : w ∣ n^5)
    (hbin : t*n^5=w*m^5+2*k*g) : m*n < 549976 := by
  let e := Nat.gcd t w
  let T := t/e
  let W := w/e
  let G := g/e
  have ht' : 0 < t := Nat.pos_of_ne_zero (by
    intro he; rw [he,zero_mul] at htw; exact (pow_ne_zero 2 hg.ne') htw.symm)
  have he : 0 < e := Nat.gcd_pos_of_pos_left _ ht'
  have hT : e*T=t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t w)
  have hW : e*W=w := Nat.mul_div_cancel' (Nat.gcd_dvd_right t w)
  have heg : e ∣ g := by
    rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0),← htw,sq]
    exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hG : e*G=g := Nat.mul_div_cancel' heg
  have hG' : 0 < G := pos_of_mul_pos_right (by rwa [hG] : 0 < e*G) he.le
  have hGd : G ∣ 2*k := dvd_trans ⟨e,by rw [mul_comm,hG]⟩ hgd
  have hTW : T*W=G^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 he.ne')
    rw [← mul_pow,hG,← htw,← hT,← hW]
    ring
  refine h1 k G T W hk hk' hG' hGd hTW (Nat.coprime_div_gcd_div_gcd he) ?_ m n hm hn
    (dvd_trans ⟨e,by rw [mul_comm,hT]⟩ ht) (dvd_trans ⟨e,by rw [mul_comm,hW]⟩ hw) ?_
  · rintro ⟨r,s,hr',hs',heq⟩
    apply hr
    refine ⟨r,s,hr',hs',?_⟩
    rw [← hT,← hW,mul_assoc,mul_assoc,heq]
  · apply mul_left_cancel₀ he.ne'
    rw [← mul_assoc,hT,mul_add,← mul_assoc,hW,mul_left_comm e,hG,hbin]

lemma square_tail (h1 : H1) {x y k : ℕ} (hx : 549976 ≤ x)
    (hk : 0 < k) (hk' : k ≤ 25633) (he : y^2=x^5+k^2) : False := by
  have hky : k < y := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    rw [he]
    exact Nat.lt_add_of_pos_left (by positivity)
  let g := Nat.gcd (y-k) (y+k)
  let u := (y-k)/g
  let v := (y+k)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hu : g*u = y-k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hv : g*v = y+k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hu' : 0 < u := pos_of_mul_pos_right (by rw [hu]; omega : 0 < g*u) (Nat.zero_le g)
  have hv' : 0 < v := pos_of_mul_pos_right (by rw [hv]; omega : 0 < g*v) (Nat.zero_le g)
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hn : x^5 = g^2*(u*v) := by
    calc
      x^5 = (y-k)*(y+k) := by
        have hk1 := Nat.sub_add_cancel hky.le
        nlinarith [congrArg (fun z : ℕ => z^2) hk1]
      _ = g^2*(u*v) := by rw [← hu,← hv]; ring
  have hdelta : g*v=g*u+2*k := by omega
  have hgd : g ∣ 2*k := ⟨v-u, by rw [Nat.mul_sub]; omega⟩
  obtain ⟨m,n,t,w,hmn,htw,ht,hw⟩ := split_product x g u v hu' hv' hcop hn
  have hmn' : 0 < m ∧ 0 < n := by
    constructor
    · by_contra! h; have : m = 0 := by omega
      rw [this,zero_mul] at hmn
      omega
    · by_contra! h; have : n = 0 := by omega
      rw [this,mul_zero] at hmn
      omega
  have hratio : ¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ t*r^5=w*s^5 := by
    rintro ⟨r,s,_,hs,heq⟩
    have hcr : u*(n*s)^5 = v*(m*r)^5 := by
      rw [mul_pow,mul_pow,ht,hw]
      rw [show u*(v*w*s^5) = u*v*(w*s^5) by ring, ← heq]
      ring
    obtain ⟨p,q,huq,hvq⟩ := fifth_ratio hcop (by have := hmn'.2; positivity) hcr
    rw [huq,hvq] at hdelta hn
    exact ratio_impossible hx hk hk' hg hdelta hn
  have hbin : t*n^5=w*m^5+2*k*g := by
    rw [ht,hw]
    calc
      _ = (t*w)*v := by ring
      _ = g*(g*v) := by rw [htw]; ring
      _ = (t*w)*u+2*k*g := by rw [hdelta,htw]; ring
      _ = _ := by ring
  have hlt := diagonal_primitive h1 k g t w m n hk hk' hg hgd htw hratio hmn'.1 hmn'.2
    ⟨u,by rw [ht,mul_comm]⟩ ⟨v,by rw [hw,mul_comm]⟩ hbin
  omega

/- Dirichlet approximation to y/x gives a vector with both
squared coordinates (the second weighted by d) at most T*x. -/
lemma small_pair (x T : ℕ) (hT : 0 < T) (hx : T ≤ x) (y d : ℤ)
    (hd' : d ≤ T^2) :
    ∃ a b : ℤ, 0 < b ∧ (x : ℤ) ∣ a-b*y ∧ a^2 ≤ T*x ∧ d*b^2 ≤ T*x := by
  have hTp : (0:ℝ) < T := by exact_mod_cast hT
  let n := Nat.sqrt (x / T)
  have nx : n^2 * T ≤ x := by
    rw [sq]
    exact Nat.le_div_iff_mul_le hT |>.mp (Nat.sqrt_le _)
  have xn : x < (n+1)^2 * T := by
    rw [sq]
    exact Nat.div_lt_iff_lt_mul hT |>.mp (Nat.lt_succ_sqrt _)
  have hn : 0 < n := Nat.sqrt_pos.mpr (Nat.div_pos hx hT)
  obtain ⟨j,b,hb,hbn,h⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((y : ℝ) / x) hn
  refine ⟨b*y-j*x,b,hb,⟨-j, by ring⟩,?_,?_⟩
  · have hx' : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hab : |(b:ℝ)*y - j*x| * (n+1 : ℝ) ≤ x := by
      rw [← mul_div_assoc, div_sub' hx'.ne', abs_div, abs_of_pos hx'] at h
      simpa [mul_one, mul_comm] using (div_le_div_iff₀ hx' (by positivity : (0:ℝ) < n+1)).mp h
    have ht : (x:ℝ) < (n+1 : ℝ)^2 * T := by exact_mod_cast xn
    have hh := pow_le_pow_left₀ (by positivity) hab 2
    rw [mul_pow, sq_abs] at hh
    have ht' : ((b:ℝ)*y - j*x)^2 ≤ T*x := by
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (n+1 : ℝ)^2)
      nlinarith only [hh, mul_le_mul_of_nonneg_left ht.le hx'.le]
    exact_mod_cast ht'
  · have hnx : (n:ℤ)^2 * T ≤ x := by exact_mod_cast nx
    calc
      d*b^2 ≤ T^2 * (n:ℤ)^2 := by gcongr
      _ ≤ T*(x:ℤ) := by nlinarith only [mul_le_mul_of_nonneg_left hnx (Int.natCast_nonneg T)]

/- Write (a+b√d)⁵/(y+√d) = r+s√d. Here B and C are the quartics
in the two coordinates a*C + b*B√d of the numerator. Bound the
imaginary coefficient s using x⁵s = y*b*B - a*C. -/
lemma quintic_bounds (x y d a b T s : ℤ) (hx : 100 ≤ x)
    (hT : 0 < T) (htx : T ≤ x) (hd : 0 < d) (hd' : d ≤ T^2)
    (hy : 0 ≤ y) (h : y^2 = x^5 + d)
    (ha : a^2 ≤ T*x) (hb : 0 < b) (hb' : d*b^2 ≤ T*x)
    (hs : y*(5*a^4*b + 10*d*a^2*b^3 + d^2*b^5) -
        (a^5 + 10*d*a^3*b^2 + 5*d^2*a*b^4) = x^5*s) :
    0 < s ∧ d*s^2 ≤ 2048*T^5 := by
  let U := a^2
  let V := d*b^2
  let B := 5*U^2 + 10*U*V + V^2
  let C := U^2 + 10*U*V + 5*V^2
  have hU : 0 ≤ U := sq_nonneg a
  have hV : 0 < V := by unfold V; positivity
  have hB : 0 < B := by unfold B; positivity
  have hC : 0 < C := by unfold C; positivity
  have lo : C ≤ 5*B := by
    unfold C B
    nlinarith only [sq_nonneg U, mul_nonneg hU hV.le]
  have up : B ≤ 16*(T*x)^2 := by
    change U ≤ T*x at ha
    change V ≤ T*x at hb'
    calc
      B ≤ 5*(T*x)^2 + 10*(T*x)*(T*x) + (T*x)^2 := by unfold B; gcongr
      _ = _ := by ring
  have hxx : 25*x^2 < x^5 := by
    have h1 : (100:ℤ)^3 ≤ x^3 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg x), show 0 < x^2 by positivity]
  have hax : |a| ≤ x := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by omega)
    rw [sq_abs]
    nlinarith only [ha, mul_le_mul_of_nonneg_right htx (show 0 ≤ x by omega)]
  have hxy : 5*x < y := by
    apply lt_of_pow_lt_pow_left₀ 2 hy
    linarith only [hxx,h,hd]
  have hab : |a*C| < y*(b*B) := by
    rw [abs_mul, abs_of_pos hC]
    calc
      _ ≤ x*(5*B) := by gcongr
      _ = (5*x)*B := by ring
      _ < y*B := by gcongr
      _ ≤ y*(b*B) := by nlinarith only [mul_nonneg hy (mul_nonneg (show 0 ≤ b-1 by omega) hB.le)]
  have eq : y*(b*B) - a*C = x^5*s := by
    unfold B C U V
    linear_combination hs
  have s1 : 0 < x^5*s := by rw [← eq]; linarith only [(abs_lt.mp hab).2]
  have s2 : x^5*s ≤ 2*y*(b*B) := by rw [← eq]; linarith only [(abs_lt.mp hab).1]
  refine ⟨pos_of_mul_pos_right s1 (by positivity), ?_⟩
  have yy : y^2 ≤ 2*x^5 := by
    have ht2 : T^2 ≤ x^2 := by gcongr
    linarith only [h,hd',ht2,hxx,sq_nonneg x]
  apply le_of_mul_le_mul_left _ (show 0 < (x^5)^2 by positivity)
  calc
    _ = d*(x^5*s)^2 := by ring
    _ ≤ d*(2*y*(b*B))^2 := by gcongr
    _ = 4*y^2*(d*b^2)*B^2 := by ring
    _ ≤ 4*(2*x^5)*(T*x)*(16*(T*x)^2)^2 := by gcongr
    _ = _ := by ring

lemma no_zero (d a b : ℤ) (hd : ¬ IsSquare d) (hb : 0 < b) : a^2 - d*b^2 ≠ 0 := by
  intro he
  apply hd
  rw [← Rat.isSquare_intCast_iff]
  refine ⟨(a:ℚ)/b,?_⟩
  rw [← sq,div_pow,eq_div_iff (by positivity)]
  exact_mod_cast (sub_eq_zero.mp he).symm

lemma mixed_divisor {R : Type*} [CommRing R] (z x A B : R)
    (hx : z ∣ x^5) (ha : ∃ j, z ∣ A - x*j) (hb : ∃ k, z ∣ B - x*k)
    (i : ℕ) (hi : i ≤ 5) : z ∣ A^(5-i) * B^i := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨k,hk⟩ := hb
  have ha' := sub_dvd_pow_sub_pow A (x*j) (5-i)
  have hb' := sub_dvd_pow_sub_pow B (x*k) i
  have hp : z ∣ (x*j)^(5-i) * (x*k)^i := by
    rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hi]
    exact dvd_mul_of_dvd_left hx _
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left (hj.trans ha') (B^i))
    (dvd_mul_of_dvd_right (hk.trans hb') ((x*j)^(5-i)))) hp using 1
  ring

lemma cancel_quadratic {d x y : ℤ} (hx : 0 < x) (h : y^2 = x^5+d)
    {A B : Zsqrtd d} (he : (⟨y,1⟩ : Zsqrtd d)*A = ⟨y,1⟩*B) : A=B := by
  have e1 := congrArg Zsqrtd.re he
  have e2 := congrArg Zsqrtd.im he
  simp at e1 e2
  ext
  · apply mul_left_cancel₀ (show x^5 ≠ 0 by positivity)
    linear_combination y*e1 - d*e2 - (A.re-B.re)*h
  · apply mul_left_cancel₀ (show x^5 ≠ 0 by positivity)
    linear_combination y*e2 - e1 - (A.im-B.im)*h

lemma coeff_id {d x y a b : ℤ} {R : Zsqrtd d} (h : y^2 = x^5+d)
    (he : (⟨a,b⟩ : Zsqrtd d)^5 = ⟨y,1⟩ * R) :
    y*(5*a^4*b + 10*d*a^2*b^3 + d^2*b^5) -
      (a^5 + 10*d*a^3*b^2 + 5*d^2*a*b^4) = x^5 * R.im := by
  have h1 := congrArg Zsqrtd.re he
  have h2 := congrArg Zsqrtd.im he
  simp [pow_succ] at h1 h2
  linear_combination y*h2 - h1 + R.im*h

lemma norm_id {d x y a b c : ℤ} {R : Zsqrtd d} (hx : 0 < x)
    (h : y^2 = x^5+d) (hc : a^2-d*b^2 = x*c)
    (he : (⟨a,b⟩ : Zsqrtd d)^5 = ⟨y,1⟩ * R) :
    R.re^2 - d*R.im^2 = c^5 := by
  have h1 := congrArg Zsqrtd.norm he
  simp only [pow_succ, pow_zero, Zsqrtd.norm_mul] at h1
  simp [Zsqrtd.norm] at h1
  have h2 : (a^2-d*b^2)^5 = (y^2-d)*(R.re^2 - d*R.im^2) := by convert h1 using 1 <;> ring
  rw [hc,h,add_sub_cancel_right,mul_pow] at h2
  exact mul_left_cancel₀ (show x^5 ≠ 0 by positivity) h2.symm

/- Divide out the content in the coordinates ((a-by)/x,b)
of the lattice itself. Bezout then completes this vector to a basis. -/
lemma lattice_basis (x y d a b M : ℤ) (hd : 0 < d) (hb : 0 < b)
    (hm : x ∣ a-b*y) (ha : a^2 ≤ M) (hb' : d*b^2 ≤ M) :
    ∃ A B U V : ℤ, 0 < B ∧ x ∣ A-B*y ∧ x ∣ U-V*y ∧ A*V-B*U=x ∧
        A^2 ≤ M ∧ d*B^2 ≤ M := by
  obtain ⟨j,hj⟩ := hm
  let g : ℤ := Int.gcd j b
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_right j hb.ne'
  obtain ⟨m,hm⟩ := Int.gcd_dvd_left j b
  obtain ⟨n,hn⟩ := Int.gcd_dvd_right j b
  change j = g*m at hm
  change b = g*n at hn
  let v := Int.gcdA j b
  let u := -Int.gcdB j b
  have huv : m*v-n*u=1 := by
    apply mul_left_cancel₀ hg.ne'
    have eq : g = j*v - b*u := by
      unfold g v u
      rw [mul_neg,sub_neg_eq_add]
      exact Int.gcd_eq_gcd_ab j b
    linear_combination -eq - v*hm + u*hn
  have hp : 0 < n := pos_of_mul_pos_right (hn ▸ hb : 0 < g*n) hg.le
  have hA : a = g*(m*x+n*y) := by rw [hm,hn] at hj; linear_combination hj
  have gg : 1 ≤ g^2 := by nlinarith
  refine ⟨m*x+n*y,n,u*x+v*y,v,hp,⟨m,by ring⟩,⟨u,by ring⟩,?_,?_,?_⟩
  · linear_combination x*huv
  · rw [hA,mul_pow] at ha
    nlinarith only [ha,mul_le_mul_of_nonneg_right gg (sq_nonneg (m*x+n*y))]
  · rw [hn,mul_pow] at hb'
    nlinarith only [hb',mul_le_mul_of_nonneg_right gg (show 0 ≤ d*n^2 by positivity)]

lemma paired_norm (x y d a b u v : ℤ) (he : y^2 = x^5+d)
    (ha : x ∣ a-b*y) (hu : x ∣ u-v*y) : x ∣ a*u-d*b*v := by
  have h1 : b*y ≡ a [ZMOD x] := Int.modEq_iff_dvd.mpr ha
  have h2 : v*y ≡ u [ZMOD x] := Int.modEq_iff_dvd.mpr hu
  have hd : d ≡ y^2 [ZMOD x] := by
    rw [Int.modEq_iff_dvd,he,add_sub_cancel_right]
    exact dvd_pow_self _ (by decide)
  apply Int.modEq_iff_dvd.mp
  calc
    d*b*v ≡ y^2*b*v [ZMOD x] := by gcongr
    _ = (b*y)*(v*y) := by ring
    _ ≡ a*u [ZMOD x] := h1.mul h2

/- Subtracting a multiple of the first basis vector from the
second reduces the mixed coefficient h modulo |c|. The norm on this
basis, divided by x, has coefficients c, 2h, l with h²-cl=d. -/
lemma normalize_basis (x y d a b u v c : ℤ)
    (hx : 0 < x) (he : y^2 = x^5+d) (ha : x ∣ a-b*y) (hu : x ∣ u-v*y)
    (hv : a*v-b*u=x) (hc : a^2-d*b^2=x*c) (hc0 : c ≠ 0) :
    ∃ U V h l : ℤ, x ∣ U-V*y ∧ a*V-b*U=x ∧ a*U-d*b*V=x*h ∧ U^2-d*V^2=x*l ∧
      0 ≤ h ∧ h < |c| ∧ h^2-c*l=d := by
  obtain ⟨z,hz⟩ := paired_norm x y d a b u v he ha hu
  let q := z / c
  let U := u-q*a
  let V := v-q*b
  have hv' : a*V-b*U=x := by unfold U V; linear_combination hv
  have hh : a*U-d*b*V=x*(z%c) := by
    have hm : c*q + z%c=z := Int.mul_ediv_add_emod z c
    unfold U V
    linear_combination hz - q*hc - x*hm
  have hu' : x ∣ U-V*y := by
    have eq : U-V*y = (u-v*y)-q*(a-b*y) := by unfold U V; ring
    rw [eq]
    exact dvd_sub hu (dvd_mul_of_dvd_right ha q)
  obtain ⟨l,hl⟩ := paired_norm x y d U V U V he hu' hu'
  rw [← sq,mul_assoc,← sq] at hl
  refine ⟨U,V,z%c,l,hu',hv',hh,hl,Int.emod_nonneg z hc0,Int.emod_lt_abs z hc0,?_⟩
  apply mul_left_cancel₀ (show x^2 ≠ 0 by positivity)
  calc
    _ = (x*(z%c))^2 - (x*c)*(x*l) := by ring
    _ = d*(a*V-b*U)^2 := by rw [← hh,← hc,← hl]; ring
    _ = _ := by rw [hv']; ring

lemma basis_formula (x d a b u v c h l : ℤ)
    (hx : 0 < x) (hv : a*v-b*u=x) (hc : a^2-d*b^2=x*c)
    (hh : a*u-d*b*v=x*h) (hl : u^2-d*v^2=x*l) :
    (c:Zsqrtd d)*⟨u,v⟩ = (⟨h,1⟩ : Zsqrtd d)*⟨a,b⟩ ∧
      c*v^2-2*h*v*b+l*b^2=x := by
  constructor
  · ext
    · simp
      apply mul_left_cancel₀ hx.ne'
      linear_combination -u*hc + a*hh + d*b*hv
    · simp
      apply mul_left_cancel₀ hx.ne'
      linear_combination -v*hc + b*hh + a*hv
  · apply mul_left_cancel₀ hx.ne'
    linear_combination -v^2*hc + 2*v*b*hh - b^2*hl + (a*v-b*u+x)*hv

/- A zero with integer slope t would force the integer
5*y-t to lie strictly between 0 and 1. -/
lemma no_integer_direction (y d t : ℤ) (hd : 0 < d) (hy : 40*d < y)
    (he : t^5 + 10*d*t^3 + 5*d^2*t = y*(5*t^4 + 10*d*t^2 + d^2)) : False := by
  let P := t^4+10*d*t^2+5*d^2
  let Q := 5*t^4+10*d*t^2+d^2
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have ht : t*P=y*Q := by unfold P Q; linear_combination he
  have ht0 : 0 < t := pos_of_mul_pos_left (ht.symm ▸ (show 0 < y*Q by
    have : 0 < y := by omega
    positivity) : 0 < t*P) hp.le
  have hu : P ≤ 5*Q := by
    unfold P Q
    linarith only [show 0 < t^4 by positivity,show 0 < d*t^2 by positivity]
  have ht8 : 8*d < t := by
    have h1 : y*Q ≤ (5*t)*Q := by rw [← ht]; nlinarith only [mul_le_mul_of_nonneg_left hu ht0.le]
    have h2 := le_of_mul_le_mul_right h1 hq
    omega
  have h1 : (5*y-t)*Q = 40*d*t^3+24*d^2*t := by unfold Q; linear_combination -5*he
  have hp1 : 0 < (5*y-t)*Q := by rw [h1]; positivity
  have hp2 : (5*y-t)*Q < Q := by
    rw [h1]
    unfold Q
    have ha : 0 < (t-8*d)*t^3 := mul_pos (by omega) (by positivity)
    have hb : 0 < (10*t-24*d)*(d*t) := mul_pos (by omega) (by positivity)
    linarith only [ha,hb,sq_nonneg d]
  have hh := pos_of_mul_pos_left hp1 hq.le
  have he' : 1*Q ≤ (5*y-t)*Q := mul_le_mul_of_nonneg_right (by omega) hq.le
  linarith only [hp2,he']

/- The polynomial in the slope is monic. Clearing the common
factor shows that a rational zero would be integral. -/
lemma no_direction (y d a b : ℤ) (hd : 0 < d) (hy : 40*d < y)
    (he : a^5 + 10*d*a^3*b^2 + 5*d^2*a*b^4 =
      y*(5*a^4*b + 10*d*a^2*b^3 + d^2*b^5)) : a=0 ∧ b=0 := by
  by_cases hb : b=0
  · subst b
    simp at he
    exact ⟨he,rfl⟩
  let g : ℤ := Int.gcd a b
  have hg : 0 < g := by unfold g; exact_mod_cast Int.gcd_pos_of_ne_zero_right a hb
  obtain ⟨m,hm⟩ := Int.gcd_dvd_left a b
  obtain ⟨n,hn⟩ := Int.gcd_dvd_right a b
  change a=g*m at hm
  change b=g*n at hn
  have hc : IsCoprime n m := by
    refine ⟨Int.gcdB a b,Int.gcdA a b,?_⟩
    apply mul_left_cancel₀ hg.ne'
    have hh : g=a*Int.gcdA a b + b*Int.gcdB a b := Int.gcd_eq_gcd_ab _ _
    linear_combination -hh - Int.gcdA a b*hm - Int.gcdB a b*hn
  have he' : m^5+10*d*m^3*n^2+5*d^2*m*n^4=y*(5*m^4*n+10*d*m^2*n^3+d^2*n^5) := by
    apply mul_left_cancel₀ (pow_ne_zero 5 hg.ne')
    rw [hm,hn] at he
    linear_combination he
  have hdiv : n ∣ m^5 :=
    ⟨y*(5*m^4+10*d*m^2*n^2+d^2*n^4)-10*d*m^3*n-5*d^2*m*n^3, by linear_combination he'⟩
  have hn1 := (hc.pow_right : IsCoprime n (m^5)).isUnit_of_dvd hdiv
  obtain ⟨t,ht⟩ := (hn1.dvd : n ∣ m)
  apply False.elim
  apply no_integer_direction y d t hd hy
  apply mul_left_cancel₀ (pow_ne_zero 5 hn1.ne_zero)
  rw [ht] at he'
  linear_combination he'

/- Let A = a+b√d and B = u+v√d. Divide each A^(5-i) B^i by
Z = y+√d. The quotients lie in ℤ[√d] because A and B are multiples
of x modulo Z, and Z divides x⁵. Multiplication by (h+√d)/c takes
each quotient to the next. The identity v*A-b*B=x gives a value
of -1 for the imaginary part of (v*A-b*B)⁵/Z. -/
lemma get_forms {d x y a b u v c h : ℤ} (hx : 0 < x) (hd : 0 < d) (hy : 40*d < y) (he : y^2 = x^5+d)
    (ha : x ∣ a-b*y) (hu : x ∣ u-v*y) (hv : a*v-b*u=x)
    (hl : (c:Zsqrtd d)*⟨u,v⟩ = (⟨h,1⟩ : Zsqrtd d)*⟨a,b⟩) :
    ∃ F G I J K L : Zsqrtd d,
      (⟨a,b⟩ : Zsqrtd d)^5 = ⟨y,1⟩ * F ∧
      (c:Zsqrtd d)*G = ⟨h,1⟩*F ∧ (c:Zsqrtd d)*I = ⟨h,1⟩*G ∧
      (c:Zsqrtd d)*J = ⟨h,1⟩*I ∧ (c:Zsqrtd d)*K = ⟨h,1⟩*J ∧
      (c:Zsqrtd d)*L = ⟨h,1⟩*K ∧
      (∀ z w : ℤ, w ≠ 0 →
        F.im*z^5 - 5*G.im*z^4*w + 10*I.im*z^3*w^2 - 10*J.im*z^2*w^3 +
          5*K.im*z*w^4 - L.im*w^5 ≠ 0) ∧
      F.im*v^5 - 5*G.im*v^4*b + 10*I.im*v^3*b^2 - 10*J.im*v^2*b^3 +
        5*K.im*v*b^4 - L.im*b^5 = -1 := by
  let A : Zsqrtd d := ⟨a,b⟩
  let B : Zsqrtd d := ⟨u,v⟩
  let Z : Zsqrtd d := ⟨y,1⟩
  let W : Zsqrtd d := ⟨h,1⟩
  have hz : (x:Zsqrtd d)^5 = Z*(⟨y,-1⟩ : Zsqrtd d) := by
    rw [← Int.cast_pow]
    unfold Z
    ext <;> simp [pow_succ]
    linear_combination -he
  have hza : ∃ j : Zsqrtd d, Z ∣ A - x*j := by
    obtain ⟨t,ht⟩ := ha
    refine ⟨t,b,?_⟩
    unfold A Z
    ext <;> simp
    linear_combination ht
  have hzb : ∃ j : Zsqrtd d, Z ∣ B - x*j := by
    obtain ⟨t,ht⟩ := hu
    refine ⟨t,v,?_⟩
    unfold B Z
    ext <;> simp
    linear_combination ht
  have mix := mixed_divisor Z x A B ⟨_,hz⟩ hza hzb
  obtain ⟨F,hF⟩ := mix 0 (by decide)
  obtain ⟨G,hG⟩ := mix 1 (by decide)
  obtain ⟨I,hI⟩ := mix 2 (by decide)
  obtain ⟨J,hJ⟩ := mix 3 (by decide)
  obtain ⟨K,hK⟩ := mix 4 (by decide)
  obtain ⟨L,hL⟩ := mix 5 (by decide)
  norm_num only [Nat.reduceSub,pow_zero,pow_one,one_mul,mul_one] at hF hG hI hJ hK hL
  have hlink : (c:Zsqrtd d)*B = W*A := hl
  have evalForm (z w : ℤ) : ∃ R : Zsqrtd d,
      ((z:Zsqrtd d)*A - w*B)^5 = Z*R ∧
      R.im = F.im*z^5 - 5*G.im*z^4*w + 10*I.im*z^3*w^2 - 10*J.im*z^2*w^3 +
        5*K.im*z*w^4 - L.im*w^5 := by
    refine ⟨(↑(z^5 : ℤ))*F - (↑(5*z^4*w : ℤ))*G + (↑(10*z^3*w^2 : ℤ))*I -
        (↑(10*z^2*w^3 : ℤ))*J + (↑(5*z*w^4 : ℤ))*K - (↑(w^5 : ℤ))*L,?_,?_⟩
    · push_cast
      linear_combination (z:Zsqrtd d)^5*hF - 5*(z:Zsqrtd d)^4*w*hG +
        10*(z:Zsqrtd d)^3*w^2*hI - 10*(z:Zsqrtd d)^2*w^3*hJ +
        5*(z:Zsqrtd d)*w^4*hK - (w:Zsqrtd d)^5*hL
    · simp only [Zsqrtd.im_sub, Zsqrtd.im_add, Zsqrtd.im_mul,
        Zsqrtd.re_intCast, Zsqrtd.im_intCast]
      ring
  refine ⟨F,G,I,J,K,L,hF,?_,?_,?_,?_,?_,?_,?_⟩
  · apply cancel_quadratic hx he
    change Z * (c*G) = Z * (W*F)
    linear_combination -(c:Zsqrtd d)*hG + W*hF + A^4*hlink
  · apply cancel_quadratic hx he
    change Z * (c*I) = Z * (W*G)
    linear_combination -(c:Zsqrtd d)*hI + W*hG + A^3*B*hlink
  · apply cancel_quadratic hx he
    change Z * (c*J) = Z * (W*I)
    linear_combination -(c:Zsqrtd d)*hJ + W*hI + A^2*B^2*hlink
  · apply cancel_quadratic hx he
    change Z * (c*K) = Z * (W*J)
    linear_combination -(c:Zsqrtd d)*hK + W*hJ + A*B^3*hlink
  · apply cancel_quadratic hx he
    change Z * (c*L) = Z * (W*K)
    linear_combination -(c:Zsqrtd d)*hL + W*hK + B^4*hlink
  · intro z w hw hn
    obtain ⟨R,hR,hi⟩ := evalForm z w
    have hz : (z:Zsqrtd d)*A - w*B = ⟨z*a-w*u,z*b-w*v⟩ := by
      unfold A B
      ext <;> simp
    rw [hz] at hR
    have hcoeff := coeff_id he hR
    rw [hi,hn,mul_zero] at hcoeff
    obtain ⟨h1,h2⟩ := no_direction y d _ _ hd hy (sub_eq_zero.mp hcoeff).symm
    apply (mul_ne_zero hw hx.ne')
    linear_combination b*h1 - a*h2 - w*hv
  · obtain ⟨R,hR,hi⟩ := evalForm v b
    have hdet : (v:Zsqrtd d)*A - b*B = x := by
      unfold A B
      ext <;> simp <;> first | linear_combination hv | ring
    rw [hdet,hz] at hR
    have hr : (⟨y,-1⟩ : Zsqrtd d) = R := cancel_quadratic hx he hR
    rw [← hi,← hr]

/- Eliminate the real coordinates to obtain an integral
second-order recurrence for the six imaginary coordinates. -/
lemma form_rec {d c h l : ℤ} (hc : c ≠ 0) (hd : h^2-c*l=d)
    {F G I : Zsqrtd d} (hf : (c:Zsqrtd d)*G = ⟨h,1⟩*F)
    (hg : (c:Zsqrtd d)*I = ⟨h,1⟩*G) :
    c*I.im = 2*h*G.im-l*F.im := by
  have e1 := congrArg Zsqrtd.im hf
  have e2 := congrArg Zsqrtd.re hf
  have e3 := congrArg Zsqrtd.im hg
  simp at e1 e2 e3
  apply mul_left_cancel₀ hc
  linear_combination c*e3 + e2 - h*e1 - F.im*hd

lemma form_minor {d c h l : ℤ} (hc : c ≠ 0) (hd : h^2-c*l=d)
    {F G I : Zsqrtd d} (hf : (c:Zsqrtd d)*G = ⟨h,1⟩*F)
    (hg : (c:Zsqrtd d)*I = ⟨h,1⟩*G) (hn : F.re^2-d*F.im^2=c^5) :
    G.im^2-F.im*I.im = c^3 := by
  have e1 := congrArg Zsqrtd.im hf
  simp at e1
  have e2 := form_rec hc hd hf hg
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  linear_combination (c*G.im - h*F.im + F.re)*e1 + hn - F.im^2*hd - c*F.im*e2

lemma nonsquare_tail (h2 : H2) (x : ℕ) (hx : 549976 ≤ x)
    (y d : ℤ) (hy : 0 ≤ y) (hd : 0 < d) (hdp : d < 657099024)
    (hns : ¬ IsSquare d) (he : y^2=(x:ℤ)^5+d) : False := by
  let T := Nat.sqrt d.toNat + 1
  have hT : 0 < T := by unfold T; omega
  have hsq : ((T:ℤ)-1)^2 < d := by
    have h1 : ((Nat.sqrt d.toNat : ℕ) : ℤ)^2 ≤ d := by
      rw [sq]
      have hcast := Int.ofNat_le.mpr (Nat.sqrt_le d.toNat)
      rw [Int.toNat_of_nonneg hd.le, Int.natCast_mul] at hcast
      exact hcast
    have hne : (↑(Nat.sqrt d.toNat) : ℤ)^2 ≠ d := fun h => hns ⟨_, by rw [← sq]; exact h.symm⟩
    simpa [T] using lt_of_le_of_ne h1 hne
  have hu : d ≤ (T:ℤ)^2 := by
    have h := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt d.toNat)
    rw [Int.toNat_of_nonneg hd.le, Int.natCast_mul] at h
    rw [sq]
    exact h.le
  have ht : T ≤ x := by
    have tmax : (T:ℤ) ≤ 25634 := by
      by_contra! h
      have hsq' : (25634:ℤ)^2 ≤ ((T:ℤ)-1)^2 := by gcongr; omega
      linarith only [hsq,hsq',hdp]
    omega
  have hx' : 0 < (x:ℤ) := by omega
  obtain ⟨a',b',hb',ha',ha0,hb0⟩ := small_pair x T hT ht y d hu
  obtain ⟨a,b,u,v,hb,ha,hv,hdet,haa,hbb⟩ :=
    lattice_basis x y d a' b' (T*x) hd hb' ha' ha0 hb0
  obtain ⟨c,hc⟩ := paired_norm x y d a b a b he ha ha
  rw [← sq,mul_assoc,← sq] at hc
  have hc0 : c ≠ 0 := by
    intro hc'
    exact no_zero d a b hns hb (by rw [hc,hc',mul_zero])
  have hcT : |c| ≤ (T:ℤ) := by
    apply le_of_mul_le_mul_left _ hx'
    rw [← abs_of_pos hx', ← abs_mul, abs_of_pos hx', ← hc, abs_le]
    constructor <;> nlinarith only [haa,hbb,sq_nonneg a,show 0 ≤ d*b^2 by positivity]
  obtain ⟨U,V,h,l,hU,hV,hh,hl,hh0,hhc,hform⟩ :=
    normalize_basis x y d a b u v c hx' he ha hv hdet hc hc0
  obtain ⟨hlink,hr⟩ := basis_formula x d a b U V c h l hx' hV hc hh hl
  have hy40 : 40*d < y := by
    have h1 : (549976:ℤ)^5 ≤ (x:ℤ)^5 := by gcongr; omega
    apply lt_of_pow_lt_pow_left₀ 2 hy
    have h2 : (40*d)^2 ≤ (40*657099024 : ℤ)^2 := by gcongr
    linarith only [he,h1,h2,hd]
  obtain ⟨F,G,I,J,K,L,hF,hG,hI,hJ,hK,hL,hroot,hunit⟩ :=
    get_forms hx' hd hy40 he ha hU hV hlink
  obtain ⟨hf,hdf⟩ := quintic_bounds x y d a b T F.im (by omega) (by omega) (by omega)
    hd hu hy he haa hb hbb (coeff_id he hF)
  have hminor := form_minor hc0 hform hG hI (norm_id hx' he hc hF)
  have hlt := h2 d T c h l F.im G.im I.im J.im K.im L.im hd hdp hns (by omega) hsq hu
    hc0 hcT hh0 hhc hform hf hdf hminor (form_rec hc0 hform hG hI)
    (form_rec hc0 hform hI hJ) (form_rec hc0 hform hJ hK) (form_rec hc0 hform hK hL)
    hroot V b hb hunit
  rw [hr] at hlt
  omega

/- Use a balanced binary tree of Boolean checks, of depth k. -/
lemma block_ok (f : ℕ → Bool) (k : ℕ) (i : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool) f
      (fun _ g j => g (2*j) && g (2*j+1)) k i = true) :
    ∀ j : ℕ, i*2^k ≤ j → j < (i+1)*2^k → f j = true := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,mul_one]
    intro j hj hj'
    obtain rfl : j = i := by omega
    exact h
  | succ k ih =>
    change (_ && _) = true at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    intro j hj hj'
    by_cases hh : j < (2*i+1)*2^k
    · apply ih (2*i) h1 j _ hh
      rw [pow_succ] at hj
      linarith only [hj]
    · apply ih (2*i+1) h2 j (by omega)
      rw [pow_succ] at hj'
      linarith only [hj']

/- Cover [lo,hi) by a block of length 2^k. Four integer Newton
steps produce a candidate t. Only the checked inequalities t² ≤ x⁵
and x⁵+d ≤ (t+1)² matter. The table comparison includes all indices
whose lower endpoints precede hi, even if blocks overlap. -/
lemma extend_gap (lo hi m d k : ℕ)
    (hu : hi ≤ lo + 2^k)
    (hd : ∀ i : Fin 31, OMA.S_oeis_a198444.xs.getD i.val 0 < hi → OMA.S_oeis_a198444.ds.getD i.val 0 ≤ d)
    (h : Nat.rec (motive := fun _ => ℕ → Bool)
      (fun j =>
        let x := lo+j
        let v := x^5
        let t := x^2*m
        let t := (t+v/t)/2
        let t := (t+v/t)/2
        let t := (t+v/t)/2
        let t := (t+v/t)/2
        Nat.ble (t^2) v && Nat.ble (v+d) ((t+1)^2))
      (fun _ g j => g (2*j) && g (2*j+1)) k 0 = true)
    (prev : ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < lo → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2) :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < hi → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  intro i x y hix hhi hy
  rcases lt_or_ge x lo with hlt | hx
  · exact prev i x y hix hlt hy
  have ht := hhi.trans_le hu
  apply le_trans (Nat.add_le_add_left (hd i (hix.trans_lt hhi)) (x^5))
  have hh := block_ok _ _ _ h (x-lo) (by simp) (by simp; omega)
  dsimp only at hh
  rw [Nat.add_sub_of_le hx] at hh
  rw [Bool.and_eq_true_iff, Nat.ble_eq, Nat.ble_eq] at hh
  have hlt := lt_of_le_of_lt hh.1 hy
  exact hh.2.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by omega) hlt)) 2)

lemma prefix_start :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 1 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  intro i x y hx ht
  have hp : ∀ j : Fin 31, 1 ≤ OMA.S_oeis_a198444.xs.getD j.val 0 := by decide +kernel
  exact False.elim ((not_lt_of_ge ((hp i).trans hx)) ht)

set_option maxHeartbeats 4000000 in
lemma prefix_723 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 723 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 686 723 26 71393 6 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 432 686 23 8217 8 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 404 432 20 8177 5 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 396 404 19 7825 3 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 104 396 15 2180 9 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 96 104 9 1828 3 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 73 96 9 368 5 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 27 73 7 37 6 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 23 27 4 26 2 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 5 23 3 11 5 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 2 5 1 4 2 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 1 2 1 3 0 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_start

set_option maxHeartbeats 4000000 in
lemma prefix_25608 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 25608 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 25592 25608 159 8186369 4 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 18231 25592 148 1846618 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 18219 18231 134 1843945 4 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 13502 18219 125 1058224 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 5310 13502 96 1058224 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 3861 5310 67 1049148 11 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 2031 3861 54 206370 11 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 2019 2031 44 203697 4 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 1159 2019 39 175485 10 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 1130 1159 33 118409 5 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 735 1130 30 75154 9 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 723 735 26 72481 4 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_723

set_option maxHeartbeats 4000000 in
lemma prefix_118095 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 118095 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 109903 118095 337 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 101711 109903 325 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 93519 101711 312 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 85327 93519 299 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 77135 85327 285 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 68943 77135 270 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 60751 68943 254 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 52559 60751 238 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 44367 52559 220 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 41992 44367 207 8197633 12 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 33800 41992 194 8197633 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 25608 33800 172 8197633 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_25608

set_option maxHeartbeats 4000000 in
lemma prefix_208333 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 208333 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 200141 208333 451 96020524 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 200015 200141 447 9600802 7 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 191823 200015 442 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 183631 191823 433 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 175439 183631 423 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 167247 175439 413 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 159055 167247 403 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 150863 159055 393 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 142671 150863 383 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 134479 142671 372 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 126287 134479 361 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 118095 126287 349 9600802 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_118095

set_option maxHeartbeats 4000000 in
lemma prefix_303954 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 303954 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 295762 303954 547 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 287570 295762 540 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 279378 287570 532 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 271186 279378 524 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 262994 271186 516 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 254802 262994 508 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 246610 254802 500 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 238418 246610 492 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 230226 238418 484 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 222034 230226 475 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 213842 222034 466 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 208333 213842 459 96020524 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_208333

set_option maxHeartbeats 4000000 in
lemma prefix_390615 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 390615 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 390148 390615 624 294638801 9 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 381956 390148 621 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 373764 381956 614 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 365572 373764 608 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 357380 365572 601 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 349188 357380 594 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 340996 349188 587 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 332804 340996 580 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 324612 332804 573 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 316420 324612 566 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 308228 316420 558 294638801 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 303954 308228 553 169503449 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_303954

set_option maxHeartbeats 4000000 in
lemma prefix_480747 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 480747 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 472555 480747 690 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 464363 472555 684 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 456171 464363 678 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 447979 456171 672 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 439787 447979 666 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 431595 439787 660 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 423403 431595 653 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 415211 423403 647 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 407019 415211 641 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 398827 407019 634 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 390635 398827 628 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 390615 390635 624 305158594 5 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_390615

set_option maxHeartbeats 4000000 in
lemma prefix_549976 :
    ∀ (i : Fin 31) (x y : ℕ), OMA.S_oeis_a198444.xs.getD i.val 0 ≤ x → x < 549976 → x^5 < y^2 → x^5 + OMA.S_oeis_a198444.ds.getD i.val 0 ≤ y^2 := by
  refine extend_gap 546283 549976 740 305192969 12 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 538091 546283 736 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 529899 538091 730 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 521707 529899 725 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 513515 521707 719 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 505323 513515 713 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 497131 505323 707 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 488939 497131 702 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  refine extend_gap 480747 488939 696 305192969 13 (by decide) (by decide +kernel) (by decide +kernel) ?_
  exact prefix_480747

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a198444.main := by
  intro h1 h2 i hi x hx y hy
  let j : Fin 31 := ⟨i,hi⟩
  have hy' : x^5 < y.natAbs^2 := by
    have hs : (x:ℤ)^5 < (y.natAbs:ℤ)^2 := by rwa [Int.natAbs_sq]
    exact_mod_cast hs
  suffices hgap : x^5 + OMA.S_oeis_a198444.ds.getD i 0 ≤ y.natAbs^2 by
    have hs : (x:ℤ)^5 + (OMA.S_oeis_a198444.ds.getD i 0 : ℤ) ≤ (y.natAbs:ℤ)^2 := by exact_mod_cast hgap
    rw [Int.natAbs_sq] at hs
    omega
  rcases lt_or_ge x 549976 with hlt | hge
  · exact prefix_549976 j x y.natAbs hx hlt hy'
  have hmax : ∀ z : Fin 31, OMA.S_oeis_a198444.ds.getD z.val 0 ≤ 657099024 := by decide +kernel
  have hbound : OMA.S_oeis_a198444.ds.getD i 0 ≤ 657099024 := hmax j
  by_contra! hfail
  let D := y.natAbs^2 - x^5
  have hd : 0 < D := by unfold D; omega
  have he : y.natAbs^2 = x^5+D := by unfold D; omega
  have hdp : D < 657099024 := by omega
  by_cases hsq : IsSquare D
  · obtain ⟨k,hk⟩ := hsq
    rw [← sq] at hk
    rw [hk] at hd he hdp
    have hk0 : 0 < k := by
      by_contra! h0
      have : k=0 := by omega
      simp [this] at hd
    have hk1 : k ≤ 25633 := by
      by_contra! h0
      have h1' : (25634:ℕ)^2 ≤ k^2 := by gcongr; omega
      omega
    exact square_tail h1 hge hk0 hk1 he
  · exact nonsquare_tail h2 x hge y.natAbs D (by positivity) (by exact_mod_cast hd)
      (by exact_mod_cast hdp) (by rwa [Int.isSquare_natCast_iff]) (by exact_mod_cast he)

end OMA.R_oeis_a198444_R1
