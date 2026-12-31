import OMAStatements.S_oeis_a179790

-- Reduction oeis-a179790.R1 of A179790
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a179790_R1

-- The primitive case. Solve F(P,Q)=1, a degree-nine Thue-type equation.
-- L is a second reduced positive quadratic form of the same determinant.
-- The polynomial identity and orientation restrict the cubic substitutions.
-- At (1,0), (0,1), (1,1), (1,-1) the identity bounds both components,
-- so there are only finitely many substitutions to test for each form.
def H1 : Prop :=
  ∀ A B C a b c e : ℤ,
    0 < A → -A ≤ 2*B → 2*B ≤ A → A ≤ C →
    A < 12400000 → C ≤ 2500000000 →
    (∀ g : ℤ, 2 ≤ g → g ∣ A → g ∣ B → g ∣ C → False) →
    0 < A*C-B^2 → A*C-B^2 < 114852386371373 →
    A=b^2-a*c → 2*B=b*c-a*e → C=c^2-b*e →
    a ≠ 0 → a^2 ≤ 4100^2 → b^2 ≤ 5600^2 →
    let F := fun m n => a*m^3+3*b*m^2*n+3*c*m*n^2+e*n^3
    (∀ i j : ℤ, IsCoprime i j → F i j ≠ 0) →
    ∀ R S T : ℤ, 0 < R → -R ≤ 2*S → 2*S ≤ R → R ≤ T →
      R*T-S^2 = A*C-B^2 →
    ∀ p q r s u v w z : ℤ,
      let P := fun i j => p*i^3+3*q*i^2*j+3*r*i*j^2+s*j^3
      let Q := fun i j => u*i^3+3*v*i^2*j+3*w*i*j^2+z*j^3
      let L := fun i j => R*i^2+2*S*i*j+T*j^2
      p*v-q*u=R^2 →
      (∀ i j, A*(P i j)^2+2*B*P i j*Q i j+C*(Q i j)^2=(L i j)^3) →
      ∀ i j, 62000 ≤ L i j → F (P i j) (Q i j) ≠ 1

-- The imprimitive case. Dividing the quadratic form by a common divisor g
-- lowers its determinant by a factor of g^2. The cubic is a linear form
-- cubed modulo g. Sieve the scaled quadratic value for cubes at F=1.
def H2 : Prop :=
  ∀ g A B C a b c e : ℤ,
    2 ≤ g → g ≤ 10720000 → 0 < A → -A ≤ 2*B → 2*B ≤ A → A ≤ C →
    g*A < 12400000 → g*C ≤ 2500000000 →
    0 < A*C-B^2 → g^2*(A*C-B^2) < 114852386371373 →
    g*A=b^2-a*c → 2*g*B=b*c-a*e → g*C=c^2-b*e →
    a ≠ 0 → a^2 ≤ 4100^2 → b^2 ≤ 5600^2 →
    let F := fun m n => a*m^3+3*b*m^2*n+3*c*m*n^2+e*n^3
    (∀ i j : ℤ, IsCoprime i j → F i j ≠ 0) →
    (∃ u v : ℤ, ∀ i j, g ∣ F i j - (u*i+v*j)^3) →
    ∀ m n : ℤ, F m n = 1 → ∀ z : ℤ, 62000 ≤ z →
      g*(A*m^2+2*B*m*n+C*n^2) ≠ z^3

-- The classical descent from Mordell equations to cubic Thue equations
-- is discussed by Bennett and Ghadermarzi, Mordell's equation: a classical
-- approach, sections 2 and 3 (arXiv 1311.7077). Here the cubic Hessian
-- must also represent a cube. The second reduction uses this extra condition.

-- Exclude a rational linear factor once the finite prefix has been checked.
lemma no_root (t y : ℤ) (ht : 238328000000000 ≤ t)
    (hpos : 0 < t^3-y^2) (hsmall : t^3-y^2 < 114852386371373)
    (z : ℤ) : z^3-3*t*z-2*y ≠ 0 := by
  intro he
  have hid : 4*(t^3-y^2) = (4*t-z^2)*(z^2-t)^2 := by
    linear_combination (z^3-3*t*z+2*y) * he
  have hn : (z^2-t)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hid
    omega
  have h1 : 1 ≤ (z^2-t)^2 := by have := sq_nonneg (z^2-t); omega
  have h2 : 1 ≤ 4*t-z^2 := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (show 4*t-z^2 ≤ 0 by omega) (sq_nonneg (z^2-t))
    omega
  by_cases h : z^2 ≤ 2*t
  · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*t-z^2 by omega)
    omega
  · have hh : 238328000000000 ≤ z^2-t := by omega
    have : (238328000000000:ℤ)^2 ≤ (z^2-t)^2 := by gcongr
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg (z^2-t))
    linarith

lemma no_coprime_zero (t y : ℤ) (ht : 238328000000000 ≤ t)
    (hpos : 0 < t^3-y^2) (hsmall : t^3-y^2 < 114852386371373)
    (u v : ℤ) (h : IsCoprime u v) :
    u^3-3*t*u*v^2-2*y*v^3 ≠ 0 := by
  intro he
  obtain ⟨r,s,hrs⟩ := h
  have hv : v ∣ 1 := by
    refine ⟨r^3*(3*t*u*v+2*y*v^2) + 3*(r*u)^2*s+3*r*u*s^2*v+s^3*v^2, ?_⟩
    calc
      (1:ℤ) = (r*u+s*v)^3 := by rw [hrs]; norm_num
      _ = _ := by linear_combination r^3 * he
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hv) with rfl|rfl
  · apply no_root t y ht hpos hsmall u
    simpa using he
  · apply no_root t y ht hpos hsmall (-u)
    linear_combination -he

-- Minimize on extendible columns, then center the other column modulo it.
lemma reduce_form (t y l : ℤ) (ht : 0 < t) (hpos : 0 < t*l-y^2) :
    ∃ u v r s : ℤ, u*s-v*r = 1 ∧
    let A := t*u^2+2*y*u*v+l*v^2
    let B := t*u*r+y*(u*s+v*r)+l*v*s
    let C := t*r^2+2*y*r*s+l*s^2
    0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C := by
  let Q (a b : ℤ) := t*a^2 + 2*y*a*b + l*b^2
  have qp (a b c e : ℤ) (hd : a*e-b*c = 1) : 0 < Q a b := by
    have hid : t * Q a b = (t*a+y*b)^2+(t*l-y^2)*b^2 := by unfold Q; ring
    have hq : 0 < t * Q a b := by
      rw [hid]
      by_cases hb : b = 0
      · have ha : a ≠ 0 := by intro h; simp [h,hb] at hd
        simp only [hb, mul_zero, add_zero]
        positivity
      · positivity
    exact pos_of_mul_pos_right hq ht.le
  let P (n : ℕ) := ∃ u v r s : ℤ, u*s-v*r=1 ∧ Q u v = n
  have hex : ∃ n, P n := by
    refine ⟨t.toNat, 1, 0, 0, 1, by norm_num, ?_⟩
    simp [Q, Int.toNat_of_nonneg ht.le]
  classical
  obtain ⟨u,v,r,s,det,heq⟩ := Nat.find_spec hex
  have minimal (a b c e : ℤ) (hd : a*e-b*c=1) : Q u v ≤ Q a b := by
    have hh := qp a b c e hd
    have hmin := Nat.find_min' hex (m := (Q a b).toNat)
      ⟨a,b,c,e,hd, (Int.toNat_of_nonneg hh.le).symm⟩
    omega
  let A := Q u v
  let B := t*u*r+y*(u*s+v*r)+l*v*s
  have ha : 0 < A := qp u v r s det
  let q := (2*B+A)/(2*A)
  have hlo := Int.emod_nonneg (2*B+A) (by omega : 2*A ≠ 0)
  have hhi := Int.emod_lt_of_pos (2*B+A) (by omega : 0 < 2*A)
  have hmod : (2*B+A)%(2*A) + 2*A*q = 2*B+A := Int.emod_add_mul_ediv _ _
  have hdet : u*(s-q*v)-v*(r-q*u)=1 := by linear_combination det
  have hmid : 2*(t*u*(r-q*u)+y*(u*(s-q*v)+v*(r-q*u))+l*v*(s-q*v)) =
      2*B-2*A*q := by unfold B A Q; ring
  refine ⟨u,v,r-q*u,s-q*v,hdet,ha,?_,?_,?_⟩
  · change -A ≤ _
    rw [hmid]; omega
  · change _ ≤ A
    rw [hmid]; omega
  · exact minimal (r-q*u) (s-q*v) (-u) (-v) (by linear_combination hdet)

-- The inverse first column gives the unit solution. The quadratic form
-- is the normalized Hessian of the transformed binary cubic.
lemma transform (t y u v r s : ℤ) (hd : u*s-v*r=1)
    (hn : ∀ i j : ℤ, IsCoprime i j → i^3-3*t*i*j^2-2*y*j^3 ≠ 0) :
    let A := t*u^2+2*y*u*v+t^2*v^2
    let B := t*u*r+y*(u*s+v*r)+t^2*v*s
    let C := t*r^2+2*y*r*s+t^2*s^2
    A*C-B^2=t^3-y^2 ∧
    ∃ a b c e m n : ℤ, A=b^2-a*c ∧ 2*B=b*c-a*e ∧ C=c^2-b*e ∧
      (∀ i j : ℤ, IsCoprime i j → a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3 ≠ 0) ∧
      (∀ i j, a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3 =
        (u*i+r*j)^3-3*t*(u*i+r*j)*(v*i+s*j)^2-2*y*(v*i+s*j)^3) ∧
      m=s ∧ n= -v ∧
      a*m^3+3*b*m^2*n+3*c*m*n^2+e*n^3=1 ∧ A*m^2+2*B*m*n+C*n^2=t := by
  intro A B C
  let a := u^3-3*t*u*v^2-2*y*v^3
  let b := u^2*r-t*(2*u*v*s+v^2*r)-2*y*v^2*s
  let c := u*r^2-t*(2*r*v*s+u*s^2)-2*y*v*s^2
  let e := r^3-3*t*r*s^2-2*y*s^3
  have form (i j : ℤ) :
      a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3 =
      (u*i+r*j)^3-3*t*(u*i+r*j)*(v*i+s*j)^2-2*y*(v*i+s*j)^3 := by
    unfold a b c e
    ring
  have hd2 : (u*s-v*r)^2=1 := by rw [hd]; norm_num
  constructor
  · calc
      A*C-B^2 = (t^3-y^2)*(u*s-v*r)^2 := by unfold A B C; ring
      _ = _ := by rw [hd2, mul_one]
  refine ⟨a,b,c,e,s,-v,?_,?_,?_,?_,form,rfl,rfl,?_,?_⟩
  · calc
      A = A*(u*s-v*r)^2 := by rw [hd2, mul_one]
      _ = _ := by unfold A a b c; ring
  · calc
      2*B = 2*B*(u*s-v*r)^2 := by rw [hd2, mul_one]
      _ = _ := by unfold B a b c e; ring
  · calc
      C = C*(u*s-v*r)^2 := by rw [hd2, mul_one]
      _ = _ := by unfold C b c e; ring
  · intro i j hij
    rw [form]
    apply hn
    obtain ⟨l,w,hw⟩ := hij
    refine ⟨l*s-w*v,w*u-l*r,?_⟩
    calc
      _ = (u*s-v*r)*(l*i+w*j) := by ring
      _ = 1 := by rw [hd, hw]; norm_num
  · rw [form, show u*s+r*(-v)=1 by linear_combination hd, show v*s+s*(-v)=0 by ring]
    ring
  · calc
      _ = t*(u*s-v*r)^2 := by unfold A B C; ring
      _ = _ := by rw [hd2, mul_one]

lemma jacobian (A B C a b c e : ℤ) (hA : A=b^2-a*c)
    (hB : 2*B=b*c-a*e) (hC : C=c^2-b*e) :
    (b*A-a*B)^2+(A*C-B^2)*a^2=A^3 := by
  rw [hA,hC]
  linear_combination -a*b*(b^2-a*c)*hB

lemma coeff_bounds (A B C a b : ℤ) (ha : 0 < A)
    (hl : -A ≤ 2*B) (hr : 2*B ≤ A) (hac : A ≤ C)
    (hk : 0 < A*C-B^2) (hm : A*C-B^2 < 114852386371373)
    (hn : a ≠ 0)
    (hj : (b*A-a*B)^2+(A*C-B^2)*a^2=A^3) :
    A < 12400000 ∧ C ≤ 2500000000 ∧ a^2 ≤ 4100^2 ∧ b^2 ≤ 5600^2 := by
  have hb : 4*B^2 ≤ A^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
  have hlow : 3*A^2 ≤ 4*(A*C-B^2) := by
    nlinarith only [hb,mul_le_mul_of_nonneg_left hac ha.le]
  have hA : A < 12400000 := by
    by_contra! hu
    have : (12400000:ℤ)^2 ≤ A^2 := by gcongr
    linarith
  have hmin : A*C-B^2 ≤ A^3 := by
    have h1 : 1 ≤ a^2 := by
      have hp := sq_pos_of_ne_zero hn
      omega
    nlinarith only [hj, sq_nonneg (b*A-a*B), mul_le_mul_of_nonneg_left h1 hk.le]
  have hC : C ≤ 2500000000 := by
    apply le_of_mul_le_mul_left _ ha
    by_cases ht : A ≤ 49900
    · have hsq : A^2 ≤ (49900:ℤ)^2 := by gcongr
      nlinarith only [ha,hb,hmin,mul_le_mul_of_nonneg_left ht ha.le,
        mul_le_mul_of_nonneg_left hsq ha.le]
    · nlinarith only [ht,hm,hb,ha,mul_le_mul_of_nonneg_left hA.le ha.le]
  have has : 3*a^2 ≤ 4*A := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    nlinarith only [hj,sq_nonneg (b*A-a*B),mul_le_mul_of_nonneg_right hlow (sq_nonneg a)]
  have haa : a^2 ≤ 4100^2 := by linarith
  have hab : (a*B)^2 ≤ (2050*A)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right haa (sq_nonneg B),hb]
  have hbA : (b*A-a*B)^2 ≤ (3540*A)^2 := by
    nlinarith only [hj, mul_nonneg hk.le (sq_nonneg a),
      mul_le_mul_of_nonneg_right hA.le (sq_nonneg A),sq_nonneg A]
  have hbb : b^2 ≤ 5600^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    nlinarith only [hab,hbA,sq_nonneg (2050*(b*A-a*B)-3540*(a*B)),sq_nonneg A]
  exact ⟨hA,hC,haa,hbb⟩

lemma change_quad (t y l u v r s : ℤ) :
    let A := t*u^2+2*y*u*v+l*v^2
    let B := t*u*r+y*(u*s+v*r)+l*v*s
    let C := t*r^2+2*y*r*s+l*s^2
    ∀ i j : ℤ, A*i^2+2*B*i*j+C*j^2 =
      t*(u*i+r*j)^2+2*y*(u*i+r*j)*(v*i+s*j)+l*(v*i+s*j)^2 := by
  intro A B C i j
  unfold A B C
  ring

-- Cube the vector i*x + j*alpha, with alpha^2 = 2*y*alpha - x^9,
-- in the basis x^3, alpha. This gives an integral map of quadratic forms.
lemma cube_norm (x y i j : ℤ) :
    let U := i^3-3*x^7*i*j^2-2*y*x^6*j^3
    let V := 3*x^2*i^2*j+6*x*y*i*j^2+(4*y^2-x^9)*j^3
    x^3*U^2+2*y*U*V+(x^3)^2*V^2 = (x*i^2+2*y*i*j+x^8*j^2)^3 := by
  intro U V
  unfold U V
  ring

set_option maxHeartbeats 2200000 in
lemma cube_coeff (x y l h w z : ℤ) (hd : l*z-h*w=1) :
    ∃ p q r s u v t f : ℤ, p*v-q*u=(x*l^2+2*y*l*h+x^8*h^2)^2 ∧
      ∀ i j : ℤ,
        let I := l*i+w*j
        let J := h*i+z*j
        p*i^3+3*q*i^2*j+3*r*i*j^2+s*j^3 = I^3-3*x^7*I*J^2-2*y*x^6*J^3 ∧
        u*i^3+3*v*i^2*j+3*t*i*j^2+f*j^3 =
          3*x^2*I^2*J+6*x*y*I*J^2+(4*y^2-x^9)*J^3 := by
  let p := l^3-3*x^7*l*h^2-2*y*x^6*h^3
  let q := l^2*w-x^7*(2*l*h*z+w*h^2)-2*y*x^6*h^2*z
  let r := l*w^2-x^7*(2*w*h*z+l*z^2)-2*y*x^6*h*z^2
  let s := w^3-3*x^7*w*z^2-2*y*x^6*z^3
  let u := 3*x^2*l^2*h+6*x*y*l*h^2+(4*y^2-x^9)*h^3
  let v := x^2*(2*l*w*h+l^2*z)+2*x*y*(2*l*h*z+w*h^2)+(4*y^2-x^9)*h^2*z
  let t := x^2*(2*l*w*z+w^2*h)+2*x*y*(2*w*h*z+l*z^2)+(4*y^2-x^9)*h*z^2
  let f := 3*x^2*w^2*z+6*x*y*w*z^2+(4*y^2-x^9)*z^3
  refine ⟨p,q,r,s,u,v,t,f,?_,?_⟩
  · calc
      _ = (l*z-h*w)*(x*l^2+2*y*l*h+x^8*h^2)^2 := by unfold p v q u; ring
      _ = _ := by rw [hd, one_mul]
  · intro i j I J
    constructor
    · unfold p q r s I J; ring
    · unfold u v t f I J; ring

set_option maxHeartbeats 1800000 in
lemma lift_cubes (x y a b c d l h w z : ℤ) (hd : a*d-b*c=1) (he : l*z-h*w=1) :
    let A := x^3*a^2+2*y*a*b+(x^3)^2*b^2
    let B := x^3*a*c+y*(a*d+b*c)+(x^3)^2*b*d
    let C := x^3*c^2+2*y*c*d+(x^3)^2*d^2
    let R := x*l^2+2*y*l*h+x^8*h^2
    let S := x*l*w+y*(l*z+h*w)+x^8*h*z
    let T := x*w^2+2*y*w*z+x^8*z^2
    R*T-S^2=x^9-y^2 ∧ R*z^2+2*S*z*(-h)+T*(-h)^2=x ∧
    ∃ p q r s u v t f : ℤ,
      let P := fun i j => p*i^3+3*q*i^2*j+3*r*i*j^2+s*j^3
      let Q := fun i j => u*i^3+3*v*i^2*j+3*t*i*j^2+f*j^3
      p*v-q*u=R^2 ∧
      (∀ i j, A*(P i j)^2+2*B*P i j*Q i j+C*(Q i j)^2=(R*i^2+2*S*i*j+T*j^2)^3) ∧
      P z (-h)=d ∧ Q z (-h)= -b := by
  intro A B C R S T
  have he2 : (l*z-h*w)^2=1 := by rw [he]; norm_num
  constructor
  · calc
      _ = (x^9-y^2)*(l*z-h*w)^2 := by unfold R S T; ring
      _ = _ := by rw [he2, mul_one]
  constructor
  · calc
      _ = x*(l*z-h*w)^2 := by unfold R S T; ring
      _ = _ := by rw [he2, mul_one]
  obtain ⟨p,q,r,s,u,v,t,f,hor,hcoeff⟩ := cube_coeff x y l h w z he
  let U := fun i j => p*i^3+3*q*i^2*j+3*r*i*j^2+s*j^3
  let V := fun i j => u*i^3+3*v*i^2*j+3*t*i*j^2+f*j^3
  let P := fun i j => (d*p-c*u)*i^3+3*(d*q-c*v)*i^2*j+3*(d*r-c*t)*i*j^2+(d*s-c*f)*j^3
  let Q := fun i j => (a*u-b*p)*i^3+3*(a*v-b*q)*i^2*j+3*(a*t-b*r)*i*j^2+(a*f-b*s)*j^3
  have hp (i j) : P i j = d*U i j-c*V i j := by unfold P U V; ring
  have hq (i j) : Q i j = a*V i j-b*U i j := by unfold Q U V; ring
  refine ⟨d*p-c*u,d*q-c*v,d*r-c*t,d*s-c*f,a*u-b*p,a*v-b*q,a*t-b*r,a*f-b*s,?_,?_,?_⟩
  · calc
      _ = (a*d-b*c)*(p*v-q*u) := by ring
      _ = _ := by rw [hd,hor,one_mul]
  · intro i j
    change A*(P i j)^2+2*B*P i j*Q i j+C*(Q i j)^2 = _
    have hu : a*P i j+c*Q i j=U i j := by
      rw [hp,hq]; linear_combination U i j * hd
    have hv : b*P i j+d*Q i j=V i j := by
      rw [hp,hq]; linear_combination V i j * hd
    unfold A B C R S T
    rw [change_quad (x^3) y ((x^3)^2) a b c d,hu,hv,change_quad x y (x^8) l h w z]
    unfold U V
    rw [(hcoeff i j).1,(hcoeff i j).2]
    exact cube_norm x y (l*i+w*j) (h*i+z*j)
  · have h0 := hcoeff z (-h)
    have hi : l*z+w*(-h)=1 := by linear_combination he
    have hj : h*z+z*(-h)=0 := by ring
    change U z (-h) = _ ∧ V z (-h) = _ at h0
    rw [hi,hj] at h0
    norm_num at h0
    change P z (-h)=d ∧ Q z (-h)= -b
    simp [hp,hq,h0.1,h0.2]

lemma content_dvd (t y u v r s g : ℤ) (hd : u*s-v*r=1)
    (hA : g ∣ t*u^2+2*y*u*v+t^2*v^2) (hB : g ∣ t*u*r+y*(u*s+v*r)+t^2*v*s)
    (hC : g ∣ t*r^2+2*y*r*s+t^2*s^2) : g ∣ t ∧ g ∣ y := by
  obtain ⟨A,hA⟩ := hA
  obtain ⟨B,hB⟩ := hB
  obtain ⟨C,hC⟩ := hC
  have hd2 : (u*s-v*r)^2=1 := by rw [hd]; norm_num
  constructor
  · refine ⟨A*s^2-2*B*s*v+C*v^2,?_⟩
    linear_combination s^2*hA-2*s*v*hB+v^2*hC-t*hd2
  · refine ⟨-A*r*s+B*(u*s+v*r)-C*u*v,?_⟩
    linear_combination -r*s*hA+(u*s+v*r)*hB-u*v*hC-y*hd2

set_option maxHeartbeats 2400000 in
lemma tail_gap (h1 : H1) (h2 : H2) (x y : ℤ) (hx : 62000 ≤ x)
    (hpos : 0 < x^9-y^2) (hsmall : x^9-y^2 < 114852386371373) : False := by
  have ht : 238328000000000 ≤ x^3 := by
    calc
      _ = (62000:ℤ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have heq : (x^3)^3=x^9 := by ring
  have h0 : 0 < (x^3)^3-y^2 := by omega
  have hmin : 0 < x^3*(x^3)^2-y^2 := by rw [show x^3*(x^3)^2=x^9 by ring]; exact hpos
  have hn := no_coprime_zero _ y ht h0 (by omega)
  obtain ⟨u,v,r,s,hd,hA,hL,hR,hC⟩ := reduce_form (x^3) y ((x^3)^2) (by omega) hmin
  let A := x^3*u^2+2*y*u*v+(x^3)^2*v^2
  let B := x^3*u*r+y*(u*s+v*r)+(x^3)^2*v*s
  let C := x^3*r^2+2*y*r*s+(x^3)^2*s^2
  change 0 < A at hA
  change -A ≤ 2*B at hL
  change 2*B ≤ A at hR
  change A ≤ C at hC
  obtain ⟨hk,a,b,c,e,m,n,ha,hb,hc,hf,hform,hms,hnv,hunit,hval⟩ :=
    transform (x^3) y u v r s hd hn
  subst m n
  change A*C-B^2=(x^3)^3-y^2 at hk
  rw [heq] at hk
  change A=b^2-a*c at ha
  change 2*B=b*c-a*e at hb
  change C=c^2-b*e at hc
  change A*s^2+2*B*s*(-v)+C*(-v)^2=x^3 at hval
  have hkp : 0 < A*C-B^2 := hk.symm ▸ hpos
  have hkm : A*C-B^2 < 114852386371373 := hk.symm ▸ hsmall
  have han : a ≠ 0 := by simpa using hf 1 0 ⟨1,0,by norm_num⟩
  obtain ⟨hAb,hCb,hab,hbb⟩ := coeff_bounds A B C a b hA hL hR hC hkp hkm han
    (jacobian A B C a b c e ha hb hc)
  by_cases prim : ∀ g : ℤ, 2 ≤ g → g ∣ A → g ∣ B → g ∣ C → False
  · have hpos' : 0 < x*x^8-y^2 := by rw [show x*x^8=x^9 by ring]; exact hpos
    obtain ⟨l,h,w,z,he,hD,hE,hF,hG⟩ := reduce_form x y (x^8) (by omega) hpos'
    obtain ⟨hk2,hl,p,q,r',s',u',v',w',z',hor,hN,hp,hq⟩ :=
      lift_cubes x y u v r s l h w z hd he
    have ff := h1 A B C a b c e hA hL hR hC hAb hCb prim hkp hkm ha hb hc han hab hbb hf
      _ _ _ hD hE hF hG (hk2.trans hk.symm) p q r' s' u' v' w' z' hor hN z (-h)
    apply ff (hx.trans (le_of_eq hl.symm))
    rw [hp,hq]
    exact hunit
  · push Not at prim
    obtain ⟨g,hg,hga,hgb,hgc,_⟩ := prim
    obtain ⟨⟨t,ht'⟩,⟨d,hy'⟩⟩ := content_dvd (x^3) y u v r s g hd hga hgb hgc
    obtain ⟨D,hD⟩ := hga
    obtain ⟨E,hE⟩ := hgb
    obtain ⟨J,hJ⟩ := hgc
    have gp : 0 < g := by omega
    have eq : A*C-B^2 = g^2*(D*J-E^2) := by rw [hD,hE,hJ]; ring
    have kp : 0 < D*J-E^2 := by
      rw [eq] at hkp
      exact pos_of_mul_pos_right hkp (sq_nonneg g)
    have gb : g ≤ 10720000 := by
      have hh := mul_le_mul_of_nonneg_left (show 1 ≤ D*J-E^2 by omega) (sq_nonneg g)
      by_contra! h
      have : (10720000:ℤ)^2 ≤ g^2 := by gcongr
      linarith
    have dp : 0 < D := pos_of_mul_pos_right (by rw [← hD]; exact hA : 0 < g*D) gp.le
    have dl : -D ≤ 2*E := by
      apply le_of_mul_le_mul_left _ gp
      rw [hD,hE] at hL
      linarith
    have dr : 2*E ≤ D := by
      apply le_of_mul_le_mul_left _ gp
      rw [hD,hE] at hR
      linarith
    have dj : D ≤ J := le_of_mul_le_mul_left (by rw [← hD,← hJ]; exact hC) gp
    have hm := h2 g D E J a b c e hg gb dp dl dr dj
      (hD ▸ hAb) (hJ ▸ hCb) kp (eq ▸ hkm) (hD ▸ ha)
      (by rw [hE] at hb; rw [mul_assoc]; exact hb) (hJ ▸ hc) han hab hbb hf
    have hm' := hm (by
      refine ⟨u,r,?_⟩
      intro i j
      change g ∣ (a*i^3+3*b*i^2*j+3*c*i*j^2+e*j^3)-(u*i+r*j)^3
      rw [hform, ht', hy']
      exact ⟨-3*t*(u*i+r*j)*(v*i+s*j)^2-2*d*(v*i+s*j)^3,by ring⟩)
    apply hm' s (-v) hunit x hx
    rw [hD,hE,hJ] at hval
    linear_combination hval

-- Only a proposal for the largest admissible square is computed by
-- Newton iteration. Both bracketing inequalities are kernel checked at
-- every base, so no rounding or convergence assertion is needed.
lemma chain_sound {check : ℕ → ℕ → Bool} {p : ℕ × ℕ} {x y : ℕ}
    (hx : p.1 ≤ x)
    (ok : ∀ d, check d x = true → d ≤ x^9 - y^2)
    (L : List (ℕ × ℕ)) (hp : p ∈ L) {t : ℕ × ℕ} (ht : x < t.1)
    (h : (L ++ [t]).IsChain fun a b =>
      a.2 ≤ b.2 ∧ (List.range' a.1 (b.1 - a.1)).all (check a.2) = true) :
    p.2 ≤ x^9 - y^2 := by
  induction L generalizing p with
  | nil => simp at hp
  | cons a L ih =>
    obtain ⟨b, bs, hb⟩ : ∃ b bs, L ++ [t] = b :: bs := by
      cases L with
      | nil => exact ⟨t, [], rfl⟩
      | cons b bs => exact ⟨b, bs ++ [t], rfl⟩
    rw [List.cons_append, hb, List.isChain_cons_cons] at h
    have ht' := h.2
    rw [← hb] at ht'
    rcases List.mem_cons.mp hp with rfl | hp
    · by_cases hb' : x < b.1
      · apply ok
        apply List.all_eq_true.mp h.1.2 x
        rw [List.mem_range'_1]
        omega
      · have bl : b ∈ L := by
          have hh : b ∈ L ++ [t] := by rw [hb]; simp
          rcases List.mem_append.mp hh with h'|h'
          · exact h'
          · simp at h'
            subst b
            omega
        exact h.1.1.trans (ih (by omega) bl ht')
    · exact ih hx hp ht'

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
lemma finite_gap {p : ℕ × ℕ} (hp : p ∈ OMA.S_oeis_a179790.records) {x y : ℕ}
    (hx : p.1 ≤ x) (ht : x < 10638) (hy : y^2 < x^9) : p.2 ≤ x^9 - y^2 := by
  let guess : ℕ → ℕ := fun x =>
    let n := x^9
    let b := if x ≤ 4 then 2 else if x ≤ 16 then 4 else if x ≤ 64 then 8
      else if x ≤ 256 then 16 else if x ≤ 1024 then 32 else if x ≤ 4096 then 64 else 128
    let a := b * x^4
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    let a := (a + n / a) / 2
    if a*a = n then a-1 else a
  let check : ℕ → ℕ → Bool := fun d x =>
    let k := guess x
    decide (x^9 ≤ (k+1)^2) && decide (d + k^2 ≤ x^9)
  have correct (d : ℕ) (h : check d x = true) : d ≤ x^9 - y^2 := by
    change (decide (x^9 ≤ (guess x+1)^2) && decide (d + (guess x)^2 ≤ x^9)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hyk : y ≤ guess x := by
      by_contra! hlt
      exact (not_le.mpr (hy.trans_le h.1)) (Nat.pow_le_pow_left hlt 2)
    have := (Nat.add_le_add_left (Nat.pow_le_pow_left hyk 2) d).trans h.2
    omega
  apply chain_sound (t := (10638, 114852386371373)) hx correct _ hp ht
  unfold check guess
  decide +kernel

lemma check_sound (test : ℕ → Bool) (n i : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun j b => test j && b) n = true)
    (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (test n && Nat.rec (motive := fun _ => Bool) true (fun j b => test j && b) n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases hi' : i = n
    · exact hi'.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
lemma medium_gap {x y : ℕ} (hl : 10638 ≤ x) (ht : x < 62000)
    (hy : y^2 < x^9) : 114852386371373 ≤ x^9 - y^2 := by
  let guess : ℕ → ℕ := fun x =>
    let n := x^9
    let j := if x ≤ 26000 then 128 else 200
    let a := (x+j*j)*x^4/(2*j)
    let a := (a + n/a) / 2
    let a := (a + n/a) / 2
    let a := (a + n/a) / 2
    let a := (a + n/a) / 2
    let a := (a + n/a) / 2
    if a*a = n then a-1 else a
  let test : ℕ → Bool := fun x =>
    let k := guess x
    decide (x^9 ≤ (k+1)^2) && decide (114852386371373 + k^2 ≤ x^9)
  let block : ℕ → Bool := fun i =>
    Nat.rec (motive := fun _ => Bool) true (fun j b => test (10638+256*i+j) && b) 256
  have hall : Nat.rec (motive := fun _ => Bool) true (fun i b => block i && b) 201 = true := by
    unfold block test guess
    decide +kernel
  have hb := check_sound block 201 ((x-10638)/256) hall (by omega)
  have h := check_sound (fun j => test (10638+256*((x-10638)/256)+j))
    256 ((x-10638)%256) hb (by omega)
  have eq : 10638+256*((x-10638)/256)+(x-10638)%256=x := by omega
  rw [eq] at h
  change (decide (x^9 ≤ (guess x+1)^2) && decide (114852386371373 + (guess x)^2 ≤ x^9)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hyk : y ≤ guess x := by
    by_contra! hlt
    exact (not_le.mpr (hy.trans_le h.1)) (Nat.pow_le_pow_left hlt 2)
  have := (Nat.add_le_add_left (Nat.pow_le_pow_left hyk 2) 114852386371373).trans h.2
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179790.main := by
  intro h1 h2 p hp x y hx _ hy
  by_cases hs : x < 10638
  · exact finite_gap hp hx hs hy
  have hm : p.2 ≤ 114852386371373 := by
    have hb : ∀ p ∈ OMA.S_oeis_a179790.records, p.2 ≤ 114852386371373 := by decide +kernel
    exact hb p hp
  by_cases ht : x < 62000
  · exact hm.trans (medium_gap (by omega) ht hy)
  by_contra! h
  have hlt : x^9 < y^2+114852386371373 := by omega
  have hgt : (y:ℤ)^2 < (x:ℤ)^9 := by exact_mod_cast hy
  have hlt' : (x:ℤ)^9 < (y:ℤ)^2+114852386371373 := by exact_mod_cast hlt
  exact tail_gap h1 h2 x y (by omega) (by linarith) (by linarith)

end OMA.R_oeis_a179790_R1
