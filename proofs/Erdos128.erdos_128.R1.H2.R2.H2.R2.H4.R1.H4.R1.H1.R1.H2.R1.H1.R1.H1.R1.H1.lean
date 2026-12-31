import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @yi908478-oss
/-!
# Sparse halves with a complete seven-cycle blow-up as the remainder

Direct proof of the complete residual seven-cycle step of Erdős 128.
The two root neighborhoods are independent. The whole graph is projected
onto them and the seven residual classes. The counting and normalization
arguments adapt @bigdegenenergy's #393591 (Apache-2.0). The initial
two-root cut tests are from my #401333. No child statements are used.

The main inequality is UniSeven.universal. If every fractional half costs
more than 1/50 and the root masses add to at least one half, then the
total edge mass is strictly greater than 139/1250. There are no further
degree or triple-size restrictions in this inequality.

For a cycle vector of mass 1/2-(a+b)t we pair a trial with its complement.
In the middle range we also shrink the cycle vector to mass 1/2-b.
For small independent triples we average seven signed balanced cuts.
Otherwise we decompose the heaviest triple and use two signed cuts and
one independent cut. Two completions of squares leave two polynomials.
The four rectangles certify them by homogeneous expansion. Each check
subtracts a positive margin before testing all 40 coefficients.

The graph application uses the original rounded threshold in both parities.
-/

namespace WideTrial

def Costly (a b z : ℚ) (s L R : Fin 7 → ℚ) : Prop :=
  ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
    (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → (∀ j, 0 ≤ w j ∧ w j ≤ 1) →
    1/2 ≤ a*u+b*v+∑ j, s j*w j →
    1/50 < z*u*v+(∑ j, L j*w j)*u+(∑ j, R j*w j)*v+∑ j, s j*s (j+1)*w j*w (j+1)

-- Scalar trials from the joint cut argument.
/-- The cost test with the weights on the cycle already fixed. -/
def Test (a b z h A B c : ℚ) : Prop :=
  ∀ u v : ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    1/2 ≤ a*u + b*v + h → 1/50 < z*u*v + A*u + B*v + c

lemma swap {a b z h A B c : ℚ} (T : Test a b z h A B c) :
    Test b a z h B A c := by
  intro u v hu hv hm
  linarith only [T v u hv hu (by linarith only [hm])]

/-- Prescribe the weight on the second part and top up with the first. -/
lemma topUp {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (v : ℚ) (hv : 0 ≤ v ∧ v ≤ 1)
    (hd : 0 ≤ 1/2-h-b*v ∧ 1/2-h-b*v ≤ a) :
    (1/50 - (B*v+c))*a < (z*v+A)*(1/2-h-b*v) := by
  let d := 1/2-h-b*v
  have hu : 0 ≤ d/a ∧ d/a ≤ 1 :=
    ⟨div_nonneg hd.1 ha.le, (div_le_iff₀ ha).mpr (by rw [one_mul]; exact hd.2)⟩
  have hm : 1/2 ≤ a*(d/a) + b*v + h := by
    rw [mul_div_cancel₀ _ ha.ne']
    dsimp [d]
    linarith
  apply (lt_div_iff₀ ha).mp
  rw [mul_div_assoc]
  linarith only [T (d/a) v hu hv hm]

/-- The two trials that use only one external part each. -/
lemma single {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (hab : a ≤ b) (hd : 0 ≤ 1/2-h ∧ 1/2-h ≤ a) :
    (a+b)*(1/50-c) < (1/2-h)*(A+B) := by
  have p := topUp T ha 0 (by norm_num) (by simpa using hd)
  have q := topUp (swap T) (ha.trans_le hab) 0 (by norm_num)
    (by simpa using And.intro hd.1 (hd.2.trans hab))
  linarith only [p, q]

/-- The two trials which include one external part in full. -/
lemma both {a b z h A B c : ℚ} (T : Test a b z h A B c)
    (ha : 0 < a) (hab : a ≤ b) (hd : b ≤ 1/2-h ∧ 1/2-h ≤ a+b) :
    (a+b)*(1/50-c) < (1/2-h)*(A+B) + (2*(1/2-h)-(a+b))*z := by
  have p := topUp T ha 1 (by norm_num) (by constructor <;> linarith [hd.1, hd.2])
  have q := topUp (swap T) (ha.trans_le hab) 1 (by norm_num)
    (by constructor <;> linarith [hd.1, hd.2])
  linarith only [p, q]

def basis (t Z : ℚ) : ℚ := 1/50/(t*(1-t))+t*Z/(1-t)

end WideTrial

namespace UniSeven

def energy (s : Fin 7 → ℚ) : ℚ := ∑ i, s i*s (i+1)

def Balance (s : Fin 7 → ℚ) (T G : ℚ) : Prop :=
  ∀ v : Fin 7 → ℚ, (∀ i, -s i ≤ v i ∧ v i ≤ s i) → (∑ i, v i) = 0 →
    G - energy v < T

def Tilt (s : Fin 7 → ℚ) (T B t : ℚ) : Prop :=
  ∀ f : Fin 7 → ℚ, (∀ i, 0 ≤ f i ∧ f i ≤ s i) → (∑ i, f i) = s 0+s 2+s 4 →
    (energy s + B)*(t*(1-t)) - (1-t)*energy f - t*energy (fun i => s i - f i) < T*(t*(1-t))

def M (p q r h : ℚ) := p^2+q^2+r^2+h^2+p*h+q*r

def nu (p q r h : ℚ) := min (p+h) (min (p+q) (q+r))

def G (D : ℚ) := 59/625 + 2/25*D

def N (D t : ℚ) := (1-t)*(1-4*D)
def Y (D t : ℚ) := 2*D*t
def W (D t : ℚ) := N D t+Y D t
def H0 (D t : ℚ) := Y D t+(1-4*D)*t*(1-2*t)
def Q (D t g : ℚ) := N D t*t*g
def B0 (D t : ℚ) := 1/50*(1-4*D+(1+10*D)*t^2)-139/1250*W D t*t

def Phi1 (D t d g : ℚ) :=
  (B0 D t+t*(2*W D t+H0 D t)*d^2/4)*(2*N D t+H0 D t) - t*((W D t+H0 D t)*d/2-Q D t g)^2

def Phi2 (D t d g : ℚ) :=
  B0 D t*W D t+t*(3/4*(W D t)^2*d^2-(3*W D t*d/2-Q D t g)^2/6)

end UniSeven

namespace UniSeven

def amount (s f L : Fin 7 → ℚ) := ∑ i, L i*(f i/s i)

def Total (s L R : Fin 7 → ℚ) (z : ℚ) :=
  z+(∑ i, L i)+(∑ i, R i)+energy s

def Trial (a b z h U V e : ℚ) : Prop :=
  ∀ m : ℚ, 0 ≤ m → m ≤ 1 → WideTrial.Test a b z (m*h) (m*U) (m*V) (m^2*e)

lemma basic {a b z h U V e : ℚ} (hT : Trial a b z h U V e) : WideTrial.Test a b z h U V e := by
  simpa using hT 1 (by norm_num) le_rfl

lemma scaled {a b z h U V e : ℚ} (hT : Trial a b z h U V e) (hb : b < 1/2) (hh : 1/2-b ≤ h) :
    1/50*h^2 < (1/2-b)*h*V+(1/2-b)^2*e := by
  have hc := sub_pos.mpr hb
  have hpos := hc.trans_le hh
  have h₁ := hT ((1/2-b)/h) (div_nonneg hc.le hpos.le) ((div_le_iff₀ hpos).mpr (by rw [one_mul]; exact hh))
     0 1 (by norm_num) (by norm_num) (by rw [div_mul_cancel₀ _ hpos.ne']; linarith)
  rw [mul_zero, zero_mul, mul_zero, zero_add, zero_add, mul_one] at h₁
  field_simp at h₁
  linarith only [h₁]

lemma amount_add (s f L : Fin 7 → ℚ) (hs : ∀ i, 0 < s i) :
    amount s f L + amount s (fun i => s i-f i) L = ∑ i, L i := by
  unfold amount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, ← add_div, add_sub_cancel, div_self (hs i).ne', mul_one]

lemma test {a b z : ℚ} {s L R f : Fin 7 → ℚ}
    (hc : WideTrial.Costly a b z s L R) (hs : ∀ i, 0 < s i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ s i) :
    Trial a b z (∑ i, f i) (amount s f L) (amount s f R) (energy f) := by
  intro m hm hu u v hu' hv h
  let w (i : Fin 7) := m*(f i/s i)
  have hw (i : Fin 7) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨mul_nonneg hm (div_nonneg (hf i).1 (hs i).le),
      mul_le_one₀ hu (div_nonneg (hf i).1 (hs i).le) ((div_le_iff₀ (hs i)).mpr (by rw [one_mul]; exact (hf i).2))⟩
  have mass (i : Fin 7) : s i*w i=m*f i := by
    unfold w
    rw [mul_left_comm, mul_div_cancel₀ _ (hs i).ne']
  have mol (Q : Fin 7 → ℚ) : (∑ i, Q i*w i) = m*amount s f Q := by
    unfold amount w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have ec : (∑ i, s i*s (i+1)*w i*w (i+1)) = m^2*energy f := by
    unfold energy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = (s i*w i)*(s (i+1)*w (i+1)) := by ring
      _ = _ := by rw [mass, mass]; ring
  have p := hc u v w hu' hv hw (by simpa only [mass, ← Finset.mul_sum] using h)
  rwa [mol,mol,ec] at p

lemma bare {a b z : ℚ} {s L R : Fin 7 → ℚ} (hc : WideTrial.Costly a b z s L R)
    (ha : 0 < a) (hb : b < 1/2) (he : 1/2 ≤ a+b) :
    1/50*a/(1/2-b) ≤ z := by
  have hbare : WideTrial.Test a b z 0 0 0 0 := by
    intro u v hu hv
    simpa using hc u v (fun _ => 0) hu hv (by intro j; norm_num)
  have ht := WideTrial.topUp hbare ha 1 (by norm_num)
    (by constructor <;> linarith only [hb, he])
  apply (div_le_iff₀ (sub_pos.mpr hb)).mpr
  linarith only [ht]

lemma energy_nonneg {f : Fin 7 → ℚ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ energy f := Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hf _)

end UniSeven

namespace UniSeven

/-- Combine the trial using all of the smaller part with a scaled cycle
trial on the larger part. The correction to the cycle cost is at most e/t. -/
theorem mixed {a b z h U V e t : ℚ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1/2)
    (ht : 0 < t) (he : 0 ≤ e) (hh : (a+b)*t = 1/2-h)
    (hl : a ≤ (a+b)*t) (hu : (a+b)*t ≤ b) (T : WideTrial.Test a b z h U V e)
    (hr : 1/50*h^2 < (1/2-b)*h*V+(1/2-b)^2*e) :
    1/50 + 1/50*((a+b)*(1-t))*h/(b*(1/2-b)) - ((a+b)*t-a)/b*z - e/t < U+V := by
  have bp := ha.trans_le hab
  have cp := sub_pos.mpr hb
  have hp : 0 < h := by linarith only [hh, hu, hb]
  have mp : 0 < (a+b)*(1-t) := by linarith only [hu, ha]
  have tp : 0 < 1-t := pos_of_mul_pos_right mp (add_pos ha bp).le
  have top := WideTrial.topUp (WideTrial.swap T) bp 1 (by norm_num)
    (by constructor <;> linarith only [hh, hl, hu, ha])
  rw [← hh] at top
  have coeff : (1/2-b)*(a+b)*t ≤ b*h := by
    have eq := congrArg (fun x => b*x) hh
    linarith only [hu, eq]
  have scaled : 1/50*((a+b)*(1-t))*h*t ≤
      ((a+b)*(1-t))*(1/2-b)*t*V + b*(1-t)*(1/2-b)*e := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [mul_lt_mul_of_pos_right hr (mul_pos mp ht),
      mul_le_mul_of_nonneg_right coeff (mul_nonneg (mul_pos tp cp).le he)]
  have denom : 0 < 1-b*2 := by linarith only [hb]
  field_simp
  linarith only [mul_lt_mul_of_pos_right top (mul_pos cp ht), scaled]

/-- At the midpoint, add the two top-up trials with the smaller part
respectively empty and full. -/
lemma balancedSimple {a b z h U V e : ℚ} (ha : 0 < a) (hab : a ≤ b)
    (hh : (a+b)/2 = 1/2-h) (T : WideTrial.Test a b z h U V e) :
    1/25-2*e-(b-a)/(2*b)*z < U+V := by
  have bp := ha.trans_le hab
  have zero := WideTrial.topUp (WideTrial.swap T) bp 0 (by norm_num)
    (by constructor <;> linarith only [ha, hab, hh])
  have one := WideTrial.topUp (WideTrial.swap T) bp 1 (by norm_num)
    (by constructor <;> linarith only [ha, hab, hh])
  rw [← hh] at zero one
  field_simp
  linarith only [zero, one]

end UniSeven

namespace UniSeven

/-- With c = 1/2 - b, the constant, linear and quadratic remainders
are controlled by squares centred at 17/93, 0 and 1/4 respectively. -/
private lemma middleEstimate (c D g : ℚ) (hd : 0 ≤ D) :
    (G D + 4/25*g^2)*((1/2-c)*c) ≤
      1/25*((1/2-c)*c) + 1/50*(c^2+1/8+2*c*D+D^2/2+g^2/2) := by
  unfold G
  linarith only [sq_nonneg (c-17/93), sq_nonneg D,
    mul_nonneg (sq_nonneg c) hd, mul_nonneg (sq_nonneg (c-1/4)) (sq_nonneg g)]

lemma middleBasis {a b z D t h k : ℚ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1/2) (he : a+b = 1/2+D) (hd : 0 ≤ D) (_ht : 0 < t) (_hu : t < 1)
    (hh : (a+b)*t = 1/2-h) (hk : (a+b)*(1-t) = 1/2-k)
    (hz : 1/50*a/(1/2-b) ≤ z) :
    G D+4/25*((a+b)*(1-2*t))^2 ≤ z +
      (1/50 + 1/50*((a+b)*(1-t))*h/(b*(1/2-b)) - ((a+b)*t-a)/b*z) +
      (1/50 + 1/50*((a+b)*(1-(1-t)))*k/(b*(1/2-b)) - ((a+b)*(1-t)-a)/b*z) := by
  have pb : 0 < b := ha.trans_le hab
  have pc : 0 < 1/2-b := sub_pos.mpr hb
  have hzc := (div_le_iff₀ pc).mp hz
  have eq : a^2+((a+b)*(1-t))*h+((a+b)*t)*k =
      (1/2-b)^2+1/8+2*(1/2-b)*D+D^2/2+((a+b)*(1-2*t))^2/2 := by
    rw [show h = 1/2-(a+b)*t by linarith only [hh],
      show k = 1/2-(a+b)*(1-t) by linarith only [hk],
      show D = a+b-1/2 by linarith only [he]]
    ring
  have lower := middleEstimate (1/2-b) D ((a+b)*(1-2*t)) hd
  rw [show 1/2-(1/2-b) = b by ring, ← eq] at lower
  apply le_of_mul_le_mul_right _ (mul_pos pb pc)
  apply lower.trans
  have cancel (x : ℚ) : x/b*z*(b*(1/2-b)) = x*z*(1/2-b) := by
    rw [← mul_assoc, mul_right_comm _ z b, div_mul_cancel₀ _ pb.ne']
  simp only [add_mul, sub_mul, cancel, div_mul_cancel₀ _ (mul_pos pb pc).ne']
  linarith only [mul_le_mul_of_nonneg_left hzc ha.le]

end UniSeven

namespace UniSeven

structure Setting (a b z D : ℚ) : Prop where
  ha : 0 < a
  hab : a ≤ b
  hb : b < 1/2
  he : a+b = 1/2+D
  hd : 0 ≤ D
  hz : 1/50*a/(1/2-b) ≤ z

def Pair (a b z t B : ℚ) : Prop :=
  ∀ h k U V X Y e q : ℚ, 0 ≤ e → 0 ≤ q →
    (a+b)*t = 1/2-h → (a+b)*(1-t) = 1/2-k →
    Trial a b z h U V e → Trial a b z k X Y q →
    B-e/t-q/(1-t) < z+(U+V)+(X+Y)

private lemma combine {t Z z x y p q : ℚ} (ht : 0 < t) (ht' : 0 < 1-t)
    (hz : Z ≤ z) (h : 1/50-p < t*x) (h' : 1/50-q < (1-t)*y + (1-2*t)*z) :
    WideTrial.basis t Z - p/t - q/(1-t) < z+x+y := by
  have h₁ : (1/50-p)/t < x := (div_lt_iff₀ ht).mpr (by linarith only [h])
  have h₂ : (1/50-q+t*Z)/(1-t) < z+y :=
    (div_lt_iff₀ ht').mpr (by linarith only [h', mul_le_mul_of_nonneg_left hz ht.le])
  have he : WideTrial.basis t Z - p/t - q/(1-t) = (1/50-p)/t + (1/50-q+t*Z)/(1-t) := by
    unfold WideTrial.basis
    field_simp
    ring
  rw [he]
  linarith only [h₁, h₂]


variable {a b z D t : ℚ}

lemma outside (S : Setting a b z D) (ht : 0 < t) (ho : (a+b)*t ≤ a) :
    Pair a b z t (WideTrial.basis t (1/50*a/(1/2-b))) := by
  intro h k U V X Y e q _ _ hh hk H K
  have hb := S.ha.trans_le S.hab
  have pp := add_pos S.ha hb
  have pl := mul_pos pp ht
  have ps : 0 < 1-t := (mul_pos_iff_of_pos_left pp).mp (by linarith only [hb,ho])
  have i := WideTrial.single (basic H) S.ha S.hab (by constructor <;> linarith only [hh,ho,pl])
  have j := WideTrial.both (basic K) S.ha S.hab (by constructor <;> linarith only [hk,ho,pl])
  rw [← hh] at i
  rw [← hk] at j
  apply combine ht ps S.hz
  · apply (mul_lt_mul_iff_right₀ pp).mp
    linarith only [i]
  · apply (mul_lt_mul_iff_right₀ pp).mp
    linarith only [j]

lemma between (S : Setting a b z D) (ht : 0 < t) (hu : t < 1) (hl : a ≤ (a+b)*t)
    (hr : (a+b)*t ≤ b) :
    Pair a b z t (G D+4/25*((a+b)*(1-2*t))^2) := by
  intro h k U V X Y e q pe pq hh hk H K
  have i := mixed S.ha S.hab S.hb ht pe hh hl hr (basic H)
    (scaled H S.hb (by linarith only [hh,hr]))
  have j := mixed S.ha S.hab S.hb (sub_pos.mpr hu) pq hk
    (by linarith only [hr]) (by linarith only [hl]) (basic K)
    (scaled K S.hb (by linarith only [hk,hl]))
  have m := middleBasis S.ha S.hab S.hb S.he S.hd ht hu hh hk S.hz
  linarith only [i,j,m]

lemma midpoint (S : Setting a b z D) : Pair a b z (1/2) (G D) := by
  have b := between S (by norm_num : (0:ℚ) < 1/2) (by norm_num)
    (by linarith only [S.hab]) (by linarith only [S.hab])
  norm_num at b
  exact b

lemma midpointAlt (S : Setting a b z D) :
    Pair a b z (1/2) (2/25+a/b*(1/50*a/(1/2-b))) := by
  intro h k U V X Y e q _ _ hh hk H K
  have i := balancedSimple S.ha S.hab (by linarith only [hh]) (basic H)
  have j := balancedSimple S.ha S.hab (by linarith only [hk]) (basic K)
  have pb := S.ha.trans_le S.hab
  have m := mul_le_mul_of_nonneg_left S.hz (div_nonneg S.ha.le pb.le)
  have e0 : (b-a)/(2*b)*z = (z-a/b*z)/2 := by field_simp
  rw [e0] at i j
  rw [show e/(1/2)=2*e by ring, show q/(1-1/2)=2*q by ring]
  linarith only [i,j,m]

end UniSeven

namespace UniSeven

variable {a b z t B : ℚ} {s L R : Fin 7 → ℚ}

lemma pairCost (P : Pair a b z t B)
    (hu : a+b+(∑ i, s i) = 1) (hs : ∀ i, 0 < s i)
    (hc : WideTrial.Costly a b z s L R) {f : Fin 7 → ℚ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ s i) (hm : (a+b)*t = 1/2-(∑ i, f i)) :
    energy s + B - energy f/t - energy (fun i => s i-f i)/(1-t) < Total s L R z := by
  let k i := s i - f i
  have hk (i) : 0 ≤ k i ∧ k i ≤ s i := ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩
  have hk' : (a+b)*(1-t) = 1/2-(∑ i,k i) := by
    unfold k
    rw [Finset.sum_sub_distrib]
    linarith only [hu,hm]
  have g := P _ _ _ _ _ _ _ _ (energy_nonneg (fun i => (hf i).1))
    (energy_nonneg (fun i => (hk i).1)) hm hk' (test hc hs hf) (test hc hs hk)
  dsimp only [k] at g
  unfold Total
  linarith only [g, amount_add s f L hs, amount_add s f R hs]

lemma balance (P : Pair a b z (1/2) B)
    (hu : a+b+(∑ i, s i) = 1) (hs : ∀ i, 0 < s i)
    (hc : WideTrial.Costly a b z s L R) :
    Balance s (Total s L R z) B := by
  intro v hv he
  let f i := (s i+v i)/2
  have hf (i) : 0 ≤ f i ∧ f i ≤ s i := by
    unfold f
    constructor <;> linarith only [hv i]
  have hm : (a+b)*(1/2) = 1/2-(∑ i, f i) := by
    unfold f
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [hu,he]
  have h := pairCost P hu hs hc hf hm
  have eq : energy f/(1/2)+energy (fun i => s i-f i)/(1-1/2) = energy s + energy v := by
    unfold energy
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [f]; ring
  linarith only [h,eq]

lemma tilted (P : Pair a b z t B)
    (hu : a+b+(∑ i, s i) = 1) (hs : ∀ i, 0 < s i)
    (hc : WideTrial.Costly a b z s L R)
    (hp : 0 < t) (ht : t < 1) (he : (a+b)*t = 1/2-(s 0+s 2+s 4)) :
    Tilt s (Total s L R z) B t := by
  intro f hf hm
  have h := pairCost P hu hs hc hf (by rw [hm]; exact he)
  have p := sub_pos.mpr ht
  have m := mul_lt_mul_of_pos_right h (mul_pos hp p)
  have hx (x : ℚ) : x/t*(t*(1-t)) = x*(1-t) := by rw [← mul_assoc,div_mul_cancel₀ _ hp.ne']
  have hy (x : ℚ) : x/(1-t)*(t*(1-t)) = x*t := by
    rw [mul_comm t (1-t),← mul_assoc,div_mul_cancel₀ _ p.ne']
  rw [sub_mul, sub_mul,hx,hy] at m
  linarith only [m]

end UniSeven

namespace UniSeven
namespace Light

private def signed (i : Fin 7) (x : ℚ) : ℚ := if i.val % 2 = 0 then x else -x

/-- Rotate the signs + - + - + - +, then take the cyclic difference. -/
private def trial (e : Fin 7 → ℚ) (n i : Fin 7) : ℚ :=
  signed (i+n) (e i) - signed (i+6+n) (e (i+6))

private lemma shifted (f : Fin 7 → ℚ) (n : Fin 7) : (∑ i, f (i+n)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight n) f

private lemma test {s e : Fin 7 → ℚ} {T B : ℚ} (hb : Balance s T B)
    (hn : ∀ i, 0 ≤ e i) (he : ∀ i, s i = e (i+6) + e i) :
    7*B - (∑ n, energy (trial e n)) < 7*T := by
  have signed_bound (i j : Fin 7) : -e i ≤ signed j (e i) ∧ signed j (e i) ≤ e i := by
    unfold signed
    split <;> constructor <;> linarith only [hn i]
  have each (n : Fin 7) : B - energy (trial e n) < T := by
    apply hb
    · intro i
      rw [he]
      unfold trial
      constructor <;> linarith only [signed_bound i (i+n), signed_bound (i+6) (i+6+n)]
    · unfold trial
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (shifted (fun i => signed (i+n) (e i)) 6).symm
  rw [Fin.sum_univ_seven]
  linarith only [each 0, each 1, each 2, each 3, each 4, each 5, each 6]

private def pair (x y z : ℚ) (j : Fin 7) : ℚ :=
  (signed j y - signed (j+6) x) * (signed (j+1) z - signed j y)

private lemma average (x y z : ℚ) :
    -(∑ j, pair x y z j) = 7*y^2 + 5*x*y + 5*y*z + 3*x*z := by
  rw [Fin.sum_univ_seven]
  change -((y-x)*(-z-y) + (-y-x)*(z- -y) + (y- -x)*(-z-y) +
    (-y-x)*(z- -y) + (y- -x)*(-z-y) + (-y-x)*(z- -y) + (y- -x)*(z-y)) = _
  ring

private lemma edge (e : Fin 7 → ℚ) (i : Fin 7) :
    -(∑ n, trial e n i * trial e n (i+1)) =
      7*(e i)^2 + 5*e (i+6)*e i + 5*e i*e (i+1) + 3*e (i+6)*e (i+1) := by
  rw [← average, ← Equiv.sum_comp (Equiv.addLeft i) (pair (e (i+6)) (e i) (e (i+1)))]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  change _ = pair (e (i+6)) (e i) (e (i+1)) (i+n)
  unfold trial pair
  rw [show i+1+6 = i by rw [add_assoc, show (1:Fin 7)+6 = 0 by decide, add_zero],
    add_right_comm i 6 n, add_right_comm i 1 n]

/-- Tangents at 1/18 for the two adjacent masses and 1/9 for their sum.
The last three squares telescope on the cycle. -/
private lemma tangent (x y z : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    1/4*((x+y)+(y+z)) - 1/72 + 5/4*(2*y^2-x^2-z^2) ≤
      7*y^2 + 5*x*y + 5*y*z + 3*x*z := by
  linarith only [sq_nonneg (x+y-1/18), sq_nonneg (y+z-1/18),
    sq_nonneg ((x+y)+(y+z)-1/9), mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz]

private lemma total {s e : Fin 7 → ℚ} {S : ℚ} (hs : (∑ i, s i) = S)
    (hn : ∀ i, 0 ≤ e i) (he : ∀ i, s i = e (i+6) + e i) :
    S/2 - 7/72 ≤ -(∑ n, energy (trial e n)) := by
  let f (i : Fin 7) := (e i)^2
  have le (i : Fin 7) :
      1/4*(s i+s (i+1)) - 1/72 + 5/4*(2*f i-f (i+6)-f (i+1)) ≤
        -(∑ n, trial e n i * trial e n (i+1)) := by
    rw [edge, he i, he (i+1),
      show i+1+6 = i by rw [add_assoc, show (1:Fin 7)+6 = 0 by decide, add_zero]]
    exact tangent _ _ _ (hn _) (hn _) (hn _)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_neg_distrib] at h
  rw [shifted s 1, shifted f 6, shifted f 1, hs] at h
  have hc : (∑ _ : Fin 7, (1/72 : ℚ)) = 7/72 := by rw [Fin.sum_univ_seven]; norm_num
  rw [hc] at h
  unfold energy
  rw [Finset.sum_comm]
  linarith only [h]

end Light

/-- When every alternating triple has mass at most half the total, seven
balanced cyclic differences force the desired bound. -/
theorem light {s : Fin 7 → ℚ} {S D T : ℚ}
    (hs : (∑ i, s i) = S) (he : S = 1/2-D) (hd : 0 ≤ D)
    (hk : ∀ i, s i+s (i+2)+s (i+4) ≤ S/2)
    (hb : Balance s T (G D)) : 139/1250 < T := by
  let e (i : Fin 7) := S/2 - (s (i+2)+s (i+4)+s (i+6))
  have hn (i : Fin 7) : 0 ≤ e i := by
    have h := hk (i+2)
    rw [add_assoc i 2 2, add_assoc i 2 4, show (2:Fin 7)+2 = 4 by decide,
      show (2:Fin 7)+4 = 6 by decide] at h
    exact sub_nonneg.mpr h
  have splitMass (i : Fin 7) : s i = e (i+6) + e i := by
    have h : (∑ j, s (i+j)) = S := (Equiv.sum_comp (Equiv.addLeft i) s).trans hs
    rw [Fin.sum_univ_seven, add_zero] at h
    unfold e
    rw [add_assoc i 6 2, add_assoc i 6 4, add_assoc i 6 6, show (6:Fin 7)+2 = 1 by decide,
      show (6:Fin 7)+4 = 3 by decide, show (6:Fin 7)+6 = 5 by decide]
    linarith only [h]
  have h₁ := Light.test hb hn splitMass
  have h₂ := Light.total hs hn splitMass
  unfold G at h₁
  linarith only [h₁, h₂, he, hd]

end UniSeven

namespace UniSeven

private def row (x p y q w r h : ℚ) : Fin 7 → ℚ := ![x,p,y,q,w,r,h]

private def edges (x p y q w r h : ℚ) : ℚ :=
  x*p+p*y+y*q+q*w+w*r+r*h+h*x

private lemma balance_at {x p y q w r h T H : ℚ} (bh : Balance (row x p y q w r h) T H)
    (a b c d e f g : ℚ)
    (ha : -x ≤ a ∧ a ≤ x) (hb : -p ≤ b ∧ b ≤ p) (hc : -y ≤ c ∧ c ≤ y)
    (hd : -q ≤ d ∧ d ≤ q) (he : -w ≤ e ∧ e ≤ w) (hf : -r ≤ f ∧ f ≤ r)
    (hg : -h ≤ g ∧ g ≤ h) (hsum : a+b+c+d+e+f+g = 0) :
    H-edges a b c d e f g < T := by
  have htest := bh (row a b c d e f g) (by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
    · exact hg) (by rw [Fin.sum_univ_seven]; exact hsum)
  rw [energy, Fin.sum_univ_seven] at htest
  exact htest

private lemma tilt_at {x p y q w r h T B t : ℚ} (bt : Tilt (row x p y q w r h) T B t)
    (a b c d e f g : ℚ)
    (ha : 0 ≤ a ∧ a ≤ x) (hb : 0 ≤ b ∧ b ≤ p) (hc : 0 ≤ c ∧ c ≤ y)
    (hd : 0 ≤ d ∧ d ≤ q) (he : 0 ≤ e ∧ e ≤ w) (hf : 0 ≤ f ∧ f ≤ r)
    (hg : 0 ≤ g ∧ g ≤ h) (hsum : a+b+c+d+e+f+g = x+y+w) :
    (edges x p y q w r h+B)*(t*(1-t)) - (1-t)*edges a b c d e f g -
      t*edges (x-a) (p-b) (y-c) (q-d) (w-e) (r-f) (h-g) < T*(t*(1-t)) := by
  have htest := bt (row a b c d e f g) (by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
    · exact hg) (by rw [Fin.sum_univ_seven]; exact hsum)
  simp only [energy, Fin.sum_univ_seven] at htest
  exact htest

/-- Allocate each deficit at an outside vertex to the central vertex. -/
private lemma deficits {x p y q w r h : ℚ}
    (hp : 0 ≤ p) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hx : h ≤ x) (hw : r ≤ w) (hxy : p+h ≤ x+y) (hyw : q+r ≤ y+w)
    (hg : p+q+r+h ≤ x+y+w) :
    ∃ α β : ℚ, 0 ≤ α ∧ α ≤ p ∧ 0 ≤ β ∧ β ≤ q ∧
      p+h-α ≤ x ∧ q+r-β ≤ w ∧ α+β ≤ y := by
  let α := max 0 (p+h-x)
  let β := max 0 (q+r-w)
  have hay : α ≤ y := max_le hy (by linarith only [hxy])
  have haw : α ≤ y-(q+r-w) :=
    max_le (by linarith only [hyw]) (by linarith only [hg])
  have hby : β ≤ y-α := max_le (by linarith only [hay]) (by linarith only [haw])
  refine ⟨α, β, le_max_left _ _, max_le hp (by linarith only [hx]),
    le_max_left _ _, max_le hq (by linarith only [hw]), ?_, ?_, ?_⟩
  · have : p+h-x ≤ α := le_max_right _ _
    linarith only [this]
  · have : q+r-w ≤ β := le_max_right _ _
    linarith only [this]
  · linarith only [hby]

private def fixed (p q r h α β : ℚ) := M p q r h+h*(p-α)+r*(q-β)

private def rest (x p y q w r h α β : ℚ) :=
  (p+h)*(x-(p+h-α))+(p+q)*(y-(α+β))+(q+r)*(w-(q+r-β))

private lemma rest_le {x p y q w r h α β : ℚ}
    (hx : p+h-α ≤ x) (hw : q+r-β ≤ w) (hy : α+β ≤ y) :
    (x+y+w-(p+q+r+h))*nu p q r h ≤ rest x p y q w r h α β := by
  have ha : nu p q r h ≤ p+h := min_le_left _ _
  have hb : nu p q r h ≤ p+q := (min_le_right _ _).trans (min_le_left _ _)
  have hc : nu p q r h ≤ q+r := (min_le_right _ _).trans (min_le_right _ _)
  unfold rest
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hw)]

private lemma fixed_lower {p q r h α β : ℚ}
    (hr : 0 ≤ r) (hh : 0 ≤ h) (hp : α ≤ p) (hq : β ≤ q) :
    M p q r h ≤ fixed p q r h α β := by
  unfold fixed
  linarith only [mul_nonneg hh (sub_nonneg.mpr hp), mul_nonneg hr (sub_nonneg.mpr hq)]

private lemma balance_pair {x p y q w r h T H α β : ℚ}
    (bh : Balance (row x p y q w r h) T H)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ha : 0 ≤ α) (hap : α ≤ p) (hb : 0 ≤ β) (hbq : β ≤ q)
    (hx : p+h-α ≤ x) (hw : q+r-β ≤ w) (hy : α+β ≤ y) :
    H+M p q r h+max 0 (r*h-2*p*q) < T := by
  have h1 := balance_at bh (p+h-α) (-p) (α-β) q (-(q+r-β)) r (-h)
    ⟨by linarith only [hap,hh,hx],hx⟩ ⟨le_rfl,by linarith only [hp]⟩
    (by constructor <;> linarith only [hy,ha,hb]) ⟨by linarith only [hq],le_rfl⟩
    (by constructor <;> linarith only [hw,hbq,hr]) ⟨by linarith only [hr],le_rfl⟩
    ⟨le_rfl,by linarith only [hh]⟩ (by ring)
  have h2 := balance_at bh (p+h-α) (-p) (α+β) (-q) (q+r-β) (-r) (-h)
    ⟨by linarith only [hap,hh,hx],hx⟩ ⟨le_rfl,by linarith only [hp]⟩
    ⟨by linarith only [hy,ha,hb],hy⟩ ⟨le_rfl,by linarith only [hq]⟩
    ⟨by linarith only [hw,hbq,hr],hw⟩ ⟨le_rfl,by linarith only [hr]⟩
    ⟨le_rfl,by linarith only [hh]⟩ (by ring)
  have hF := fixed_lower hr hh hap hbq
  have hJ : p*β+q*α ≤ 2*p*q := by
    linarith only [mul_le_mul_of_nonneg_left hbq hp, mul_le_mul_of_nonneg_left hap hq]
  unfold edges at h1 h2
  unfold fixed M at hF
  unfold M
  rcases le_total 0 (r*h-2*p*q) with u|u
  · rw [max_eq_right u]
    linarith only [h1,hF,hJ]
  · rw [max_eq_left u]
    linarith only [h1,h2,hF]

/-- Weight the two complementary sign trials by t(1-t) each and the
independent triple by the remaining amount. -/
private lemma tilt_sum {E F J R A T B t : ℚ} (ht : 0 < t) (htu : t ≤ 1/2)
    (he : E = F+A+J+R)
    (h₀ : (E+B)*(t*(1-t))-t*A < T*(t*(1-t)))
    (hp : 2*((E+B)*(t*(1-t)))-(1-t)*(J+R)-t*J < 2*(T*(t*(1-t)))) :
    B+F+t*R+(t*(1-2*t)/(1-t))*A < T := by
  have hu : 0 < 1-t := by linarith only [htu]
  have hc : 0 ≤ 1-2*(t*(1-t)) := by linarith only [sq_nonneg (1-2*t)]
  rw [he] at h₀ hp
  have h1 := mul_lt_mul_of_pos_left hp (mul_pos ht hu)
  have h2 := mul_le_mul_of_nonneg_left h₀.le hc
  rw [div_mul_eq_mul_div]
  apply (mul_lt_mul_iff_left₀ hu).mp
  rw [add_mul, div_mul_cancel₀ _ hu.ne']
  apply (mul_lt_mul_iff_right₀ ht).mp
  linarith only [h1,h2]

private lemma tilt_pair {x p y q w r h T B t α β : ℚ}
    (bt : Tilt (row x p y q w r h) T B t) (ht : 0 < t) (htu : t ≤ 1/2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (ha : 0 ≤ α) (hap : α ≤ p) (hb : 0 ≤ β) (hbq : β ≤ q)
    (hx : p+h-α ≤ x) (hw : q+r-β ≤ w) (hy : α+β ≤ y) :
    B+fixed p q r h α β+t*rest x p y q w r h α β+
      (t*(1-2*t)/(1-t))*(r*h) < T := by
  have hX : 0 ≤ p+h-α := by linarith only [hap,hh]
  have hW : 0 ≤ q+r-β := by linarith only [hbq,hr]
  have hY := (add_nonneg ha hb).trans hy
  have h₀ := tilt_at bt x 0 y 0 w 0 0
    ⟨hX.trans hx,le_rfl⟩ ⟨le_rfl,hp⟩ ⟨hY,le_rfl⟩ ⟨le_rfl,hq⟩
    ⟨hW.trans hw,le_rfl⟩ ⟨le_rfl,hr⟩ ⟨le_rfl,hh⟩ (by ring)
  have e₁ := tilt_at bt x 0 (y-β) q (w-(q+r-β)) r 0
    ⟨hX.trans hx,le_rfl⟩ ⟨le_rfl,hp⟩ (by constructor <;> linarith only [ha,hb,hy]) ⟨hq,le_rfl⟩
    ⟨sub_nonneg.mpr hw,sub_le_self _ hW⟩ ⟨hr,le_rfl⟩ ⟨le_rfl,hh⟩ (by ring)
  have e₂ := tilt_at bt (x-(p+h-α)) p (y-α) 0 w 0 h
    ⟨sub_nonneg.mpr hx,sub_le_self _ hX⟩ ⟨hp,le_rfl⟩
    (by constructor <;> linarith only [ha,hb,hy]) ⟨le_rfl,hq⟩
    ⟨hW.trans hw,le_rfl⟩ ⟨le_rfl,hr⟩ ⟨hh,le_rfl⟩ (by ring)
  apply tilt_sum (E := edges x p y q w r h) (J := p*β+q*α) ht htu
  · unfold edges fixed M rest
    ring
  · simpa [edges] using h₀
  · unfold edges at e₁ e₂ ⊢
    unfold rest
    linarith only [e₁,e₂]

theorem signs {s : Fin 7 → ℚ} {T B H t g : ℚ} (hs : ∀ i, 0 ≤ s i)
    (hk : ∀ i, s i+s (i+2)+s (i+4) ≤ s 0+s 2+s 4)
    (hg : g = s 0+s 2+s 4-(s 1+s 3+s 5+s 6)) (hg0 : 0 ≤ g)
    (ht : 0 < t) (htu : t ≤ 1/2) (bt : Tilt s T B t) (bh : Balance s T H) :
    B+M (s 1) (s 3) (s 5) (s 6)+t*g*nu (s 1) (s 3) (s 5) (s 6) +
      (t*(1-2*t)/(1-t))*(s 5*s 6) < T ∧
    H+M (s 1) (s 3) (s 5) (s 6) + max 0 (s 5*s 6-2*s 1*s 3) < T := by
  have h₂ : s 2+s 4+s 6 ≤ s 0+s 2+s 4 := hk 2
  have h₃ : s 3+s 5+s 0 ≤ s 0+s 2+s 4 := hk 3
  have h₄ : s 4+s 6+s 1 ≤ s 0+s 2+s 4 := hk 4
  have h₅ : s 5+s 0+s 2 ≤ s 0+s 2+s 4 := hk 5
  have hrow : s = row (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) := by
    funext i
    fin_cases i <;> rfl
  rw [hrow] at bt bh
  obtain ⟨α,β,ha,hap,hb,hbq,hx,hw,hy⟩ :=
    deficits (x := s 0) (w := s 4) (r := s 5) (h := s 6) (hs 1) (hs 2) (hs 3)
      (by linarith only [h₂]) (by linarith only [h₅]) (by linarith only [h₄])
      (by linarith only [h₃]) (by linarith only [hg,hg0])
  refine ⟨?_, balance_pair bh (hs 1) (hs 3) (hs 5) (hs 6) ha hap hb hbq hx hw hy⟩
  have tf := tilt_pair bt ht htu (hs 1) (hs 3) (hs 5) (hs 6) ha hap hb hbq hx hw hy
  have hm := fixed_lower (hs 5) (hs 6) hap hbq
  have hr := rest_le hx hw hy
  rw [← hg] at hr
  linarith only [tf, hm, mul_le_mul_of_nonneg_left hr ht.le]

end UniSeven

namespace UniSeven

private lemma coefficient {a b D : ℚ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1/2) (he : a+b = 1/2+D) (hd : 0 ≤ D) :
    (1+2*D)/50 ≤ (1-4*D+2*D*(a/b))*(1/50*a/(1/2-b)) := by
  have pb := ha.trans_le hab
  have hgap : 0 < 1-2*b := by linarith only [hb]
  -- Clearing denominators leaves 2 D (a-b)^2.
  field_simp
  linarith only [mul_nonneg hd (sq_nonneg (a-b)), congrArg (fun x : ℚ => b*x) he]

private lemma cancel_tilt (D t Z m g v r : ℚ) (ht : 0 < t) (hu : 0 < 1-t) :
    N D t * (WideTrial.basis t Z + m+t*g*v+(t*(1-2*t)/(1-t))*r)*t =
    (1-4*D)*(1/50+t^2*Z)+t*(N D t*m+Q D t g*v+(H0 D t-Y D t)*r) := by
  unfold WideTrial.basis Q H0 N
  field_simp
  ring

private lemma weighted {X Y x y T : ℚ} (hx : x < T) (hy : y < T)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 0 < X+Y) : X*x+Y*y < (X+Y)*T := by
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (max_lt hx hy) hs)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hX)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hY)

theorem blend {a b D t g p q r h T : ℚ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1/2) (he : a+b = 1/2+D) (hd : 0 ≤ D) (hu : D ≤ 1/4)
    (ht : 1/4 ≤ t) (htu : t ≤ 1/2)
    (htest : WideTrial.basis t (1/50*a/(1/2-b))+M p q r h+t*g*nu p q r h +
      (t*(1-2*t)/(1-t))*(r*h) < T)
    (hbal : (2/25+a/b*(1/50*a/(1/2-b)))+M p q r h + max 0 (r*h-2*p*q) < T)
    (hbound : 0 ≤ B0 D t + t*(W D t*M p q r h + (H0 D t-Y D t)*(r*h) +
      Y D t*max 0 (r*h-2*p*q)+Q D t g*nu p q r h)) : 139/1250 < T := by
  have pt : 0 < t := by linarith only [ht]
  have pt' : 0 < 1-t := by linarith only [htu]
  have hn : 0 ≤ N D t := mul_nonneg pt'.le (by linarith only [hu])
  have hy : 0 ≤ Y D t := mul_nonneg (by linarith only [hd]) pt.le
  have hw : 0 < N D t+Y D t := by
    unfold N Y
    linarith only [ht, mul_le_mul_of_nonneg_right hu (show 0 ≤ 4-6*t by linarith only [htu])]
  have hm := mul_lt_mul_of_pos_right (weighted htest hbal hn hy hw) pt
  rw [add_mul, cancel_tilt _ _ _ _ _ _ _ pt pt'] at hm
  have hc := mul_le_mul_of_nonneg_right (coefficient ha hab hb he hd) (sq_nonneg t)
  apply (mul_lt_mul_iff_right₀ (mul_pos hw pt)).mp
  unfold B0 W at hbound
  unfold Y at hbound hm ⊢
  linarith only [hbound, hc, hm]

theorem trivialOuter {a b D t : ℚ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1/2) (he : a+b = 1/2+D) (hd : 0 ≤ D) (ht : 0 < t)
    (htu : t ≤ 1/2) (hor : t ≤ 1/4 ∨ 1/4 ≤ D) :
    139/1250 ≤ WideTrial.basis t (1/50*a/(1/2-b)) := by
  have hgap : 0 < 1/2-b := sub_pos.mpr hb
  have hu : 0 < 1-t := by linarith only [htu]
  have hp := div_pos hgap ha
  rw [show 1/50*a/(1/2-b) = 1/50/((1/2-b)/a) by field_simp]
  rcases hor with hs|hl
  · have hz : 1/50 ≤ 1/50/((1/2-b)/a) := by
      rw [le_div_iff₀ hp, ← mul_div_assoc, div_le_iff₀ ha]
      linarith only [he,hd]
    have hh : 0 ≤ (1-4*t)*(3-5*t) :=
      mul_nonneg (by linarith only [hs]) (by linarith only [hs])
    refine le_trans (show (139:ℚ)/1250 ≤ 17/150 by norm_num) ?_
    apply le_trans (b := WideTrial.basis t (1/50))
    · unfold WideTrial.basis
      field_simp
      linarith only [hh]
    · exact add_le_add (le_refl _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz ht.le) hu.le)
  · have hz : 3/50 ≤ 1/50/((1/2-b)/a) := by
      rw [le_div_iff₀ hp, ← mul_div_assoc, div_le_iff₀ ha]
      linarith only [he,hl,hab]
    refine le_trans (show (139:ℚ)/1250 ≤ 3/25 by norm_num) ?_
    apply le_trans (b := WideTrial.basis t (3/50))
    · unfold WideTrial.basis
      field_simp
      linarith only [sq_nonneg (1-3*t)]
    · exact add_le_add (le_refl _) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz ht.le) hu.le)

end UniSeven

namespace UniSeven

/-- When the middle pair is not minimal, the two outside pairs
already control the sum of squares. -/
private lemma twoPairs {p q r h d : ℚ} (he : d = p+q+r+h) :
    nu p q r h = p+q ∨
    3/4*((nu p q r h)^2 + (d-nu p q r h)^2) ≤ M p q r h := by
  unfold nu M
  rw [he]
  rcases le_total (p+h) (min (p+q) (q+r)) with a | a
  · rw [min_eq_left a]
    right
    linarith only [sq_nonneg (p-h), sq_nonneg (q-r)]
  rw [min_eq_right a]
  rcases le_total (p+q) (q+r) with b | b
  · exact .inl (min_eq_left b)
  · rw [min_eq_right b]
    right
    linarith only [sq_nonneg (p-h), sq_nonneg (q-r)]

private lemma deviation {p q r h d : ℚ} (he : d = p+q+r+h) :
    3/8*d^2+1/2*(nu p q r h-d/2)^2 ≤ M p q r h := by
  rcases twoPairs he with hmid | hside
  · rw [hmid, he]
    unfold M
    linarith only [sq_nonneg (p-q),sq_nonneg (r-h),sq_nonneg ((p-q)-(r-h))]
  · linarith only [hside,sq_nonneg (nu p q r h-d/2)]

theorem inner {D t d g p q r h T : ℚ} (hd : 0 ≤ D) (ht : 0 < t) (htu : t ≤ 1/2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (he : d = p+q+r+h) (hf : d = (1/2+D)*t-D) (hg : g = (1/2+D)*(1-2*t))
    (H : G D+4/25*g^2+M p q r h+t*g*nu p q r h < T) : 139/1250 < T := by
  have hA : 0 ≤ 1/2+D := by linarith only [hd]
  have gs : 0 ≤ g := by
    rw [hg]
    exact mul_nonneg hA (by linarith only [htu])
  have ns : 0 ≤ nu p q r h :=
    le_min (add_nonneg hp hh) (le_min (add_nonneg hp hq) (add_nonneg hq hr))
  have de : d = (1/2-D-g)/2 := by linarith only [hg,hf]
  have hm := deviation he
  by_cases hv : 1/5 ≤ t
  · have htg := mul_le_mul_of_nonneg_right hv (mul_nonneg gs ns)
    have bound : G D + 7/50*g^2+3/8*d^2+g*d/10 < T := by
      linarith only [H,hm,htg,sq_nonneg (nu p q r h-d/2+g/5)]
    rw [de] at bound
    unfold G at bound
    linarith only [bound,hd,sq_nonneg D,sq_nonneg (g-55/147*(1/2-D))]
  · have htg := mul_nonneg (mul_nonneg ht.le gs) ns
    have bound : G D + 4/25*g^2+3/8*d^2 < T := by
      linarith only [H,hm,htg,sq_nonneg (nu p q r h-d/2)]
    have lower : 0 ≤ g-(3/10+3/5*D) := by
      linarith only [hg,mul_le_mul_of_nonneg_left (le_of_not_ge hv) hA]
    rw [de] at bound
    unfold G at bound
    linarith only [bound,hd,sq_nonneg D,lower,sq_nonneg (g-(3/10+3/5*D)),
      mul_nonneg hd lower]

/-- In the middle-pair case, keep the contribution of the clipped
cross term. The remaining quadratic is a sum of three weighted squares. -/
private lemma middleBound {w H y p q r h d : ℚ}
    (hw : 0 ≤ w) (hy : 0 ≤ y) (hH : H ≤ w) (he : d = p+q+r+h) :
    (2*w+H)*d^2/4 - (w+H)*d*(p+q)/2 + (2*w+H-2*y)*(p+q)^2/4 ≤
      w*M p q r h+(H-y)*(r*h)+y*max 0 (r*h-2*p*q) := by
  rw [he]
  unfold M
  have h1 := mul_nonneg hw (sq_nonneg ((p-q)-(r-h)))
  have h2 := mul_nonneg (show 0 ≤ w+2*y by linarith only [hw,hy]) (sq_nonneg (p-q))
  have h3 := mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg (r-h))
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left (le_max_right 0 (r*h-2*p*q)) hy]

private lemma middleSquare {B w H C d t u z A : ℚ}
    (ht : 0 < t) (hC : 0 < C)
    (hf : 0 < (B+t*(2*w+H)*d^2/4)*C - t*((w+H)*d/2-z)^2)
    (hl : (2*w+H)*d^2/4 - (w+H)*d*u/2 + C*u^2/4 ≤ A) :
    0 ≤ B+t*(A+z*u) := by
  apply nonneg_of_mul_nonneg_right _ hC
  linarith only [hf,mul_nonneg ht.le (sq_nonneg (C*u/2-((w+H)*d/2-z))),
    mul_le_mul_of_nonneg_left hl (mul_nonneg hC.le ht.le)]

private lemma sideSquare {B w d t u z A : ℚ}
    (ht : 0 < t) (hw : 0 < w)
    (hs : 0 < B*w+t*(3/4*w^2*d^2-(3*w*d/2-z)^2/6))
    (hl : w*(3/4*(u^2+(d-u)^2)) ≤ A) :
    0 ≤ B+t*(A+z*u) := by
  apply nonneg_of_mul_nonneg_right _ hw
  linarith only [hs,mul_nonneg ht.le (sq_nonneg (3*w*u-(3*w*d/2-z))),
    mul_le_mul_of_nonneg_left hl (mul_nonneg hw.le ht.le)]

theorem outer {D t d g p q r h : ℚ} (hd : 0 ≤ D) (hu : D ≤ 1/4)
    (ht : 1/4 ≤ t) (htu : t ≤ 1/2) (_hp : 0 ≤ p) (_hq : 0 ≤ q)
    (hr : 0 ≤ r) (hh : 0 ≤ h) (he : d = p+q+r+h)
    (hf : 0 < Phi1 D t d g) (hs : 0 < Phi2 D t d g) :
    0 ≤ B0 D t + t*(W D t*M p q r h + (H0 D t-Y D t)*(r*h) +
      Y D t*max 0 (r*h-2*p*q)+Q D t g*nu p q r h) := by
  have ht0 : 0 < t := by linarith only [ht]
  have scale : 0 ≤ 1-4*D := by linarith only [hu]
  have half : 0 ≤ 1-2*t := by linarith only [htu]
  have ny : D/2 ≤ Y D t := by
    unfold Y
    linarith only [mul_le_mul_of_nonneg_left ht hd]
  have hy : 0 ≤ Y D t := by linarith only [ny,hd]
  have nn : 1/2*(1-4*D) ≤ N D t := by
    unfold N
    exact mul_le_mul_of_nonneg_right (by linarith only [htu]) scale
  have hw : 0 < W D t := by unfold W; linarith only [ny,nn,hu]
  have hhy : Y D t ≤ H0 D t := by
    unfold H0
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg scale ht0.le) half)
  have hhw : H0 D t ≤ W D t := by
    unfold H0 W N
    linarith only [mul_nonneg scale half, mul_nonneg scale (sq_nonneg t)]
  rcases twoPairs he with hmid | hside
  · rw [hmid]
    have hC : 0 < 2*N D t+H0 D t := by linarith only [nn,ny,hhy,hu]
    have lower := middleBound hw.le hy hhw he
    rw [show 2*W D t+H0 D t-2*Y D t = 2*N D t+H0 D t by unfold W; ring] at lower
    unfold Phi1 at hf
    exact middleSquare ht0 hC hf lower
  · unfold Phi2 at hs
    apply sideSquare ht0 hw hs
    exact le_trans (le_trans (mul_le_mul_of_nonneg_left hside hw.le)
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hhy) (mul_nonneg hr hh))))
      (le_add_of_nonneg_right (mul_nonneg hy (le_max_left _ _)))

end UniSeven

namespace UniSeven

def homogeneous1 (x u y v : ℚ) :=
  let d := (u/2+x)*y-x*v
  let g := (u/2+x)*(v-2*y)
  let n := (v-y)*(u-4*x)
  let w := n+2*x*y
  let h := 2*x*y*v+(u-4*x)*y*(v-2*y)
  let q := n*y*g
  let b := ((u-4*x)*v^2+(u+10*x)*y^2)/50 - (139/1250)*w*y
  (b*u^2*v^3+y*(2*w*v+h)*d^2/4)*(2*n*v+h) - y*((w*v+h)*d/2-q)^2

def homogeneous2 (x u y v : ℚ) :=
  let d := (u/2+x)*y-x*v
  let g := (u/2+x)*(v-2*y)
  let n := (v-y)*(u-4*x)
  let w := n+2*x*y
  let q := n*y*g
  let b := ((u-4*x)*v^2+(u+10*x)*y^2)/50 - (139/1250)*w*y
  b*w*u^2*v^4+y*(3/4*w^2*v^2*d^2-(3*w*v*d/2-q)^2/6)

def Rect (a b c d e f g h : ℚ) : Prop :=
  ∀ x y z w : ℚ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
    0 ≤ 300000*homogeneous1 (a*x+c*y) (b*x+d*y) (e*z+g*w) (f*z+h*w) -
      (b*x+d*y)^4*(f*z+h*w)^7 ∧
    0 ≤ 300000*homogeneous2 (a*x+c*y) (b*x+d*y) (e*z+g*w) (f*z+h*w) -
      (b*x+d*y)^4*(f*z+h*w)^7

lemma atOne {a b c d e f g h D t x y z w : ℚ}
    (H : Rect a b c d e f g h) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (ha : a*x+c*y = D) (hb : b*x+d*y = 1) (hc : e*z+g*w = t) (hd : f*z+h*w = 1) :
    0 < Phi1 D t ((1/2+D)*t-D) ((1/2+D)*(1-2*t)) ∧
    0 < Phi2 D t ((1/2+D)*t-D) ((1/2+D)*(1-2*t)) := by
  have hv := H x y z w hx hy hz hw
  rw [ha, hb, hc, hd] at hv
  have u : homogeneous1 D 1 t 1 = Phi1 D t ((1/2+D)*t-D) ((1/2+D)*(1-2*t)) := by
    unfold homogeneous1 Phi1 H0 Q B0 W N Y
    ring
  have v : homogeneous2 D 1 t 1 = Phi2 D t ((1/2+D)*t-D) ((1/2+D)*(1-2*t)) := by
    unfold homogeneous2 Phi2 Q B0 W N Y
    ring
  rw [u,v] at hv
  constructor <;> linarith only [hv.1,hv.2]

end UniSeven

namespace UniSeven

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma rect1 : Rect 0 1 3 32 1 4 1 3 := by
  intro x y z w hx hy hz hw
  constructor
  · unfold homogeneous1
    ring_nf
    positivity
  · unfold homogeneous2
    ring_nf
    positivity

end UniSeven

namespace UniSeven

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma rect2 : Rect 0 1 3 32 1 3 1 2 := by
  intro x y z w hx hy hz hw
  constructor
  · unfold homogeneous1
    ring_nf
    positivity
  · unfold homogeneous2
    ring_nf
    positivity

end UniSeven

namespace UniSeven

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma rect3 : Rect 3 32 1 4 1 4 1 3 := by
  intro x y z w hx hy hz hw
  constructor
  · unfold homogeneous1
    ring_nf
    positivity
  · unfold homogeneous2
    ring_nf
    positivity

end UniSeven

namespace UniSeven

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma rect4 : Rect 3 32 1 4 1 3 1 2 := by
  intro x y z w hx hy hz hw
  constructor
  · unfold homogeneous1
    ring_nf
    positivity
  · unfold homogeneous2
    ring_nf
    positivity

end UniSeven

namespace UniSeven

theorem charts {D t d g : ℚ} (hd : 0 ≤ D) (hu : D ≤ 1/4)
    (ht : 1/4 ≤ t) (hv : t ≤ 1/2)
    (he : d = (1/2+D)*t-D) (hf : g = (1/2+D)*(1-2*t)) :
    0 < Phi1 D t d g ∧ 0 < Phi2 D t d g := by
  rw [he, hf]
  rcases le_total D (3/32) with m | m <;> rcases le_total t (1/3) with n | n
  · apply atOne (x := (3-32*D)/3) (y := D/3)
      (z := 1-3*t) (w := 4*t-1) rect1 <;> linarith only [hd,hu,ht,hv,m,n]
  · apply atOne (x := (3-32*D)/3) (y := D/3)
      (z := 1-2*t) (w := 3*t-1) rect2 <;> linarith only [hd,hu,ht,hv,m,n]
  · apply atOne (x := (1-4*D)/20) (y := (32*D-3)/20)
      (z := 1-3*t) (w := 4*t-1) rect3 <;> linarith only [hd,hu,ht,hv,m,n]
  · apply atOne (x := (1-4*D)/20) (y := (32*D-3)/20)
      (z := 1-2*t) (w := 3*t-1) rect4 <;> linarith only [hd,hu,ht,hv,m,n]

end UniSeven

namespace UniSeven

lemma dropCost {B t p q r h g T : ℚ}
    (ht : 0 < t) (ht' : t ≤ 1/2) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (h₁ : B+M p q r h+t*g*nu p q r h + (t*(1-2*t)/(1-t))*(r*h) < T) : B < T := by
  have h₂ : 0 ≤ M p q r h := by unfold M; positivity
  have h₃ : 0 ≤ nu p q r h := by
    unfold nu
    exact le_min (add_nonneg hp hh) (le_min (add_nonneg hp hq) (add_nonneg hq hr))
  have aux : 0 ≤ 1-2*t := by linarith only [ht']
  have aux' : 0 < 1-t := by linarith only [ht']
  linarith only [h₁,h₂,mul_nonneg (mul_nonneg ht.le hg) h₃,
    mul_nonneg (div_nonneg (mul_nonneg ht.le aux) aux'.le) (mul_nonneg hr hh)]

set_option maxHeartbeats 800000 in
lemma oriented {a b z D : ℚ} {s L R : Fin 7 → ℚ} (S : Setting a b z D)
    (hu : a+b+(∑ i, s i) = 1) (hs : ∀ i, 0 < s i)
    (hc : WideTrial.Costly a b z s L R)
    (hk : ∀ i, s i+s (i+2)+s (i+4) ≤ s 0+s 2+s 4) :
    139/1250 < Total s L R z := by
  let d := s 1+s 3+s 5+s 6
  let k := s 0+s 2+s 4
  let g := k-d
  have he : (∑ i, s i) = 1/2-D := by linarith only [hu,S.he]
  have sum : (∑ i, s i) = k+d := by
    dsimp only [k,d]
    rw [Fin.sum_univ_seven]
    ring
  by_cases h : k ≤ d
  · apply light rfl he S.hd _ (balance (midpoint S) hu hs hc)
    intro i
    exact (hk i).trans (by change k ≤ _; linarith only [sum,h])
  have hg : 0 ≤ g := sub_nonneg.mpr (le_of_not_ge h)
  have hd : 0 < d := by
    dsimp only [d]
    linarith only [hs 1,hs 3,hs 5,hs 6]
  let t := (1/2-k)/(a+b)
  have pa := add_pos S.ha (S.ha.trans_le S.hab)
  have ht : 0 < t := div_pos (by linarith only [he,sum,hd,S.hd]) pa
  have ht' : t ≤ 1/2 := (div_le_iff₀ pa).mpr (by linarith only [hu,sum,h])
  have ht1 : t < 1 := by linarith only [ht']
  have h1 : (a+b)*t = 1/2-k := mul_div_cancel₀ _ pa.ne'
  have h2 : d = (1/2+D)*t-D := by rw [← S.he]; linarith only [h1,he,sum]
  have h3 : g = (1/2+D)*(1-2*t) := by
    dsimp only [g]
    rw [← S.he]
    linarith only [hu,sum,h1]
  have hp := (hs 1).le
  have hq := (hs 3).le
  have hr := (hs 5).le
  have hh := (hs 6).le
  have bal := balance (midpointAlt S) hu hs hc
  have tn : 0 ≤ (t*(1-2*t)/(1-t))*(s 5*s 6) :=
    mul_nonneg (div_nonneg (mul_nonneg ht.le (by linarith only [ht'])) (sub_nonneg.mpr ht1.le))
      (mul_nonneg hr hh)
  have go (B : ℚ) := signs (B := B) (fun i => (hs i).le) hk (show g = _ from rfl) hg ht ht'
    (T := Total s L R z) (H := 2/25+a/b*(1/50*a/(1/2-b)))
  rcases le_total a ((a+b)*t) with l|l
  · have r : (a+b)*t ≤ b := by
      linarith only [mul_le_mul_of_nonneg_left ht' pa.le, S.hab]
    have pair := between S ht ht1 l r
    rw [S.he, ← h3] at pair
    have bound := (go _ (tilted pair hu hs hc ht ht1 h1) bal).1
    exact inner S.hd ht ht' hp hq hr hh rfl h2 h3 (by linarith only [bound,tn])
  · obtain ⟨u,v⟩ := go _ (tilted (outside S ht l) hu hs hc ht ht1 h1) bal
    by_cases sm : t ≤ 1/4 ∨ 1/4 ≤ D
    · exact (trivialOuter S.ha S.hab S.hb S.he S.hd ht ht' sm).trans_lt
        (dropCost ht ht' hg hp hq hr hh u)
    have sm := not_or.mp sm
    have sm := And.intro (lt_of_not_ge sm.1) (lt_of_not_ge sm.2)
    obtain ⟨c₁,c₂⟩ := charts S.hd sm.2.le sm.1.le ht' h2 h3
    exact blend S.ha S.hab S.hb S.he S.hd sm.2.le sm.1.le ht' u v
      (outer S.hd sm.2.le sm.1.le ht' hp hq hr hh rfl c₁ c₂)

end UniSeven

/-
Adapted from the normalization and quadratic-form argument of
@bigdegenenergy's Erdős 128 reduction #393591 (Apache-2.0).
A normalized cut of mass at least one half always meets the original
integer threshold, including when the order of the graph is odd.
-/

namespace UniSeven

def Obstruction : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
    0 < a → a ≤ b → b < 1/2 → 1/2 < a+b →
    a+b+(∑ i, s i) = 1 → (∀ i, 0 < s i) →
    z+(∑ i,L i)+(∑ i,R i)+(∑ i,s i*s (i+1)) ≤ 1/9 →
    WideTrial.Costly a b z s L R → False

end UniSeven

namespace UniFloor

theorem finish (H : UniSeven.Obstruction) (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) :
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  0 < n → 9*e ≤ n^2 → (∑ j,m j)=n → (∀ j,0 < s j) →
  0 < a → a ≤ b → 2*b < n → n < 2*(a+b) →
  (∀ x y,B x y=B y x) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False := by
  dsimp only
  intro hn hehi hmass hpos ha hab hbu hroot sym hdiag hcycle hedge hcut
  let N : ℚ := n
  let a₀ : ℕ := m (.inl 0)
  let b₀ : ℕ := m (.inl 1)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl 0) (.inl 1)
  let U (j : Fin 7) : ℕ := B (.inl 0) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl 1) (.inr j)
  let a : ℚ := a₀/N
  let b : ℚ := b₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := Z/N^2
  let L (j : Fin 7) : ℚ := U j/N^2
  let R (j : Fin 7) : ℚ := V j/N^2
  have Np : 0<N := by dsimp [N]; exact_mod_cast hn
  have N₂ : 0<N^2 := pow_pos Np 2
  have floor_le : ((n/2 : ℕ) : ℚ) ≤ 1/2*N := by
    have h : (2:ℚ)*((n/2 : ℕ) : ℚ) ≤ N := by
      dsimp only [N]
      exact_mod_cast Nat.mul_div_le n 2
    linarith only [h]
  have pa : 0 < a := div_pos (by exact_mod_cast ha) Np
  have pab : a ≤ b := (div_le_div_iff_of_pos_right Np).mpr (by exact_mod_cast hab)
  have pb : b < 1/2 := by
    have h : (2 : ℚ)*(b₀ : ℚ) < N := by dsimp only [N]; exact_mod_cast hbu
    apply (div_lt_iff₀ Np).mpr
    linarith only [h]
  have ablo : (1/2 : ℚ)<a+b := by
    have h : N < 2*((a₀ : ℚ)+(b₀ : ℚ)) := by dsimp only [N]; exact_mod_cast hroot
    simp only [a,b,←add_div,lt_div_iff₀ Np]
    linarith only [h]
  have mass : a+b+(∑ j,s j)=1 := by
    have h : a₀+b₀+(∑ j,s₀ j)=n := by
      simpa only [Fintype.sum_sum_type,Fin.sum_univ_two] using hmass
    have h' : (a₀ : ℚ)+(b₀ : ℚ)+(∑ j,(s₀ j : ℚ))=N := by dsimp only [N]; exact_mod_cast h
    simp only [a,b,s,←Finset.sum_div,←add_div,h',div_self Np.ne']
  have spos (j : Fin 7) : 0<s j := div_pos (by exact_mod_cast hpos j) Np
  have symZ : B (.inl 1) (.inl 0)=Z := sym _ _
  have symU (j : Fin 7) : B (.inr j) (.inl 0)=U j := sym _ _
  have symV (j : Fin 7) : B (.inr j) (.inl 1)=V j := sym _ _
  have adj (j k : Fin 7) : k+1=j ↔ k=j-1 := by
    rw [eq_sub_iff_add_eq]
  have distinct : ∀ j : Fin 7, j+1 ≠ j-1 := by decide
  have cycleSplit (j k : Fin 7) :
      B (.inr j) (.inr k) =
        (if k=j+1 then s₀ j*s₀ k else 0)+(if k=j-1 then s₀ j*s₀ k else 0) := by
    simp only [hcycle, adj j k]
    by_cases h : k=j+1
    · simp [h,distinct j,s₀]
    · simp [h,Ne.symm h,s₀]
  have cycleQuad (w : Fin 7 → ℚ) :
      (∑ j,∑ k,(B (.inr j) (.inr k) : ℚ)*w j*w k) =
        2*(∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    let f (j k : Fin 7) := (s₀ j : ℚ)*(s₀ k : ℚ)*w j*w k
    have entry (j k : Fin 7) : (B (.inr j) (.inr k) : ℚ)*w j*w k =
        (if k=j+1 then f j k else 0)+(if k=j-1 then f j k else 0) := by
      rw [cycleSplit]
      split_ifs <;> simp [f,add_mul]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have shift : (∑ j,f j (j-1))=∑ j,f j (j+1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => f j (j-1))]
      apply Finset.sum_congr rfl
      intro j _
      change f (j+1) ((j+1)-1) = f j (j+1)
      simp only [add_sub_cancel_right,f]
      ring
    rw [shift, two_mul]
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1)) := by
    simp only [Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one,hdiag,symZ,symU,symV,
      Nat.cast_zero,zero_mul,zero_add,add_zero]
    simp only [Finset.sum_add_distrib,cycleQuad]
    have fA (j : Fin 7) : (B (.inl 0) (.inr j) : ℚ)*u*w j = (U j : ℚ)*w j*u := by
      dsimp only [U]
      ring
    have fB (j : Fin 7) : (B (.inl 1) (.inr j) : ℚ)*v*w j = (V j : ℚ)*w j*v := by
      dsimp only [V]
      ring
    simp only [fA,fB,←Finset.sum_mul]
    dsimp only [Z]
    ring
  have lifted (u v : ℚ) (w : Fin 7 → ℚ) :
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) =
        ((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
    have cyc (j : Fin 7) :
        s j*s (j+1)*w j*w (j+1) =
          ((s₀ j : ℚ)*(s₀ (j+1) : ℚ)*w j*w (j+1))/N^2 := by
      dsimp only [s]
      rw [div_mul_div_comm, pow_two, div_mul_eq_mul_div, div_mul_eq_mul_div]
    simp only [cyc,z,L,R,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  have total : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1))=(e : ℚ)/N^2 := by
    have W : (Sum.elim ![(1:ℚ),1] (fun _ : Fin 7 => 1) : Fin 2 ⊕ Fin 7 → ℚ) = fun _ => 1 := by
      funext x
      cases x with
      | inl i => fin_cases i <;> rfl
      | inr j => rfl
    have hh := qform 1 1 (fun _ => 1)
    dsimp only at hh
    simp only [W,mul_one] at hh
    have h : (∑ x,∑ y,(B x y : ℚ))=2*(e : ℚ) := by exact_mod_cast hedge
    rw [h] at hh
    simpa only [mul_one] using (lifted 1 1 (fun _ => 1)).trans
      (congrArg (fun t : ℚ => t/N^2) (show _=(e : ℚ) by simp only [mul_one]; linarith only [hh]))
  have denhi : z+(∑ j,L j)+(∑ j,R j)+(∑ j,s j*s (j+1)) ≤ (1/9 : ℚ) := by
    have h : (9:ℚ)*(e : ℚ) ≤ N^2 := by dsimp only [N]; exact_mod_cast hehi
    rw [total,div_le_iff₀ N₂]
    linarith only [h]
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) (hm : 1/2 ≤ a*u+b*v+∑ j,s j*w j) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) := by
    let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
    have wh (i) : 0 ≤ W i ∧ W i ≤ 1 := by
      cases i with
      | inl i => fin_cases i <;> assumption
      | inr j => exact hw j
    have hmw : ((n/2 : ℕ) : ℚ) ≤ ∑ j,(m j : ℚ)*W j := by
      simp only [a,b,s,div_mul_eq_mul_div,←Finset.sum_div,←add_div] at hm
      simp only [Fintype.sum_sum_type,Fin.sum_univ_two,W,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      change _ ≤ (a₀ : ℚ)*u+(b₀ : ℚ)*v+∑ j,(s₀ j : ℚ)*w j
      exact floor_le.trans ((le_div_iff₀ Np).mp hm)
    have h := hcut W wh hmw
    rw [qform u v w] at h
    rw [lifted,lt_div_iff₀ N₂]
    linarith only [h]
  exact H a b z s L R pa pab pb ablo mass spos denhi bad

end UniFloor

namespace UniSeven

lemma shift (i : Fin 7) (f : Fin 7 → ℚ) : (∑ j, f (i+j)) = ∑ j, f j :=
  Equiv.sum_comp (Equiv.addLeft i) f

lemma rotate_test {a b z : ℚ} {s L R : Fin 7 → ℚ} (i : Fin 7)
    (hc : WideTrial.Costly a b z s L R) :
    WideTrial.Costly a b z (fun j => s (i+j)) (fun j => L (i+j)) (fun j => R (i+j)) := by
  intro u v w hu hv hw ht
  let w' (j : Fin 7) := w (j-i)
  have h (f : Fin 7 → ℚ) : (∑ j, f j*w' j) = ∑ j, f (i+j)*w j := by
    rw [← shift i (fun j => f j*w' j)]
    simp only [w', add_sub_cancel_left]
  have h' : (∑ j,s j*s (j+1)*w' j*w' (j+1)) = ∑ j, s (i+j)*s (i+(j+1))*w j*w (j+1) := by
    rw [← shift i (fun j => s j*s (j+1)*w' j*w' (j+1))]
    simp only [w', add_assoc, add_sub_cancel_left]
  have hw' (j : Fin 7) := hw (j-i)
  have ht' := hc u v w' hu hv hw' (by rw [h]; exact ht)
  rw [h,h,h'] at ht'
  exact ht'

/-- No upper bounds on either root size or on their sum are needed. -/
theorem universal {a b z : ℚ} {s L R : Fin 7 → ℚ}
    (ha : 0 < a) (hab : a ≤ b) (hm : 1/2 ≤ a+b)
    (hu : a+b+(∑ i, s i) = 1) (hs : ∀ i, 0 < s i)
    (hc : WideTrial.Costly a b z s L R) :
    139/1250 < z+(∑ i,L i)+(∑ i,R i)+(∑ i,s i*s (i+1)) := by
  have hb : b < 1/2 := by
    by_contra! h
    have r := hc 0 1 (fun _ => 0) (by norm_num) (by norm_num)
      (by intro i; norm_num) (by simpa using h)
    norm_num at r
  let D := a+b-1/2
  have he : Setting a b z D :=
    ⟨ha,hab,hb,by unfold D; ring,sub_nonneg.mpr hm,bare hc ha hb hm⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin 7 => s j+s (j+2)+s (j+4)) Finset.univ_nonempty
  have hmax (j : Fin 7) : s (i+j)+s (i+(j+2))+s (i+(j+4)) ≤ s (i+0)+s (i+2)+s (i+4) := by
    simpa only [add_assoc,add_zero] using hi (i+j) (Finset.mem_univ _)
  have hcut := rotate_test i hc
  have H := oriented he (by rw [shift]; exact hu) (fun j => hs (i+j)) hcut hmax
  change 139/1250 < Total (fun j => s (i+j)) (fun j => L (i+j)) (fun j => R (i+j)) z at H
  unfold Total energy at H
  have e := shift i (fun j => s j*s (j+1))
  simp only [add_assoc] at e
  rwa [shift i L,shift i R,e] at H

theorem obstruction : Obstruction := by
  intro a b z s L R ha hab _ hm hu hs hT hc
  have h := universal ha hab hm.le hu hs hc
  linarith only [h,hT]

end UniSeven

/-
Adapted from @bigdegenenergy's Erdős 128 reduction #393591 (Apache-2.0).
We use the nine classes given by the two neighborhoods and the seven
fibers of the residual cycle. The specified representatives make all
seven fibers nonempty, and both adjacency implications determine their
contribution to the quadratic form.
-/

namespace UniSeven
open Finset
open scoped BigOperators

-- Local forms of the two elementary counting lemmas from the ancestor
-- reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.
private lemma ncard_neighborSet_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = #((Finset.univ : Finset V).filter (G.Adj v)) := by
  have : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_coe_finset]

private lemma two_mul_edgeSet_ncard {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = ∑ v : V, (G.neighborSet v).ncard := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro v _
  rw [ncard_neighborSet_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

private lemma sum_fibers_gen {V K M : Type} [Fintype V] [Fintype K] [DecidableEq K]
    [AddCommMonoid M] (g : V → K) (f : V → M) :
    ∑ x : V, f x = ∑ i : K, ∑ x ∈ univ.filter (g · = i), f x :=
  (Finset.sum_fiberwise_of_maps_to (g := g) (t := (Finset.univ : Finset K))
    (fun _ _ => Finset.mem_univ _) f).symm

private lemma part_row_eq {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (i : K) :
    (∑ j : K, ∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) =
      ∑ x ∈ univ.filter (g · = i), (G.neighborSet x).ncard := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hpart := (sum_fibers_gen g (fun y => if G.Adj x y then (1 : ℕ) else 0)).symm
  refine (Finset.sum_congr rfl fun j _ => ?_).trans hpart
  simp only [Finset.card_filter]

private lemma part_weight_mass {V K : Type} [Fintype V] [Fintype K] [DecidableEq K]
    (g : V → K) (w : K → ℚ) :
    ∑ x : V, w (g x) = ∑ i : K, (#(univ.filter (g · = i)) : ℚ) * w i := by
  rw [sum_fibers_gen g (fun x => w (g x))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcon : ∑ x ∈ univ.filter (g · = i), w (g x) =
      ∑ _x ∈ univ.filter (g · = i), w i :=
    Finset.sum_congr rfl fun x hx => congrArg w (Finset.mem_filter.mp hx).2
  rw [hcon, Finset.sum_const, nsmul_eq_mul]

private lemma part_weight_quad {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → K) (w : K → ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ i : K, ∑ j : K,
        (((∑ x ∈ univ.filter (g · = i), #((univ.filter (g · = j)).filter (G.Adj x))) : ℕ) : ℚ) *
          w i * w j := by
  rw [sum_fibers_gen g (fun x => ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx1 : (∑ x ∈ univ.filter (g · = i), ∑ y : V, if G.Adj x y then w (g x) * w (g y) else 0) =
      ∑ x ∈ univ.filter (g · = i), ∑ j : K,
        ∑ y ∈ univ.filter (g · = j), if G.Adj x y then w i * w j else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [sum_fibers_gen g (fun y => if G.Adj x y then w (g x) * w (g y) else 0)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
  rw [hx1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

set_option maxHeartbeats 1000000 in
theorem graph (H : Obstruction) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∀ x y,c x+1=c y∨c y+1=c x → G.Adj x.1 y.1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2 := by
  intro V _ G _ u v
  dsimp only
  intro htf hn _ hehi _ _ _ _ _ _ _ _ hdeg _
    huv hle hheavy hdu _ _ _ _ _ _ _
    f _ _ c hcf _ toCycle _ ofCycle cut
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let d (x : V) := (N x).ncard
  let n := Fintype.card V
  let K := Fin 2 ⊕ Fin 7
  let A (r : Fin 2) : V := if r=0 then u else v
  let g (x : V) : K :=
    if hx : x∈R then .inr (c ⟨x,hx⟩)
    else if x∈N u then .inl 0 else .inl 1
  let C (j : K) := univ.filter (g · = j)
  let m (j : K) := #(C j)
  let B (j l : K) := ∑ x ∈ C j, #((C l).filter (G.Adj x))
  have hdis : Disjoint (N u) (N v) :=
    Set.disjoint_left.mpr fun _ hx hy =>
      (G.isIndepSet_neighborSet_of_triangleFree htf u) huv hx (G.ne_of_adj hy) hy
  have hCr (j : Fin 7) (x : V) :
      x∈C (.inr j) ↔ ∃ hx : x∈R, c ⟨x,hx⟩=j := by
    by_cases hx : x∈R
    · simp [C, g, hx]
      exact ⟨Sum.inr.inj, congrArg Sum.inr⟩
    · by_cases hu : x∈N u <;> simp [C, g, hx, hu]
  have hCl (r : Fin 2) (x : V) :
      x∈C (.inl r) ↔ G.Adj (A r) x := by
    fin_cases r
    · change x∈C (.inl 0) ↔ x∈N u
      by_cases hx : x∈R
      · exact iff_of_false (by simp [C,g,hx]) (fun h => hx.2 (Or.inl h))
      · by_cases hu : x∈N u <;> simp [C,g,hx,hu]
        decide
    · change x∈C (.inl 1) ↔ x∈N v
      by_cases hx : x∈R
      · exact iff_of_false (by simp [C,g,hx]) (fun h => hx.2 (Or.inr h))
      · by_cases hu : x∈N u
        · exact iff_of_false (by simp [C,g,hx,hu]; decide) (Set.disjoint_left.mp hdis hu)
        · have hv : x∈N v := by
            by_contra hv
            exact hx ⟨Set.mem_univ _, fun hx' => hx'.elim hu hv⟩
          simp [C,g,hx,hu,hv]
  have hl (r : Fin 2) : m (.inl r)=d (A r) := by
    change #(C (.inl r)) = _
    rw [show C (.inl r) = univ.filter (G.Adj (A r)) by ext x; simp [hCl]]
    exact (ncard_neighborSet_eq_card_filter G _).symm
  have hspos (j : Fin 7) : 0 < m (.inr j) :=
    Finset.card_pos.mpr ⟨(f j).1, (hCr j (f j).1).mpr ⟨(f j).2, hcf j⟩⟩
  have hc (x y : R) : G.Adj x.1 y.1 ↔ c x+1=c y ∨ c y+1=c x :=
    ⟨toCycle x y, ofCycle x y⟩
  have hm : (∑ j,m j)=n := by
    simpa [m,C,n] using (sum_fibers_gen g (fun _ => (1 : ℕ))).symm
  have hb (j l : K) : B j l=B l j := by
    simp only [B, Finset.card_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
      if_congr (G.adj_comm x y) rfl rfl
  have hdiag (r : Fin 2) : B (.inl r) (.inl r)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy hadj
    exact (G.isIndepSet_neighborSet_of_triangleFree htf (A r))
      ((hCl r x).mp hx) ((hCl r y).mp hy) hadj.ne hadj
  have hcycle (j l : Fin 7) :
      B (.inr j) (.inr l)=if j+1=l∨l+1=j then m (.inr j)*m (.inr l) else 0 := by
    have hlink (x : V) (hx : x∈C (.inr j)) (y : V) (hy : y∈C (.inr l)) :
        G.Adj x y ↔ j+1=l∨l+1=j := by
      obtain ⟨hx', ex⟩ := (hCr j x).mp hx
      obtain ⟨hy', ey⟩ := (hCr l y).mp hy
      simpa only [ex,ey] using hc ⟨x,hx'⟩ ⟨y,hy'⟩
    split_ifs with h
    · calc
        B (.inr j) (.inr l) = ∑ _x ∈ C (.inr j), m (.inr l) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.filter_true_of_mem fun y hy => (hlink x hx y hy).mpr h]
        _ = m (.inr j)*m (.inr l) := by simp [m]
    · apply Finset.sum_eq_zero
      intro x hx
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun y hy e => h ((hlink x hx y hy).mp e))
  have hrow (j : K) : (∑ l, B j l) = ∑ x∈C j, d x :=
    part_row_eq G g j
  have hedgeSum : (∑ j,∑ l,B j l)=2*G.edgeSet.ncard := by
    rw [show (∑ j,∑ l,B j l)=∑ x : V,d x by
      simp_rw [hrow]; exact (sum_fibers_gen g d).symm]
    exact (two_mul_edgeSet_ncard G).symm
  have hcut (w : K → ℚ) (hw : ∀ j,0 ≤ w j∧w j ≤ 1)
      (hmass : (↑(n/2) : ℚ) ≤ ∑ j,(m j : ℚ)*w j) :
      (n : ℚ)^2 < 25*∑ j,∑ l,(B j l : ℚ)*w j*w l := by
    have h := cut (w ∘ g) (fun x => hw (g x)) (by simpa only [Function.comp_apply, part_weight_mass g w] using hmass)
    simpa only [Function.comp_apply, part_weight_quad G g w] using h
  have ha : m (.inl 0)=d u := hl 0
  have hb' : m (.inl 1)=d v := hl 1
  change 93*n < 500*d u at hdu
  have hv : 200*d v < 69*n := hdeg v
  have hn' : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  exfalso
  refine UniFloor.finish H n G.edgeSet.ncard m B hn' hehi hm hspos
    ?_ ?_ ?_ ?_ hb hdiag hcycle hedgeSum hcut
  · rw [ha]
    omega
  · rw [ha, hb']
    exact hle
  · rw [hb']
    omega
  · rw [ha, hb']
    exact hheavy

end UniSeven

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  exact UniSeven.graph UniSeven.obstruction
