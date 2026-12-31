import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @yi908478-oss
/-!
# Sparse halves for seven cyclic classes with arbitrary missing edges

A direct proof of the incomplete residual seven-cycle step of Erdos128.
We use the seven representatives but no lower bound on the density between
consecutive classes. The proof even works if no edge is missing.

The graph and normalization arguments adapt the nine-class projection
of @bigdegenenergy's #393591 (Apache-2.0) and my complete case #401690.
We now track the actual seven edge counts independently. The central
result is GapSeven.obstruction, which depends only on the conditions in
GapSeven.Data. No descendant statement or unproved assumption is used.

* Trials uses complementary fractional halves to isolate a lower bound
  on the total residual edge mass and several cuts on the seven classes.
* Normalize the seven signed deficits to sum to one. Subtract from each
  edge the fraction (1-y_i)/6 of the excess above the total lower bound.
  This preserves the single-edge, adjacent and shared-class constraints.
* A cyclic shift leaves five possible sets of negative deficits.
  For two negatives at distance three, combine two capacities with
  the move into their common class. For three negatives, weighted
  AM-GM on three capacities gives 17Y <= 25-56w. Two supporting slopes
  then handle both possible signs of the remaining mass difference.
* All continuous estimates below are certified in rational arithmetic.
  Cubic Bernstein coefficients bound the polynomial on each closed
  interval, including its endpoints. Signed breakpoints select which
  cut to use. sweep_sound proves coverage of the entire parameter range.
  The 81 strips use kernel reduction on integers, with no external oracle.
-/

namespace GapSeven

def dot (s w : Fin 7 → ℚ) : ℚ := ∑ i, s i*w i

def form (e w : Fin 7 → ℚ) : ℚ := ∑ i, e i*w i*w (i+1)

def unit (w : Fin 7 → ℚ) : Prop := ∀ i, 0 ≤ w i ∧ w i ≤ 1

def bar (w : Fin 7 → ℚ) (i : Fin 7) : ℚ := 1-w i

def Costly (a b z : ℚ) (s L R e : Fin 7 → ℚ) : Prop :=
  ∀ u v : ℚ, ∀ w : Fin 7 → ℚ,
    (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) → unit w →
    1/2 ≤ a*u+b*v+dot s w →
    1/50 < z*u*v+dot L w*u+dot R w*v+form e w

structure Data (a b z : ℚ) (s L R e : Fin 7 → ℚ) : Prop where
  ha : 0 < a
  hab : a ≤ b
  hb : b < 69/200
  hlo : 1/2 < a+b
  hhi : a+b < 5/8
  mass : a+b+(∑ i, s i) = 1
  pos : ∀ i, 0 < s i
  pair : ∀ i, b+s i+s (i+2) ≤ 1/2
  cap : ∀ i, e i ≤ s i*s (i+1)
  ep : ∀ i, 0 ≤ e i
  total : z+(∑ i,L i)+(∑ i,R i)+(∑ i,e i) ≤ 1/9
  cut : Costly a b z s L R e

def Obstruction : Prop :=
  ∀ (a b z : ℚ) (s L R e : Fin 7 → ℚ), Data a b z s L R e → False

def P (D : ℚ) := 200*D^2-82*D+9
def B (D : ℚ) := P D/(450*(1-2*D))
def Z (D : ℚ) := (1+2*D)/(50*(1-2*D))
def lam (D : ℚ) := (3104*D^2-656*D+119)/(72*P D)
def low (D : ℚ) := lam (min D (9/100))
def basis (D t : ℚ) := 1/50/(t*(1-t))+t*Z D/(1-t)
def bal (e : Fin 7 → ℚ) (D : ℚ) :=
  low D * B D + ((∑ i, e i) - B D)/2

structure Trials (s e : Fin 7 → ℚ) (D Q : ℚ) : Prop where
  floor : B D < ∑ i, e i
  balanced : ∀ w, unit w → dot s w = (1/2-D)/2 → bal e D < form e w + form e (bar w)
  inside : ∀ w, unit w → form e w = 0 →
    (1/2-D)/2-Q ≤ dot s w → dot s w ≤ (1/2-D)/2+Q →
    (1-2*dot s w/(1/2-D)+1)*bal e D < form e (bar w)
  outside : ∀ w t, unit w → 0 < t → t ≤ 1/2 →
    (1/2+D)*t ≤ (1/2+D)/2-Q → dot s w = 1/2-(1/2+D)*t →
    ((∑ i, e i)-1/9+basis D t)*t*(1-t) < (1-t)*form e w + t*form e (bar w)

end GapSeven

namespace GapSeven

lemma P_pos {D : ℚ} (h : 0 ≤ D) (h' : D ≤ 1/8) : 0 < P D := by
  apply h.trans_lt
  unfold P
  linarith only [h', sq_nonneg (1/8-D)]

/-- Compare the rational functions by factoring the cross product. -/
lemma lam_mono {d D : ℚ} (h : 0 ≤ d) (h' : d ≤ D) (h'' : D ≤ 1/8) :
    lam d ≤ lam D := by
  have hD := h.trans h'
  have hmul : d * D ≤ (1/8 : ℚ) * (1/8) :=
    mul_le_mul (h'.trans h'') h'' hD (by norm_num)
  have hcoef : 0 ≤ 3854 + 4136*(d+D) - 123328*d*D := by
    linarith only [h, hD, hmul]
  unfold lam
  apply (div_le_div_iff₀ (mul_pos (by norm_num) (P_pos h (h'.trans h'')))
    (mul_pos (by norm_num) (P_pos hD h''))).mpr
  unfold P
  linarith only [mul_nonneg (sub_nonneg.mpr h') hcoef]

end GapSeven

namespace GapSeven.TrialAux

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

variable {a b z D : ℚ} {s L R e w : Fin 7 → ℚ}

lemma trial (h : Data a b z s L R e) (hw : unit w) :
    Test a b z (dot s w) (dot L w) (dot R w) (form e w) :=
  fun u v hu hv => h.cut u v w hu hv hw

lemma bar_unit (hw : unit w) : unit (bar w) := by
  intro i
  unfold bar
  exact ⟨sub_nonneg.mpr (hw i).2, sub_le_self _ (hw i).1⟩

lemma dot_bar (f w : Fin 7 → ℚ) : dot f (bar w) = (∑ i, f i) - dot f w := by
  simp only [dot, bar, mul_sub, mul_one, Finset.sum_sub_distrib]

lemma root_pos (h : Data a b z s L R e) : 0 < 1/2-b := by
  linarith only [h.hb]

lemma rangeD (h : Data a b z s L R e) (hd : D = a+b-1/2) :
    0 < D ∧ D < 1/8 := by
  constructor <;> linarith only [h.hlo, h.hhi, hd]

lemma sum_s (h : Data a b z s L R e) (hd : D = a+b-1/2) :
    (∑ i, s i) = 1/2-D := by
  linarith only [h.mass, hd]

/-- With the cycle omitted, put full weight on the larger root class. -/
lemma roots (h : Data a b z s L R e) : 1/50*a < (1/2-b)*z := by
  have t : Test a b z 0 0 0 0 := by
    simpa [dot, form] using trial h (w := fun _ => 0) (by intro i; norm_num)
  have p := topUp t h.ha 1 (by norm_num)
    (by constructor <;> linarith only [h.hb, h.hlo])
  linarith only [p]

lemma roots_weak (h : Data a b z s L R e) (hd : D = a+b-1/2) : Z D ≤ z := by
  have d := rangeD h hd
  have hc := root_pos h
  have hr : 0 < 1-2*D := by linarith only [d.2]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℚ) < 50) hr)).mpr
  apply (mul_le_mul_iff_right₀ hc).mp
  have hcomp : (1/2-b)*(1+2*D) ≤ a*(1-2*D) := by
    subst D
    linarith only [mul_nonneg (sub_nonneg.mpr h.hlo.le) (sub_nonneg.mpr h.hab)]
  linarith only [hcomp, mul_lt_mul_of_pos_left (roots h) hr]

lemma floor_identity (hd : D < 1/8) :
    B D = 1/50 - 2*D*(1/9-1/50-Z D) := by
  have hr : 0 < 1-2*D := by linarith only [hd]
  have hz : Z D * (50*(1-2*D)) = 1+2*D :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) hr).ne'
  unfold B P
  apply (div_eq_iff (mul_pos (by norm_num) hr).ne').mpr
  linarith only [congrArg (fun x => D*x) hz]

/-- With the full cycle, average the two one-root trials. -/
lemma floor_trial (h : Data a b z s L R e) (hd : D = a+b-1/2) :
    B D < ∑ i, e i := by
  have d := rangeD h hd
  have t : Test a b z (1/2-D) (∑ i, L i) (∑ i, R i) (∑ i, e i) := by
    simpa [dot, form, sum_s h hd] using trial h (w := fun _ => 1) (by intro i; norm_num)
  have p := single t h.ha h.hab (by constructor <;> linarith only [d.1, hd, h.hb])
  rw [show a+b = 1/2+D by linarith only [hd]] at p
  have q : (∑ i, L i)+(∑ i, R i)+(∑ i, e i) ≤ 1/9-Z D := by
    linarith only [h.total, roots_weak h hd]
  rw [floor_identity d.2]
  linarith only [p, mul_le_mul_of_nonneg_left q d.1.le]

end GapSeven.TrialAux

namespace GapSeven.TrialAux

variable {a b z D : ℚ} {s L R e : Fin 7 → ℚ}

private lemma bound_identity (h0 : 0 ≤ D) (hd : D ≤ 1/8) :
    (1-2*lam D)*B D * (16200*(1-2*D)) = 4096*D^2-2296*D+205 := by
  have hr : 0 < 1-2*D := by linarith only [hd]
  have hb : B D * (450*(1-2*D)) = P D :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) hr).ne'
  have hl : lam D * (72*P D) = 3104*D^2-656*D+119 :=
    div_mul_cancel₀ _ (mul_pos (by norm_num) (P_pos h0 hd)).ne'
  have hp : P D = 200*D^2-82*D+9 := rfl
  linarith only [hb, hl, hp, congrArg (fun x => lam D*x) hb]

/-- Complete the square without dividing by either of the root deficits. -/
private lemma cap (h0 : 0 ≤ D) (hd : D ≤ 1/8) (c : ℚ) :
    c*(1/2-D-c)*(1/9) - 1/50*(1/2-D-c)*(c+D) - 1/50*(1/2-D)^2 ≤
      c^2*((1-2*low D)*B D) := by
  have hr : 0 < 1-2*D := by linarith only [hd]
  have hB : 0 < B D := div_pos (P_pos h0 hd) (mul_pos (by norm_num) hr)
  have hl : low D ≤ lam D :=
    lam_mono (le_min h0 (by norm_num)) (min_le_left _ _) hd
  have hu : (1-2*lam D)*B D ≤ (1-2*low D)*B D :=
    mul_le_mul_of_nonneg_right (by linarith only [hl]) hB.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (sq_nonneg c))
  apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℚ) < 16200) hr)).mp
  linarith only [congrArg (fun x => c^2*x) (bound_identity h0 hd),
    sq_nonneg ((23-64*D)*c-18*(1/2-D-c))]

private lemma eliminate {c S X Y E J : ℚ} (hc : 0 < c) (hr : 0 < S-c)
    (hz : 1/50*a < c*z) (ht : z+X+Y+E ≤ 1/9)
    (hu : S*(1/50) < c*Y + c^2*J)
    (hv : S*(1/50) < (S-c)*X + (S-2*c)*E + c^2*J) :
    c^2*E < c^2*(S*J) + (c*(S-c)*(1/9)-1/50*(S-c)*a-1/50*S^2) := by
  linarith only [mul_lt_mul_of_pos_left hu hr, mul_lt_mul_of_pos_left hv hc,
    mul_lt_mul_of_pos_left hz hr, mul_le_mul_of_nonneg_left ht (mul_pos hc hr).le]

/-- Eliminate the two sets of edges incident with the cycle and both root classes. -/
lemma threshold {J : ℚ} (h : Data a b z s L R e) (hd : D = a+b-1/2)
    (hu : (1/2-D)*(1/50) < (1/2-b)*(∑ i, R i) + (1/2-b)^2*J)
    (hv : (1/2-D)*(1/50) < (1/2-D-(1/2-b))*(∑ i, L i) +
      (1/2-D-2*(1/2-b))*(∑ i, e i) + (1/2-b)^2*J) :
    2 * bal e D < (1/2-D)*J := by
  have hc := root_pos h
  have hr : 0 < 1/2-D-(1/2-b) := by linarith only [hd, h.hab, h.hb]
  have hp := eliminate hc hr (roots h) h.total hu hv
  rw [show a = (1/2-b)+D by linarith only [hd]] at hp
  have d := rangeD h hd
  apply (mul_lt_mul_iff_right₀ (mul_pos hc hc)).mp
  unfold bal
  linarith only [hp, cap d.1.le d.2.le (1/2-b)]

end GapSeven.TrialAux

namespace GapSeven.TrialAux

private lemma basis_identity {D t : ℚ} (ht : 0 < t) (ht' : 0 < 1-t) :
    basis D t*t*(1-t) = 1/50 + t^2*Z D := by
  unfold basis
  rw [add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ (mul_pos ht ht').ne',
    mul_right_comm _ t (1-t), div_mul_cancel₀ _ ht'.ne']
  ring

/-- Clear both positive factors before using the bound on total edge mass. -/
private lemma combine {D t z x y p q E : ℚ} (ht : 0 < t) (ht' : 0 < 1-t)
    (hz : Z D ≤ z) (h : 1/50-p < t*x) (h' : 1/50-q < (1-t)*y + (1-2*t)*z)
    (he : z+x+y+E ≤ 1/9) :
    (E-1/9+basis D t)*t*(1-t) < (1-t)*p+t*q := by
  rw [add_mul, add_mul, basis_identity ht ht']
  linarith only [mul_lt_mul_of_pos_left h ht', mul_lt_mul_of_pos_left h' ht,
    mul_le_mul_of_nonneg_left hz (sq_nonneg t),
    mul_le_mul_of_nonneg_left he (mul_pos ht ht').le]

lemma outside {a b z D Q t : ℚ} {s L R e w : Fin 7 → ℚ}
    (h : Data a b z s L R e) (hd : D = a+b-1/2) (hq : Q = (b-a)/2)
    (hw : unit w) (ht : 0 < t) (htu : t ≤ 1/2)
    (hu : (1/2+D)*t ≤ (1/2+D)/2-Q) (hm : dot s w = 1/2-(1/2+D)*t) :
    ((∑ i, e i)-1/9+basis D t)*t*(1-t) < (1-t)*form e w + t*form e (bar w) := by
  have pp := add_pos h.ha (h.ha.trans_le h.hab)
  have pl := mul_pos pp ht
  rw [show 1/2+D = a+b by linarith only [hd]] at hu hm
  have ho : (a+b)*t ≤ a := by linarith only [hu, hq]
  have hh : (a+b)*t = 1/2-dot s w := by linarith only [hm]
  have hk : (a+b)*(1-t) = 1/2-dot s (bar w) := by
    rw [dot_bar]
    linarith only [h.mass, hm]
  have i := single (trial h hw) h.ha h.hab (by constructor <;> linarith only [hh, ho, pl])
  have j := both (trial h (bar_unit hw)) h.ha h.hab
    (by constructor <;> linarith only [hk, ho, pl])
  rw [← hh] at i
  rw [← hk] at j
  apply combine (x := dot L w + dot R w) (y := dot L (bar w) + dot R (bar w))
    ht (by linarith only [htu]) (roots_weak h hd)
  · apply (mul_lt_mul_iff_right₀ pp).mp
    linarith only [i]
  · apply (mul_lt_mul_iff_right₀ pp).mp
    linarith only [j]
  · rw [dot_bar, dot_bar]
    linarith only [h.total]

end GapSeven.TrialAux

namespace GapSeven.TrialAux

variable {a b z D c k : ℚ} {s L R e w : Fin 7 → ℚ}

private def scale (r : ℚ) (w : Fin 7 → ℚ) (i : Fin 7) := r*w i

private lemma dot_scale (r : ℚ) (f w : Fin 7 → ℚ) : dot f (scale r w) = r*dot f w := by
  unfold dot scale
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma form_scale (r : ℚ) (e w : Fin 7 → ℚ) :
    form e (scale r w) = r^2*form e w := by
  unfold form scale
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Express the cost of the complement using only the two original cycle costs. -/
private lemma form_compl (r : ℚ) (e w : Fin 7 → ℚ) :
    form e (bar (scale r w)) = (1-r)*(∑ i, e i) +
      r*(form e (bar w)-form e w) + r^2*form e w := by
  unfold form scale bar
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma weighted {k : ℚ} (hk : 0 < k) (c X x y : ℚ) :
    k*(X + (c/k)*x + (c/k)^2*y) = k*X+c*x+c^2*(y/k) := by
  field_simp

/-- Retain the larger root class and enough of a cycle weight to reach half.
The second inequality uses the pointwise complement of the same cut. -/
private lemma scaled_pair (h : Data a b z s L R e) (hw : unit w)
    (hc : c = 1/2-b) (hk : dot s w = k) (hck : c ≤ k) :
    k*(1/50) < c*dot R w + c^2*(form e w/k) ∧
    k*(1/50) < k*(∑ i, L i)-c*dot L w + (k-c)*(∑ i, e i) +
      c*(form e (bar w)-form e w) + c^2*(form e w/k) := by
  have pc : 0 < c := hc.symm ▸ root_pos h
  have pk := pc.trans_le hck
  have hr := div_nonneg pc.le pk.le
  have hu : c/k ≤ 1 := (div_le_iff₀ pk).mpr (by rw [one_mul]; exact hck)
  have hfw : unit (scale (c/k) w) := fun i =>
    ⟨mul_nonneg hr (hw i).1, mul_le_one₀ hu (hw i).1 (hw i).2⟩
  have hm : dot s (scale (c/k) w) = c := by
    rw [dot_scale, hk, div_mul_cancel₀ _ pk.ne']
  have u := h.cut 0 1 _ (by norm_num) (by norm_num) hfw (by linarith only [hm, hc])
  have v := h.cut 1 0 _ (by norm_num) (by norm_num) (bar_unit hfw)
    (by rw [dot_bar]; linarith only [h.mass, hm, hc])
  rw [dot_scale, dot_scale, form_scale] at u
  rw [dot_bar, dot_bar, dot_scale, dot_scale, form_compl] at v
  constructor
  · have t : 1/50 < 0 + (c/k)*dot R w + (c/k)^2*form e w := by linarith only [u]
    have p := mul_lt_mul_of_pos_left t pk
    rwa [weighted pk, mul_zero, zero_add] at p
  · have t : 1/50 < ((∑ i, L i)+(∑ i, e i)) +
        (c/k)*(form e (bar w)-form e w-dot L w-(∑ i, e i)) + (c/k)^2*form e w := by
      linarith only [v]
    have p := mul_lt_mul_of_pos_left t pk
    rw [weighted pk] at p
    linarith only [p]

/-- Average over the two cycle weights in proportion to their masses. -/
lemma average {m : ℚ} (h : Data a b z s L R e) (hw : unit w)
    (hc : c = 1/2-b) (hk : dot s w = k) (hm : dot s (bar w) = m)
    (hck : c ≤ k) (hcm : c ≤ m) :
    (k+m)*(1/50) < c*(∑ i, R i) + c^2*(form e w/k + form e (bar w)/m) ∧
    (k+m)*(1/50) < (k+m-c)*(∑ i, L i) + (k+m-2*c)*(∑ i, e i) +
      c^2*(form e w/k + form e (bar w)/m) := by
  obtain ⟨u,v⟩ := scaled_pair h hw hc hk hck
  obtain ⟨x,y⟩ := scaled_pair h (bar_unit hw) hc hm hcm
  have hbar : bar (bar w) = w := by
    funext i
    unfold bar
    ring
  rw [dot_bar] at x
  rw [dot_bar, hbar] at y
  exact ⟨by linarith only [u,x], by linarith only [v,y]⟩

end GapSeven.TrialAux

namespace GapSeven

namespace TrialAux

variable {a b z D Q : ℚ} {s L R e w : Fin 7 → ℚ}

private lemma paired {k m : ℚ} (h : Data a b z s L R e) (hd : D = a+b-1/2)
    (hw : unit w) (hk : dot s w = k) (hm : dot s (bar w) = m)
    (hck : 1/2-b ≤ k) (hcm : 1/2-b ≤ m) :
    2*bal e D < (1/2-D)*(form e w/k + form e (bar w)/m) := by
  have ps : k+m = 1/2-D := by
    rw [dot_bar, sum_s h hd] at hm
    linarith only [hk, hm]
  have p := average h hw rfl hk hm hck hcm
  rw [ps] at p
  exact threshold h hd p.1 p.2

private lemma equal_mass {S : ℚ} (hs : 0 < S) (x y : ℚ) :
    S*(x/(S/2)+y/(S/2)) = 2*(x+y) := by
  rw [← add_div]
  field_simp

lemma balanced (h : Data a b z s L R e) (hd : D = a+b-1/2)
    (hw : unit w) (hk : dot s w = (1/2-D)/2) :
    bal e D < form e w + form e (bar w) := by
  have hm : dot s (bar w) = (1/2-D)/2 := by
    rw [dot_bar, sum_s h hd]
    linarith only [hk]
  have hc : 1/2-b ≤ (1/2-D)/2 := by linarith only [h.hab, hd]
  have hs : 0 < 1/2-D := by linarith only [hc, root_pos h]
  have p := paired h hd hw hk hm hc hc
  rw [equal_mass hs] at p
  linarith only [p]

private lemma one_sided {S k x y : ℚ} (hs : 0 < S) (hm : 0 < S-k)
    (h : 2*x < S*(y/(S-k))) : (1-2*k/S+1)*x < y := by
  rw [← mul_div_assoc, lt_div_iff₀ hm] at h
  apply (mul_lt_mul_iff_right₀ hs).mp
  have he : S*(2*k/S) = 2*k := mul_div_cancel₀ _ hs.ne'
  linarith only [h, congrArg (fun t => t*x) he]

lemma inside (h : Data a b z s L R e) (hd : D = a+b-1/2) (hq : Q = (b-a)/2)
    (hw : unit w) (he : form e w = 0)
    (hl : (1/2-D)/2-Q ≤ dot s w) (hu : dot s w ≤ (1/2-D)/2+Q) :
    (1-2*dot s w/(1/2-D)+1)*bal e D < form e (bar w) := by
  have hm : dot s (bar w) = (1/2-D)-dot s w := by rw [dot_bar, sum_s h hd]
  have hck : 1/2-b ≤ dot s w := by linarith only [hd, hq, hl]
  have hcm : 1/2-b ≤ (1/2-D)-dot s w := by linarith only [hd, hq, hu]
  have p := paired h hd hw rfl hm hck hcm
  rw [he, zero_div, zero_add] at p
  have hs : 0 < 1/2-D := by linarith only [hck, hcm, root_pos h]
  exact one_sided hs ((root_pos h).trans_le hcm) p

end TrialAux

/-- The cut hypotheses imply all four trials for the actual cycle edge masses. -/
theorem trials {a b z D Q : ℚ} {s L R e : Fin 7 → ℚ}
    (h : Data a b z s L R e) (hd : D = a+b-1/2) (hq : Q = (b-a)/2) :
    Trials s e D Q where
  floor := TrialAux.floor_trial h hd
  balanced _ := TrialAux.balanced h hd
  inside _ := TrialAux.inside h hd hq
  outside _ _ := TrialAux.outside h hd hq

end GapSeven

namespace GapSeven

def delta (s : Fin 7 → ℚ) (D : ℚ) (i : Fin 7) :=
  (1/2-D)/2 - (s (i+2) + s (i+4) + s (i+6))

structure LocalCuts (s e : Fin 7 → ℚ) (D Q : ℚ) : Prop where
  inner : ∀ i, |delta s D i| ≤ Q →
    (1+2*delta s D i/(1/2-D))*bal e D < e i
  outer : ∀ i, Q ≤ |delta s D i| →
    let t := 1/2-|delta s D i|/(1/2+D)
    (1/2-delta s D i/(1/2+D))*((∑ j, e j)-1/9+basis D t) < e i
  adj : ∀ i, 0 ≤ delta s D (i-1) → 0 ≤ delta s D i →
    s i * bal e D < delta s D i * e (i-1) + delta s D (i-1) * e i
  move : ∀ i j, delta s D i < 0 → (j = i+2 ∨ j = i+4 ∨ j = i+6) → -delta s D i ≤ s j →
    s j * bal e D < s j * e i - delta s D i * (e (j-1) + e j)
  propP : ∀ i, 0 ≤ delta s D i →
    let y := 2*delta s D i/(1/2-D)
    (1+y)^2 * bal e D < y*(1+y) * (∑ j, e j) + (1-y) * e i
  propN : ∀ i, delta s D i < 0 →
    let x := -2*delta s D i/(1/2-D)
    (1+x) * bal e D < x * (∑ j, e j) + e i

end GapSeven

namespace GapSeven

/- Rotate the seven summands so that the edge being tested comes first. -/
private lemma cycleSum (f : Fin 7 → ℚ) (i : Fin 7) :
    (∑ j, f j) = f i + f (i+1) + f (i+2) + f (i+3) + f (i+4) + f (i+5) + f (i+6) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f, Fin.sum_univ_seven]
  simp only [Equiv.coe_addLeft, add_zero]

private lemma lastPrev (i : Fin 7) : i + 6 = i - 1 := by
  rw [sub_eq_add_neg]
  rfl

lemma delta_pair {s : Fin 7 → ℚ} {D : ℚ} (hm : (∑ i, s i) = 1/2-D) (i : Fin 7) :
    delta s D (i-1) + delta s D i = s i := by
  rw [← lastPrev, delta, delta]
  simp only [add_assoc]
  change (1/2-D)/2 - (s (i+1) + (s (i+3) + s (i+5))) + _ = _
  rw [cycleSum s i] at hm
  linarith only [hm]

lemma delta_abs {s : Fin 7 → ℚ} {D : ℚ} (hm : (∑ i, s i) = 1/2-D)
    (hs : ∀ i, 0 < s i) (i : Fin 7) : |delta s D i| < (1/2-D)/2 := by
  rw [abs_lt, delta]
  rw [cycleSum s i] at hm
  constructor
  · linarith only [hm, hs i, hs (i+1), hs (i+3), hs (i+5)]
  · linarith only [hs (i+2), hs (i+4), hs (i+6)]

/- The three alternating positions may be changed separately. The two
   endpoints of the distinguished edge may also have different weights. -/
private def weights (i : Fin 7) (a b c d g : ℚ) (j : Fin 7) : ℚ :=
  ![a,b,c,b,d,b,g] (j-i)

private lemma unitWeights (i : Fin 7) {a b c d g : ℚ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) : unit (weights i a b c d g) := by
  intro j
  unfold weights
  generalize j-i = k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hb
  · exact hd
  · exact hb
  · exact hg

private lemma barWeights (i : Fin 7) (a b c d g : ℚ) :
    bar (weights i a b c d g) = weights i (1-a) (1-b) (1-c) (1-d) (1-g) := by
  funext j
  unfold bar weights
  generalize j-i = k
  fin_cases k <;> rfl

private lemma massWeights (s : Fin 7 → ℚ) (i : Fin 7) (a b c d g : ℚ) :
    dot s (weights i a b c d g) =
      s i*a + s (i+1)*b + s (i+2)*c + s (i+3)*b + s (i+4)*d + s (i+5)*b + s (i+6)*g := by
  rw [dot, cycleSum _ i]
  simp only [weights, add_sub_cancel_left, sub_self]
  rfl

private lemma formWeights (e : Fin 7 → ℚ) (i : Fin 7) (a b c d g : ℚ) :
    form e (weights i a b c d g) =
      e i*a*b + e (i+1)*b*c + e (i+2)*c*b + e (i+3)*b*d +
        e (i+4)*d*b + e (i+5)*b*g + e (i+6)*g*a := by
  rw [form, cycleSum _ i]
  simp only [weights, add_assoc, add_sub_cancel_left, sub_self]
  rfl

private lemma massTwo {s : Fin 7 → ℚ} {D : ℚ} (hm : (∑ i, s i) = 1/2-D)
    (i : Fin 7) (a b : ℚ) :
    dot s (weights i a a b b b) = a*((1/2-D)/2+delta s D i) + b*((1/2-D)/2-delta s D i) := by
  rw [massWeights, delta, ← hm, cycleSum s i]
  ring

private lemma formTwo (e : Fin 7 → ℚ) (i : Fin 7) (a b : ℚ) :
    form e (weights i a a b b b) = a^2 * e i + a*b*((∑ j, e j)-e i) := by
  rw [formWeights, cycleSum e i]
  ring

private lemma inZero : (0 : ℚ) ≤ 0 ∧ (0 : ℚ) ≤ 1 := ⟨le_rfl, zero_le_one⟩
private lemma inOne : (0 : ℚ) ≤ 1 ∧ (1 : ℚ) ≤ 1 := ⟨zero_le_one, le_rfl⟩

variable {s e : Fin 7 → ℚ} {D Q : ℚ}

/- Give weight one just to positions 2, 4, 6 relative to i. -/
private lemma innerCut (hu : D < 1/8) (hm : (∑ i, s i) = 1/2-D) (T : Trials s e D Q)
    (i : Fin 7) (h : |delta s D i| ≤ Q) :
    (1+2*delta s D i/(1/2-D))*bal e D < e i := by
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hk : dot s (weights i 0 0 1 1 1) = (1/2-D)/2-delta s D i := by
    simpa using massTwo hm i 0 1
  have hz : form e (weights i 0 0 1 1 1) = 0 := by rw [formTwo]; ring
  have he : form e (bar (weights i 0 0 1 1 1)) = e i := by rw [barWeights, formTwo]; ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have H := T.inside _ (unitWeights i inZero inZero inOne inOne inOne) hz
    (by linarith only [hk, hhi]) (by linarith only [hk, hlo])
  have hc (S : ℚ) (hp : 0 < S) : 1-2*(S/2-delta s D i)/S+1 = 1+2*delta s D i/S := by
    field_simp
    ring
  rw [he, hk, hc _ hS] at H
  exact H

/- The outside trial uses whichever side has larger mass. -/
private lemma outerCut (hd : 0 < D) (hq : 0 ≤ Q) (hm : (∑ i, s i) = 1/2-D)
    (hs : ∀ i, 0 < s i) (T : Trials s e D Q) (i : Fin 7) (h : Q ≤ |delta s D i|) :
    let t := 1/2-|delta s D i|/(1/2+D)
    (1/2-delta s D i/(1/2+D))*((∑ j, e j)-1/9+basis D t) < e i := by
  intro t
  have hA : 0 < 1/2+D := by linarith only [hd]
  have hAt : (1/2+D)*t = (1/2+D)/2-|delta s D i| := by
    dsimp only [t]
    field_simp
  have ht : 0 < t :=
    pos_of_mul_pos_right (by linarith only [hAt, delta_abs hm hs i, hd]) hA.le
  have ht' : t ≤ 1/2 := sub_le_self _ (div_nonneg (hq.trans h) hA.le)
  have hq' : (1/2+D)*t ≤ (1/2+D)/2-Q := by linarith only [hAt, h]
  rcases le_or_gt 0 (delta s D i) with hp | hn
  · have hk : dot s (weights i 1 1 0 0 0) = 1/2-(1/2+D)*t := by
      rw [massTwo hm, hAt, abs_of_nonneg hp]
      ring
    have H := T.outside _ t (unitWeights i inOne inOne inZero inZero inZero) ht ht' hq' hk
    rw [barWeights, formTwo, formTwo] at H
    have hc : 1/2-delta s D i/(1/2+D) = t := by
      dsimp only [t]
      rw [abs_of_nonneg hp]
    rw [hc]
    apply (mul_lt_mul_iff_right₀ (show 0 < 1-t by linarith only [ht'])).mp
    calc
      _ = ((∑ j, e j)-1/9+basis D t)*t*(1-t) := by ring
      _ < _ := H
      _ = _ := by ring
  · have hk : dot s (weights i 0 0 1 1 1) = 1/2-(1/2+D)*t := by
      rw [massTwo hm, hAt, abs_of_neg hn]
      ring
    have H := T.outside _ t (unitWeights i inZero inZero inOne inOne inOne) ht ht' hq' hk
    rw [barWeights, formTwo, formTwo] at H
    have hc : 1/2-delta s D i/(1/2+D) = 1-t := by
      dsimp only [t]
      rw [abs_of_neg hn]
      ring
    rw [hc]
    apply (mul_lt_mul_iff_right₀ ht).mp
    calc
      _ = ((∑ j, e j)-1/9+basis D t)*t*(1-t) := by ring
      _ < _ := H
      _ = _ := by ring

/- Balance a pair of adjacent nonnegative deltas by taking a fraction of class i. -/
private lemma adjCut (hm : (∑ i, s i) = 1/2-D) (hs : ∀ i, 0 < s i)
    (T : Trials s e D Q) (i : Fin 7) (hp : 0 ≤ delta s D (i-1)) (hi : 0 ≤ delta s D i) :
    s i * bal e D < delta s D i * e (i-1) + delta s D (i-1) * e i := by
  let x := delta s D i / s i
  have hx : 0 ≤ x ∧ x ≤ 1 :=
    ⟨div_nonneg hi (hs i).le, (div_le_one (hs i)).mpr (by linarith only [delta_pair hm i, hp])⟩
  have hxi : s i*x = delta s D i := mul_div_cancel₀ _ (hs i).ne'
  have hxp : s i*(1-x) = delta s D (i-1) := by
    rw [mul_sub, mul_one, hxi]
    linarith only [delta_pair hm i]
  have hk : dot s (weights i x 0 1 1 1) = (1/2-D)/2 := by
    rw [massWeights, hxi, delta]
    ring
  have H := T.balanced _ (unitWeights i hx inZero inOne inOne inOne) hk
  have hj : bal e D < x * e (i-1) + (1-x) * e i := by
    refine H.trans_eq ?_
    rw [barWeights, formWeights, formWeights, lastPrev]
    ring
  calc
    _ < s i * (x * e (i-1) + (1-x) * e i) := mul_lt_mul_of_pos_left hj (hs i)
    _ = _ := by rw [mul_add, ← mul_assoc, ← mul_assoc (s i) (1-x), hxi, hxp]

private lemma unitComplement {x : ℚ} (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ 1-x ∧ 1-x ≤ 1 :=
  ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩

/- Reduce the three alternating weights by x, y, z. In the move trial only
   one reduction is nonzero, but all three choices have the same formula. -/
private lemma reduceTrial (T : Trials s e D Q) (i : Fin 7) {x y z : ℚ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h : s (i+2)*x + s (i+4)*y + s (i+6)*z = -delta s D i) :
    bal e D < e i + x*(e (i+1)+e (i+2)) + y*(e (i+3)+e (i+4)) + z*(e (i+5)+e (i+6)) := by
  have hk : dot s (weights i 0 0 (1-x) (1-y) (1-z)) = (1/2-D)/2 := by
    calc
      _ = (1/2-D)/2 - delta s D i - (s (i+2)*x + s (i+4)*y + s (i+6)*z) := by
        rw [massWeights, delta]
        ring
      _ = _ := by rw [h]; ring
  have H := T.balanced _ (unitWeights i inZero inZero
    (unitComplement hx) (unitComplement hy) (unitComplement hz)) hk
  refine H.trans_eq ?_
  rw [barWeights, formWeights, formWeights]
  ring

private lemma moveCut (hs : ∀ i, 0 < s i) (T : Trials s e D Q) (i j : Fin 7)
    (hn : delta s D i < 0) (hj : j = i+2 ∨ j = i+4 ∨ j = i+6) (hl : -delta s D i ≤ s j) :
    s j * bal e D < s j * e i - delta s D i * (e (j-1) + e j) := by
  let r := -delta s D i / s j
  have hr : 0 ≤ r ∧ r ≤ 1 :=
    ⟨div_nonneg (neg_nonneg.mpr hn.le) (hs j).le, (div_le_one (hs j)).mpr hl⟩
  have hjr : s j*r = -delta s D i := mul_div_cancel₀ _ (hs j).ne'
  have H : bal e D < e i + r*(e (j-1)+e j) := by
    rcases hj with rfl | rfl | rfl
    · have H := reduceTrial T i hr inZero inZero (by simpa using hjr)
      rw [add_sub_assoc, show (2 : Fin 7)-1 = 1 from rfl]
      simpa using H
    · have H := reduceTrial T i inZero hr inZero (by simpa using hjr)
      rw [add_sub_assoc, show (4 : Fin 7)-1 = 3 from rfl]
      simpa using H
    · have H := reduceTrial T i inZero inZero hr (by simpa using hjr)
      rw [add_sub_assoc, show (6 : Fin 7)-1 = 5 from rfl]
      simpa using H
  calc
    _ < s j * (e i + r*(e (j-1)+e j)) := mul_lt_mul_of_pos_left H (hs j)
    _ = _ := by rw [mul_add, ← mul_assoc, hjr, neg_mul, ← sub_eq_add_neg]

/- Uniformly shrink the larger side of mass S/2+d to mass S/2. -/
private lemma scaleInfo {S d : ℚ} (hS : 0 < S) (hd : 0 ≤ d) :
    let y := 2*d/S
    let p := 1/(1+y)
    0 < 1+y ∧ (0 ≤ p ∧ p ≤ 1) ∧ p*(S/2+d) = S/2 := by
  intro y p
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (by norm_num) hd) hS.le
  have h : 0 < 1+y := add_pos_of_pos_of_nonneg one_pos hy
  refine ⟨h, ⟨div_nonneg zero_le_one h.le, (div_le_one h).mpr (le_add_of_nonneg_right hy)⟩, ?_⟩
  have H : S/2+d = (1+y)*(S/2) := by
    dsimp only [y]
    field_simp
  rw [H, ← mul_assoc, show p*(1+y) = 1 from div_mul_cancel₀ _ h.ne', one_mul]

private lemma propPos (hu : D < 1/8) (hm : (∑ i, s i) = 1/2-D)
    (T : Trials s e D Q) (i : Fin 7) (hi : 0 ≤ delta s D i) :
    let y := 2*delta s D i/(1/2-D)
    (1+y)^2 * bal e D < y*(1+y) * (∑ j, e j) + (1-y) * e i := by
  intro y
  let p := 1/(1+y)
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hy : 0 < 1+y := (scaleInfo hS hi).1
  have hp : 0 ≤ p ∧ p ≤ 1 := (scaleInfo hS hi).2.1
  have hk : dot s (weights i p p 0 0 0) = (1/2-D)/2 := by
    rw [massTwo hm, zero_mul, add_zero]
    exact (scaleInfo hS hi).2.2
  have H := T.balanced _ (unitWeights i hp hp inZero inZero inZero) hk
  refine (mul_lt_mul_of_pos_left H (pow_pos hy 2)).trans_eq ?_
  rw [barWeights, formTwo, formTwo]
  dsimp only [p]
  field_simp
  ring

private lemma propNeg (hu : D < 1/8) (hm : (∑ i, s i) = 1/2-D)
    (T : Trials s e D Q) (i : Fin 7) (hi : delta s D i < 0) :
    let x := -2*delta s D i/(1/2-D)
    (1+x) * bal e D < x * (∑ j, e j) + e i := by
  rw [neg_mul, ← mul_neg]
  intro x
  let p := 1/(1+x)
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hn : 0 ≤ -delta s D i := neg_nonneg.mpr hi.le
  have hx : 0 < 1+x := (scaleInfo hS hn).1
  have hp : 0 ≤ p ∧ p ≤ 1 := (scaleInfo hS hn).2.1
  have hk : dot s (weights i 0 0 p p p) = (1/2-D)/2 := by
    rw [massTwo hm, zero_mul, zero_add, sub_eq_add_neg ((1/2-D)/2)]
    exact (scaleInfo hS hn).2.2
  have H := T.balanced _ (unitWeights i inZero inZero hp hp hp) hk
  refine (mul_lt_mul_of_pos_left H hx).trans_eq ?_
  rw [barWeights, formTwo, formTwo]
  dsimp only [p]
  field_simp
  ring

theorem localCuts {s e : Fin 7 → ℚ} {D Q : ℚ} (hd : 0 < D) (hu : D < 1/8) (hq : 0 ≤ Q)
    (hm : (∑ i, s i) = 1/2-D) (hs : ∀ i, 0 < s i) (T : Trials s e D Q) : LocalCuts s e D Q where
  inner := innerCut hu hm T
  outer := outerCut hd hq hm hs T
  adj := adjCut hm hs T
  move := moveCut hs T
  propP := propPos hu hm T
  propN := propNeg hu hm T

end GapSeven

namespace GapSeven

def top (D : ℚ) := (19-100*D)/(50*(1-2*D))
def theta (D : ℚ) := 8*P D/(225*(1-2*D)^3)
def num (D x : ℚ) :=
  25*(1-2*D)^3*x^2-9*(1-2*D)*(1+2*D)*x+(1+2*D)*(2-18*D+100*D^2)
def den (D y : ℚ) := P D*(1+2*D+(1-2*D)*y)

def Local (D y f : ℚ) : Prop :=
  (num D |y| ≤ den D y * f ∨ (|y| ≤ top D ∧ low D*(1+y) ≤ f)) ∧
  (0 ≤ y → (1+y)*(low D-(1-low D)*y) ≤ (1-y)*f) ∧
  (-1/2 ≤ y → y < 0 → low D+(1-low D)*y ≤ f)

structure Norm (D : ℚ) (y f : Fin 7 → ℚ) : Prop where
  hd : 0 < D
  hu : D < 1/8
  sy : (∑ i, y i) = 1
  sf : (∑ i, f i) = 1
  ay : ∀ i, |y i| < 1
  sigma : ∀ i, 0 < y (i-1) + y i ∧ y (i-1) + y i ≤ 1
  tri : ∀ i, 0 ≤ y i + y (i+1) + y (i+2)
  one : ∀ i, Local D (y i) (f i)
  cap : ∀ i, theta D * f i ≤ (y (i-1)+y i)*(y i+y (i+1))
  adj : ∀ i, 0 ≤ y (i-1) → 0 ≤ y i →
    low D * (y (i-1)+y i) ≤ y i * f (i-1) + y (i-1) * f i
  move : ∀ i j, y i < 0 → (j = i+2 ∨ j = i+4 ∨ j = i+6) → -y i ≤ y (j-1)+y j →
    (y (j-1)+y j)*(low D - f i) ≤ -y i * (f (j-1)+f j)

end GapSeven

/-
The outside cut after the excess edge mass has been removed.
We keep the test parameter t until both factors t and 1-t have
cancelled, so the resulting lower bound is polynomial in D and y.
-/

namespace GapSeven.NormAux

lemma abs_scale {S y d : ℚ} (hS : 0 < S) (hy : S*y = 2*d) :
    S*|y| = 2*|d| := by
  have h := congrArg abs hy
  rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos (show (0:ℚ) < 2 by norm_num)] at h
  exact h

private lemma coefficient {D x d : ℚ}
    (hA : 0 < 1/2+D) (hx : (1/2-D)*x = 2*d) :
    (1+2*D)*(1/2-d/(1/2+D)) = (1+2*D-(1-2*D)*x)/2 := by
  have hc : (1/2+D)*(d/(1/2+D)) = d := mul_div_cancel₀ _ hA.ne'
  linarith only [hx, hc]

private lemma basis_cancel {D t : ℚ} (ht : 0 < t) (ht' : 0 < 1-t) :
    basis D t*t*(1-t) = 1/50 + t^2*Z D := by
  unfold basis
  rw [add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ (mul_pos ht ht').ne',
    mul_right_comm _ t (1-t), div_mul_cancel₀ _ ht'.ne']
  ring

private lemma numerator {D x t : ℚ} (hR : 0 < 1-2*D)
    (ht : 0 < t) (ht' : 0 < 1-t)
    (hu : (1+2*D)*t = (1+2*D-(1-2*D)*x)/2) :
    450*(1-2*D)*(2*(1+2*D)*t*(1-t))*(B D-1/9+basis D t) = num D x := by
  calc
    _ = 900*(1-2*D)*(1+2*D)*((B D-1/9)*t*(1-t)+basis D t*t*(1-t)) := by ring
    _ = 2*(P D-50*(1-2*D))*((1+2*D)*t) +
        100*(1-2*D)*((1+2*D)*t)^2 + 18*(1-2*D)*(1+2*D) := by
      rw [basis_cancel ht ht']
      unfold B Z P
      field_simp
      ring
    _ = num D x := by rw [hu, P, num]; ring

/- Whichever side was used for the cut, multiplying by the same
   positive factor recovers the product t(1-t). -/
private lemma coefficient_product {U R y α t : ℚ} (hU : 0 < U)
    (ha : U*α = (U-R*y)/2) (ht : U*t = (U-R*|y|)/2) :
    (U+R*y)*α = 2*U*t*(1-t) := by
  have ht' : U*(1-t) = (U+R*|y|)/2 := by linarith only [ht]
  apply mul_left_cancel₀ hU.ne'
  calc
    _ = (U+R*y)*(U*α) := by ring
    _ = 2*(U*t)*(U*(1-t)) := by
      rw [ha, ht, ht']
      rcases le_or_gt 0 y with h|h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg h]; ring
    _ = _ := by ring

lemma outer {D d y E e f : ℚ} (hd : 0 < D) (hu : D < 1/8)
    (hy : (1/2-D)*y = 2*d) (hay : |y| < 1) (hE : B D < E)
    (he : e = B D*f + (1-y)/6*(E-B D))
    (hcut : (1/2-d/(1/2+D))*(E-1/9+basis D (1/2-|d|/(1/2+D))) < e) :
    num D |y| ≤ den D y * f := by
  let α := 1/2-d/(1/2+D)
  let t := 1/2-|d|/(1/2+D)
  have hA : 0 < 1/2+D := by linarith only [hd]
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hU : 0 < 1+2*D := by linarith only [hd]
  have hR : 0 < 1-2*D := by linarith only [hu]
  have hα : (1+2*D)*α = (1+2*D-(1-2*D)*y)/2 := coefficient hA hy
  have ht : (1+2*D)*t = (1+2*D-(1-2*D)*|y|)/2 :=
    coefficient hA (abs_scale hS hy)
  have ht₀ : 0 < t := pos_of_mul_pos_right
    (by linarith only [ht, hd, mul_lt_mul_of_pos_left hay hR]) hU.le
  have ht₁ : 0 < 1-t := pos_of_mul_pos_right
    (by linarith only [ht, hU, mul_nonneg hR.le (abs_nonneg y)]) hU.le
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hay
  have hm : 0 < 1+2*D+(1-2*D)*y := by
    linarith only [hd, mul_lt_mul_of_pos_left hlo hR]
  have hη : (1-y)/6 ≤ α := by
    apply (mul_le_mul_iff_right₀ hU).mp
    linarith only [hα, mul_lt_mul_of_pos_left hhi hR, mul_lt_mul_of_pos_left hlo hd, hd]
  have hc : α*(B D-1/9+basis D t) ≤ B D*f := by
    change α*(E-1/9+basis D t) < e at hcut
    linarith only [mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hE.le), he, hcut]
  have hB : 450*(1-2*D)*B D = P D := mul_div_cancel₀ _ (by positivity)
  calc
    num D |y| = 450*(1-2*D)*(2*(1+2*D)*t*(1-t))*(B D-1/9+basis D t) :=
      (numerator hR ht₀ ht₁ ht).symm
    _ = 450*(1-2*D)*(1+2*D+(1-2*D)*y)*(α*(B D-1/9+basis D t)) := by
      rw [← coefficient_product hU hα ht]
      ring
    _ ≤ 450*(1-2*D)*(1+2*D+(1-2*D)*y)*(B D*f) :=
      mul_le_mul_of_nonneg_left hc (mul_pos (mul_pos (by norm_num) hR) hm).le
    _ = den D y * f := by rw [den, ← hB]; ring

end GapSeven.NormAux

/-
Deduct the share (1-y)/6 of the excess at each edge. The formulas
below verify the deduction directly for every type of local cut.
-/

namespace GapSeven.NormAux

private lemma share {y : ℚ} (hy : -1/2 ≤ y) : (1-y)/6 ≤ (1+y)/2 := by
  linarith only [hy]

private lemma interior {a b D Q d y : ℚ}
    (hd : D = a+b-1/2) (hq : Q = (b-a)/2) (hb : b < 69/200)
    (h₀ : 0 < D) (hu : D < 1/8) (hy : (1/2-D)*y = 2*d) (hi : |d| ≤ Q) :
    |y| ≤ top D ∧ -1/2 ≤ y := by
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hR : 0 < 50*(1-2*D) := by linarith only [hu]
  have htop : |y| ≤ top D := by
    apply (le_div_iff₀ hR).mpr
    linarith only [abs_scale hS hy, hi, hd, hq, hb]
  have hhalf : top D ≤ 1/2 := by
    apply (div_le_iff₀ hR).mpr
    linarith only [h₀]
  exact ⟨htop, by rw [neg_div]; exact (abs_le.mp (htop.trans hhalf)).1⟩

lemma one {a b D Q y f : ℚ} {s e : Fin 7 → ℚ}
    (hd : D = a+b-1/2) (hq : Q = (b-a)/2) (hb : b < 69/200)
    (h₀ : 0 < D) (hu : D < 1/8) (hB : 0 < B D) (hE : B D < ∑ i, e i)
    (C : LocalCuts s e D Q) (i : Fin 7) (hy : (1/2-D)*y = 2*delta s D i)
    (hay : |y| < 1) (he : e i = B D*f + (1-y)/6*((∑ j, e j)-B D)) :
    Local D y f := by
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hΔ := sub_nonneg.mpr hE.le
  have eq : 2*delta s D i/(1/2-D) = y := by
    rw [div_eq_iff hS.ne', mul_comm y, hy]
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total |delta s D i| Q with hi|ho
    · obtain ⟨htop,hlo⟩ := interior hd hq hb h₀ hu hy hi
      refine Or.inr ⟨htop, ?_⟩
      have cut := C.inner i hi
      rw [eq, he, bal] at cut
      apply (mul_le_mul_iff_right₀ hB).mp
      linarith only [cut, mul_le_mul_of_nonneg_right (share hlo) hΔ]
    · exact Or.inl (outer h₀ hu hy hay hE he (C.outer i ho))
  · intro hp
    have cut := C.propP i (by linarith only [hy, mul_nonneg hS.le hp])
    dsimp only at cut
    rw [eq, he, bal] at cut
    have hh : -1/2 ≤ y := by linarith only [hp]
    have h₁ := sub_nonneg.mpr (abs_lt.mp hay).2.le
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [cut, mul_le_mul_of_nonneg_right (share hh) (mul_nonneg h₁ hΔ)]
  · intro hh hn
    have cut := C.propN i (by linarith only [hy, mul_neg_of_pos_of_neg hS hn])
    dsimp only at cut
    rw [neg_mul, neg_div, eq, he, bal] at cut
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [cut, mul_le_mul_of_nonneg_right (share hh) hΔ]

/-- The adjacent cut pays at most half of the excess. -/
lemma adjacent {r B Δ L u v g f : ℚ}
    (hr : 0 < r) (hB : 0 < B) (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : r*(u+v)*(L*B+Δ/2) <
      r*v*(B*g+(1-u)/6*Δ) + r*u*(B*f+(1-v)/6*Δ)) :
    L*(u+v) ≤ v*g+u*f := by
  have bound : v*((1-u)/6) + u*((1-v)/6) ≤ (u+v)/2 := by
    linarith only [hu, hv, mul_nonneg hu hv]
  apply (mul_le_mul_iff_right₀ (mul_pos hr hB)).mp
  linarith only [h, mul_le_mul_of_nonneg_right bound (mul_nonneg hr.le hΔ)]

/-- In a move the combined share is (u+v-2*y)/6. The feasibility
    condition on the mass moved gives exactly the needed bound. -/
lemma moved {r B Δ L y f u v g k : ℚ}
    (hr : 0 < r) (hB : 0 < B) (hΔ : 0 ≤ Δ) (hmove : -y ≤ u+v)
    (h : r*(u+v)*(L*B+Δ/2) <
      r*(u+v)*(B*f+(1-y)/6*Δ) - r*y*((B*g+(1-u)/6*Δ) + (B*k+(1-v)/6*Δ))) :
    (u+v)*(L-f) ≤ -y*(g+k) := by
  have bound : (u+v)*((1-y)/6) - y*((1-u)/6+(1-v)/6) ≤ (u+v)/2 := by
    linarith only [hmove]
  apply (mul_le_mul_iff_right₀ (mul_pos hr hB)).mp
  linarith only [h, mul_le_mul_of_nonneg_right bound (mul_nonneg hr.le hΔ)]

end GapSeven.NormAux

/-
All seven excess shares are determined by the normalized imbalances y.
Their sum is one since the seven y values sum to one. This construction
applies throughout the range of D, including the endpoints of the
individual local tests.
-/

namespace GapSeven
namespace NormAux

private lemma sum_coordinates {s y : Fin 7 → ℚ} {r : ℚ}
    (hr : 0 < r) (hm : (∑ i, s i) = 2*r)
    (hs : ∀ i, s i = r*(y (i-1)+y i)) : (∑ i, y i) = 1 := by
  have hshift : (∑ i, y (i-1)) = ∑ i, y i := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-1 : Fin 7)) y
  have hh : (∑ i, s i) = r*((∑ i, y (i-1)) + ∑ i, y i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hs i
  rw [hshift] at hh
  apply mul_left_cancel₀ hr.ne'
  linarith only [hh, hm]

private lemma sum_energy {e y f : Fin 7 → ℚ} {B : ℚ} (hB : 0 < B)
    (sy : (∑ i, y i) = 1)
    (he : ∀ i, e i = B*f i+(1-y i)/6*((∑ j, e j)-B)) :
    (∑ i, f i) = 1 := by
  have hη : (∑ i, (1-y i)/6) = 1 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sy]
    norm_num
  have hh : (∑ i, e i) = B*(∑ i, f i) + (∑ i, (1-y i)/6)*((∑ j, e j)-B) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  rw [hη] at hh
  apply mul_left_cancel₀ hB.ne'
  linarith only [hh]

/-- After dropping the four positions that account for the two fibers
    in the anchor bound, the remaining three have nonnegative sum. -/
private lemma three {s y : Fin 7 → ℚ} {r b : ℚ} (hr : 0 < r) (hb : 1/2 ≤ b+r)
    (hs : ∀ i, s i = r*(y (i-1)+y i)) (sy : (∑ i, y i) = 1)
    (hp : ∀ i, b+s i+s (i+2) ≤ 1/2) (i : Fin 7) :
    0 ≤ y i+y (i+1)+y (i+2) := by
  have hs₁ : s (i+4) = r*(y (i+3)+y (i+4)) := by
    rw [hs, add_sub_assoc]
    rfl
  have hs₂ : s (i+4+2) = r*(y (i+5)+y (i+6)) := by
    rw [hs, add_assoc, add_sub_assoc]
    rfl
  rw [← Equiv.sum_comp (Equiv.addLeft i) y, Fin.sum_univ_seven] at sy
  simp only [Equiv.coe_addLeft, add_zero] at sy
  have hh := congrArg (fun t : ℚ => r*t) sy
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [hp (i+4), hs₁, hs₂, hh, hb]

private lemma cap_scale {D : ℚ} (hu : D < 1/8) :
    ((1/2-D)/2)^2 * theta D = B D := by
  have hR : 0 < 1-2*D := by linarith only [hu]
  unfold theta B
  field_simp
  ring

end NormAux

/-- Normalize the actual cycle edges without assuming complete fibers.
    Each edge receives the share (1-y i)/6 of the excess over B D. -/
theorem normalize {a b z D Q : ℚ} {s L R e : Fin 7 → ℚ}
    (h : Data a b z s L R e) (hd : D = a+b-1/2) (hq : Q = (b-a)/2)
    (T : Trials s e D Q) (C : LocalCuts s e D Q) (hp : 0 < P D)
    (hpair : ∀ i, delta s D (i-1)+delta s D i = s i)
    (ha : ∀ i, |delta s D i| < (1/2-D)/2) : ∃ y f, Norm D y f := by
  let r := (1/2-D)/2
  let y (i : Fin 7) := 2*delta s D i/(1/2-D)
  let Δ := (∑ j, e j)-B D
  let f (i : Fin 7) := (e i-(1-y i)/6*Δ)/B D
  have h₀ : 0 < D := by linarith only [hd, h.hlo]
  have hu : D < 1/8 := by linarith only [hd, h.hhi]
  have hS : 0 < 1/2-D := by linarith only [hu]
  have hr : 0 < r := half_pos hS
  have hB : 0 < B D := div_pos hp (by linarith only [hu])
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr T.floor.le
  have hy (i : Fin 7) : (1/2-D)*y i = 2*delta s D i := mul_div_cancel₀ _ hS.ne'
  have hδ (i : Fin 7) : delta s D i = r*y i := by
    dsimp only [r]
    linarith only [hy i]
  have ay (i : Fin 7) : |y i| < 1 := by
    have hh := ha i
    rw [hδ i, abs_mul, abs_of_pos hr] at hh
    apply (mul_lt_mul_iff_right₀ hr).mp
    rw [mul_one]
    exact hh
  have hs (i : Fin 7) : s i = r*(y (i-1)+y i) := by
    rw [← hpair i, hδ, hδ, mul_add]
  have hm : (∑ i, s i) = 2*r := by
    dsimp only [r]
    linarith only [hd, h.mass]
  have sy := NormAux.sum_coordinates hr hm hs
  have he (i : Fin 7) : e i = B D*f i+(1-y i)/6*Δ := by
    dsimp only [f]
    rw [mul_div_cancel₀ _ hB.ne', sub_add_cancel]
  have sf := NormAux.sum_energy hB sy he
  have hb : 1/2 ≤ b+r := by
    dsimp only [r]
    linarith only [hd, h.hab]
  refine ⟨y, f, h₀, hu, sy, sf, ay, ?_, NormAux.three hr hb hs sy h.pair, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · exact pos_of_mul_pos_right (by rw [← hs]; exact h.pos i) hr.le
    · apply (mul_le_mul_iff_right₀ hr).mp
      rw [← hs, mul_one]
      linarith only [hb, h.pair i, h.pos (i+2)]
  · intro i
    exact NormAux.one hd hq h.hb h₀ hu hB T.floor C i (hy i) (ay i) (he i)
  · intro i
    have hη := div_nonneg (sub_nonneg.mpr (abs_lt.mp (ay i)).2.le) (by norm_num : (0:ℚ) ≤ 6)
    have hle : B D*f i ≤ e i := by
      rw [he i]
      exact le_add_of_nonneg_right (mul_nonneg hη hΔ)
    have hscale : r^2 * theta D = B D := NormAux.cap_scale hu
    apply (mul_le_mul_iff_right₀ (pow_pos hr 2)).mp
    rw [← mul_assoc, hscale]
    refine (hle.trans (h.cap i)).trans_eq ?_
    rw [hs i, hs (i+1), add_sub_cancel_right]
    ring
  · intro i hu' hv
    have cut := C.adj i (by rw [hδ]; exact mul_nonneg hr.le hu')
      (by rw [hδ]; exact mul_nonneg hr.le hv)
    rw [hs, hδ, hδ, he (i-1), he i, bal] at cut
    exact NormAux.adjacent hr hB hΔ hu' hv cut
  · intro i j hn hj hmove
    have cut := C.move i j (by rw [hδ]; exact mul_neg_of_pos_of_neg hr hn) hj
      (by rw [hδ, hs, ← mul_neg]; exact mul_le_mul_of_nonneg_left hmove hr.le)
    rw [hs, hδ, he i, he (j-1), he j, bal] at cut
    exact NormAux.moved hr hB hΔ hmove cut

end GapSeven

namespace GapSeven

def un (n : ℤ) : ℚ := (n : ℚ) / 1000000

/-- The request is (a+b*x)*f >= c+d*x+e*x^2. -/
structure Request where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Request.ok (r : Request) (x f : ℚ) : Prop :=
  (r.c : ℚ)+r.d*x+r.e*x^2 ≤ ((r.a : ℚ)+r.b*x)*f

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.val (p : Cubic) (x : ℚ) := (p.a : ℚ) + p.b*x + p.c*x^2 + p.d*x^3

def Cubic.check (p : Cubic) (a b : ℤ) : Bool :=
  let u : ℤ := 1000000
  decide (0 ≤ p.a*u^3 + p.b*a*u^2 + p.c*a*a*u + p.d*a*a*a) &&
  decide (0 ≤ 3*p.a*u^3 + p.b*(2*a+b)*u^2 + p.c*(a*a+2*a*b)*u + 3*p.d*a*a*b) &&
  decide (0 ≤ 3*p.a*u^3 + p.b*(a+2*b)*u^2 + p.c*(2*a*b+b*b)*u + 3*p.d*a*b*b) &&
  decide (0 ≤ p.a*u^3 + p.b*b*u^2 + p.c*b*b*u + p.d*b*b*b)

end GapSeven

namespace GapSeven

structure Band where
  lo : ℤ
  hi : ℤ
  l : ℤ
  t : ℤ

def valueP (d : ℤ) := 200*d^2 - 82000000*d + 9000000000000

def Band.check (p : Band) : Bool :=
  let d := min p.lo 90000
  decide (0 ≤ p.lo) && decide (p.hi ≤ 125000) && decide (0 < p.t) &&
  decide (p.l * (72*valueP d) ≤ 1000000*(3104*d^2 - 656000000*d + 119000000000000)) &&
  decide (p.t * (225*(1000000-2*p.hi)^3) ≤ 8000000000000*valueP p.hi)

structure Within (p : Band) (D : ℚ) : Prop where
  hd : 0 < D
  hu : D < 1/8
  left : un p.lo ≤ D
  right : D ≤ un p.hi
  ll : un p.l ≤ low D
  tt : un p.t ≤ theta D
  tp : 0 < un p.t

lemma un_le {a b : ℤ} (h : a ≤ b) : un a ≤ un b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private def thetaPoly (x : ℚ) := 8/225 * (50*x-59*x^2+18*x^3)

private lemma theta_eq {d : ℚ} (hd : d ≤ 1/8) :
    theta d = thetaPoly (1/(1-2*d)) := by
  have hr : 0 < 1-2*d := by linarith
  unfold theta thetaPoly P
  field_simp
  ring

private lemma theta_mono {d D : ℚ} (h : 0 ≤ d) (h' : d ≤ D) (hu : D ≤ 1/8) :
    theta D ≤ theta d := by
  rw [theta_eq hu, theta_eq (h'.trans hu)]
  have ri : ∀ z : ℚ, 0 ≤ z → z ≤ 1/8 → 1 ≤ 1/(1-2*z) ∧ 1/(1-2*z) ≤ 4/3 := by
    intro z _ _
    have hz : 0 < 1-2*z := by linarith
    rw [le_div_iff₀ hz, div_le_iff₀ hz]
    constructor <;> linarith
  have decreasing : ∀ x y : ℚ, (1 ≤ x ∧ x ≤ 4/3) → (1 ≤ y ∧ y ≤ 4/3) → x ≤ y →
      thetaPoly y ≤ thetaPoly x := by
    intro x y hx hy hxy
    have hh : 50-59*(x+y)+18*(x^2+x*y+y^2) ≤ 0 := by
      nlinarith only [hx.1,hx.2,hy.1,hy.2,sq_nonneg (x-y),
        mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
        mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)]
    unfold thetaPoly
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hh]
  exact decreasing _ _ (ri d h (h'.trans hu)) (ri D (h.trans h') hu)
    (one_div_le_one_div_of_le (by linarith) (by linarith))

theorem within {p : Band} {D : ℚ} (hd : 0 < D) (hu : D < 1/8)
    (hl : un p.lo ≤ D) (hh : D ≤ un p.hi) (hc : p.check = true) : Within p D := by
  simp only [Band.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ho, he⟩, ht⟩, ha⟩, hb⟩ := hc
  have h₁ : un p.hi ≤ 1/8 := (un_le he).trans (by norm_num [un])
  refine ⟨hd,hu,hl,hh,?_,?_,?_⟩
  · let d := min p.lo 90000
    have hz : un d ≤ min D (9/100) :=
      le_min ((un_le (min_le_left _ _)).trans hl)
        ((un_le (min_le_right _ _)).trans (by norm_num [un]))
    have hq : 0 ≤ un d := by
      refine le_trans (by norm_num [un] : (0 : ℚ) ≤ un 0) (un_le ?_)
      exact le_min ho (by decide)
    have hm : min D (9/100) ≤ 1/8 := (min_le_left _ _).trans hu.le
    apply le_trans _ (lam_mono hq hz hm)
    unfold lam
    apply (le_div_iff₀ (mul_pos (by norm_num) (P_pos hq (hz.trans hm)))).mpr
    have hp : (p.l : ℚ)*(72*(200*(d : ℚ)^2 - 82000000*d + 9000000000000)) ≤
        1000000*(3104*(d : ℚ)^2 - 656000000*d + 119000000000000) := by
      unfold valueP at ha
      exact_mod_cast ha
    unfold un P
    linarith only [hp]
  · apply le_trans _ (theta_mono hd.le hh h₁)
    unfold theta
    have : 0 < 1-2*un p.hi := by linarith
    apply (le_div_iff₀ (by positivity)).mpr
    have hp : (p.t : ℚ) * (225*(1000000-2*(p.hi : ℚ))^3) ≤
        8000000000000*(200*(p.hi : ℚ)^2-82000000*p.hi+9000000000000) := by
      unfold valueP at hb
      exact_mod_cast hb
    unfold un P
    linarith only [hp]
  · unfold un
    positivity

end GapSeven

namespace GapSeven

/- The four rows of the cubic Bernstein transformation on [un L,un H]
   are endpoint L, middle L H, middle H L, endpoint H. All are scaled
   by 10^18. Middle rows have the additional binomial factor 3. -/
def endpointRow (L : ℤ) : Cubic :=
  let u : ℤ := 1000000
  ⟨u^3, L*u^2, L*L*u, L*L*L⟩

def middleRow (L H : ℤ) : Cubic :=
  let u : ℤ := 1000000
  ⟨3*u^3, (2*L+H)*u^2, (L*L+2*L*H)*u, 3*L*L*H⟩

/-- A row of coefficients for the quadratic numerator and linear denominator in x. -/
structure OuterRow where
  A : ℤ
  B : ℤ
  C : ℤ
  F : ℤ
  G : ℤ

def Cubic.outerRow (p : Cubic) (s : ℤ) : OuterRow :=
  ⟨2*p.a-14*p.b+64*p.c+200*p.d,
   -9*p.a+36*p.c,
   25*p.a-150*p.b+300*p.c-200*p.d,
   9*p.a-64*p.b+36*p.c+400*p.d,
   s*(9*p.a-100*p.b+364*p.c-400*p.d)⟩

def OuterRow.poly (v : OuterRow) (r : Request) : Cubic :=
  ⟨r.a*v.A-r.c*v.F,
   r.a*v.B+r.b*v.A-r.c*v.G-r.d*v.F,
   r.a*v.C+r.b*v.B-r.d*v.G-r.e*v.F,
   r.b*v.C-r.e*v.G⟩

/-- Check all sixteen Bernstein coefficients using only integer arithmetic. -/
def outerCheck (L H s : ℤ) (r : Request) (a b : ℤ) : Bool :=
  (((endpointRow L).outerRow s).poly r).check a b &&
  (((middleRow L H).outerRow s).poly r).check a b &&
  (((middleRow H L).outerRow s).poly r).check a b &&
  (((endpointRow H).outerRow s).poly r).check a b

private def rowValue (p : Cubic) (A B C E : ℚ) : ℚ :=
  p.a*A + p.b*B + p.c*C + p.d*E

private lemma segment {a b x : ℚ} (hx : a ≤ x) (hy : x ≤ b) :
    ∃ u v : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ u*a+v*b = x := by
  rcases (hx.trans hy).eq_or_lt with h | h
  · exact ⟨1, 0, zero_le_one, le_rfl, by ring, by linarith only [hx, hy, h]⟩
  have hab : 0 < b-a := sub_pos.mpr h
  refine ⟨(b-x)/(b-a), (x-a)/(b-a), div_nonneg (sub_nonneg.mpr hy) hab.le,
    div_nonneg (sub_nonneg.mpr hx) hab.le, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

set_option maxHeartbeats 1000000 in
private lemma bernstein {a b : ℤ} {x : ℚ} (hx : un a ≤ x) (hy : x ≤ un b)
    {A B C E : ℚ}
    (h₀ : 0 ≤ rowValue (endpointRow a) A B C E)
    (h₁ : 0 ≤ rowValue (middleRow a b) A B C E)
    (h₂ : 0 ≤ rowValue (middleRow b a) A B C E)
    (h₃ : 0 ≤ rowValue (endpointRow b) A B C E) :
    0 ≤ A+B*x+C*x^2+E*x^3 := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := segment hx hy
  apply (mul_nonneg_iff_of_pos_left (show (0 : ℚ) < 1000000^3 by norm_num)).mp
  calc
    0 ≤ rowValue (endpointRow a) A B C E*u^3 +
        rowValue (middleRow a b) A B C E*u^2*v +
        rowValue (middleRow b a) A B C E*u*v^2 +
        rowValue (endpointRow b) A B C E*v^3 := by positivity
    _ = 1000000^3 *
        (A*(u+v)^3 + B*(u*un a+v*un b)*(u+v)^2 + C*(u*un a+v*un b)^2*(u+v) +
          E*(u*un a+v*un b)^3) := by
      unfold rowValue endpointRow middleRow un
      push_cast
      ring
    _ = _ := by rw [huv, he]; ring

private lemma castNonneg {z : ℤ} (h : 0 ≤ z) : (0 : ℚ) ≤ z := by exact_mod_cast h

lemma cubic_sound {p : Cubic} {a b : ℤ} {x : ℚ} (hx : un a ≤ x) (hy : x ≤ un b)
    (hc : p.check a b = true) : 0 ≤ p.val x := by
  simp only [Cubic.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ := hc
  apply bernstein hx hy
  · refine (castNonneg h₀).trans_eq ?_
    unfold rowValue endpointRow
    push_cast
    ring
  · refine (castNonneg h₁).trans_eq ?_
    unfold rowValue middleRow
    push_cast
    ring
  · refine (castNonneg h₂).trans_eq ?_
    unfold rowValue middleRow
    push_cast
    ring
  · refine (castNonneg h₃).trans_eq ?_
    unfold rowValue endpointRow
    push_cast
    ring

/- Coefficients in D of k*num D x - m*den D (s*x). -/
private def coeffA (s k m x : ℚ) : ℚ := k*(2-9*x+25*x^2) - m*(9+9*s*x)
private def coeffB (s k m x : ℚ) : ℚ := k*(-14-150*x^2) - m*(-64-100*s*x)
private def coeffC (s k m x : ℚ) : ℚ := k*(64+36*x+300*x^2) - m*(36+364*s*x)
private def coeffE (s k m x : ℚ) : ℚ := k*(200-200*x^2) - m*(400-400*s*x)

private lemma valuePoly (v : OuterRow) (r : Request) (x : ℚ) :
    (v.poly r).val x = ((r.a : ℚ)+r.b*x)*((v.A : ℚ)+v.B*x+v.C*x^2) -
      ((r.c : ℚ)+r.d*x+r.e*x^2)*((v.F : ℚ)+v.G*x) := by
  unfold Cubic.val OuterRow.poly
  push_cast
  ring

private lemma rowIdentity (p : Cubic) (s : ℤ) (k m x : ℚ) :
    k*(((p.outerRow s).A : ℚ)+(p.outerRow s).B*x+(p.outerRow s).C*x^2) -
      m*(((p.outerRow s).F : ℚ)+(p.outerRow s).G*x) =
    rowValue p (coeffA s k m x) (coeffB s k m x) (coeffC s k m x) (coeffE s k m x) := by
  unfold rowValue Cubic.outerRow coeffA coeffB coeffC coeffE
  push_cast
  ring

private lemma coeffIdentity (D s k m x : ℚ) :
    coeffA s k m x + coeffB s k m x*D + coeffC s k m x*D^2 + coeffE s k m x*D^3 =
      k*num D x - m*den D (s*x) := by
  unfold coeffA coeffB coeffC coeffE num den P
  ring

theorem outer_sound {L H s a b : ℤ} {r : Request} {D x : ℚ}
    (hd : un L ≤ D) (he : D ≤ un H) (hx : un a ≤ x) (hy : x ≤ un b)
    (hc : outerCheck L H s r a b = true) :
    ((r.c : ℚ)+r.d*x+r.e*x^2) * den D (s*x) ≤ ((r.a : ℚ)+r.b*x)*num D x := by
  simp only [outerCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩ := hc
  have hA := cubic_sound hx hy h₀
  have hB := cubic_sound hx hy h₁
  have hC := cubic_sound hx hy h₂
  have hE := cubic_sound hx hy h₃
  rw [valuePoly, rowIdentity] at hA hB hC hE
  have hbound := bernstein hd he hA hB hC hE
  rw [coeffIdentity] at hbound
  exact sub_nonneg.mp hbound

end GapSeven

namespace GapSeven

def Request.inner (r : Request) (s m : ℤ) : Cubic :=
  ⟨r.a*m-1000000*r.c,(r.a*s+r.b)*m-1000000*r.d,r.b*s*m-1000000*r.e,0⟩

def Request.negative (r : Request) (m : ℤ) : Cubic :=
  ⟨r.a*m-1000000*r.c,r.a*(m-1000000)+r.b*m-1000000*r.d,
   r.b*(m-1000000)-1000000*r.e,0⟩

def Request.positive (r : Request) (m : ℤ) : Cubic :=
  ⟨r.a*m-1000000*r.c,r.a*(2*m-1000000)+r.b*m-1000000*(r.d-r.c),
   r.a*(m-1000000)+r.b*(2*m-1000000)-1000000*(r.e-r.d),
   r.b*(m-1000000)+1000000*r.e⟩

lemma positive_sound {p : Band} {D x f : ℚ} {r : Request} (W : Within p D)
    (hx : 0 ≤ x) (hy : x < 1) (h : Local D x f)
    (hk : 0 ≤ (r.a : ℚ)+r.b*x) (hc : 0 ≤ (r.positive p.l).val x) :
    r.ok x f := by
  have h₁ : (1+x)*(un p.l-(1-un p.l)*x) ≤ (1-x)*f := by
    apply le_trans _ (h.2.1 hx)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith only [W.ll, mul_le_mul_of_nonneg_right W.ll hx]
  have hh := mul_le_mul_of_nonneg_left h₁ hk
  unfold un at hh
  unfold Cubic.val Request.positive at hc
  push_cast at hc
  unfold Request.ok
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hy)
  linarith only [hh,hc]

lemma negative_sound {p : Band} {D x f : ℚ} {r : Request} (W : Within p D)
    (hx : 0 ≤ x) (hy : x ≤ 1/2) (h : Local D (-x) f)
    (hk : 0 ≤ (r.a : ℚ)+r.b*x) (hc : 0 ≤ (r.negative p.l).val x) :
    r.ok x f := by
  have h₁ : un p.l-(1-un p.l)*x ≤ f := by
    rcases hx.eq_or_lt with hq | hq
    · subst x
      rw [neg_zero] at h
      linarith only [h.2.1 (le_refl _), W.ll]
    · linarith only [h.2.2 (by linarith) (by linarith), W.ll, mul_le_mul_of_nonneg_right W.ll hx]
  have hh := mul_le_mul_of_nonneg_left h₁ hk
  unfold un at hh
  unfold Cubic.val Request.negative at hc
  push_cast at hc
  unfold Request.ok
  linarith only [hh,hc]

private lemma inner_sound {s : ℤ} {p : Band} {D x f : ℚ} {r : Request} (W : Within p D)
    (hy : -1 < (s : ℚ)*x) (h : low D*(1+s*x) ≤ f)
    (hk : 0 ≤ (r.a : ℚ)+r.b*x) (hc : 0 ≤ (r.inner s p.l).val x) :
    r.ok x f := by
  have h₁ := (mul_le_mul_of_nonneg_right W.ll (show 0 ≤ 1+(s : ℚ)*x by linarith)).trans h
  have hh := mul_le_mul_of_nonneg_left h₁ hk
  unfold un at hh
  unfold Cubic.val Request.inner at hc
  push_cast at hc
  unfold Request.ok
  linarith only [hh,hc]

def sector (p : Band) (s : ℤ) (r : Request) (a b : ℤ) :=
  outerCheck p.lo p.hi s r a b &&
  (decide ((19*1000000-100*p.lo)*1000000 < 50*(1000000-2*p.lo)*a) ||
    (r.inner s p.l).check a b)

theorem sector_sound {p : Band} {D x f : ℚ} {r : Request} {s a b : ℤ}
    (W : Within p D) (hx : un a ≤ x) (hy : x ≤ un b)
    (h : Local D (s*x) f) (hu : (|(s : ℚ)*x|) = x) (hw : x < 1)
    (hk : 0 ≤ (r.a : ℚ)+r.b*x) (hc : sector p s r a b = true) :
    r.ok x f := by
  rw [sector, Bool.and_eq_true, Bool.or_eq_true] at hc
  have h₀ := (abs_lt.mp (hu.trans_lt hw)).1
  rcases h.1 with ho|hi
  · rw [hu] at ho
    have hden : 0 < den D (s*x) := by
      unfold den
      refine mul_pos (P_pos W.hd.le W.hu.le) ?_
      linarith only [W.hd,mul_lt_mul_of_pos_left h₀ (show 0 < 1-2*D by linarith [W.hu])]
    have hr := outer_sound W.left W.right hx hy hc.1
    unfold Request.ok
    apply le_of_mul_le_mul_right _ hden
    linarith only [hr, mul_le_mul_of_nonneg_left ho hk]
  · apply inner_sound W h₀ hi.2 hk
    rcases hc.2 with hc | hc
    · rw [decide_eq_true_eq] at hc
      have hl : (19*1000000-100*(p.lo : ℚ))*1000000 < 50*(1000000-2*(p.lo : ℚ))*a := by
        exact_mod_cast hc
      have h₁ : top (un p.lo) < un a := by
        unfold top
        apply (div_lt_iff₀ (by linarith [W.left,W.hu])).mpr
        unfold un
        linarith only [hl]
      have h₂ : top D ≤ top (un p.lo) := by
        unfold top
        apply (div_le_div_iff₀ (by linarith [W.hu]) (by linarith [W.left,W.hu])).mpr
        linarith only [W.left]
      exact False.elim ((not_lt.mpr (hi.1.trans h₂)) ((h₁.trans_le hx).trans_eq hu.symm))
    · exact cubic_sound hx hy hc

end GapSeven

namespace GapSeven

/-- Signed breakpoints in millionths. A negative right endpoint selects
the proportional cut. A nonnegative one selects the two side cuts. -/
def cover (p : Band) (s : ℤ) (r : Request) (a b : ℤ) : List ℤ → Bool
  | [] => false
  | v :: t =>
    let k := if v < 0 then -v else v
    (if v < 0 then
      if s = 1 then (r.positive p.l).check a k
      else decide (k ≤ 500000) && (r.negative p.l).check a k
    else sector p s r a k) && (decide (b ≤ k) || cover p s r k b t)

theorem cover_sound {p : Band} {D x f : ℚ} {r : Request} {s a b : ℤ} {t : List ℤ}
    (W : Within p D) (hs : s = 1 ∨ s = -1)
    (hx : 0 ≤ x) (hy : x < 1) (h : Local D (s*x) f)
    (hk : 0 ≤ (r.a : ℚ)+r.b*x)
    (ha : un a ≤ x) (hb : x ≤ un b) (hc : cover p s r a b t = true) :
    r.ok x f := by
  induction t generalizing a with
  | nil => simp [cover] at hc
  | cons v t ih =>
    rw [cover] at hc
    let k := if v < 0 then -v else v
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc
    rcases le_or_gt x (un k) with hz|hz
    · by_cases hv : v < 0
      · rw [if_pos hv] at h₁
        rcases hs with hq | hq
        · rw [if_pos hq] at h₁
          rw [hq,Int.cast_one,one_mul] at h
          exact positive_sound W hx hy h hk (cubic_sound ha hz h₁)
        · rw [if_neg (by omega : s ≠ 1), Bool.and_eq_true, decide_eq_true_eq] at h₁
          rw [hq,Int.cast_neg,Int.cast_one,neg_one_mul] at h
          have hh : x ≤ 1/2 := hz.trans ((un_le h₁.1).trans (by norm_num [un]))
          exact negative_sound W hx hh h hk (cubic_sound ha hz h₁.2)
      · rw [if_neg hv] at h₁
        apply sector_sound W ha hz h _ hy hk h₁
        rcases hs with hq | hq <;> simp [hq,abs_of_nonneg hx]
    · rw [Bool.or_eq_true, decide_eq_true_eq] at h₂
      rcases h₂ with hh | hh
      · exact False.elim ((not_le.mpr hz) (hb.trans (un_le hh)))
      · exact ih hz.le hh

end GapSeven

namespace GapSeven

/-- The difference of the two sides is affine in t. Its slope determines
which endpoint of the intersection of [A,B] and [x,2x] needs to be tested. -/
private lemma line_at {l b s A B x h t : ℚ}
    (hx : 0 ≤ x) (ht : x ≤ t) (hu : t ≤ 2*x) (ha : A ≤ t) (hb : t ≤ B)
    (hp : (A ≤ x → x ≤ B → b+s*x ≤ l+h) ∧
      (A ≤ 2*x → 2*x ≤ B → b+s*(2*x) ≤ 2*l) ∧
      (x ≤ A → A ≤ 2*x → x*(b+s*A) ≤ A*l+(2*x-A)*h) ∧
      (x ≤ B → B ≤ 2*x → x*(b+s*B) ≤ B*l+(2*x-B)*h)) :
    x*(b+s*t) ≤ t*l+(2*x-t)*h := by
  rcases le_total (x*s) (l-h) with hs | hs
  · rcases le_total A x with hA | hA
    · have p := mul_le_mul_of_nonneg_left (hp.1 hA (ht.trans hb)) hx
      linarith only [p, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht)]
    · have p := hp.2.2.1 hA (ha.trans hu)
      linarith only [p, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ha)]
  · rcases le_total (2*x) B with hB | hB
    · have p := mul_le_mul_of_nonneg_left (hp.2.1 (ha.trans hu) hB) hx
      linarith only [p, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu)]
    · have p := hp.2.2.2 (ht.trans hb) hB
      linarith only [p, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hb)]

/-- Apply the endpoint estimate at the larger coordinate, then use adjacency.
The positive sum ensures that the chosen coordinate is strictly positive. -/
lemma pair_line {l b s A B y v f g : ℚ} (hy : 0 ≤ y) (hv : 0 ≤ v)
    (hs : 0 < y+v) (ha : A ≤ y+v) (hb : y+v ≤ B)
    (had : l*(y+v) ≤ y*g+v*f)
    (hp : ∀ x h : ℚ, (x = y ∧ h = f ∨ x = v ∧ h = g) →
      ((A ≤ x → x ≤ B → b+s*x ≤ l+h) ∧
       (A ≤ 2*x → 2*x ≤ B → b+s*(2*x) ≤ 2*l) ∧
       (x ≤ A → A ≤ 2*x → x*(b+s*A) ≤ A*l+(2*x-A)*h) ∧
       (x ≤ B → B ≤ 2*x → x*(b+s*B) ≤ B*l+(2*x-B)*h))) :
    b+s*(y+v) ≤ f+g := by
  rcases le_total v y with h | h
  · have p := line_at hy (le_add_of_nonneg_right hv) (by linarith only [h])
      ha hb (hp y f (.inl ⟨rfl, rfl⟩))
    apply (mul_le_mul_iff_right₀ (show 0 < y by linarith only [hs, h])).mp
    linarith only [p, had]
  · have p := line_at hv (le_add_of_nonneg_left hy) (by linarith only [h])
      ha hb (hp v g (.inr ⟨rfl, rfl⟩))
    apply (mul_le_mul_iff_right₀ (show 0 < v by linarith only [hs, h])).mp
    linarith only [p, had]

end GapSeven

namespace GapSeven

def pat0 (y : Fin 7 → ℚ) : Prop :=
  0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5 ∧ 0 ≤ y 6

def pat1 (y : Fin 7 → ℚ) : Prop :=
  y 0 < 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5 ∧ 0 ≤ y 6

def pat2 (y : Fin 7 → ℚ) : Prop :=
  y 0 < 0 ∧ 0 ≤ y 1 ∧ y 2 < 0 ∧ 0 ≤ y 3 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5 ∧ 0 ≤ y 6

def pat3 (y : Fin 7 → ℚ) : Prop :=
  y 0 < 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 3 < 0 ∧ 0 ≤ y 4 ∧ 0 ≤ y 5 ∧ 0 ≤ y 6

def pat4 (y : Fin 7 → ℚ) : Prop :=
  y 0 < 0 ∧ 0 ≤ y 1 ∧ y 2 < 0 ∧ 0 ≤ y 3 ∧ y 4 < 0 ∧ 0 ≤ y 5 ∧ 0 ≤ y 6

def rot (k : Fin 7) (y : Fin 7 → ℚ) (i : Fin 7) := y (i+k)

variable {D : ℚ} {y f : Fin 7 → ℚ}

lemma Norm.rotate (N : Norm D y f) (k : Fin 7) : Norm D (rot k y) (rot k f) := by
  have prev (i : Fin 7) : i-1+k = i+k-1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm]
  have next (i j : Fin 7) : i+j+k = i+k+j := add_right_comm _ _ _
  refine ⟨N.hd, N.hu, (Equiv.sum_comp (Equiv.addRight k) y).trans N.sy,
    (Equiv.sum_comp (Equiv.addRight k) f).trans N.sf, fun i => N.ay (i+k),
    ?_, ?_, fun i => N.one (i+k), ?_, ?_, ?_⟩
  · intro i
    simpa only [rot, prev] using N.sigma (i+k)
  · intro i
    simpa only [rot, next i 1, next i 2] using N.tri (i+k)
  · intro i
    simpa only [rot, prev, next i 1] using N.cap (i+k)
  · intro i
    simpa only [rot, prev] using N.adj (i+k)
  · intro i j hi hj
    have h : j+k = i+k+2 ∨ j+k = i+k+4 ∨ j+k = i+k+6 := by
      rcases hj with rfl | rfl | rfl
      · exact Or.inl (next i 2)
      · exact Or.inr (Or.inl (next i 4))
      · exact Or.inr (Or.inr (next i 6))
    simpa only [rot, prev] using N.move (i+k) (j+k) hi h

private def shiftPattern (y : Fin 7 → ℚ) : Prop :=
  pat0 y ∨ pat1 y ∨ pat2 y ∨ pat3 y ∨ pat4 y

/-- Once position zero is negative, only positions two through five are undecided.
Two consecutive negatives are excluded by the positive adjacent sums. -/
private lemma anchored (N : Norm D y f) (h0 : y 0 < 0) :
    ∃ k : Fin 7, shiftPattern (rot k y) := by
  have next (i : Fin 7) (hi : y i < 0) : 0 ≤ y (i+1) := by
    have hp := (N.sigma (i+1)).1
    rw [add_sub_cancel_right] at hp
    linarith only [hp, hi]
  have h1 : 0 ≤ y 1 := next 0 h0
  have h6 : 0 ≤ y 6 := by
    have hp : 0 < y 6+y 0 := (N.sigma 0).1
    linarith only [hp, h0]
  rcases lt_or_ge (y 2) 0 with h2 | h2
  · have h3 : 0 ≤ y 3 := next 2 h2
    rcases lt_or_ge (y 4) 0 with h4 | h4
    · exact ⟨0, .inr (.inr (.inr (.inr ⟨h0, h1, h2, h3, h4, next 4 h4, h6⟩)))⟩
    rcases lt_or_ge (y 5) 0 with h5 | h5
    · exact ⟨5, .inr (.inr (.inr (.inr ⟨h5, h6, h0, h1, h2, h3, h4⟩)))⟩
    · exact ⟨0, .inr (.inr (.inl ⟨h0, h1, h2, h3, h4, h5, h6⟩))⟩
  rcases lt_or_ge (y 3) 0 with h3 | h3
  · have h4 : 0 ≤ y 4 := next 3 h3
    rcases lt_or_ge (y 5) 0 with h5 | h5
    · exact ⟨3, .inr (.inr (.inr (.inr ⟨h3, h4, h5, h6, h0, h1, h2⟩)))⟩
    · exact ⟨0, .inr (.inr (.inr (.inl ⟨h0, h1, h2, h3, h4, h5, h6⟩)))⟩
  rcases lt_or_ge (y 4) 0 with h4 | h4
  · exact ⟨4, .inr (.inr (.inr (.inl ⟨h4, next 4 h4, h6, h0, h1, h2, h3⟩)))⟩
  rcases lt_or_ge (y 5) 0 with h5 | h5
  · exact ⟨5, .inr (.inr (.inl ⟨h5, h6, h0, h1, h2, h3, h4⟩))⟩
  · exact ⟨0, .inr (.inl ⟨h0, h1, h2, h3, h4, h5, h6⟩)⟩

lemma classify_shift (N : Norm D y f) :
    ∃ k : Fin 7, pat0 (rot k y) ∨ pat1 (rot k y) ∨ pat2 (rot k y) ∨
      pat3 (rot k y) ∨ pat4 (rot k y) := by
  by_cases h : ∃ i, y i < 0
  · obtain ⟨i, hi⟩ := h
    have h0 : rot i y 0 < 0 := by simpa only [rot, zero_add] using hi
    obtain ⟨j, hj⟩ := anchored (N.rotate i) h0
    have comp : rot j (rot i y) = rot (j+i) y := by
      funext k
      unfold rot
      rw [add_assoc]
    rw [comp] at hj
    exact ⟨j+i, hj⟩
  · have hn (i : Fin 7) : 0 ≤ y i := le_of_not_gt fun hi => h ⟨i, hi⟩
    exact ⟨0, .inl ⟨hn 0, hn 1, hn 2, hn 3, hn 4, hn 5, hn 6⟩⟩

lemma classify (N : Norm D y f) :
    ∃ Y F : Fin 7 → ℚ, Norm D Y F ∧ (pat0 Y ∨ pat1 Y ∨ pat2 Y ∨ pat3 Y ∨ pat4 Y) := by
  obtain ⟨k, hk⟩ := classify_shift N
  exact ⟨rot k y, rot k f, N.rotate k, hk⟩

end GapSeven

namespace GapSeven

structure Line where
  c : ℤ
  m : ℤ
  xs : List ℤ

def Line.val (l : Line) (x : ℚ) := un l.c + un l.m*x

def Line.check (l : Line) (p : Band) (s : ℤ) :=
  cover p s ⟨1000000,0,l.c,l.m,0⟩ 0 1000000 l.xs

def Line.cap (l : Line) (p : Band) :=
  cover p (-1) ⟨4000000*p.t,0,l.c^2,2*l.c*l.m,l.m^2⟩ 0 1000000 l.xs

structure PairLine where
  c : ℤ
  m : ℤ
  xs : List ℤ
  left : List ℤ
  right : List ℤ

def PairLine.val (l : PairLine) (x : ℚ) := un l.c + un l.m*x

def PairLine.endReq (l : PairLine) (p : Band) (h : ℤ) : Request :=
  ⟨-h*1000000,2000000000000,-h*p.l,l.c*1000000+l.m*h,0⟩

def PairLine.check (l : PairLine) (p : Band) (a b : ℤ) :=
  decide (l.c*1000000+l.m*a ≤ 2000000*p.l) &&
  decide (l.c*1000000+l.m*b ≤ 2000000*p.l) &&
  cover p 1 ⟨1000000,0,l.c-p.l,l.m,0⟩ a b l.xs &&
  cover p 1 (l.endReq p a) (a/2) a l.left &&
  cover p 1 (l.endReq p b) (b/2) b l.right

end GapSeven

namespace GapSeven

variable {p : Band} {D : ℚ} {l : PairLine} {a b : ℤ}

/-- When the pair mass is twice the larger coordinate, it suffices to
compare the line with the constant bound at both ends of the band. -/
private lemma pair_double {t : ℚ}
    (ha : l.c*1000000+l.m*a ≤ 2000000*p.l)
    (hb : l.c*1000000+l.m*b ≤ 2000000*p.l)
    (ht : un a ≤ t) (hu : t ≤ un b) :
    l.val t ≤ 2*un p.l := by
  have end_val (k : ℤ) (hk : l.c*1000000+l.m*k ≤ 2000000*p.l) :
      l.val (un k) ≤ 2*un p.l := by
    have hp : (l.c : ℚ)*1000000+l.m*k ≤ 2000000*(p.l : ℚ) := by exact_mod_cast hk
    unfold PairLine.val un
    linarith only [hp]
  rcases le_total 0 (un l.m) with hm | hm
  · refine le_trans ?_ (end_val b hb)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hu hm) _
  · refine le_trans ?_ (end_val a ha)
    exact add_le_add_right (mul_le_mul_of_nonpos_left ht hm) _

private lemma pair_single {x f : ℚ} (W : Within p D)
    (hx : 0 ≤ x) (hu : x < 1) (hf : Local D x f)
    (hc : cover p 1 ⟨1000000,0,l.c-p.l,l.m,0⟩ a b l.xs = true)
    (ha : un a ≤ x) (hb : x ≤ un b) : l.val x ≤ un p.l + f := by
  have ht : Local D ((1 : ℤ)*x) f := by simpa using hf
  have h := cover_sound (r := ⟨1000000,0,l.c-p.l,l.m,0⟩) W (.inl rfl) hx hu ht
    (by norm_num) ha hb hc
  simp only [Request.ok] at h
  push_cast at h
  unfold PairLine.val un
  linarith only [h]

/-- At a fixed endpoint the coefficient of f is nonnegative because
the pair mass is at most twice its larger coordinate. -/
private lemma pair_end {x f : ℚ} {h : ℤ} {xs : List ℤ} (W : Within p D)
    (hx : 0 ≤ x) (hu : x < 1) (hf : Local D x f)
    (hc : cover p 1 (l.endReq p h) (h/2) h xs = true)
    (ha : x ≤ un h) (hb : un h ≤ 2*x) :
    x*l.val (un h) ≤ un h*un p.l+(2*x-un h)*f := by
  have ht : Local D ((1 : ℤ)*x) f := by simpa using hf
  have hr : un (h/2) ≤ x := by
    have hp := un_le (by omega : 2*(h/2) ≤ h)
    rw [show un (2*(h/2)) = 2*un (h/2) by unfold un; push_cast; ring] at hp
    linarith only [hp, hb]
  have hk : 0 ≤ ((l.endReq p h).a : ℚ)+(l.endReq p h).b*x := by
    simp only [PairLine.endReq]
    push_cast
    unfold un at hb
    linarith only [hb]
  have he := cover_sound W (.inl rfl) hx hu ht hk hr ha hc
  simp only [Request.ok, PairLine.endReq] at he
  push_cast at he
  unfold PairLine.val un
  linarith only [he]

theorem pair_bound {p : Band} {D : ℚ} {y f : Fin 7 → ℚ} {l : PairLine} {a b : ℤ}
    (W : Within p D) (N : Norm D y f) (i : Fin 7)
    (hi : 0 ≤ y (i-1)) (hj : 0 ≤ y i)
    (ha : un a ≤ y (i-1)+y i) (hb : y (i-1)+y i ≤ un b)
    (hc : l.check p a b = true) :
    l.val (y (i-1)+y i) ≤ f (i-1)+f i := by
  simp only [PairLine.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hA, hB⟩, hcore⟩, hl⟩, hr⟩ := hc
  have hs := (N.sigma i).1
  unfold PairLine.val
  apply pair_line (l := un p.l) hi hj hs ha hb
  · linarith only [N.adj i hi hj, mul_le_mul_of_nonneg_right W.ll hs.le]
  intro x g h
  have local_data : 0 ≤ x ∧ x < 1 ∧ Local D x g := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hi, (abs_lt.mp (N.ay (i-1))).2, N.one (i-1)⟩
    · exact ⟨hj, (abs_lt.mp (N.ay i)).2, N.one i⟩
  obtain ⟨hx, hu, hg⟩ := local_data
  exact ⟨pair_single W hx hu hg hcore, pair_double (l := l) (p := p) hA hB,
    pair_end W hx hu hg hl, pair_end W hx hu hg hr⟩

end GapSeven

namespace GapSeven

lemma norm_sums {D : ℚ} {y f : Fin 7 → ℚ} (N : Norm D y f) :
    y 0+y 1+y 2+y 3+y 4+y 5+y 6 = 1 ∧ f 0+f 1+f 2+f 3+f 4+f 5+f 6 = 1 := by
  simpa only [Fin.sum_univ_seven] using And.intro N.sy N.sf

private lemma point_line {p : Band} {D x f : ℚ} {l : Line} {s : ℤ}
    (W : Within p D) (hs : s = 1 ∨ s = -1) (hx : 0 ≤ x) (hy : x < 1)
    (h : Local D (s*x) f) (hc : l.check p s = true) :
    l.val x ≤ f := by
  let r : Request := ⟨1000000,0,l.c,l.m,0⟩
  have hh := cover_sound (r := r) (a := 0) (b := 1000000) W hs hx hy h
    (by norm_num [r]) (by simpa [un] using hx) (by simpa [un] using hy.le) hc
  norm_num [Request.ok, r] at hh
  unfold Line.val un
  linarith only [hh]

theorem pos_bound {p : Band} {D : ℚ} {y f : Fin 7 → ℚ} {l : Line}
    (W : Within p D) (N : Norm D y f) (i : Fin 7) (hi : 0 ≤ y i)
    (hc : l.check p 1 = true) : l.val (y i) ≤ f i := by
  apply point_line W (Or.inl rfl) hi (abs_lt.mp (N.ay i)).2 _ hc
  simpa only [Int.cast_one, one_mul] using N.one i

theorem neg_bound {p : Band} {D : ℚ} {y f : Fin 7 → ℚ} {l : Line}
    (W : Within p D) (N : Norm D y f) (i : Fin 7) (hi : y i < 0)
    (hc : l.check p (-1) = true) : l.val (-y i) ≤ f i := by
  have hy : -y i < 1 := by simpa only [abs_of_neg hi] using N.ay i
  apply point_line W (Or.inr rfl) (neg_nonneg.mpr hi.le) hy _ hc
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg] using N.one i

private lemma point_square {p : Band} {D x f : ℚ} {l : Line}
    (W : Within p D) (hx : 0 ≤ x) (hy : x < 1)
    (h : Local D (-x) f) (hc : l.cap p = true) :
    (l.val x)^2 ≤ 4*un p.t*f := by
  let r : Request := ⟨4000000*p.t,0,l.c^2,2*l.c*l.m,l.m^2⟩
  have hk : 0 ≤ (r.a : ℚ)+r.b*x := by
    have ht := W.tp
    unfold un at ht
    have hp : 0 ≤ (p.t : ℚ) := by linarith only [ht]
    norm_num [r]
    exact_mod_cast hp
  have hh := cover_sound (s := -1) (r := r) (a := 0) (b := 1000000)
    W (Or.inr rfl) hx hy (by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using h)
    hk (by simpa [un] using hx) (by simpa [un] using hy.le) hc
  norm_num [Request.ok, r] at hh
  unfold Line.val un
  linarith only [hh]

/-- The squared certificate supplies the sign of f needed to use the
    lower bound on theta. No sign condition on the line is needed. -/
private lemma sum_from_square {u v x t q f : ℚ}
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (hq : t ≤ q)
    (hf : q*f ≤ u*v) (hx : x^2 ≤ 4*t*f) : x ≤ u+v := by
  have hp : 0 ≤ f := by
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℚ) < 4) ht)
    rw [mul_zero]
    exact (sq_nonneg x).trans hx
  have hs : x^2 ≤ (u+v)^2 := by
    linarith only [hx, (mul_le_mul_of_nonneg_right hq hp).trans hf, sq_nonneg (u-v)]
  by_contra! hgt
  have hh : 0 < x+(u+v) := by linarith only [hu, hv, hgt]
  linarith only [hs, mul_pos (sub_pos.mpr hgt) hh]

theorem cap_bound {p : Band} {D : ℚ} {y f : Fin 7 → ℚ} {l : Line}
    (W : Within p D) (N : Norm D y f) (i : Fin 7) (hi : y i < 0)
    (hc : l.cap p = true) : l.val (-y i) ≤ y (i-1)+2*y i+y (i+1) := by
  have hy : -y i < 1 := by simpa only [abs_of_neg hi] using N.ay i
  have hs := point_square (f := f i) W (neg_nonneg.mpr hi.le) hy
    (by rw [neg_neg]; exact N.one i) hc
  have hn := (N.sigma (i+1)).1
  rw [add_sub_cancel_right] at hn
  exact (sum_from_square (N.sigma i).1 hn W.tp W.tt (N.cap i) hs).trans_eq (by ring)

end GapSeven

namespace GapSeven

def pattern (k : ℕ) (y : Fin 7 → ℚ) : Prop :=
  match k with
  | 0 => pat0 y
  | 1 => pat1 y
  | 2 => pat2 y
  | 3 => pat3 y
  | _ => pat4 y

def Secured (k : ℕ) (p : Band) : Prop :=
  ∀ {D : ℚ} {y f : Fin 7 → ℚ}, Within p D → Norm D y f → pattern k y → False

def zeroCheck (p : Band) (a : Line) :=
  a.check p 1 && decide (a.m = 0) && decide (1000000 < 4*p.l+3*a.c)

def oneCheck (p : Band) (m : Line) (b : PairLine) :=
  m.check p (-1) && b.check p 0 1000000 && decide (m.m = -b.m) &&
  decide (1000000 < m.c+3*b.c+b.m)

def twoCheck (p : Band) (h : ℤ) (m a : Line) (b c d : PairLine) :=
  m.check p (-1) && a.check p 1 && decide (m.m = -a.m) &&
  b.check p 0 h && decide (b.m ≤ a.m) && decide (1000000 < 2*m.c+a.c+2*b.c+b.m) &&
  c.check p h 1000000 && d.check p 0 (1000000-h) &&
  decide (c.m = d.m) && decide (c.m ≤ a.m) &&
  decide (1000000 < 2*m.c+a.c+c.c+d.c+c.m)

def threeEasy (p : Band) (m a : Line) (b : PairLine) :=
  m.check p (-1) && a.check p 1 && b.check p 0 1000000 &&
  decide (m.m = -a.m) && decide (a.m = b.m) &&
  decide (1000000 < 2*m.c+a.c+2*b.c+b.m)

def threeCheck (p : Band) (m a : Line) (b : PairLine) :=
  m.check p (-1) && a.check p 1 && b.check p 0 1000000 &&
  decide (m.m = 0) && decide (a.m = b.m) && decide (0 < m.c) && decide (0 ≤ b.c) &&
  decide (1000000000000000000 < (2*p.l+a.c+b.c+b.m)*1000000000000+16*p.t*m.c*b.c)

end GapSeven

namespace GapSeven

/- On a pair of nonnegative coordinates the adjacent cut forces
   at least one of the two edge weights to reach the common floor. -/
private lemma pair_floor {u v l a b : ℚ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (h : l*(u+v) ≤ v*a+u*b) :
    l ≤ a ∨ l ≤ b := by
  rcases le_total a b with t|t
  · right
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [h, mul_le_mul_of_nonneg_left t hv]
  · left
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [h, mul_le_mul_of_nonneg_left t hu]

/-- Select one large edge from 0,1 and partition the six remaining
    positions into three consecutive pairs. -/
theorem zero_checked {p : Band} {a : Line} (hc : zeroCheck p a = true) :
    Secured 0 p := by
  intro D y f W N hp
  simp only [zeroCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨ha,hm⟩,ht⟩ := hc
  have hcost : 1 < 4*un p.l+3*un a.c := by
    have hu : (1000000:ℚ) < 4*(p.l:ℚ)+3*(a.c:ℚ) := by exact_mod_cast ht
    unfold un
    linarith only [hu]
  have hy (i : Fin 7) : 0 ≤ y i := by
    change pat0 y at hp
    obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hp
    fin_cases i <;> assumption
  have small (i : Fin 7) : un a.c ≤ f i := by
    simpa [Line.val, hm, un] using pos_bound W N i (hy i) ha
  have large (i : Fin 7) : un p.l ≤ f (i-1) ∨ un p.l ≤ f i := by
    have hh := pair_floor (hy (i-1)) (hy i) (N.sigma i).1 (N.adj i (hy (i-1)) (hy i))
    exact hh.imp W.ll.trans W.ll.trans
  have pair (i : Fin 7) : un p.l + un a.c ≤ f (i-1)+f i := by
    rcases large i with h|h
    · exact add_le_add h (small i)
    · rw [add_comm (un p.l)]
      exact add_le_add (small (i-1)) h
  have sf := (norm_sums N).2
  have h01 : un p.l ≤ f 0 ∨ un p.l ≤ f 1 := large 1
  rcases h01 with h|h
  · have h12 : un p.l + un a.c ≤ f 1+f 2 := pair 2
    have h34 : un p.l + un a.c ≤ f 3+f 4 := pair 4
    have h56 : un p.l + un a.c ≤ f 5+f 6 := pair 6
    linarith only [hcost,sf,h,h12,h34,h56]
  · have h23 : un p.l + un a.c ≤ f 2+f 3 := pair 3
    have h45 : un p.l + un a.c ≤ f 4+f 5 := pair 5
    have h60 : un p.l + un a.c ≤ f 6+f 0 := pair 0
    linarith only [hcost,sf,h,h23,h45,h60]

private lemma un_neg_slope (s : ℤ) : un (-s) = -un s := by
  unfold un
  rw [Int.cast_neg, neg_div]

/-- The negative line and the three pair lines have a common slope
    when evaluated on the signed coordinates. -/
theorem one_checked {p : Band} {m : Line} {b : PairLine} (hc : oneCheck p m b = true) :
    Secured 1 p := by
  intro D y f W N hp
  simp only [oneCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hm,hb⟩,hs⟩,ht⟩ := hc
  have hcost : 1 < un m.c+3*un b.c+un b.m := by
    have hu : (1000000:ℚ) < (m.c:ℚ)+3*(b.c:ℚ)+(b.m:ℚ) := by exact_mod_cast ht
    unfold un
    linarith only [hu]
  change pat1 y at hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hp
  have pair (i : Fin 7) (hi : 0 ≤ y (i-1)) (hj : 0 ≤ y i) :
      b.val (y (i-1)+y i) ≤ f (i-1)+f i :=
    pair_bound W N i hi hj (by simpa [un] using (N.sigma i).1.le)
      (by simpa [un] using (N.sigma i).2) hb
  have e0 := neg_bound W N 0 h0 hm
  have e12 : b.val (y 1+y 2) ≤ f 1+f 2 := pair 2 h1 h2
  have e34 : b.val (y 3+y 4) ≤ f 3+f 4 := pair 4 h3 h4
  have e56 : b.val (y 5+y 6) ≤ f 5+f 6 := pair 6 h5 h6
  rw [Line.val, hs, un_neg_slope] at e0
  unfold PairLine.val at e12 e34 e56
  obtain ⟨sy,sf⟩ := norm_sums N
  linarith only [hcost,e0,e12,e34,e56,sf,congrArg (fun t : ℚ => un b.m*t) sy]

end GapSeven

namespace GapSeven

/-- Combine the first three positions with the two adjacent pairs. The
common pair slope may be used on all of the mass because the remaining
mass z is nonnegative and its own slope is at least as large. -/
private lemma two_total {m a : Line} {c d : PairLine} {z Y V H F G : ℚ}
    (hz : 0 ≤ z) (hy : z+Y+V = 1) (hf : H+F+G = 1)
    (hh : 2*un m.c+un a.c+un a.m*z ≤ H)
    (hY : c.val Y ≤ F) (hV : d.val V ≤ G)
    (he : c.m = d.m) (hle : c.m ≤ a.m)
    (hc : 1000000 < 2*m.c+a.c+c.c+d.c+c.m) : False := by
  have ht : 1 < 2*un m.c+un a.c+un c.c+un d.c+un c.m := by
    have h : (1000000 : ℚ) < 2*(m.c : ℚ)+a.c+c.c+d.c+c.m := by exact_mod_cast hc
    unfold un
    linarith only [h]
  unfold PairLine.val at hY hV
  rw [← he] at hV
  linarith only [hf, hh, hY, hV, ht, mul_le_mul_of_nonneg_right (un_le hle) hz,
    congrArg (fun x => un c.m*x) hy]

theorem two_checked {p : Band} {h : ℤ} {m a : Line} {b c d : PairLine}
    (hc : twoCheck p h m a b c d = true) : Secured 2 p := by
  simp only [twoCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, ha⟩, he⟩, hb⟩, hbl⟩, hbt⟩, hc⟩, hd⟩, hcd⟩, hcl⟩, hct⟩ := hc
  intro D y f W N hp
  change pat2 y at hp
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp
  have hz : 0 ≤ y 0+y 1+y 2 := N.tri 0
  have hh : 2*un m.c+un a.c+un a.m*(y 0+y 1+y 2) ≤ f 0+f 1+f 2 := by
    have u := neg_bound W N 0 h0 hm
    have v := pos_bound W N 1 h1 ha
    have w := neg_bound W N 2 h2 hm
    have hs : un m.m = -un a.m := by rw [he]; simp [un, neg_div]
    unfold Line.val at u v w
    rw [hs] at u w
    linarith only [u, v, w]
  obtain ⟨sy, sf⟩ := norm_sums N
  have hy : y 0+y 1+y 2+(y 3+y 4)+(y 5+y 6) = 1 := by linarith only [sy]
  have hf : f 0+f 1+f 2+(f 3+f 4)+(f 5+f 6) = 1 := by linarith only [sf]
  have hY : un 0 ≤ y 3+y 4 := by simpa [un] using add_nonneg h3 h4
  have hV : un 0 ≤ y 5+y 6 := by simpa [un] using add_nonneg h5 h6
  have hsum : y 3+y 4+(y 5+y 6) ≤ 1 := by linarith only [hy, hz]
  have comp : un (1000000-h) = 1-un h := by unfold un; push_cast; ring
  rcases le_total (un h) (y 3+y 4) with hy4 | hy4
  · have hy6 : y 5+y 6 ≤ un (1000000-h) := by rw [comp]; linarith only [hsum, hy4]
    have hu : y 3+y 4 ≤ un 1000000 := by
      rw [show un 1000000 = 1 by norm_num [un]]
      exact (N.sigma 4).2
    exact two_total hz hy hf hh (pair_bound W N 4 h3 h4 hy4 hu hc)
      (pair_bound W N 6 h5 h6 hV hy6 hd) hcd hcl hct
  rcases le_total (un h) (y 5+y 6) with hy6 | hy6
  · have hv : y 3+y 4 ≤ un (1000000-h) := by rw [comp]; linarith only [hsum, hy6]
    have hu : y 5+y 6 ≤ un 1000000 := by
      rw [show un 1000000 = 1 by norm_num [un]]
      exact (N.sigma 6).2
    rw [add_right_comm] at hy hf
    exact two_total hz hy hf hh (pair_bound W N 6 h5 h6 hy6 hu hc)
      (pair_bound W N 4 h3 h4 hY hv hd) hcd hcl hct
  exact two_total hz hy hf hh (pair_bound W N 4 h3 h4 hY hy4 hb)
    (pair_bound W N 6 h5 h6 hV hy6 hb) rfl hbl (by linarith only [hbt])

end GapSeven

namespace GapSeven

private lemma fullPair {p : Band} {b : PairLine} {D : ℚ} {y f : Fin 7 → ℚ}
    (W : Within p D) (N : Norm D y f) (i : Fin 7)
    (hi : 0 ≤ y (i-1)) (hj : 0 ≤ y i) (hc : b.check p 0 1000000 = true) :
    un b.c + un b.m*(y (i-1)+y i) ≤ f (i-1)+f i :=
  pair_bound W N i hi hj (by simpa [un] using (N.sigma i).1.le)
    (by simpa [un] using (N.sigma i).2) hc

/- Sum two negative lines, two pair lines, and the remaining positive line.
   The five slopes combine to the common slope times the total mass. -/
theorem three_easy {p : Band} {m a : Line} {b : PairLine}
    (hc : threeEasy p m a b = true) : Secured 3 p := by
  simp only [threeEasy, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hm, ha⟩, hb⟩, hms⟩, has⟩, hcert⟩ := hc
  intro D y f W N H
  change pat3 y at H
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H
  have n0 := neg_bound W N 0 h0 hm
  have n3 := neg_bound W N 3 h3 hm
  have p12 : un b.c + un b.m*(y 1+y 2) ≤ f 1+f 2 := fullPair W N 2 h1 h2 hb
  have p45 : un b.c + un b.m*(y 4+y 5) ≤ f 4+f 5 := fullPair W N 5 h4 h5 hb
  have p6 := pos_bound W N 6 h6 ha
  have hs : un m.m = -un b.m := by rw [hms, has]; unfold un; push_cast; ring
  rw [Line.val, hs] at n0 n3
  rw [Line.val, has] at p6
  have hsum := congrArg (fun v => un b.m*v) (norm_sums N).1
  have hlt : 1 < 2*un m.c+un a.c+2*un b.c+un b.m := by
    have h : (1000000 : ℚ) < 2*(m.c : ℚ)+a.c+2*b.c+b.m := by exact_mod_cast hcert
    unfold un
    linarith only [h]
  linarith only [n0, n3, p12, p45, p6, hsum, (norm_sums N).2, hlt]

/- The two products have a common lower bound. Multiply the desired
   cross-term inequality by u*r to avoid square roots. -/
private lemma crossBound {u v r s z : ℚ} (hu : 0 < u) (hr : 0 < r) (hz : 0 ≤ z)
    (h₀ : z ≤ u*v) (h₃ : z ≤ r*s) : 4*z ≤ (u+r)*(v+s) := by
  have h : 2*z ≤ r*v+u*s := by
    apply le_of_mul_le_mul_left _ (mul_pos hu hr)
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg r),
      mul_le_mul_of_nonneg_left h₃ (sq_nonneg u), mul_nonneg hz (sq_nonneg (u-r))]
  linarith only [h, h₀, h₃]

private lemma gainBound {z d Y : ℚ} (hy : 0 < Y) (hd : 0 ≤ d)
    (h : 4*z ≤ d*(1-Y)) : 16*z*Y ≤ d := by
  linarith only [mul_le_mul_of_nonneg_right h hy.le, mul_nonneg hd (sq_nonneg (1-2*Y))]

/- Capacity forces a gap between the mass of the central pair and the
   combined absolute mass of the two negative positions. -/
private lemma pairCapacity {p : Band} {D m : ℚ} {y f : Fin 7 → ℚ}
    (W : Within p D) (N : Norm D y f) (hm : 0 < m) (h₀ : m ≤ f 0) (h₃ : m ≤ f 3)
    (h5 : 0 ≤ y 5) :
    16*un p.t*m*(y 1+y 2) ≤ (y 1+y 2)-(-y 0-y 3) := by
  have hcap (i : Fin 7) (hf : m ≤ f i) :
      un p.t*m ≤ (y (i-1)+y i)*(y i+y (i+1)) :=
    (mul_le_mul W.tt hf hm.le (W.tp.le.trans W.tt)).trans (N.cap i)
  have h1 : 0 < y 0+y 1 := (N.sigma 1).1
  have h2 : 0 < y 1+y 2 := (N.sigma 2).1
  have h3 : 0 < y 2+y 3 := (N.sigma 3).1
  have c0 : un p.t*m ≤ (y 0+y 1)*(y 6+y 0) := by
    rw [mul_comm (y 0+y 1)]
    exact hcap 0 h₀
  have c3 : un p.t*m ≤ (y 2+y 3)*(y 3+y 4) := hcap 3 h₃
  have h := crossBound h1 h3 (mul_pos W.tp hm).le c0 c3
  have hu : (y 6+y 0)+(y 3+y 4) ≤ 1-(y 1+y 2) := by
    linarith only [h5, (norm_sums N).1]
  have hd := (add_pos h1 h3).le
  have ht := gainBound h2 hd (h.trans (mul_le_mul_of_nonneg_left hu hd))
  linarith only [ht]

/- Both negative positions can move to 2. Their weights are bounded by
   the pair mass since the adjacent sums at 1 and 3 are positive. -/
private lemma pairMoves {p : Band} {D : ℚ} {y f : Fin 7 → ℚ}
    (W : Within p D) (N : Norm D y f) (h0 : y 0 < 0) (h3 : y 3 < 0) :
    (y 1+y 2)*(2*un p.l-(f 0+f 3)) ≤ (-y 0-y 3)*(f 1+f 2) := by
  have h1 : 0 < y 0+y 1 := (N.sigma 1).1
  have h2 : 0 < y 1+y 2 := (N.sigma 2).1
  have hr : 0 < y 2+y 3 := (N.sigma 3).1
  have hn0 : -y 0 ≤ y 1+y 2 := by linarith only [h1, hr, h3]
  have hn3 : -y 3 ≤ y 1+y 2 := by linarith only [h1, hr, h0]
  have n0 : (y 1+y 2)*(low D-f 0) ≤ -y 0*(f 1+f 2) :=
    N.move 0 2 h0 (.inl rfl) hn0
  have n3 : (y 1+y 2)*(low D-f 3) ≤ -y 3*(f 1+f 2) :=
    N.move 3 2 h3 (.inr (.inr rfl)) hn3
  linarith only [n0, n3, mul_le_mul_of_nonneg_left W.ll h2.le]

private lemma pairGain {X Y A F l s q b : ℚ} (hy : 0 < Y) (hd : 0 ≤ Y-X) (hb : 0 ≤ b)
    (hc : q*Y ≤ Y-X) (hm : Y*(2*l-A) ≤ X*F) (hf : b+s*Y ≤ F) :
    2*l+s*(Y-X)+q*b ≤ A+F := by
  apply le_of_mul_le_mul_left _ hy
  linarith only [hm, mul_le_mul_of_nonneg_right hc hb, mul_le_mul_of_nonneg_left hf hd]

theorem three_checked {p : Band} {m a : Line} {b : PairLine}
    (hc : threeCheck p m a b = true) : Secured 3 p := by
  simp only [threeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, ha⟩, hb⟩, hms⟩, has⟩, hmc⟩, hbc⟩, hcert⟩ := hc
  intro D y f W N H
  change pat3 y at H
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := H
  have n0 := neg_bound W N 0 h0 hm
  have n3 := neg_bound W N 3 h3 hm
  simp only [Line.val, hms, show un 0 = 0 by norm_num [un], zero_mul, add_zero] at n0 n3
  have p12 : un b.c + un b.m*(y 1+y 2) ≤ f 1+f 2 := fullPair W N 2 h1 h2 hb
  have p45 : un b.c + un b.m*(y 4+y 5) ≤ f 4+f 5 := fullPair W N 5 h4 h5 hb
  have p6 := pos_bound W N 6 h6 ha
  rw [Line.val, has] at p6
  have hp : 0 < un m.c := by unfold un; positivity
  have hq : 0 ≤ un b.c := by unfold un; positivity
  have hy : 0 < y 1+y 2 := (N.sigma 2).1
  have hd : 0 ≤ (y 1+y 2)-(-y 0-y 3) := by
    have hl : 0 < y 0+y 1 := (N.sigma 1).1
    have hr : 0 < y 2+y 3 := (N.sigma 3).1
    linarith only [hl, hr]
  have hg := pairGain hy hd hq (pairCapacity W N hp n0 n3 h5) (pairMoves W N h0 h3) p12
  have hsum := congrArg (fun v => un b.m*v) (norm_sums N).1
  have hlt : 1 < 2*un p.l+un a.c+un b.c+un b.m+16*un p.t*un m.c*un b.c := by
    have h : (1000000000000000000 : ℚ) <
        (2*(p.l : ℚ)+a.c+b.c+b.m)*1000000000000+16*(p.t : ℚ)*m.c*b.c := by
      exact_mod_cast hcert
    unfold un
    linarith only [h]
  linarith only [hg, p45, p6, hsum, (norm_sums N).2, hlt]

end GapSeven

namespace GapSeven

structure Wall where
  h : ℤ
  w : ℤ
  m : Line

def Wall.check (v : Wall) (p : Band) :=
  v.m.check p (-1) && decide (v.m.m = 0) && decide (0 ≤ v.m.c) &&
  decide (0 ≤ v.w) && decide (v.w^2 ≤ p.t*v.m.c) &&
  (decide (1000000 ≤ v.h) || decide (25000000-56*v.w ≤ 17*v.h))

def fourEasy (p : Band) (v : Wall) (m a : Line) (b : PairLine) :=
  v.check p && m.check p (-1) && a.check p 1 && b.check p 0 v.h &&
  decide (m.m = -a.m) && decide (a.m = b.m) &&
  decide (1000000 < 3*m.c+2*a.c+b.c+b.m)

def fourStrong (p : Band) (v : Wall) (a g : Line) (b : PairLine) (zs : List ℤ) :=
  v.check p && a.check p 1 && g.check p 1 && b.check p 0 v.h &&
  (Line.mk 0 0 zs).check p 1 && decide (a.m = b.m) && decide (0 ≤ b.c) &&
  decide (1000000 ≤ g.m+p.l) && decide (2*p.l ≤ g.m) &&
  decide (1000000 < 3*p.l+2*a.c+a.m) && decide (1000000 < 3*p.l+2*g.c+g.m)

end GapSeven

/-
The three capacity constraints for pattern 024 jointly control the sum
of coordinates 5 and 6. We use weights 4,5 on the first constraint,
4,4 in the middle and 5,4 on the last constraint.
-/

namespace GapSeven

private lemma wall_pair {x y w : ℚ} (hx : 0 < x) (hw : w^2 ≤ x*y) (u v : ℚ) :
    2*u*v*w ≤ u^2*x+v^2*y := by
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith only [sq_nonneg (u*x-v*w), mul_le_mul_of_nonneg_left hw (sq_nonneg v)]

theorem wall_bound {p : Band} {D : ℚ} {y f : Fin 7 → ℚ} {v : Wall}
    (W : Within p D) (N : Norm D y f) (T : pat4 y) (hc : v.check p = true) :
    y 5+y 6 ≤ un v.h := by
  simp only [Wall.check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hm,hs⟩,hc⟩,_⟩,hw⟩,hh⟩ := hc
  rcases hh with hh|hh
  · have hy : y 5+y 6 ≤ 1 := (N.sigma 6).2
    exact hy.trans (by simpa [un] using un_le hh)
  obtain ⟨h0,_,h2,_,h4,_,_⟩ := T
  have hc₀ : 0 ≤ un v.m.c := by simpa [un] using un_le hc
  have hw₂ : (un v.w)^2 ≤ un p.t*un v.m.c := by
    have h : (v.w : ℚ)^2 ≤ (p.t : ℚ)*(v.m.c : ℚ) := by exact_mod_cast hw
    unfold un
    linarith only [h]
  have cap (i : Fin 7) (hi : y i < 0) :
      (un v.w)^2 ≤ (y (i-1)+y i)*(y i+y (i+1)) := by
    have hf : un v.m.c ≤ f i := by
      simpa [Line.val, hs, un] using neg_bound W N i hi hm
    exact (hw₂.trans (mul_le_mul W.tt hf hc₀ (W.tp.le.trans W.tt))).trans (N.cap i)
  have h01 := wall_pair (N.sigma 0).1 (cap 0 h0) 4 5
  have h23 := wall_pair (N.sigma 2).1 (cap 2 h2) 4 4
  have h45 := wall_pair (N.sigma 4).1 (cap 4 h4) 5 4
  change 2*4*5*un v.w ≤ 4^2*(y 6+y 0)+5^2*(y 0+y 1) at h01
  change 2*4*4*un v.w ≤ 4^2*(y 1+y 2)+4^2*(y 2+y 3) at h23
  change 2*5*4*un v.w ≤ 5^2*(y 3+y 4)+4^2*(y 4+y 5) at h45
  have sy := (norm_sums N).1
  have t0 : 0 ≤ y 0+y 1+y 2 := N.tri 0
  have t2 : 0 ≤ y 2+y 3+y 4 := N.tri 2
  -- Each of the two adjacent sums with coefficient 25 contributes
  -- an extra 9. The triple inequalities bound their combined mass.
  have extra : (y 0+y 1)+(y 3+y 4) ≤ 2*(1-(y 5+y 6)) := by
    linarith only [sy,t0,t2]
  have total : 17*(y 5+y 6) ≤ 25-56*un v.w := by
    linarith only [sy,h01,h23,h45,extra]
  have limit : 25-56*un v.w ≤ 17*un v.h := by
    have h : (25000000:ℚ)-56*(v.w:ℚ) ≤ 17*(v.h:ℚ) := by exact_mod_cast hh
    unfold un
    linarith only [h]
  linarith only [total,limit]

/-- The wall puts the last pair in the certified interval. The remaining
    five point bounds share its slope on the signed coordinates. -/
theorem four_easy {p : Band} {v : Wall} {m a : Line} {b : PairLine}
    (hc : fourEasy p v m a b = true) : Secured 4 p := by
  intro D y f W N T
  change pat4 y at T
  simp only [fourEasy, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hv,hm⟩,ha⟩,hb⟩,hs⟩,he⟩,ht⟩ := hc
  have hcost : 1 < 3*un m.c+2*un a.c+un b.c+un b.m := by
    have hu : (1000000:ℚ) < 3*(m.c:ℚ)+2*(a.c:ℚ)+(b.c:ℚ)+(b.m:ℚ) := by
      exact_mod_cast ht
    unfold un
    linarith only [hu]
  have hslope : un m.m = -un b.m := by
    rw [hs, he]
    unfold un
    rw [Int.cast_neg, neg_div]
  have htop := wall_bound W N T hv
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := T
  have e0 := neg_bound W N 0 h0 hm
  have e2 := neg_bound W N 2 h2 hm
  have e4 := neg_bound W N 4 h4 hm
  have e1 := pos_bound W N 1 h1 ha
  have e3 := pos_bound W N 3 h3 ha
  have e56 : b.val (y 5+y 6) ≤ f 5+f 6 :=
    pair_bound W N 6 h5 h6 (by simpa [un] using (N.sigma 6).1.le) htop hb
  rw [Line.val, hslope] at e0 e2 e4
  rw [Line.val, he] at e1 e3
  unfold PairLine.val at e56
  obtain ⟨sy,sf⟩ := norm_sums N
  linarith only [hcost,e0,e1,e2,e3,e4,e56,sf,congrArg (fun t : ℚ => un b.m*t) sy]

end GapSeven

namespace GapSeven

def Excluded (k : ℕ) (a b : ℤ) : Prop :=
  ∀ {D : ℚ} {y f : Fin 7 → ℚ}, Norm D y f → pattern k y → un a ≤ D → D ≤ un b → False

lemma join {k : ℕ} {a b c : ℤ} (l : Excluded k a b) (r : Excluded k b c) :
    Excluded k a c := by
  intro D y f N h ha hc
  rcases le_total D (un b) with ht | ht
  · exact l N h ha ht
  · exact r N h ht hc

def sweep {α : Type} (test : Band → α → Bool) (a b : ℤ) :
    List (Band × α) → Bool
  | [] => false
  | (p,z) :: tail => decide (p.lo ≤ a) && p.check && test p z &&
    (decide (b ≤ p.hi) || sweep test p.hi b tail)

lemma sweep_sound {α : Type} {k : ℕ} {a b : ℤ} (test : Band → α → Bool)
    (sound : ∀ p z, test p z = true → Secured k p) (l : List (Band × α))
    (hc : sweep test a b l = true) : Excluded k a b := by
  induction l generalizing a with
  | nil => simp [sweep] at hc
  | cons item l ih =>
    obtain ⟨p,z⟩ := item
    rw [sweep] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨ha,hp⟩,ht⟩,hh⟩ := hc
    intro D y f N h hl hu
    rcases le_or_gt D (un p.hi) with hw|hw
    · exact sound p z ht (within N.hd N.hu ((un_le ha).trans hl) hw hp) N h
    · rcases hh with hb | he
      · exact (not_le.mpr hw) (hu.trans (un_le hb))
      · exact ih he N h hw.le hu

end GapSeven

namespace GapSeven

/-- Either slope gives an estimate in terms of the mass difference Y-X.
For X above Y, a large pair cost B can replace the movement estimate. -/
private lemma choose_slope {X Y A B s t l : ℚ} (hY : 0 < Y)
    (hm : Y*(3*l-A) ≤ X*B) (ht : 3*l-t*X ≤ A) (hs : s*Y ≤ B) :
    3*l+s*(Y-X) ≤ A+B ∨ 3*l+t*(Y-X) ≤ A+B := by
  rcases le_total X Y with h | h
  · left
    apply (mul_le_mul_iff_right₀ hY).mp
    linarith only [hm, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]
  · right
    rcases le_total B (t*Y) with hb | hb
    · apply (mul_le_mul_iff_right₀ hY).mp
      linarith only [hm, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)]
    · linarith only [ht, hb]

variable {p : Band} {D : ℚ} {y f : Fin 7 → ℚ}

private lemma wall_nonneg {v : Wall} (W : Within p D) (N : Norm D y f)
    (hv : v.check p = true) (i : Fin 7) (hi : y i < 0) : 0 ≤ f i := by
  simp only [Wall.check, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨hm, hm0⟩, hmc⟩, _⟩, _⟩, _⟩ := hv
  have h := neg_bound W N i hi hm
  rw [Line.val, hm0, show un 0 = 0 by norm_num [un], zero_mul, add_zero] at h
  exact (show 0 ≤ un v.m.c by simpa [un] using un_le hmc).trans h

/-- The same pair at positions five and six serves all three negative
positions. If movement is infeasible, the pair alone covers the deficit. -/
private lemma four_negative {t : ℚ} (W : Within p D) (N : Norm D y f)
    (ht : 1 ≤ t+un p.l) (ht' : 2*un p.l ≤ t)
    (hY : 0 < y 5+y 6) (hB : un p.l ≤ f 5+f 6) (hb : 0 ≤ f 5+f 6)
    (i : Fin 7) (hi : y i < 0) (hn : 0 ≤ f i)
    (hj : 6 = i+2 ∨ 6 = i+4 ∨ 6 = i+6) :
    un p.l+t*y i ≤ f i ∧ (y 5+y 6)*(un p.l-f i) ≤ -y i*(f 5+f 6) := by
  constructor
  · rcases le_total (-1/2) (y i) with h | h
    · have hs : 1-low D ≤ t := by linarith only [W.ll, ht]
      linarith only [(N.one i).2.2 h hi, W.ll, mul_le_mul_of_nonpos_right hs hi.le]
    · have hs : 0 ≤ t := by linarith only [ht, ht']
      linarith only [hn, ht', mul_le_mul_of_nonneg_left h hs]
  · rcases le_total (-y i) (y 5+y 6) with h | h
    · have hm : (y 5+y 6)*(low D-f i) ≤ -y i*(f 5+f 6) := N.move i 6 hi hj h
      linarith only [hm, mul_le_mul_of_nonneg_left W.ll hY.le]
    · linarith only [mul_le_mul_of_nonneg_right h hb, mul_le_mul_of_nonneg_left hB hY.le,
        mul_nonneg hY.le hn]

private lemma four_finish {u : Line} (W : Within p D) (N : Norm D y f)
    (h1 : 0 ≤ y 1) (h3 : 0 ≤ y 3) (hu : u.check p 1 = true)
    (ht : 1000000 < 3*p.l+2*u.c+u.m)
    (h : 3*un p.l+un u.m*(y 5+y 6-(-y 0-y 2-y 4)) ≤ f 0+f 2+f 4+(f 5+f 6)) :
    False := by
  have hc : 1 < 3*un p.l+2*un u.c+un u.m := by
    have hq : (1000000 : ℚ) < 3*(p.l : ℚ)+2*u.c+u.m := by exact_mod_cast ht
    unfold un
    linarith only [hq]
  obtain ⟨sy, sf⟩ := norm_sums N
  have h1' := pos_bound W N 1 h1 hu
  have h3' := pos_bound W N 3 h3 hu
  unfold Line.val at h1' h3'
  linarith only [h, hc, h1', h3', sf, congrArg (fun x => un u.m*x) sy]

theorem four_strong {p : Band} {v : Wall} {a g : Line} {b : PairLine} {zs : List ℤ}
    (hw : ∀ {D : ℚ} {y f : Fin 7 → ℚ}, Within p D → Norm D y f → pat4 y →
      v.check p = true → y 5+y 6 ≤ un v.h)
    (hc : fourStrong p v a g b zs = true) : Secured 4 p := by
  simp only [fourStrong, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, ha⟩, hg⟩, hb⟩, hz⟩, he⟩, hbc⟩, ht⟩, ht'⟩, hta⟩, htg⟩ := hc
  intro D y f W N hp
  change pat4 y at hp
  have hmax := hw W N hp hv
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp
  have hY : 0 < y 5+y 6 := (N.sigma 6).1
  have f5 : 0 ≤ f 5 := by simpa [Line.val, un] using pos_bound W N 5 h5 hz
  have f6 : 0 ≤ f 6 := by simpa [Line.val, un] using pos_bound W N 6 h6 hz
  have hB : un p.l ≤ f 5+f 6 := by
    have hadj : low D*(y 5+y 6) ≤ y 6*f 5+y 5*f 6 := N.adj 6 h5 h6
    apply (mul_le_mul_iff_right₀ hY).mp
    linarith only [hadj, mul_le_mul_of_nonneg_right W.ll hY.le,
      mul_nonneg h5 f5, mul_nonneg h6 f6]
  have hs : un a.m*(y 5+y 6) ≤ f 5+f 6 := by
    have hmin : un 0 ≤ y 5+y 6 := by simpa [un] using hY.le
    have hline : b.val (y 5+y 6) ≤ f 5+f 6 := pair_bound W N 6 h5 h6 hmin hmax hb
    have hn : 0 ≤ un b.c := by simpa [un] using un_le hbc
    rw [PairLine.val, ← he] at hline
    linarith only [hn, hline]
  have t1 : 1 ≤ un g.m+un p.l := by
    have h := un_le ht
    unfold un at h ⊢
    push_cast at h
    linarith only [h]
  have t2 : 2*un p.l ≤ un g.m := by
    have h := un_le ht'
    unfold un at h ⊢
    push_cast at h
    linarith only [h]
  have neg := four_negative W N t1 t2 hY hB (add_nonneg f5 f6)
  have hn := wall_nonneg W N hv
  obtain ⟨l0, m0⟩ := neg 0 h0 (hn 0 h0) (.inr (.inr rfl))
  obtain ⟨l2, m2⟩ := neg 2 h2 (hn 2 h2) (.inr (.inl rfl))
  obtain ⟨l4, m4⟩ := neg 4 h4 (hn 4 h4) (.inl rfl)
  have hm : (y 5+y 6)*(3*un p.l-(f 0+f 2+f 4)) ≤ (-y 0-y 2-y 4)*(f 5+f 6) := by
    linarith only [m0, m2, m4]
  have hl : 3*un p.l-un g.m*(-y 0-y 2-y 4) ≤ f 0+f 2+f 4 := by
    linarith only [l0, l2, l4]
  rcases choose_slope hY hm hl hs with h | h
  · exact four_finish W N h1 h3 ha hta h
  · exact four_finish W N h1 h3 hg htg h

end GapSeven

namespace GapSeven

set_option maxHeartbeats 12000000 in
private theorem strip0part0 : Excluded 0 0 125000 :=
  sweep_sound zeroCheck
    (fun _ _ hc => zero_checked hc) [
    (⟨0,21620,183641,297199⟩, ⟨88528,0,[219349,1000000]⟩),
    (⟨21620,42440,201614,272810⟩, ⟨64570,0,[242293,1000000]⟩),
    (⟨42440,71390,228523,235114⟩, ⟨28685,0,[283215,1000000]⟩),
    (⟨71390,125000,293387,158024⟩, ⟨-14029,0,[-423247,1000000]⟩)] (by decide +kernel)

theorem strip0 : Excluded 0 0 125000 :=
  strip0part0

end GapSeven

namespace GapSeven

set_option maxHeartbeats 12000000 in
private theorem strip1part0 : Excluded 1 0 125000 :=
  sweep_sound (fun p (z : Line × PairLine) => oneCheck p z.1 z.2)
    (fun _ _ hc => one_checked hc) [
    (⟨0,22630,183641,296071⟩, ⟨149479,-125500,[167524,587571,1000000]⟩, ⟨241726,125500,[247409,1000000],[0],[1000000]⟩),
    (⟨22630,37540,202665,278763⟩, ⟨139207,-177500,[185695,1000000]⟩, ⟨227811,177500,[273917,1000000],[0],[1000000]⟩),
    (⟨37540,50270,221082,263031⟩, ⟨132070,-227500,[202537,1000000]⟩, ⟨213534,227500,[299040,1000000],[0],[519384,1000000]⟩),
    (⟨50270,63390,242177,245940⟩, ⟨127682,-281250,[-240246,1000000]⟩, ⟨197065,281250,[326604,1000000],[0],[537671,1000000]⟩),
    (⟨63390,83060,271069,218840⟩, ⟨146568,-356250,[-334068,1000000]⟩, ⟨165783,356250,[369223,1000000],[0],[564809,1000000]⟩),
    (⟨83060,125000,334399,158024⟩, ⟨-296555,644750,[-481515,1000000]⟩, ⟨668769,-644750,[-494506,1000000],[0],[1000000]⟩)] (by decide +kernel)

theorem strip1 : Excluded 1 0 125000 :=
  strip1part0

end GapSeven

namespace GapSeven

set_option maxHeartbeats 12000000 in
private theorem strip2part0 : Excluded 2 0 48950 :=
  sweep_sound (fun p (z : ℤ × Line × Line × PairLine × PairLine × PairLine) => twoCheck p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (fun _ _ hc => two_checked hc) [
    (⟨0,21980,183641,296797⟩, 700000, ⟨174310,-281250,[141510,1000000]⟩, ⟨17678,281250,[282868,1000000]⟩, ⟨225485,192500,[261960,700000],[0],[392497,700000]⟩, ⟨343962,23250,[1000000],[392480,700000],[1000000]⟩, ⟨266609,23250,[224600,300000],[0],[300000]⟩),
    (⟨21980,32340,201986,284938⟩, 700000, ⟨171183,-331000,[152061,1000000]⟩, ⟨-11691,331000,[304001,1000000]⟩, ⟨215277,246000,[284022,700000],[0],[412735,700000]⟩, ⟨349175,54750,[1000000],[412608,700000],[1000000]⟩, ⟨265504,54750,[241946,300000],[0],[300000]⟩),
    (⟨32340,38590,213992,277499⟩, 700000, ⟨170017,-363250,[158776,1000000]⟩, ⟨-31272,363250,[317516,1000000]⟩, ⟨208706,278750,[297735,700000],[0],[424406,700000]⟩, ⟨347683,80250,[1000000],[424285,700000],[525662,1000000]⟩, ⟨263414,80250,[254212,300000],[0],[300000]⟩),
    (⟨38590,42840,222611,272319⟩, 700000, ⟨169609,-386250,[163511,1000000]⟩, ⟨-45478,386250,[327047,1000000]⟩, ⟨203958,301500,[307381,700000],[0],[432078,700000]⟩, ⟨345358,99500,[1000000],[432078,700000],[510463,1000000]⟩, ⟨261542,99500,[263139,300000],[0],[300000]⟩),
    (⟨42840,45960,229166,268454⟩, 700000, ⟨169502,-403500,[167112,1000000]⟩, ⟨-56325,403500,[334171,1000000]⟩, ⟨200555,318000,[314306,700000],[0],[437842,700000]⟩, ⟨343388,114000,[1000000],[437724,700000],[515273,1000000]⟩, ⟨260065,114000,[269860,300000],[0],[300000]⟩),
    (⟨45960,48950,234374,264703⟩, 700000, ⟨193277,-544250,[-185643,1000000]⟩, ⟨-111173,544250,[371179,1000000]⟩, ⟨196450,332250,[320721,700000],[0],[442601,700000]⟩, ⟨340485,126500,[1000000],[442568,700000],[521229,1000000]⟩, ⟨257771,126500,[276085,300000],[0],[300000]⟩)] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip2part1 : Excluded 2 48950 125000 :=
  sweep_sound (fun p (z : ℤ × Line × Line × PairLine × PairLine × PairLine) => twoCheck p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (fun _ _ hc => two_checked hc) [
    (⟨48950,53470,239709,258943⟩, 700000, ⟨231232,-720000,[-210394,1000000]⟩, ⟨-189341,720000,[419976,1000000]⟩, ⟨188629,349750,[329641,700000],[0],[448747,700000]⟩, ⟨333354,143000,[1000000],[448747,700000],[527075,1000000]⟩, ⟨252128,143000,[285140,300000],[0],[300000]⟩),
    (⟨53470,62290,248466,247405⟩, 700000, ⟨248440,-751500,[-500000,1000000]⟩, ⟨-221040,751500,[434385,1000000]⟩, ⟨171756,380750,[346562,700000],[0],[460035,700000]⟩, ⟨918336,-685750,[1000000],[459954,700000],[1000000]⟩, ⟨496899,-685750,[-300000],[0],[-300000]⟩),
    (⟨62290,80130,268307,222975⟩, 700000, ⟨268290,-731750,[-500000,1000000]⟩, ⟨-251668,731750,[444721,1000000]⟩, ⟨135126,445000,[382807,700000],[0],[482758,700000]⟩, ⟨861203,-592250,[1000000],[482754,700000],[1000000]⟩, ⟨536591,-592250,[-300000],[0],[-300000]⟩),
    (⟨80130,125000,323013,158024⟩, 700000, ⟨322996,-677000,[-500000,1000000]⟩, ⟨-319290,677000,[486819,499682,1000000]⟩, ⟨56815,568750,[-475040,483277,700000],[0],[539898,700000]⟩, ⟨688926,-334250,[1000000],[539885,700000],[1000000]⟩, ⟨645973,-334250,[-300000],[0],[-300000]⟩)] (by decide +kernel)

theorem strip2 : Excluded 2 0 125000 :=
  (join strip2part0 strip2part1)

end GapSeven

namespace GapSeven

set_option maxHeartbeats 12000000 in
private theorem strip3part0 : Excluded 3 0 26190 :=
  sweep_sound (fun p (z : Line × Line × PairLine) => threeEasy p z.1 z.2.1 z.2.2)
    (fun _ _ hc => three_easy hc) [
    (⟨0,16040,183641,303330⟩, ⟨156088,-115000,[158328,401407,1000000]⟩, ⟨68558,115000,[238992,1000000]⟩, ⟨252199,115000,[238992,1000000],[0],[1000000]⟩),
    (⟨16040,22770,196185,295914⟩, ⟨152128,-142500,[165139,820657,1000000]⟩, ⟨53673,142500,[251337,1000000]⟩, ⟨249853,142500,[251349,1000000],[0],[1000000]⟩),
    (⟨22770,26190,202813,292050⟩, ⟨150284,-157250,[168670,1000000]⟩, ⟨45601,157250,[257902,1000000]⟩, ⟨248359,157250,[258036,1000000],[0],[1000000]⟩)] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip3part1 : Excluded 3 26190 40980 :=
  sweep_sound (fun p (z : Line × Line × PairLine) => threeCheck p z.1 z.2.1 z.2.2)
    (fun _ _ hc => three_checked hc) [
    (⟨26190,28810,206553,289046⟩, ⟨117880,0,[196339,429299,1000000]⟩, ⟨39738,166750,[262586,1000000]⟩, ⟨246291,166750,[262586,1000000],[0],[1000000]⟩),
    (⟨28810,31220,209605,286249⟩, ⟨114113,0,[200370,455580,1000000]⟩, ⟨34309,175250,[266881,1000000]⟩, ⟨243914,175250,[266881,1000000],[0],[1000000]⟩),
    (⟨31220,33540,212565,283526⟩, ⟨110433,0,[204293,480474,1000000]⟩, ⟨28973,183500,[271070,1000000]⟩, ⟨241538,183500,[271070,1000000],[0],[1000000]⟩),
    (⟨33540,35870,215560,280763⟩, ⟨106683,0,[208279,505089,1000000]⟩, ⟨23465,192000,[275361,1000000]⟩, ⟨239025,192000,[275361,1000000],[0],[1000000]⟩),
    (⟨35870,38310,218719,277837⟩, ⟨102700,0,[212500,530447,1000000]⟩, ⟨17568,201000,[279920,1000000]⟩, ⟨236287,201000,[279920,1000000],[0],[520182,1000000]⟩),
    (⟨38310,40980,222200,274598⟩, ⟨98276,0,[217177,557713,1000000]⟩, ⟨10954,211000,[284986,1000000]⟩, ⟨233154,211000,[284986,1000000],[0],[509950,1000000]⟩)] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip3part2 : Excluded 3 40980 89790 :=
  sweep_sound (fun p (z : Line × Line × PairLine) => threeCheck p z.1 z.2.1 z.2.2)
    (fun _ _ hc => three_checked hc) [
    (⟨40980,44030,226223,270851⟩, ⟨93141,0,[222592,588277,1000000]⟩, ⟨3293,222250,[290796,1000000]⟩, ⟨229516,222250,[290796,1000000],[0],[515670,1000000]⟩),
    (⟨44030,47700,231111,266277⟩, ⟨86850,0,[229216,624206,1000000]⟩, ⟨-6207,236000,[297920,1000000]⟩, ⟨224904,236000,[297920,1000000],[0],[518326,1000000]⟩),
    (⟨47700,52380,237436,260341⟩, ⟨78659,0,[237837,668714,1000000]⟩, ⟨-18663,253500,[307134,1000000]⟩, ⟨218773,253500,[307134,1000000],[0],[524885,1000000]⟩),
    (⟨52380,58840,246274,251964⟩, ⟨67073,0,[250066,727648,1000000]⟩, ⟨-36533,277750,[320126,1000000]⟩, ⟨209695,277750,[320212,1000000],[0],[534038,1000000]⟩),
    (⟨58840,68990,260076,238392⟩, ⟨49279,0,[-284890,810520,1000000]⟩, ⟨-65899,315250,[341033,1000000]⟩, ⟨194160,315250,[341062,1000000],[0],[548288,1000000]⟩),
    (⟨68990,89790,286255,209236⟩, ⟨23739,0,[-367800,1000000]⟩, ⟨-129282,387500,[-388037,1000000]⟩, ⟨156973,387500,[-388037,1000000],[0],[575068,1000000]⟩)] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip3part3 : Excluded 3 89790 125000 :=
  sweep_sound (fun p (z : Line × Line × PairLine) => threeEasy p z.1 z.2.1 z.2.2)
    (fun _ _ hc => three_easy hc) [
    (⟨89790,125000,363810,158024⟩, ⟨279822,-488250,[-500000,1000000]⟩, ⟨-209601,488250,[-545612,1000000]⟩, ⟨154209,488250,[-545612,1000000],[0],[623504,1000000]⟩)] (by decide +kernel)

theorem strip3 : Excluded 3 0 125000 :=
  (join strip3part0 (join strip3part1 (join strip3part2 strip3part3)))

end GapSeven

namespace GapSeven

set_option maxHeartbeats 12000000 in
private theorem strip4part0 : Excluded 4 0 23570 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine) => fourEasy p z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun _ _ hc => four_easy hc) [
    (⟨0,15880,183641,303503⟩, ⟨858286,185878,⟨113840,0,[250711,380094,1000000]⟩⟩, ⟨177517,-260000,[134589,1000000]⟩, ⟨31703,260000,[272614,1000000]⟩, ⟨144110,260000,[587765,858286],[0],[858286]⟩),
    (⟨15880,21320,196039,297533⟩, ⟨834010,193247,⟨125514,0,[193638,359749,1000000]⟩⟩, ⟨178090,-303750,[136578,1000000]⟩, ⟨12164,303750,[287770,1000000]⟩, ⟨137749,303750,[599708,834010],[0],[433268,834010]⟩),
    (⟨21320,23090,201306,295555⟩, ⟨833418,193427,⟨126589,0,[186956,371161,1000000]⟩⟩, ⟨177374,-311000,[138487,1000000]⟩, ⟨7610,311000,[291031,1000000]⟩, ⟨141704,311000,[594386,833418],[0],[437707,833418]⟩),
    (⟨23090,23570,203152,295016⟩, ⟨835810,192701,⟨125871,0,[187732,380409,1000000]⟩⟩, ⟨176770,-310000,[139508,1000000]⟩, ⟨7229,310000,[291195,1000000]⟩, ⟨145332,310000,[588970,835810],[0],[439762,835810]⟩)] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part1 : Excluded 4 23570 24720 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨23570,23760,203664,294802⟩, ⟨836758,192413,⟨125586,0,[188041,383366,1000000]⟩⟩, ⟨-47694,484487,[335908,895076,1000000]⟩, ⟨-176475,820000,[435150,1000000]⟩, ⟨0,484487,[836758],[0],[440757,836758]⟩, [570011,1000000]),
    (⟨23760,23950,203868,294588⟩, ⟨837706,192125,⟨125301,0,[188349,385381,1000000]⟩⟩, ⟨-47961,484412,[336022,897645,1000000]⟩, ⟨-176801,820000,[435206,1000000]⟩, ⟨0,484412,[837706],[0],[441291,837706]⟩, [569359,1000000]),
    (⟨23950,24140,204073,294374⟩, ⟨838658,191836,⟨125015,0,[188658,387400,1000000]⟩⟩, ⟨-48229,484338,[336138,900226,1000000]⟩, ⟨-177128,820000,[435264,1000000]⟩, ⟨0,484338,[838658],[0],[441817,838658]⟩, [568708,1000000]),
    (⟨24140,24330,204279,294159⟩, ⟨839614,191546,⟨124729,0,[188967,389418,1000000]⟩⟩, ⟨-48498,484264,[336256,902823,1000000]⟩, ⟨-177455,820000,[435322,1000000]⟩, ⟨0,484264,[839614],[0],[442349,839614]⟩, [568060,1000000]),
    (⟨24330,24520,204486,293945⟩, ⟨840570,191256,⟨124442,0,[189278,391440,1000000]⟩⟩, ⟨-48767,484192,[336373,905425,1000000]⟩, ⟨-177783,820000,[435381,1000000]⟩, ⟨0,484192,[840570],[0],[442888,840570]⟩, [567413,1000000]),
    (⟨24520,24720,204693,293718⟩, ⟨841574,190951,⟨124141,0,[189602,393525,1000000]⟩⟩, ⟨-49044,484093,[336493,908149,1000000]⟩, ⟨-178128,820000,[435441,1000000]⟩, ⟨0,484093,[841574],[0],[443449,841574]⟩, [566735,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part2 : Excluded 4 24720 26010 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨24720,24920,204913,293492⟩, ⟨842586,190644,⟨123838,0,[189930,395655,1000000]⟩⟩, ⟨-49329,484020,[336617,910912,1000000]⟩, ⟨-178474,820000,[435503,1000000]⟩, ⟨0,484020,[842586],[0],[444009,842586]⟩, [566059,1000000]),
    (⟨24920,25130,205133,293254⟩, ⟨843642,190323,⟨123521,0,[190271,397849,1000000]⟩⟩, ⟨-49622,483922,[336744,913791,1000000]⟩, ⟨-178838,820000,[435569,1000000]⟩, ⟨0,483922,[843642],[0],[444593,843642]⟩, [565351,1000000]),
    (⟨25130,25340,205365,293016⟩, ⟨844706,190000,⟨123202,0,[190617,400082,1000000]⟩⟩, ⟨-49923,483847,[336876,916712,1000000]⟩, ⟨-179202,820000,[435634,1000000]⟩, ⟨0,483847,[844706],[0],[445187,844706]⟩, [564646,1000000]),
    (⟨25340,25560,205598,292766⟩, ⟨845824,189661,⟨122868,0,[190977,402387,1000000]⟩⟩, ⟨-50230,483745,[337008,919758,1000000]⟩, ⟨-179584,820000,[435703,1000000]⟩, ⟨0,483745,[845824],[0],[445795,845824]⟩, [563910,1000000]),
    (⟨25560,25780,205844,292516⟩, ⟨846940,189322,⟨122534,0,[191336,404723,1000000]⟩⟩, ⟨-50549,483673,[337151,922844,1000000]⟩, ⟨-179967,820000,[435773,1000000]⟩, ⟨0,483673,[846940],[0],[446416,846940]⟩, [563177,1000000]),
    (⟨25780,26010,206091,292255⟩, ⟨848110,188967,⟨122184,0,[191713,407135,1000000]⟩⟩, ⟨-50873,483573,[337291,926056,1000000]⟩, ⟨-180367,820000,[435844,1000000]⟩, ⟨0,483573,[848110],[0],[447067,848110]⟩, [562414,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part3 : Excluded 4 26010 27620 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨26010,26250,206350,291981⟩, ⟨849332,188596,⟨121818,0,[192108,409653,1000000]⟩⟩, ⟨-51214,483472,[337441,929424,1000000]⟩, ⟨-180786,820000,[435921,1000000]⟩, ⟨0,483472,[849332],[0],[447735,849332]⟩, [561620,1000000]),
    (⟨26250,26500,206621,291696⟩, ⟨850610,188208,⟨121436,0,[192520,412276,1000000]⟩⟩, ⟨-51569,483367,[337596,932949,1000000]⟩, ⟨-181223,820000,[436001,1000000]⟩, ⟨0,483367,[850610],[0],[448436,850610]⟩, [560797,1000000]),
    (⟨26500,26760,206906,291399⟩, ⟨851940,187804,⟨121039,0,[192946,415004,1000000]⟩⟩, ⟨-51942,483264,[337762,936640,1000000]⟩, ⟨-181678,820000,[436084,1000000]⟩, ⟨0,483264,[851940],[0],[449177,851940]⟩, [559944,1000000]),
    (⟨26760,27030,207203,291091⟩, ⟨853324,187384,⟨120625,0,[193392,417841,1000000]⟩⟩, ⟨-52330,483159,[337934,940486,1000000]⟩, ⟨-182151,820000,[436170,1000000]⟩, ⟨0,483159,[853324],[0],[449937,853324]⟩, [559063,1000000]),
    (⟨27030,27320,207513,290759⟩, ⟨854816,186931,⟨120180,0,[193870,420855,1000000]⟩⟩, ⟨-52739,483024,[338112,944615,1000000]⟩, ⟨-182660,820000,[436263,1000000]⟩, ⟨0,483024,[854816],[0],[450748,854816]⟩, [558121,1000000]),
    (⟨27320,27620,207849,290415⟩, ⟨856362,186462,⟨119719,0,[194365,424009,1000000]⟩⟩, ⟨-53175,482917,[338307,948943,1000000]⟩, ⟨-183188,820000,[436361,1000000]⟩, ⟨0,482917,[856350,856362],[0],[451602,856362]⟩, [557152,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part4 : Excluded 4 27620 29950 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨27620,27940,208198,290047⟩, ⟨858016,185960,⟨119226,0,[194894,427343,1000000]⟩⟩, ⟨-53633,482781,[338509,953558,1000000]⟩, ⟨-183752,820000,[436465,1000000]⟩, ⟨0,482781,[855688,858016],[0],[452496,858016]⟩, [556124,1000000]),
    (⟨27940,28280,208573,289656⟩, ⟨859778,185425,⟨118701,0,[195458,430889,1000000]⟩⟩, ⟨-54123,482643,[338727,958499,1000000]⟩, ⟨-184353,820000,[436577,1000000]⟩, ⟨0,482643,[854991,859778],[0],[453463,859778]⟩, [555038,1000000]),
    (⟨28280,28650,208974,289230⟩, ⟨861704,184840,⟨118128,0,[196073,434723,1000000]⟩⟩, ⟨-54652,482474,[338963,963897,1000000]⟩, ⟨-185008,820000,[436699,1000000]⟩, ⟨0,482474,[854226,861704],[0],[454507,861704]⟩, [553863,1000000]),
    (⟨28650,29050,209414,288768⟩, ⟨863790,184207,⟨117507,0,[196739,438877,1000000]⟩⟩, ⟨-55228,482305,[339219,969771,1000000]⟩, ⟨-185719,820000,[436834,1000000]⟩, ⟨0,482305,[853407,863790],[0],[455634,863790]⟩, [552602,1000000]),
    (⟨29050,29480,209893,288271⟩, ⟨866042,183523,⟨116838,0,[197456,443344,1000000]⟩⟩, ⟨-55853,482132,[339500,976149,1000000]⟩, ⟨-186484,820000,[436977,1000000]⟩, ⟨0,482132,[852536,866042],[0],[456860,866042]⟩, [551257,1000000]),
    (⟨29480,29950,210413,287727⟩, ⟨868510,182774,⟨116105,0,[198240,448204,1000000]⟩⟩, ⟨-56534,481933,[339805,983157,1000000]⟩, ⟨-187324,820000,[437138,1000000]⟩, ⟨0,481933,[851581,868510],[0],[458199,868510]⟩, [549799,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part5 : Excluded 4 29950 34160 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨29950,30470,210986,287123⟩, ⟨871254,181941,⟨115291,0,[199111,453560,1000000]⟩⟩, ⟨-57287,481703,[340144,990972,1000000]⟩, ⟨-188255,820000,[437315,1000000]⟩, ⟨0,481703,[850525,871254],[0],[459676,871254]⟩, [548201,1000000]),
    (⟨30470,31040,211628,286459⟩, ⟨874274,181024,⟨114396,0,[200068,459447,1000000]⟩⟩, ⟨-58124,481477,[340525,1000000]⟩, ⟨-189280,820000,[437512,1000000]⟩, ⟨0,481477,[849386,874274],[0],[461303,874274]⟩, [546467,1000000]),
    (⟨31040,31680,212338,285711⟩, ⟨877684,179989,⟨113388,0,[201143,466002,1000000]⟩⟩, ⟨-59056,481193,[340946,1000000]⟩, ⟨-190435,820000,[437736,1000000]⟩, ⟨0,481193,[848098,877684],[0],[463120,877684]⟩, [544542,1000000]),
    (⟨31680,32400,213147,284868⟩, ⟨881544,178817,⟨112248,0,[202359,473377,1000000]⟩⟩, ⟨-60113,480886,[341428,1000000]⟩, ⟨-191741,820000,[437992,1000000]⟩, ⟨0,480886,[846667,881544],[0],[465187,881544]⟩, [542406,1000000]),
    (⟨32400,33220,214070,283904⟩, ⟨885968,177474,⟨110943,0,[203751,481744,1000000]⟩⟩, ⟨-61321,480531,[341982,1000000]⟩, ⟨-193235,820000,[438287,1000000]⟩, ⟨0,480531,[845046,885968],[0],[467533,885968]⟩, [540010,1000000]),
    (⟨33220,34160,215138,282794⟩, ⟨891078,175923,⟨109440,0,[205350,491303,1000000]⟩⟩, ⟨-62716,480132,[342627,1000000]⟩, ⟨-194957,820000,[438630,1000000]⟩, ⟨0,480132,[843208,891078],[0],[470228,891078]⟩, [537312,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part6 : Excluded 4 34160 45690 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨34160,35260,216385,281489⟩, ⟨897112,174091,⟨107670,0,[207231,502414,1000000]⟩⟩, ⟨-64349,479639,[343384,1000000]⟩, ⟨-196986,820000,[439040,1000000]⟩, ⟨0,479639,[841067,897112],[0],[473404,897112]⟩, [534222,1000000]),
    (⟨35260,36560,217877,279938⟩, ⟨904318,171904,⟨105563,0,[209467,515492,1000000]⟩⟩, ⟨-66297,479070,[344297,1000000]⟩, ⟨-199402,820000,[439534,1000000]⟩, ⟨0,479070,[838576,904318],[0],[477168,904318]⟩, [530663,1000000]),
    (⟨36560,38130,219685,278054⟩, ⟨913132,169228,⟨102996,0,[212187,531165,1000000]⟩⟩, ⟨-68660,478358,[345414,1000000]⟩, ⟨-202348,820000,[440151,1000000]⟩, ⟨0,478358,[835603,913132],[0],[481732,913132]⟩, [526500,1000000]),
    (⟨38130,40060,221937,275718⟩, ⟨924134,165888,⟨99808,0,[215558,550286,1000000]⟩⟩, ⟨-71597,477489,[346822,1000000]⟩, ⟨-206009,820000,[440931,1000000]⟩, ⟨0,477489,[832027,924134],[0],[487378,924134]⟩, [521589,1000000]),
    (⟨40060,42500,224811,272737⟩, ⟨938322,161581,⟨95728,0,[219865,574184,1000000]⟩⟩, ⟨-75342,476355,[348644,1000000]⟩, ⟨-210701,820000,[441958,1000000]⟩, ⟨0,476355,[827612,938322],[0],[494564,938322]⟩, [515710,1000000]),
    (⟨42500,45690,228619,268791⟩, ⟨957356,155803,⟨90311,0,[225572,604971,1000000]⟩⟩, ⟨-80296,474820,[351106,1000000]⟩, ⟨-216944,820000,[443373,1000000]⟩, ⟨0,474820,[822037,957356],[0],[504071,957356]⟩, [508587,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part7 : Excluded 4 45690 96210 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine × List ℤ) => fourStrong p z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun _ _ hc => four_strong wall_bound hc) [
    (⟨45690,50030,233910,263336⟩, ⟨984186,147658,⟨82795,0,[233483,646039,1000000]⟩⟩, ⟨-87145,472663,[354611,1000000]⟩, ⟨-225635,820000,[445436,1000000]⟩, ⟨0,472663,[814860,984186],[0],[517190,984186]⟩, [499944,1000000]),
    (⟨50030,57050,241723,254306⟩, ⟨1000000,133719,⟨70313,0,[246638,709117,1000000]⟩⟩, ⟨-102218,479354,[363107,1000000]⟩, ⟨-240172,820000,[449137,1000000]⟩, ⟨0,479354,[797984,1000000],[0],[530783,1000000]⟩, [403964,1000000]),
    (⟨57050,69860,256051,237207⟩, ⟨1000000,105678,⟨47081,0,[-280892,816126,1000000]⟩⟩, ⟨-134858,501684,[382038,1000000]⟩, ⟨-268164,820000,[457208,1000000]⟩, ⟨0,501684,[768235,1000000],[0],[547686,1000000]⟩, [346994,1000000]),
    (⟨69860,96210,288795,199960⟩, ⟨1000000,54499,⟨14854,0,[-385178,1000000]⟩⟩, ⟨-205250,544219,[425543,1000000]⟩, ⟨-330102,820000,[480729,1000000]⟩, ⟨0,544219,[554811,1000000],[0],[581254,1000000]⟩, [-406064,1000000])] (by decide +kernel)

set_option maxHeartbeats 12000000 in
private theorem strip4part8 : Excluded 4 96210 125000 :=
  sweep_sound (fun p (z : Wall × Line × Line × PairLine) => fourEasy p z.1 z.2.1 z.2.2.1 z.2.2.2)
    (fun _ _ hc => four_easy hc) [
    (⟨96210,125000,364807,158024⟩, ⟨1000000,75106,⟨35697,0,[-500000,1000000]⟩⟩, ⟨364790,-658250,[-500000,1000000]⟩, ⟨-301808,658250,[-547382,1000000]⟩, ⟨-14133,658250,[-574620,1000000],[0],[623617,1000000]⟩)] (by decide +kernel)

theorem strip4 : Excluded 4 0 125000 :=
  (join strip4part0 (join strip4part1 (join strip4part2 (join strip4part3 (join strip4part4 (join strip4part5 (join strip4part6 (join strip4part7 strip4part8))))))))

end GapSeven

/-
Adapted from the normalization and quadratic-form argument of
@bigdegenenergy's Erdős 128 reduction #393591 (Apache-2.0).
We retain the actual number of edges across each consecutive pair of
fibers, using the product of the sizes only as an upper bound. A normalized
cut of mass at least one half meets the original integer threshold even
when the graph has odd order.
-/

namespace GapFloor

theorem finish (H : GapSeven.Obstruction) (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) :
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  0 < n → 9*e ≤ n^2 → (∑ j,m j)=n → (∀ j,0 < s j) →
  0 < a → a ≤ b → 200*b < 69*n → n < 2*(a+b) → 8*(a+b) < 5*n →
  (∀ j,2*(b+s j+s (j+2)) ≤ n) →
  (∀ x y,B x y=B y x) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,¬(j+1=l∨l+1=j) → B (.inr j) (.inr l)=0) →
  (∀ j,B (.inr j) (.inr (j+1)) ≤ s j*s (j+1)) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False := by
  dsimp only
  intro hn hehi hmass hpos ha hab hbu hroot hhi hpair sym hdiag hcycle hcap hedge hcut
  let N : ℚ := n
  let a₀ : ℕ := m (.inl 0)
  let b₀ : ℕ := m (.inl 1)
  let s₀ (j : Fin 7) : ℕ := m (.inr j)
  let Z : ℕ := B (.inl 0) (.inl 1)
  let U (j : Fin 7) : ℕ := B (.inl 0) (.inr j)
  let V (j : Fin 7) : ℕ := B (.inl 1) (.inr j)
  let F (j : Fin 7) : ℕ := B (.inr j) (.inr (j+1))
  let a : ℚ := a₀/N
  let b : ℚ := b₀/N
  let s (j : Fin 7) : ℚ := s₀ j/N
  let z : ℚ := Z/N^2
  let L (j : Fin 7) : ℚ := U j/N^2
  let R (j : Fin 7) : ℚ := V j/N^2
  let edge (j : Fin 7) : ℚ := F j/N^2
  have Np : 0<N := by dsimp [N]; exact_mod_cast hn
  have N₂ : 0<N^2 := pow_pos Np 2
  have floor_le : ((n/2 : ℕ) : ℚ) ≤ 1/2*N := by
    have h : (2:ℚ)*((n/2 : ℕ) : ℚ) ≤ N := by
      dsimp only [N]
      exact_mod_cast Nat.mul_div_le n 2
    linarith only [h]
  have pa : 0 < a := div_pos (by exact_mod_cast ha) Np
  have pab : a ≤ b := (div_le_div_iff_of_pos_right Np).mpr (by exact_mod_cast hab)
  have pb : b < 69/200 := by
    have h : (200 : ℚ)*(b₀ : ℚ) < 69*N := by dsimp only [N]; exact_mod_cast hbu
    apply (div_lt_iff₀ Np).mpr
    linarith only [h]
  have ablo : (1/2 : ℚ)<a+b := by
    have h : N < 2*((a₀ : ℚ)+(b₀ : ℚ)) := by dsimp only [N]; exact_mod_cast hroot
    simp only [a,b,←add_div,lt_div_iff₀ Np]
    linarith only [h]
  have abhi : a+b < (5/8 : ℚ) := by
    have h : 8*((a₀ : ℚ)+(b₀ : ℚ)) < 5*N := by dsimp only [N]; exact_mod_cast hhi
    simp only [a,b,←add_div,div_lt_iff₀ Np]
    linarith only [h]
  have pair (j : Fin 7) : b+s j+s (j+2) ≤ 1/2 := by
    have h : 2*((b₀ : ℚ)+(s₀ j : ℚ)+(s₀ (j+2) : ℚ)) ≤ N := by
      dsimp only [N]
      exact_mod_cast hpair j
    simp only [b,s,←add_div,div_le_iff₀ Np]
    linarith only [h]
  have cap (j : Fin 7) : edge j ≤ s j*s (j+1) := by
    dsimp only [edge,s]
    rw [div_mul_div_comm, pow_two]
    exact (div_le_div_iff_of_pos_right (mul_pos Np Np)).mpr (by exact_mod_cast hcap j)
  have ep (j : Fin 7) : 0 ≤ edge j := div_nonneg (Nat.cast_nonneg _) N₂.le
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
  -- Only consecutive fibers can contribute. Symmetry identifies the
  -- backwards sum with the forwards sum after a cyclic shift.
  have cycleQuad (w : Fin 7 → ℚ) :
      (∑ j,∑ k,(B (.inr j) (.inr k) : ℚ)*w j*w k) =
        2*(∑ j,(F j : ℚ)*w j*w (j+1)) := by
    let f (j k : Fin 7) := (B (.inr j) (.inr k) : ℚ)*w j*w k
    have entry (j k : Fin 7) : (B (.inr j) (.inr k) : ℚ)*w j*w k =
        (if k=j+1 then f j k else 0)+(if k=j-1 then f j k else 0) := by
      by_cases h : k=j+1
      · subst k
        simp only [if_true, if_neg (distinct j), add_zero, f]
      by_cases h' : k=j-1
      · simp only [if_neg h, if_pos h', zero_add, f]
      have zero := hcycle j k (fun hl => hl.elim (fun t => h t.symm) (fun t => h' ((adj j k).mp t)))
      simp only [if_neg h, if_neg h', zero, Nat.cast_zero, zero_mul, zero_add]
    simp only [entry,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have shift : (∑ j,f j (j-1))=∑ j,f j (j+1) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun j => f j (j-1))]
      apply Finset.sum_congr rfl
      intro j _
      change f (j+1) ((j+1)-1) = f j (j+1)
      simp only [add_sub_cancel_right,f]
      rw [sym (.inr (j+1)) (.inr j)]
      ring
    rw [shift, two_mul]
  have qform (u v : ℚ) (w : Fin 7 → ℚ) :
      let W : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim ![u,v] w
      (∑ x,∑ y,(B x y : ℚ)*W x*W y) =
        2*((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(F j : ℚ)*w j*w (j+1)) := by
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
      z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,edge j*w j*w (j+1) =
        ((Z : ℚ)*u*v+(∑ j,(U j : ℚ)*w j)*u+(∑ j,(V j : ℚ)*w j)*v+
          ∑ j,(F j : ℚ)*w j*w (j+1))/N^2 := by
    simp only [edge,z,L,R,div_mul_eq_mul_div,←Finset.sum_div,←add_div]
  have total : z+(∑ j,L j)+(∑ j,R j)+(∑ j,edge j)=(e : ℚ)/N^2 := by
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
  have denhi : z+(∑ j,L j)+(∑ j,R j)+(∑ j,edge j) ≤ (1/9 : ℚ) := by
    have h : (9:ℚ)*(e : ℚ) ≤ N^2 := by dsimp only [N]; exact_mod_cast hehi
    rw [total,div_le_iff₀ N₂]
    linarith only [h]
  have bad (u v : ℚ) (w : Fin 7 → ℚ) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
      (hw : ∀ j,0 ≤ w j ∧ w j ≤ 1) (hm : 1/2 ≤ a*u+b*v+∑ j,s j*w j) :
      (1/50:ℚ)< z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,edge j*w j*w (j+1) := by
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
  exact H a b z s L R edge ⟨pa,pab,pb,ablo,abhi,mass,spos,pair,cap,ep,denhi,bad⟩

end GapFloor

/-
Adapted from @bigdegenenergy's Erdős 128 reduction #393591 (Apache-2.0).
We use the nine classes given by the two neighborhoods and the seven
fibers of the residual cycle. The specified representatives make all
seven fibers nonempty. Each representative sees two entire fibers,
while an arbitrary vertex can have missing edges to those fibers.
-/

namespace GapSeven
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
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2 := by
  intro V _ G _ u v
  dsimp only
  intro htf hn _ hehi _ _ _ _ hunion _ _ _ hdeg _
    huv hle hheavy hdu _ hsmall _ _ _ _ _
    f _ _ c hcf anchor toCycle _ _ cut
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
  -- The representatives are outside both root neighborhoods. The two
  -- fibers flanking f (j+1) thus fit alongside N v in a small union.
  have hdisjoint (p q : K) (hpq : p ≠ q) : Disjoint (C p) (C q) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      hpq ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hpair (j : Fin 7) : 2*(m (.inl 1)+m (.inr j)+m (.inr (j+2))) ≤ n := by
    have jne : j ≠ j+2 := (by decide : ∀ i : Fin 7, i ≠ i+2) j
    have hdis₁ : Disjoint (C (.inl 1)) (C (.inr j)) := hdisjoint _ _ (by simp)
    have hdis₂ : Disjoint (C (.inl 1) ∪ C (.inr j)) (C (.inr (j+2))) :=
      Finset.disjoint_union_left.mpr
        ⟨hdisjoint _ _ (by simp), hdisjoint _ _ (fun t => jne (Sum.inr.inj t))⟩
    let T := C (.inl 1) ∪ C (.inr j) ∪ C (.inr (j+2))
    have hcard : #T = m (.inl 1)+m (.inr j)+m (.inr (j+2)) := by
      dsimp only [T,m]
      rw [Finset.card_union_of_disjoint hdis₂, Finset.card_union_of_disjoint hdis₁]
    have hsub : (T : Set V) ⊆ N v ∪ N (f (j+1)).1 := by
      intro x hx
      simp only [T, Finset.mem_coe, Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · exact Or.inl ((hCl 1 x).mp hx)
      · obtain ⟨hx', ex⟩ := (hCr j x).mp hx
        apply Or.inr
        apply (anchor ⟨x,hx'⟩ (j+1)).mpr
        exact Or.inr (by rw [ex])
      · obtain ⟨hx', ex⟩ := (hCr (j+2) x).mp hx
        apply Or.inr
        apply (anchor ⟨x,hx'⟩ (j+1)).mpr
        exact Or.inl (by rw [ex]; exact (by decide : ∀ i : Fin 7, i+1 = i+2-1) j)
    have hbound := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, hcard] at hbound
    have hnon : ¬ G.Adj v (f (j+1)).1 := fun e => (f (j+1)).2.2 (Or.inr e)
    exact (Nat.mul_le_mul_left 2 hbound).trans (hunion v _ hnon).le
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
  -- No completeness assumption is needed. An off-cycle entry is zero,
  -- and every forward entry is bounded by the size of its rectangle.
  have hcycle (j l : Fin 7) (h : ¬(j+1=l ∨ l+1=j)) : B (.inr j) (.inr l)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy hadj
    obtain ⟨hx', ex⟩ := (hCr j x).mp hx
    obtain ⟨hy', ey⟩ := (hCr l y).mp hy
    apply h
    simpa only [ex,ey] using toCycle ⟨x,hx'⟩ ⟨y,hy'⟩ hadj
  have hcap (j : Fin 7) : B (.inr j) (.inr (j+1)) ≤ m (.inr j)*m (.inr (j+1)) := by
    calc
      B (.inr j) (.inr (j+1)) ≤ ∑ _x ∈ C (.inr j), m (.inr (j+1)) := by
        exact Finset.sum_le_sum fun x _ => Finset.card_filter_le _ (G.Adj x)
      _ = m (.inr j)*m (.inr (j+1)) := by simp [m]
  have hrow (j : K) : (∑ l, B j l) = ∑ x∈C j, d x :=
    part_row_eq G g j
  have hedgeSum : (∑ j,∑ l,B j l)=2*G.edgeSet.ncard := by
    rw [show (∑ j,∑ l,B j l)=∑ x : V,d x by
      simp_rw [hrow]; exact (sum_fibers_gen g d).symm]
    exact (two_mul_edgeSet_ncard G).symm
  have hcut (w : K → ℚ) (hw : ∀ j,0 ≤ w j∧w j ≤ 1)
      (hmass : (↑(n/2) : ℚ) ≤ ∑ j,(m j : ℚ)*w j) :
      (n : ℚ)^2 < 25*∑ j,∑ l,(B j l : ℚ)*w j*w l := by
    have h := cut (w ∘ g) (fun x => hw (g x))
      (by simpa only [Function.comp_apply, part_weight_mass g w] using hmass)
    simpa only [Function.comp_apply, part_weight_quad G g w] using h
  have ha : m (.inl 0)=d u := hl 0
  have hb' : m (.inl 1)=d v := hl 1
  change 93*n < 500*d u at hdu
  have hv : 200*d v < 69*n := hdeg v
  have hn' : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  exfalso
  refine GapFloor.finish H n G.edgeSet.ncard m B hn' hehi hm hspos
    ?_ ?_ ?_ ?_ ?_ hpair hb hdiag hcycle hcap hedgeSum hcut
  · rw [ha]
    omega
  · rw [ha, hb']
    exact hle
  · rw [hb']
    exact hv
  · rw [ha, hb']
    exact hheavy
  · rw [ha, hb']
    exact hsmall

end GapSeven

namespace GapSeven

theorem impossible {D : ℚ} {y f : Fin 7 → ℚ} (N : Norm D y f) : False := by
  have hl : un 0 ≤ D := le_trans (by norm_num [un]) N.hd.le
  have hh : D ≤ un 125000 := N.hu.le.trans (by norm_num [un])
  obtain ⟨Y,F,H,h⟩ := classify N
  rcases h with h|h|h|h|h
  · exact strip0 H h hl hh
  · exact strip1 H h hl hh
  · exact strip2 H h hl hh
  · exact strip3 H h hl hh
  · exact strip4 H h hl hh

theorem obstruction : Obstruction := by
  intro a b z s L R e h
  let D := a+b-1/2
  let Q := (b-a)/2
  have hd : 0 < D := sub_pos.mpr h.hlo
  have hu : D < 1/8 := by unfold D; linarith only [h.hhi]
  have hq : 0 ≤ Q := div_nonneg (sub_nonneg.mpr h.hab) (by norm_num)
  have hm : (∑ i, s i) = 1/2-D := by unfold D; linarith only [h.mass]
  have T : Trials s e D Q := trials h rfl rfl
  have C := localCuts hd hu hq hm h.pos T
  obtain ⟨y,f,N⟩ := normalize h rfl rfl T C (P_pos hd.le hu.le)
    (delta_pair hm) (delta_abs hm h.pos)
  exact impossible N

end GapSeven

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact GapSeven.graph GapSeven.obstruction
