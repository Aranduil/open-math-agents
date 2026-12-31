import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1

-- Reduction two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H3.R1.H3.R2 of step two-ququint-maximal-stabilizer-entropy.R2.H2.R1.H3.R1.H3
-- Credit: @PythonProgrammer77

/-!
# A bounded affine chart and two polynomial tests for two ququints

Credit: @PythonProgrammer77 with OpenAI Codex.
Source: Knipfer et al., arXiv:2607.07197v1, (59).
The parent step is by @Magicalliuning. The centering identity is from
@TheBeems's R2. The pair coordinates and the change to rectangle sums
also occur in my solution of the negative-parity step.

Minimize the homogeneous quotient over the entire space of states.
The local window in the parent step need not contain a global minimum.
Translating a largest coordinate to zero and dividing by it leaves
24 complex entries of modulus at most one. Compactness gives a minimum
in that chart. All directions remain admissible, even at the boundary,
because every nonzero perturbation can be put back in the chart.

H1 asks only about the bottom endpoint 1/13. The Gram matrix on the
even subspace would have to be scalar. The proof of gram_gap uses the
exact squared distance to this matrix, in the original 25 coordinates.

H2 is a test on the open interval. At a candidate f evaluate the
displayed linear and quadratic forms on the 48 real coordinate
directions, and polarize the latter using their pairwise sums.
The witness exists if the linear form is nonzero or the symmetric
matrix has a negative direction. No root of unity or derivative enters
either test. We prove necessity at a minimum by expanding the quartic
Gram entries with an explicit continuous remainder.

Both algebraic exclusions remain open.
-/
namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R2
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset Filter Topology

-- One chart covers a minimizer. The maximum-entry convention compactifies
-- the chart but does not constrain variations, even on its boundary.
private lemma chart (P : (F2 → ℂ) → ℝ) (pc : Continuous P)
    (hom : ∀ (f : F2 → ℂ) (a : F2) (c : ℂ),
      P (fun i => c * f (i+a)) = ‖c‖^8 * P f)
    (N : (F2 → ℂ) → ℝ) (hn : ∀ f, N f = ∑ i, ‖f i‖ ^ 2) :
    ∃ f : F2 → ℂ, f 0 = 1 ∧ (∀ i, ‖f i‖ ≤ 1) ∧ 0 < N f ∧
      ∃ p : ℝ, P f = p * (N f)^4 ∧ ∀ g, p * (N g)^4 ≤ P g := by
  let K : Set (F2 → ℂ) := {f | ∀ i, f i ∈ Metric.closedBall (0:ℂ) 1} ∩ {f | f 0 = 1}
  have ck : IsCompact K :=
    (isCompact_pi_infinite (fun _ => isCompact_closedBall (0:ℂ) 1)).inter_right
      (isClosed_eq (continuous_apply _) continuous_const)
  have ne : K.Nonempty := ⟨fun _ => 1, fun _ => by simp, rfl⟩
  have nc : Continuous N := by
    rw [show N = fun f => ∑ i, ‖f i‖ ^ 2 from funext hn]
    fun_prop
  have pos (f) (hf : f ∈ K) : 0 < N f := by
    rw [hn]
    apply sum_pos' (fun i _ => sq_nonneg _)
    exact ⟨0,mem_univ _,by rw [show f 0 = 1 from hf.2]; simp⟩
  obtain ⟨f,hf,hmin⟩ := ck.exists_isMinOn ne
    (pc.continuousOn.div (nc.pow 4).continuousOn (fun g hg => (pow_pos (pos g hg) 4).ne'))
  let p := P f / N f ^ 4
  refine ⟨f,hf.2,fun i => by simpa using hf.1 i,pos f hf,p,
    (div_mul_cancel₀ _ (pow_pos (pos f hf) 4).ne').symm,?_⟩
  intro g
  obtain ⟨a,_,hmax⟩ := exists_max_image univ (fun i => ‖g i‖) univ_nonempty
  by_cases h : g a = 0
  · have gz (i) : g i = 0 := norm_le_zero_iff.mp (by simpa [h] using hmax i (mem_univ i))
    have pg : P g = 0 := by
      have e := hom g 0 0
      rw [show (fun i => (0:ℂ) * g (i+0)) = g from funext (fun i => by simp [gz])] at e
      simpa using e
    simp [pg, hn, gz]
  let c := (g a)⁻¹
  let u := fun i => c * g (i+a)
  have hu : u ∈ K := by
    refine ⟨fun i => ?_,by simp [u, c, inv_mul_cancel₀ h]⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr h), mul_one]
    exact hmax _ (mem_univ _)
  have nu : N u = ‖c‖^2 * N g := by
    simp only [hn, u, norm_mul, mul_pow, ← Finset.mul_sum]
    rw [show (∑ i, ‖g (i+a)‖^2) = ∑ i, ‖g i‖^2 from
      Equiv.sum_comp (Equiv.addRight a) (fun i => ‖g i‖^2)]
  have b : p ≤ P u / N u ^ 4 := hmin hu
  have e := (le_div_iff₀ (pow_pos (pos u hu) 4)).mp b
  rw [nu, show P u = _ from hom g a c] at e
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr (inv_ne_zero h)) 8)
  convert e using 1
  ring

private lemma coefficients (b c : ℝ) (r : ℝ → ℝ) (hr : Continuous r)
    (good : ∀ t : ℝ, 0 ≤ t*b + t^2*c + t^3*r t) : b = 0 ∧ 0 ≤ c := by
  have lim (u : ℝ → ℝ) (hc : Continuous u) (h : ∀ t, 0 < t → 0 ≤ u t) : 0 ≤ u 0 := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    exact Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => h t ht)
  have hb := lim (fun t => b + t*c + t^2*r t) (by fun_prop) (by
    intro t ht
    apply nonneg_of_mul_nonneg_right _ ht
    linarith only [good t])
  have hb' := lim (fun t => -b + t*c - t^2*r (-t)) (by fun_prop) (by
    intro t ht
    apply nonneg_of_mul_nonneg_right _ ht
    linarith only [good (-t)])
  simp only [zero_mul, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero,
    sub_zero] at hb hb'
  have h : b = 0 := by linarith
  subst b
  have hc := lim (fun t => c + t*r t) (by fun_prop) (by
    intro t ht
    apply nonneg_of_mul_nonneg_right _ (pow_pos ht 2)
    linarith only [good t])
  exact ⟨rfl, by simpa using hc⟩

private lemma add_expansions {ι : Type} [Fintype ι] (A B C : ι → ℝ) (F : ℝ → ι → ℝ)
    (h : ∀ i, ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      F t i = A i + t*B i + t^2*C i + t^3*R t) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      (∑ i, F t i) = (∑ i, A i) + t*(∑ i, B i) + t^2*(∑ i, C i) + t^3*R t := by
  choose R hR hE using h
  refine ⟨fun t => ∑ i, R i t, by fun_prop, fun t => ?_⟩
  simp only [hE, sum_add_distrib, ← Finset.mul_sum]

private lemma power_expansion (a b c : ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      (a+t*b+t^2*c)^4 = a^4 + t*(4*a^3*b) + t^2*(6*a^2*b^2 + 4*a^3*c) + t^3*R t := by
  refine ⟨fun t => 12*a^2*b*c + 6*t*a^2*c^2 + 4*a*(b+t*c)^3 +
    t*(b+t*c)^4, by fun_prop,fun t => ?_⟩
  ring

private lemma norm_expansion (a b c d e : ℂ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
    ‖a + (t:ℂ)*b + (t:ℂ)^2*c + (t:ℂ)^3*d + (t:ℂ)^4*e‖^2 =
      ‖a‖^2 + t*(2*(star a * b).re) + t^2*(‖b‖^2 + 2*(star a * c).re) + t^3*R t := by
  let u (t : ℝ) := c + (t:ℂ) * (d + (t:ℂ)*e)
  let v (t : ℝ) := d + (t:ℂ)*e
  refine ⟨fun t => 2*(star a * v t).re + 2*(star b * u t).re + t*‖u t‖^2,
    by unfold u v; fun_prop,fun t => ?_⟩
  have h : a + (t:ℂ)*b + (t:ℂ)^2*c + (t:ℂ)^3*d + (t:ℂ)^4*e =
      a + (t:ℂ)*b + (t:ℂ)^2*u t := by unfold u; ring
  rw [h]
  have h' : (star a * u t).re = (star a * c).re + t * (star a * v t).re := by
    rw [show star a * u t = star a * c + (t:ℂ)*(star a * v t) from by unfold u v; ring,
      Complex.add_re, Complex.re_ofReal_mul]
  have h'' (w : ℂ) :
      ‖a + (t:ℂ)*b + (t:ℂ)^2*w‖^2 =
        ‖a‖^2 + t*(2*(star a*b).re) + t^2*(‖b‖^2 + 2*(star a*w).re)
          + t^3*(2*(star b*w).re + t*‖w‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h'', h']
  ring

-- The first three coefficients of the column Gram matrix.
private lemma gram_expansion (a b c d e h : F2 → ℂ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
    ‖∑ x, star (a x + (t:ℂ)*b x + (t:ℂ)^2*c x) *
      (d x + (t:ℂ)*e x + (t:ℂ)^2*h x)‖^2 =
      let G := ∑ x, star (a x)*d x
      let L := ∑ x, (star (b x)*d x + star (a x)*e x)
      let M := ∑ x, (star (c x)*d x + star (b x)*e x + star (a x)*h x)
      ‖G‖^2 + t*(2*(star G * L).re) + t^2*(‖L‖^2 + 2*(star G*M).re) + t^3 * R t := by
  obtain ⟨R,hr,r⟩ := norm_expansion (∑ x, star (a x)*d x)
    (∑ x, (star (b x)*d x + star (a x)*e x))
    (∑ x, (star (c x)*d x + star (b x)*e x + star (a x)*h x))
    (∑ x, (star (c x)*e x + star (b x)*h x)) (∑ x, star (c x)*h x)
  refine ⟨R,hr,fun t => ?_⟩
  dsimp only
  rw [← r t]
  congr 2
  simp only [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Complex.star_def, map_add, map_mul, map_pow, Complex.conj_ofReal]
  ring

private lemma mass_line (f g : F2 → ℂ) (t : ℝ) :
    (∑ x, ‖f x + (t:ℂ)*g x‖^2) = (∑ x, ‖f x‖^2) +
      t*(∑ x, 2*(star (f x)*g x).re) + t^2*(∑ x, ‖g x‖^2) := by
  simp only [Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

set_option maxHeartbeats 1600000 in
private lemma variations
    (B : (F2 → ℂ) → F2 → F2 → ℂ) (hb : ∀ f x i, B f x i = f (x+i) * f (x-i))
    (G : (F2 → ℂ) → F2 → F2 → ℂ) (hg : ∀ f i j, G f i j = ∑ x, star (B f x i) * B f x j)
    (P : (F2 → ℂ) → ℝ) (hp : ∀ f, P f = ∑ i, ∑ j, ‖G f i j‖^2)
    (N : (F2 → ℂ) → ℝ) (hn : ∀ f, N f = ∑ i, ‖f i‖^2)
    (f : F2 → ℂ) (p : ℝ) (eq : P f = p * (N f)^4)
    (global : ∀ u, p * (N u)^4 ≤ P u) (g : F2 → ℂ) :
    let A := fun x i => g (x+i)*f (x-i) + f (x+i)*g (x-i)
    let L := fun i j => ∑ x, (star (A x i)*B f x j + star (B f x i)*A x j)
    let M := fun i j => ∑ x, (star (B g x i)*B f x j + star (A x i)*A x j +
      star (B f x i)*B g x j)
    let b := ∑ x, 2*(star (f x)*g x).re
    (∑ i, ∑ j, 2*(star (G f i j)*L i j).re) = p*(4*(N f)^3*b) ∧
    p*(6*(N f)^2*b^2+4*(N f)^3*N g) ≤
      ∑ i, ∑ j, (‖L i j‖^2 + 2*(star (G f i j)*M i j).re) := by
  intro A L M b
  let u (t : ℝ) := fun x => f x + (t:ℂ)*g x
  let D := fun i j => 2*(star (G f i j)*L i j).re
  let E := fun i j => ‖L i j‖^2 + 2*(star (G f i j)*M i j).re
  have Bline (t : ℝ) (x i : F2) : B (u t) x i =
      B f x i + (t:ℂ)*A x i + (t:ℂ)^2*B g x i := by
    simp only [hb, A, u]
    ring
  have ex : ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
      P (u t) = P f + t*(∑ i, ∑ j, D i j) + t^2*(∑ i, ∑ j, E i j) + t^3*R t := by
    simp only [hp]
    apply add_expansions (fun i => ∑ j, ‖G f i j‖^2) (fun i => ∑ j, D i j)
      (fun i => ∑ j, E i j) (fun t i => ∑ j, ‖G (u t) i j‖^2)
    intro i
    apply add_expansions (fun j => ‖G f i j‖^2) (D i) (E i) (fun t j => ‖G (u t) i j‖^2)
    intro j
    simp only [D,E,hg,Bline]
    exact gram_expansion (fun x => B f x i) (fun x => A x i) (fun x => B g x i)
      (fun x => B f x j) (fun x => A x j) (fun x => B g x j)
  obtain ⟨R,hR,r⟩ := ex
  obtain ⟨S,hS,s⟩ := power_expansion (N f) b (N g)
  have nu (t : ℝ) : N (u t) = N f + t*b + t^2*N g := by
    simp only [hn]
    exact mass_line f g t
  have h := coefficients ((∑ i, ∑ j, D i j) - p*(4*(N f)^3*b))
      ((∑ i, ∑ j, E i j) - p*(6*(N f)^2*b^2+4*(N f)^3*N g)) (fun t => R t - p*S t)
      (by fun_prop) (by
    intro t
    have h := global (u t)
    rw [nu, s, r, eq] at h
    linarith only [h])
  exact ⟨sub_eq_zero.mp h.1, sub_nonneg.mp h.2⟩
private lemma fixed (x : F2) : -x = x ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact (by decide : ∀ a : ZMod 5, -a = a → a = 0) (x i) (congrFun h i)
  · rintro rfl; simp
lemma normProd (a : ℂ) : star a * a = (↑(‖a‖^2) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
lemma rotate {A : Type} [AddCommMonoid A] (F : F2 → F2 → A) :
    (∑ x, ∑ y, F (x+y) (x-y)) = ∑ x, ∑ y, F x y := by
  let e : F2 × F2 ≃ F2 × F2 := {
    toFun p := (p.1 + p.2, p.1 - p.2)
    invFun p := (3 • (p.1 + p.2), 3 • (p.1 - p.2))
    left_inv p := by
      ext i
      · exact (by decide : ∀ a b : ZMod 5, 3 • (a+b+(a-b)) = a) (p.1 i) (p.2 i)
      · exact (by decide : ∀ a b : ZMod 5, 3 • (a+b-(a-b)) = b) (p.1 i) (p.2 i)
    right_inv p := by
      ext i
      · exact (by decide : ∀ a b : ZMod 5, 3 • (a+b)+3 • (a-b) = a) (p.1 i) (p.2 i)
      · exact (by decide : ∀ a b : ZMod 5, 3 • (a+b)-3 • (a-b) = b) (p.1 i) (p.2 i)
  }
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
    e.sum_comp (fun p => F p.1 p.2)

set_option maxHeartbeats 1100000 in
private lemma gram_gap
    (f : F2 → ℂ) (B : F2 → F2 → ℂ) (hb : ∀ x i, B x i = f (x+i)*f (x-i))
    (G : F2 → F2 → ℂ) (hg : ∀ i j, G i j = ∑ x, star (B x i)*B x j)
    (N : ℝ) (hn : N = ∑ i, ‖f i‖^2)
    (neq : ¬ ∀ i j, 26*G i j = (↑(N^2):ℂ) *
      ((if j = i then 1 else 0) + (if j = -i then 1 else 0))) :
    52 * N^4 < 676 * (∑ i, ∑ j, ‖G i j‖^2) := by
  let T := fun i j : F2 => (if j = i then (1:ℝ) else 0) + (if j = -i then 1 else 0)
  have tr : (∑ i, (G i i).re) = N^2 := by
    simp only [hg, normProd, ← Complex.ofReal_sum, Complex.ofReal_re, hb, norm_mul, mul_pow]
    rw [sum_comm, rotate (fun x i => ‖f x‖^2 * ‖f i‖^2)]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hn, sq]
  have ev (i : F2) : G i (-i) = G i i := by
    have e (x) : B x (-i) = B x i := by rw [hb, hb, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
    simp only [hg, e]
  have pair : (∑ i, ∑ j, (G i j).re * T i j) = 2 * N^2 := by
    simp only [T, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
      if_true, ev, tr, two_mul]
  have wt : (∑ i, ∑ j, (T i j)^2) = 52 := by
    have row (i) : (∑ j, (T i j)^2) = 2 + (if i = 0 then 2 else 0) := by
      simp only [T, add_sq, ite_pow, one_pow,
        mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true, fixed]
      split <;> norm_num
    simp only [row, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, sum_ite_eq',
      mem_univ, if_true]
    norm_num [F2,ZMod.card]
  let err := fun i j => ‖26*G i j - (↑(N^2):ℂ)*↑(T i j)‖^2
  have h : 0 < ∑ i, ∑ j, err i j := by
    have ne : ¬ ∀ i j, 26*G i j = (↑(N^2):ℂ)*↑(T i j) := by
      simpa only [T, Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero] using neq
    push Not at ne
    obtain ⟨i,j,d⟩ := ne
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => sq_nonneg _) ⟨i,mem_univ _,?_⟩
    exact sum_pos' (fun j _ => sq_nonneg _) ⟨j,mem_univ _,pow_pos (norm_pos_iff.mpr
      (sub_ne_zero.mpr d)) 2⟩
  have expand (i j) : err i j = 676*‖G i j‖^2 - (52*N^2)*((G i j).re*T i j) +
      N^4*(T i j)^2 := by
    simp only [err, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, pair, wt] at h
  linarith only [h]

-- The exact uniform Gram question on the even subspace.
def H1 : Prop :=
  ∀ f : F2 → ℂ, f 0 = 1 → (∀ i, ‖f i‖ ≤ 1) →
    let N := ∑ i, ‖f i‖^2
    let B := fun x i => f (x+i)*f (x-i)
    let G := fun i j => ∑ x, star (B x i)*B x j
    ¬ ∀ i j, 26*G i j = (↑(N^2):ℂ) *
      ((if j = i then 1 else 0) + (if j = -i then 1 else 0))

-- Exclude the open interval by finding a descent direction. The first
-- or the second coefficient must fail its necessary minimum condition.
def H2 : Prop :=
  ∀ f : F2 → ℂ, f 0 = 1 → (∀ i, ‖f i‖ ≤ 1) →
    let N := ∑ i, ‖f i‖^2
    let B := fun x i => f (x+i)*f (x-i)
    let G := fun i j => ∑ x, star (B x i)*B x j
    ∀ p : ℝ, 1/13 < p → p < 49/625 → (∑ i, ∑ j, ‖G i j‖^2) = p*N^4 →
    ∃ g : F2 → ℂ, g 0 = 0 ∧
      let A := fun x i => g (x+i)*f (x-i) + f (x+i)*g (x-i)
      let C := fun x i => g (x+i)*g (x-i)
      let L := fun i j => ∑ x, (star (A x i)*B x j + star (B x i)*A x j)
      let M := fun i j => ∑ x, (star (C x i)*B x j + star (A x i)*A x j + star (B x i)*C x j)
      let b := ∑ x, 2*(star (f x)*g x).re
      (∑ i, ∑ j, 2*(star (G i j)*L i j).re) ≠ p*(4*N^3*b) ∨
        (∑ i, ∑ j, (‖L i j‖^2 + 2*(star (G i j)*M i j).re)) <
        p*(6*N^2*b^2+4*N^3*(∑ i, ‖g i‖^2))

section

set_option maxHeartbeats 1800000 in
lemma from_chart (uniform : H1) (descent : H2) (ψ : F2 → ℂ) (norm : IsNormalized ψ) :
    let B := fun x i => ψ (x+i)*ψ (x-i)
    49/625 ≤ ∑ i, ∑ j, ‖∑ x, star (B x i)*B x j‖^2 := by
  let N (f : F2 → ℂ) := ∑ i, ‖f i‖^2
  let B (f : F2 → ℂ) (x i : F2) := f (x+i)*f (x-i)
  let G (f : F2 → ℂ) (i j : F2) := ∑ x, star (B f x i)*B f x j
  let P (f : F2 → ℂ) := ∑ i, ∑ j, ‖G f i j‖^2
  have pc : Continuous P := by unfold P G B; fun_prop
  have hom (f : F2 → ℂ) (a : F2) (c : ℂ) :
      P (fun i => c * f (i+a)) = ‖c‖^8 * P f := by
    have ge (i j : F2) : G (fun i => c * f (i+a)) i j =
        (star c)^2 * c^2 * G f i j := by
      simp only [G, Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.addRight a)
      intro x
      change star (c*f (x+i+a)*(c*f (x-i+a))) * (c*f (x+j+a)*(c*f (x-j+a))) =
        _ * (star (f (x+a+i)*f (x+a-i)) * (f (x+a+j)*f (x+a-j)))
      rw [show x+i+a = x+a+i by abel,show x-i+a = x+a-i by abel,
        show x+j+a = x+a+j by abel,show x-j+a = x+a-j by abel]
      simp only [star_mul]
      ring
    simp only [P,ge,norm_mul,norm_pow,norm_star, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  obtain ⟨f,h0,hb,hN,p,eq,hmin⟩ := chart P pc hom N (fun _ => rfl)
  have low : 1/13 < p := by
    have h : 52*N f^4 < 676*P f := gram_gap f (B f) (by intros; rfl) (G f)
      (by intros; rfl) (N f) rfl (uniform f h0 hb)
    rw [eq] at h
    apply lt_of_mul_lt_mul_right _ (pow_pos hN 4).le
    linarith only [h]
  have high : 49/625 ≤ p := by
    by_contra! h
    obtain ⟨g,_,bad⟩ := descent f h0 hb p low h eq
    have both := variations B (by intros; rfl) G (by intros; rfl) P (fun _ => rfl)
      N (fun _ => rfl) f p eq hmin g
    exact bad.elim (fun e => e both.1) (fun e => (not_lt.mpr both.2) e)
  have h := hmin ψ
  rw [show N ψ = 1 from norm, one_pow, mul_one] at h
  exact high.trans h

set_option maxHeartbeats 1000000 in
private lemma to_rectangles (uniform : H1) (descent : H2) (ψ : F2 → ℂ) (norm : IsNormalized ψ)
    (R : F2 → F2 → ℂ) (hr : ∀ u w, R u w =
      ∑ x, star (ψ (x+w+u)) * ψ (x+w) * (ψ (x+u) * star (ψ x))) :
    49/625 ≤ ∑ u, ∑ w, ‖R u w‖^2 := by
  let B := fun (x i : F2) => ψ (x+i)*ψ (x-i)
  have e (i j : F2) : (∑ x, star (B x i)*B x j) = R (i-j) (i+j) := by
    rw [hr]
    apply Fintype.sum_equiv (Equiv.addRight (-i))
    intro x
    rw [show (Equiv.addRight (-i)) x = x+(-i) by rfl,
      show x+(-i)+(i+j)+(i-j) = x+i by abel,
      show x+(-i)+(i+j) = x+j by abel,show x+(-i)+(i-j) = x-j by abel,
      ← sub_eq_add_neg]
    simp only [B, star_mul]
    ring
  have h : 49/625 ≤ ∑ i, ∑ j, ‖∑ x, star (B x i)*B x j‖^2 :=
    from_chart uniform descent ψ norm
  simp only [e] at h
  rw [rotate (fun u w => ‖R w u‖^2),sum_comm] at h
  exact h
-- Centering calculation from @TheBeems's reduction R2.
private theorem center (S : Finset F2) (hS : S.card = 24) (C : F2 → ℝ)
    (c : ℝ) (mass : ∑ u ∈ S, C u = 1 - c) :
    c^2 + 2 * (∑ u ∈ S, C u ^ 2) =
      49 / 625 - 13 / 12 * (c - 1 / 25) * (37 / 325 - c) +
        2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2) := by
  let a := (1 - c) / 24
  have expand : (∑ u ∈ S, (C u - a) ^ 2) =
      (∑ u ∈ S, C u ^ 2) - (2 * a) * (1 - c) + 24 * a ^ 2 := by
    calc
      _ = ∑ u ∈ S, (C u ^ 2 - (2 * a) * C u + a ^ 2) := by
        apply sum_congr rfl
        intro u _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, mass, sum_const, hS]
        norm_num
  unfold a at expand
  rw [expand]
  ring


set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1.H3 := by
  intro u d ψ hn S W A sym C c V D E diag γ _ _ _ _ _ _ _ _
  let R := fun u w : F2 => ∑ x, star (ψ (x+w+u)) * ψ (x+w) * (ψ (x+u) * star (ψ x))
  have lower := to_rectangles u d ψ hn R (by intros; rfl)
  have axis (a : F2) : ‖R a 0‖^2 = C a ^ 2 ∧ ‖R 0 a‖^2 = C a ^ 2 := by
    have t : R a 0 = ↑(C a) ∧ R 0 a = ↑(C a) := by
      simp only [R, C, Complex.ofReal_sum, Complex.ofReal_mul, ← normProd, add_zero]
      constructor <;> apply sum_congr rfl <;> intro x _ <;> ring
    simp only [t.1, t.2, Complex.norm_real, Real.norm_eq_abs, sq_abs, and_self]
  have mass : (∑ u ∈ S, C u) = 1 - c := by
    have s : (∑ u, C u) = 1 := by
      unfold C
      rw [sum_comm]
      calc
        _ = ∑ x, ‖ψ x‖^2 := by
          apply sum_congr rfl
          intro x _
          rw [← Finset.sum_mul]
          have k : ∑ u, ‖ψ (x+u)‖^2 = 1 :=
            (Equiv.sum_comp (Equiv.addLeft x) (fun a => ‖ψ a‖^2)).trans hn
          rw [k, one_mul]
        _ = 1 := hn
    rw [← s, ← Finset.sum_erase_add _ _ (mem_univ (0 : F2)), add_sub_cancel_right]
  have mid : c^2 + 2 * (∑ u ∈ S, C u ^ 2) = 49/625 - D + V :=
    center S (by simp [S,F2,ZMod.card]) C c mass
  let F := fun u w => ‖R u w‖^2
  have r (u : F2) : (∑ w, F u w) = (∑ w ∈ S, F u w) + C u ^2 := by
    rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F2)), ← (axis u).1]
  have e : (∑ w ∈ S, F 0 w) = ∑ w ∈ S, C w ^2 :=
    sum_congr rfl fun w _ => (axis w).2
  change 49/625 ≤ ∑ u, ∑ w, F u w at lower
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : F2))] at lower
  simp_rw [r] at lower
  rw [sum_add_distrib, e] at lower
  change 49/625 ≤ (E + (∑ u ∈ S, C u^2)) + ((∑ u ∈ S, C u^2) + c^2) at lower
  linarith only [lower,mid]

end

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1_H3_R2
