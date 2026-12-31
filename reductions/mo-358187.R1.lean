import OMAStatements.S_mo_358187

-- Reduction mo-358187.R1 of Again, polynomial bijection $f:{\mathbb Q}\times{\mathbb Q}\times{\mathbb Q}\to {\mathbb Q}$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_358187_R1

/- Restrict the output parameter by a sequence of degree-two rational maps.
The strategy of studying preimages under covers is inspired by Tao and
Bresciani (arXiv 2101.01090). Their conditional binary results are not
used as theorems here. The two density questions below remain open in
this argument. We use only the stated specialization property in the
one-dimensional case. -/

open Function Polynomial Filter

/-- First restriction, in three variables. We have excluded low degree, a local
obstruction on ternary outer factors at each good prime, and factorizations through
a binary injection. Seek just one nonzero polynomial vanishing on the input
points over a suitable set of values. A list acts from left to right by the
maps u ↦ a + 1/(u² + b), using the usual Lean convention for inversion at zero. -/
def H1 : Prop :=
  ∀ f : MvPolynomial (Fin 3) ℚ,
    Injective (fun x => MvPolynomial.eval x f) →
    3 ≤ f.totalDegree →
    (∀ (g : MvPolynomial (Fin 3) ℚ) (h : Fin 3 → MvPolynomial (Fin 3) ℚ),
      (∀ x, MvPolynomial.eval x f = MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g) →
      2 ≤ g.totalDegree → ∀ p : ℕ, p.Prime → (∀ d, padicNorm p (MvPolynomial.coeff d g) ≤ 1) →
      ∃ y : Fin 3 → ℚ, (∀ i, padicNorm p (y i) ≤ 1) ∧ (∃ i, padicNorm p (y i) = 1) ∧
        padicNorm p (MvPolynomial.eval y (MvPolynomial.homogeneousComponent g.totalDegree g)) < 1) →
    (∀ (g : MvPolynomial (Fin 2) ℚ) (h : Fin 2 → MvPolynomial (Fin 3) ℚ),
      Injective (fun z => MvPolynomial.eval z g) →
      ∃ x, MvPolynomial.eval x f ≠ MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g) →
    ∃ (L : List (ℚ × ℚ)) (P : MvPolynomial (Fin 3) ℚ), P ≠ 0 ∧
      ∀ (t : ℚ) (x : Fin 3 → ℚ),
        MvPolynomial.eval x f = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
        MvPolynomial.eval x P = 0

/-- On a proper algebraic locus, if one coordinate and the parameter are
still Zariski dense in the plane, a further restriction gains a new relation.
The last witness requires the relation to be genuinely new on rational points. -/
def H2 : Prop :=
  ∀ (f : MvPolynomial (Fin 3) ℚ) (L : List (ℚ × ℚ)),
    Injective (fun x => MvPolynomial.eval x f) →
    (∃ P : MvPolynomial (Fin 3) ℚ, P ≠ 0 ∧
      ∀ (t : ℚ) (x : Fin 3 → ℚ),
        MvPolynomial.eval x f = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
        MvPolynomial.eval x P = 0) →
    (∃ i : Fin 3, ∀ R : Polynomial ℚ[X], R ≠ 0 →
      ∃ (t : ℚ) (x : Fin 3 → ℚ),
        MvPolynomial.eval x f = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t ∧
        (R.map (evalRingHom t)).eval (x i) ≠ 0) →
    ∃ (N : List (ℚ × ℚ)) (Q : MvPolynomial (Fin 3) ℚ),
      (∀ (t : ℚ) (x : Fin 3 → ℚ),
        MvPolynomial.eval x f = (N ++ L).foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
        MvPolynomial.eval x Q = 0) ∧
      ∃ (t : ℚ) (x : Fin 3 → ℚ),
        MvPolynomial.eval x f = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t ∧
        MvPolynomial.eval x Q ≠ 0

/-- A root formulation of Hilbert irreducibility over the rational line.
At infinitely many specializations all rational roots come from a finite list of
rational functions. The index set may be empty. A route is to specialize
the nonlinear irreducible factors simultaneously and avoid degree drops. -/
def H3 : Prop :=
  ∀ R : Polynomial ℚ[X], R ≠ 0 →
    ∃ (n : ℕ) (p q : Fin n → ℚ[X]), (∀ j, q j ≠ 0) ∧
      ∃ᶠ t in cofinite, ∀ y : ℚ, (R.map (evalRingHom t)).eval y = 0 →
        ∃ j, y = (p j).eval t / (q j).eval t

/-- A quadratic has a reflection symmetry. A nonconstant affine restriction
already takes the value of every point off the line. -/
lemma line_obstruction (F : (Fin 3 → ℚ) → ℚ) (hi : Injective F)
    (u v : Fin 3 → ℚ) (i : Fin 3) (hv : v i ≠ 0) (a b c : ℚ)
    (h : ∀ t : ℚ, F (fun j => u j + v j * t) = a * t ^ 2 + b * t + c) : False := by
  have inj : Injective (fun t : ℚ => a * t ^ 2 + b * t + c) := by
    intro t s he
    have hu := congrFun (hi ((h t).trans (he.trans (h s).symm))) i
    exact mul_left_cancel₀ hv (add_left_cancel hu)
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · exact zero_ne_one (inj (a₁ := 0) (a₂ := 1) (by simp [hb]))
    obtain ⟨j, hj⟩ := exists_ne i
    let w : Fin 3 → ℚ := fun k => if k = i then u k else u k + 1
    let t := (F w - c) / b
    have hw : (fun k => u k + v k * t) = w := by
      apply hi
      rw [h]
      dsimp [t]
      field_simp
      ring
    have ht : t = 0 := by
      have eq := congrFun hw i
      simp [w, hv] at eq
      exact eq
    have eq := congrFun hw j
    simp [w, hj, ht] at eq
  · let r := -b / (2*a)
    have he : r - 1 = r + 1 := by
      apply inj
      dsimp [r]
      field_simp
      ring
    linarith

/-- Write p(t) in the basis 1, t over the ring generated by t²+a. -/
lemma split_sq (p : ℚ[X]) (a : ℚ) :
    ∃ A B : ℚ[X], ∀ t : ℚ, p.eval t = A.eval (t ^ 2 + a) + t * B.eval (t ^ 2 + a) := by
  induction p using Polynomial.induction_on with
  | C k =>
    exact ⟨C k, 0, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, B, h⟩ := hp
    obtain ⟨E, G, k⟩ := hq
    exact ⟨A + E, B + G, fun t => by simp only [eval_add, h, k]; ring⟩
  | monomial n k ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨(X - C a) * B, A, fun t => ?_⟩
    rw [pow_succ, ← mul_assoc, eval_mul, h]
    simp only [eval_X, eval_mul, eval_sub, eval_C]
    ring

lemma eventually_ne_zero {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ t in cofinite, p.eval t ≠ 0 :=
  Polynomial.eventually_cofinite_not_isRoot hp

/-- Rational functions fixed by t ↦ -t descend through t²+a.
Multiplying by the conjugate denominator also handles a zero even part. -/
lemma descend_fraction (a : ℚ) (p q : ℚ[X]) (hq : q ≠ 0)
    (he : ∀ᶠ t in cofinite, p.eval t / q.eval t = p.eval (-t) / q.eval (-t)) :
    ∃ r s : ℚ[X], s ≠ 0 ∧ ∀ᶠ t in cofinite,
      p.eval t / q.eval t = r.eval (t^2+a) / s.eval (t^2+a) := by
  obtain ⟨A, B, hp⟩ := split_sq p a
  obtain ⟨E, G, hk⟩ := split_sq q a
  let r := A * E - (X - C a) * B * G
  let s := E ^ 2 - (X - C a) * G ^ 2
  have ds (t : ℚ) : s.eval (t^2+a) = q.eval t * q.eval (-t) := by
    simp only [s, eval_sub, eval_pow, eval_mul, eval_X, eval_C, hk, neg_sq]
    ring
  have nr (t : ℚ) : 2 * r.eval (t^2+a) = p.eval t * q.eval (-t) + p.eval (-t) * q.eval t := by
    simp only [r, eval_sub, eval_mul, eval_X, eval_C, hk, hp, neg_sq]
    ring
  have nn := (eventually_ne_zero hq).and
    ((neg_injective (G := ℚ)).tendsto_cofinite.eventually (eventually_ne_zero hq))
  refine ⟨r, s, ?_, ?_⟩
  · obtain ⟨t, ht, ht'⟩ := nn.exists
    intro hs
    have eq := ds t
    rw [hs, eval_zero] at eq
    exact mul_ne_zero ht ht' eq.symm
  · filter_upwards [nn, he] with t ht hh
    obtain ⟨h₁, h₂⟩ := ht
    rw [ds, div_eq_div_iff h₁ (mul_ne_zero h₁ h₂)]
    have heq := (div_eq_div_iff h₁ h₂).mp hh
    have heqr : p.eval t * q.eval (-t) = r.eval (t^2+a) := by linarith [nr t]
    rw [← heqr]
    ring

/-- On two parallel lines the second coordinate of an inverse would be
identically zero and identically one on two infinite sets of values. -/
lemma no_section (F : (Fin 3 → ℚ) → ℚ) (hi : Injective F)
    (p q : Fin 3 → ℚ[X]) (hq : ∀ i, q i ≠ 0)
    (h : ∀ᶠ t in cofinite, F (fun i => (p i).eval t / (q i).eval t) = t) : False := by
  let w (b s : ℚ) : Fin 3 → ℚ := ![s,b,0]
  have hx (b : ℚ) : Injective (fun s => F (w b s)) := by
    intro s r he
    exact congrFun (hi he) 0
  have eq (b : ℚ) : ∀ᶠ s in cofinite,
      (p 1).eval (F (w b s)) / (q 1).eval (F (w b s)) = b := by
    filter_upwards [(hx b).tendsto_cofinite.eventually h] with s hs
    exact congrFun (hi hs) 1
  have hp : p 1 = 0 := by
    by_contra hn
    obtain ⟨t, he, hu, hv⟩ := ((eq 0).and ((hx 0).tendsto_cofinite.eventually
      ((eventually_ne_zero hn).and (eventually_ne_zero (hq 1))))).exists
    exact div_ne_zero hu hv he
  obtain ⟨t, he⟩ := (eq 1).exists
  simp [hp] at he

/-- Work with fractions defined away from finitely many parameters.
These closure lemmas keep all exceptional sets finite. -/
lemma fraction_add {f g : ℚ → ℚ}
    (hf : ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, f t = p.eval t / q.eval t)
    (hg : ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, g t = p.eval t / q.eval t) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, f t + g t = p.eval t / q.eval t := by
  obtain ⟨r, s, hs, h⟩ := hf
  obtain ⟨u, v, hv, k⟩ := hg
  refine ⟨r*v+s*u, s*v, mul_ne_zero hs hv, ?_⟩
  filter_upwards [h, k, eventually_ne_zero hs, eventually_ne_zero hv] with t ht kt es ev
  rw [ht, kt, eval_add, eval_mul, eval_mul, eval_mul, div_add_div _ _ es ev]

lemma fraction_mul {f g : ℚ → ℚ}
    (hf : ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, f t = p.eval t / q.eval t)
    (hg : ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, g t = p.eval t / q.eval t) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, f t * g t = p.eval t / q.eval t := by
  obtain ⟨r, s, hs, h⟩ := hf
  obtain ⟨u, v, hv, k⟩ := hg
  refine ⟨r*u, s*v, mul_ne_zero hs hv, ?_⟩
  filter_upwards [h, k] with t ht kt
  rw [ht, kt, eval_mul, eval_mul, div_mul_div_comm]

lemma fraction_inv {f : ℚ → ℚ}
    (hf : ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, f t = p.eval t / q.eval t) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, (f t)⁻¹ = p.eval t / q.eval t := by
  obtain ⟨r, s, hs, h⟩ := hf
  by_cases hr : r = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    filter_upwards [h] with t ht
    simp [ht, hr]
  refine ⟨s, r, hr, ?_⟩
  filter_upwards [h] with t ht
  rw [ht, inv_div]

lemma fraction_const (a : ℚ) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, a = p.eval t / q.eval t :=
  ⟨C a, 1, one_ne_zero, by simp⟩

lemma fraction_poly {f : ℚ → ℚ}
    (hf : ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, f t = p.eval t / q.eval t)
    (g : ℚ[X]) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite, g.eval (f t) = p.eval t / q.eval t := by
  induction g using Polynomial.induction_on with
  | C a => simpa only [eval_C] using fraction_const a
  | add g h hg hh =>
    simp only [eval_add]
    exact fraction_add hg hh
  | monomial n a ih =>
    simp only [pow_succ, ← mul_assoc, eval_mul, eval_X] at ih ⊢
    exact fraction_mul ih hf

lemma tower_rat (L : List (ℚ × ℚ)) :
    ∃ p q : ℚ[X], q ≠ 0 ∧ ∀ᶠ t in cofinite,
      L.foldl (fun x a => a.1 + (x ^ 2 + a.2)⁻¹) t = p.eval t / q.eval t := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨X, 1, one_ne_zero, by simp⟩
  | append_singleton L a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, sq] at ih ⊢
    exact fraction_add (fraction_const a.1)
      (fraction_inv (fraction_add (fraction_mul ih ih) (fraction_const a.2)))

/-- Agreement on infinitely many parameters extends to all but finitely many
by clearing denominators and using the polynomial root bound. -/
lemma extend_ratio (f : MvPolynomial (Fin 3) ℚ)
    (p q : Fin 3 → ℚ[X]) (hq : ∀ i, q i ≠ 0) (L : List (ℚ × ℚ))
    (h : ∃ᶠ t in cofinite,
      MvPolynomial.eval (fun i => (p i).eval t / (q i).eval t) f =
      L.foldl (fun x a => a.1 + (x ^ 2 + a.2)⁻¹) t) :
    ∀ᶠ t in cofinite, MvPolynomial.eval (fun i => (p i).eval t / (q i).eval t) f =
      L.foldl (fun x a => a.1 + (x ^ 2 + a.2)⁻¹) t := by
  have hm : ∃ r s : ℚ[X], s ≠ 0 ∧ ∀ᶠ t in cofinite,
      MvPolynomial.eval (fun i => (p i).eval t / (q i).eval t) f = r.eval t / s.eval t := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using fraction_const a
    | add f g hf hg =>
      simp only [map_add]
      exact fraction_add hf hg
    | mul_X f i hf =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact fraction_mul hf ⟨p i, q i, hq i, by simp⟩
  obtain ⟨r, s, hs, he⟩ := hm
  obtain ⟨u, v, hv, hu⟩ := tower_rat L
  have hd := (eventually_ne_zero hs).and (eventually_ne_zero hv)
  have eq : r*v - u*s = 0 := by
    by_contra hn
    obtain ⟨t, ht, h₁, h₂, h₃, h₄, h₅⟩ :=
      (h.and_eventually (he.and (hu.and ((eventually_ne_zero hs).and ((eventually_ne_zero hv).and (eventually_ne_zero hn)))))).exists
    apply h₅
    rw [eval_sub, eval_mul, eval_mul, sub_eq_zero]
    exact (div_eq_div_iff h₃ h₄).mp (h₁.symm.trans (ht.trans h₂))
  filter_upwards [he, hu, hd] with t ht h₂ h₃
  rw [ht, h₂, div_eq_div_iff h₃.1 h₃.2, ← eval_mul, ← eval_mul, sub_eq_zero.mp eq]

lemma frequently_square (a : ℚ) (P : ℚ → Prop) (h : ∀ᶠ t in cofinite, P (t^2+a)) :
    ∃ᶠ t in cofinite, P t := by
  have hj : Injective (fun n : ℕ => (n : ℚ)^2 + a) := by
    intro n m e
    have hs : (n : ℚ)^2 = (m : ℚ)^2 := add_right_cancel e
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg n) (Nat.cast_nonneg m)).mp hs
  exact hj.tendsto_cofinite.frequently (p := P)
    (((Nat.cast_injective (R := ℚ)).tendsto_cofinite.eventually h).frequently)

lemma invert_parameter (a : ℚ) (p q : ℚ[X]) :
    ∃ r s : ℚ[X], s ≠ 0 ∧ ∀ᶠ t in cofinite,
      p.eval (t - a)⁻¹ / q.eval (t - a)⁻¹ = r.eval t / s.eval t := by
  have hf : ∃ u v : ℚ[X], v ≠ 0 ∧ ∀ᶠ t in cofinite, (t-a)⁻¹ = u.eval t / v.eval t := by
    apply fraction_inv
    exact ⟨X - C a, 1, one_ne_zero, by simp⟩
  simp_rw [div_eq_mul_inv _ (q.eval _)]
  exact fraction_mul (fraction_poly hf p) (fraction_inv (fraction_poly hf q))

/-- A single rational parametrization cannot supply preimages even
infinitely often. Extend the identity, use injectivity for the two signs,
then undo one shifted reciprocal square at a time. -/
lemma no_cover_section (f : MvPolynomial (Fin 3) ℚ)
    (hi : Injective (fun x => MvPolynomial.eval x f)) (L : List (ℚ × ℚ))
    (p q : Fin 3 → ℚ[X]) (hq : ∀ i, q i ≠ 0)
    (h : ∃ᶠ t in cofinite, MvPolynomial.eval (fun i => (p i).eval t / (q i).eval t) f =
      L.foldl (fun x a => a.1 + (x ^ 2 + a.2)⁻¹) t) : False := by
  induction L generalizing p q with
  | nil => exact no_section _ hi p q hq (extend_ratio f p q hq [] h)
  | cons a L ih =>
    have e := extend_ratio f p q hq (a :: L) h
    simp only [List.foldl_cons] at e
    have ev (i : Fin 3) : ∀ᶠ t in cofinite,
        (p i).eval t / (q i).eval t = (p i).eval (-t) / (q i).eval (-t) := by
      filter_upwards [e, (neg_injective (G := ℚ)).tendsto_cofinite.eventually e] with t e₁ e₂
      simp only [neg_sq] at e₂
      exact congrFun (hi (e₁.trans e₂.symm)) i
    choose r s hs he using fun i => descend_fraction a.2 (p i) (q i) (hq i) (ev i)
    choose u v hv hu using fun i => invert_parameter a.1 (r i) (s i)
    apply ih u v hv
    have hj : Injective (fun z : ℚ => a.1 + z⁻¹) := by
      intro z y eq
      exact inv_injective (add_left_cancel eq)
    have hbase : ∃ᶠ z in cofinite, MvPolynomial.eval (fun i => (r i).eval z / (s i).eval z) f =
        L.foldl (fun x a => a.1 + (x ^ 2 + a.2)⁻¹) (a.1 + z⁻¹) := by
      apply frequently_square a.2
      filter_upwards [e, eventually_all.mpr he] with t et eq
      rw [← et, funext eq]
    refine hj.tendsto_cofinite.frequently ?_
    refine (hbase.and_eventually (hj.tendsto_cofinite.eventually (eventually_all.mpr hu))).mono ?_
    rintro z ⟨hz, eq⟩
    simp only [add_sub_cancel_left, inv_inv] at eq
    rw [← hz, funext eq]

/-- Multiply all three relations in the same two variables, so a single
specialization works simultaneously. One choice of the three branches
must then occur for infinitely many parameters. -/
lemma algebraic_coordinates (hh : H3) (f : MvPolynomial (Fin 3) ℚ)
    (hb : Bijective (fun x => MvPolynomial.eval x f)) (L : List (ℚ × ℚ))
    (hr : ∀ i : Fin 3, ∃ R : Polynomial ℚ[X], R ≠ 0 ∧
      ∀ (t : ℚ) (x : Fin 3 → ℚ),
        MvPolynomial.eval x f = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
        (R.map (evalRingHom t)).eval (x i) = 0) : False := by
  choose R hR h using hr
  obtain ⟨n, p, q, hq, ht⟩ := hh (∏ i, R i) (Finset.prod_ne_zero_iff.mpr (fun i _ => hR i))
  have hf : ∃ᶠ t in cofinite, ∃ k : Fin 3 → Fin n,
      MvPolynomial.eval (fun i => (p (k i)).eval t / (q (k i)).eval t) f =
      L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t := by
    refine ht.mono ?_
    intro t e
    obtain ⟨x,hx⟩ := hb.2 (L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t)
    have hhx (i : Fin 3) : ∃ j, x i = (p j).eval t / (q j).eval t := by
      apply e
      rw [Polynomial.map_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (h i t x hx)
    choose k hk using hhx
    exact ⟨k, by rw [← funext hk]; exact hx⟩
  obtain ⟨k,hk⟩ := frequently_exists.mp hf
  exact no_cover_section f hb.1 L (p ∘ k) (q ∘ k) (fun i => hq (k i)) hk

/-- Precomposing the parameter can only increase the ideal of relations.
The polynomial ring is Noetherian, so all further restrictions can be made
without gaining any new relation after a suitable initial choice. -/
lemma stabilize (F : (Fin 3 → ℚ) → ℚ) (L₀ : List (ℚ × ℚ)) :
    ∃ L : List (ℚ × ℚ), (∃ M, L = M ++ L₀) ∧
      ∀ (N : List (ℚ × ℚ)) (P : MvPolynomial (Fin 3) ℚ),
        (∀ (t : ℚ) (x : Fin 3 → ℚ),
          F x = (N ++ L).foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
          MvPolynomial.eval x P = 0) →
        ∀ (t : ℚ) (x : Fin 3 → ℚ),
          F x = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
          MvPolynomial.eval x P = 0 := by
  let I (L : List (ℚ × ℚ)) : Ideal (MvPolynomial (Fin 3) ℚ) :=
    ⨅ (t : ℚ) (x : Fin 3 → ℚ) (_ : F x = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t),
      RingHom.ker (MvPolynomial.eval x)
  have mem (L) (P : MvPolynomial (Fin 3) ℚ) :
      P ∈ I L ↔ ∀ (t : ℚ) (x : Fin 3 → ℚ),
        F x = L.foldl (fun u a => a.1 + (u ^ 2 + a.2)⁻¹) t →
        MvPolynomial.eval x P = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  let A := Set.range (fun M => I (M ++ L₀))
  obtain ⟨J, ⟨M, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
    A (Set.range_nonempty _)
  refine ⟨M ++ L₀, ⟨M, rfl⟩, ?_⟩
  intro N P h
  have hle : I (M ++ L₀) ≤ I (N ++ (M ++ L₀)) := by
    intro Q hQ
    apply (mem _ _).mpr
    intro t x hx
    rw [List.foldl_append] at hx
    exact (mem _ _).mp hQ _ x hx
  have ha : I (N ++ (M ++ L₀)) ∈ A := ⟨N ++ M, by simp only [List.append_assoc]⟩
  have eq := hle.eq_or_lt.resolve_right (hmax _ ha)
  apply (mem _ P).mp
  rw [eq]
  exact (mem _ P).mpr h

open MvPolynomial

lemma homogeneous_scale (f : MvPolynomial (Fin 3) ℚ) (d : ℕ) (hf : f.IsHomogeneous d)
    (a : ℚ) (x : Fin 3 → ℚ) :
    MvPolynomial.eval (fun i => a * x i) f = a ^ d * MvPolynomial.eval x f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : (∑ i ∈ e.support, e i) = d := by
    rw [← Finsupp.degree_apply]
    by_contra hn
    exact mem_support_iff.mp he (hf.coeff_eq_zero hn)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Restrict to the line through the origin in direction (1,1,1). -/
lemma deg_lower_bound (f : MvPolynomial (Fin 3) ℚ)
    (hi : Injective (fun x => MvPolynomial.eval x f)) : 3 ≤ f.totalDegree := by
  by_contra! hn
  let e : Fin 3 → ℚ := fun _ => 1
  let b (n : ℕ) := MvPolynomial.eval e (homogeneousComponent n f)
  apply line_obstruction _ hi (fun _ => 0) e 0 one_ne_zero (b 2) (b 1) (b 0)
  intro t
  have he : (fun i => (0:ℚ) + e i * t) = fun i => t * e i := by
    funext i
    simp [e]
  rw [he]
  have h : f = ∑ k ∈ Finset.range 3, homogeneousComponent k f := by
    conv_lhs => rw [← sum_homogeneousComponent f]
    exact Finset.sum_subset (Finset.range_mono hn) (fun k _ hk =>
      homogeneousComponent_eq_zero k f (by simp only [Finset.mem_range] at hk; omega))
  conv_lhs => rw [h, map_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    homogeneous_scale _ _ (homogeneousComponent_isHomogeneous _ _)]
  dsimp only [b]
  ring

lemma norm_sum_bound {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (v : ι → ℚ)
    (B : ℚ) (hB : 0 ≤ B) (h : ∀ i ∈ s, padicNorm p (v i) ≤ B) :
    padicNorm p (∑ i ∈ s, v i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, padicNorm.zero] using hB
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact padicNorm.nonarchimedean.trans (max_le (h i (by simp))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

lemma norm_pow_eq {p : ℕ} [Fact p.Prime] (t : ℚ) (n : ℕ) :
    padicNorm p (t ^ n) = padicNorm p t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

lemma norm_integral {p : ℕ} [Fact p.Prime] (f : MvPolynomial (Fin 3) ℚ)
    (hc : ∀ d, padicNorm p (coeff d f) ≤ 1)
    (x : Fin 3 → ℚ) (hx : ∀ i, padicNorm p (x i) ≤ 1) :
    padicNorm p (MvPolynomial.eval x f) ≤ 1 := by
  rw [eval_eq]
  apply norm_sum_bound _ _ _ zero_le_one
  intro d _
  rw [padicNorm.mul]
  apply mul_le_one₀ (hc d) (padicNorm.nonneg _)
  suffices hh : ∀ s : Finset (Fin 3), padicNorm p (∏ i ∈ s, x i ^ d i) ≤ 1 from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, padicNorm.mul, norm_pow_eq]
    exact mul_le_one₀ (pow_le_one₀ (padicNorm.nonneg _) (hx i)) (padicNorm.nonneg _) ih

/-- Use a preimage of 1/p and rescale by the coordinate of largest p-adic
norm B. If the top form does not vanish modulo p at this direction, its
norm before rescaling is B^d. All lower terms have smaller norm and
B^d exceeds p because B is at least p and d is at least two. -/
lemma local_direction (f : MvPolynomial (Fin 3) ℚ) (hd : 2 ≤ f.totalDegree)
    (ho : Surjective (fun x => MvPolynomial.eval x f))
    (p : ℕ) (hp : p.Prime) (hc : ∀ d, padicNorm p (coeff d f) ≤ 1) :
    ∃ y : Fin 3 → ℚ, (∀ i, padicNorm p (y i) ≤ 1) ∧ (∃ i, padicNorm p (y i) = 1) ∧
      padicNorm p (MvPolynomial.eval y (homogeneousComponent f.totalDegree f)) < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have pgt : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  obtain ⟨x,hx⟩ := ho (1 / (p : ℚ))
  have hfx : padicNorm p (MvPolynomial.eval x f) = (p : ℚ) := by
    change MvPolynomial.eval x f = _ at hx
    rw [hx, padicNorm.div, padicNorm.one, padicNorm.padicNorm_p hp.one_lt, one_div, inv_inv]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => padicNorm p (x i))
    Finset.univ_nonempty
  let w := x j
  let B := padicNorm p w
  have hB : 1 < B := by
    by_contra! hn
    have hl := norm_integral f hc x (fun i => (hj i (Finset.mem_univ _)).trans hn)
    exact pgt.not_ge (hfx ▸ hl)
  have hw : w ≠ 0 := by
    intro hz
    norm_num [B, hz, padicNorm.zero] at hB
  have hBp : (p : ℚ) ≤ B := by
    obtain ⟨z, hz⟩ := padicNorm.values_discrete (p := p) hw
    have hpos : 1 ≤ -z := by
      by_contra! hn
      have hle := zpow_le_zpow_right₀ pgt.le (show -z ≤ 0 by omega)
      rw [zpow_zero, ← hz] at hle
      exact hB.not_ge hle
    exact (zpow_one (p:ℚ)).symm.le.trans ((zpow_le_zpow_right₀ pgt.le hpos).trans hz.symm.le)
  let y (i : Fin 3) := x i / w
  have hy : ∀ i, padicNorm p (y i) ≤ 1 := by
    intro i
    change padicNorm p (x i / w) ≤ 1
    rw [padicNorm.div, div_le_one (zero_lt_one.trans hB)]
    exact hj i (Finset.mem_univ i)
  refine ⟨y, hy, ⟨j, ?_⟩, ?_⟩
  · change padicNorm p (w / w) = 1
    rw [div_self hw, padicNorm.one]
  let D := f.totalDegree
  let b (i : ℕ) := MvPolynomial.eval y (homogeneousComponent i f)
  have hb (i : ℕ) : padicNorm p (b i) ≤ 1 := by
    apply norm_integral _ _ y hy
    intro d
    rw [coeff_homogeneousComponent]
    split
    · exact hc _
    · rw [padicNorm.zero]; exact zero_le_one
  have he : MvPolynomial.eval x f =
      (∑ i ∈ Finset.range D, w^i * b i) + w^D * b D := by
    rw [← Finset.sum_range_succ]
    calc
      MvPolynomial.eval x f = MvPolynomial.eval (fun i => w * y i)
          (∑ k ∈ Finset.range (D+1), homogeneousComponent k f) := by
        have eq : (fun i => w * y i) = x := funext (fun i => mul_div_cancel₀ (x i) hw)
        rw [eq, sum_homogeneousComponent]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ =>
          homogeneous_scale _ _ (homogeneousComponent_isHomogeneous _ _) w y)
  have hlow : padicNorm p (∑ i ∈ Finset.range D, w^i * b i) ≤ B^(D-1) := by
    apply norm_sum_bound _ _ _ (pow_nonneg (padicNorm.nonneg _) _)
    intro i hi
    rw [padicNorm.mul, norm_pow_eq]
    apply le_trans (mul_le_of_le_one_right (pow_nonneg (padicNorm.nonneg _) _) (hb i))
    exact pow_le_pow_right₀ hB.le (by rw [Finset.mem_range] at hi; omega)
  by_contra! h
  have eq : padicNorm p (b D) = 1 := le_antisymm (hb D) h
  have htop : padicNorm p (w^D * b D) = B^D := by rw [padicNorm.mul, norm_pow_eq, eq, mul_one]
  have hlt : padicNorm p (∑ i ∈ Finset.range D, w^i * b i) < padicNorm p (w^D * b D) := by
    rw [htop]
    exact hlow.trans_lt (pow_lt_pow_right₀ hB (by dsimp [D]; omega))
  rw [he, padicNorm.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le, htop] at hfx
  have hbig : B < B ^ D := by
    simpa using (pow_lt_pow_right₀ hB (show 1 < D from hd))
  exact hbig.not_ge (hfx.le.trans hBp)

/-- Surjectivity passes to every outer polynomial, in any number of variables. -/
lemma outer_surjective {n : ℕ} {f : MvPolynomial (Fin 3) ℚ}
    (hf : Surjective (fun x => MvPolynomial.eval x f))
    (g : MvPolynomial (Fin n) ℚ) (h : Fin n → MvPolynomial (Fin 3) ℚ)
    (he : ∀ x, MvPolynomial.eval x f = MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g) :
    Surjective (fun z => MvPolynomial.eval z g) := by
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨fun i => MvPolynomial.eval x (h i), (he x).symm.trans hx⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_358187.main := by
  intro h₁ h₂ h₃ hbin htern
  obtain ⟨f, hf⟩ := htern
  have hd := deg_lower_bound f hf.1
  have hn (g : MvPolynomial (Fin 2) ℚ) (h : Fin 2 → MvPolynomial (Fin 3) ℚ)
      (hg : Injective (fun z => MvPolynomial.eval z g)) :
      ∃ x, MvPolynomial.eval x f ≠ MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g := by
    by_contra! he
    exact hbin ⟨g, hg, outer_surjective hf.2 g h he⟩
  obtain ⟨L₀, P, hp, he⟩ := h₁ f hf.1 hd
    (fun g h he hg => local_direction g hg (outer_surjective hf.2 g h he)) hn
  obtain ⟨L, ⟨M, rfl⟩, hs⟩ := stabilize (fun x => MvPolynomial.eval x f) L₀
  apply algebraic_coordinates h₃ f hf (M ++ L₀)
  intro i
  by_contra! hdense
  obtain ⟨N, Q, hQ, t, x, hx, hnQ⟩ :=
    h₂ f (M ++ L₀) hf.1 ⟨P, hp, by
      intro t x hx
      rw [List.foldl_append] at hx
      exact he _ x hx⟩ ⟨i, hdense⟩
  exact hnQ (hs N Q hQ t x hx)

end OMA.R_mo_358187_R1
