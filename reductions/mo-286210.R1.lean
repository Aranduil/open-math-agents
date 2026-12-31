import OMAStatements.S_mo_286210

/-!
Leading monomials of the derivative resultants
===============================================

Astra (OpenAI Codex) did the mathematics and formalization.
@JohnnyHBomb provided computing resources. Source MathOverflow 286210,
Jürgen Böhm, statement by @jobiweiss.

Write d = m+1. Prefix s means the first s indices numbered from one.
All theorems before H1 and H2 are independent of those hypotheses.

Theorem first_five proves both equalities for every d and every
prefix up to five. Several infinite families cover the entire prefix
range. The two remaining tests below are together equivalent to the
question. They use neither leading ideals nor polynomial derivatives.

1. Sections (axis_test, section_iff, equations)

The j-th resultant is divisible by its corresponding variable, by
evaluating a Bézout relation at zero. Homogeneity follows by keeping
track of row and column weights in the Sylvester determinant. For a
homogeneous ideal, a pure power can be made leading precisely when
the corresponding variable is nilpotent after killing the variables
strictly later than it. Apply this successively. Both rings reduce to
one section of the full ideal, and even the full prefix in S alone
would suffice for everything. The Nullstellensatz gives the common
root system for the polynomial and its divided derivatives.

2. Prime tests (support_lcm, compress, integral_test)

Take a valuation ring of the complex numbers above p. Scale both
parameters and common roots. Some coefficient stays nonzero on
reduction. An index i with a surviving coefficient has p not dividing
binom(d,i), so it is divisible by every power of p dividing d.
In particular d divides the least common multiple of the actual
support, and hence lcm(1,...,s). Each fixed prefix now leaves only
finitely many degrees. Lucas descent by p^k shortens the prefix to
floor(s/p^k). We prove the prime power, double prime power, odd triple
prime power, and explicit fourfold and fivefold families. See also
short_section, two_blocks and three_blocks.

For s at most five the extra cases needed are d = 12, 30. Reduce at
11 and 29 respectively. The normalized nonzero residue root is simple,
so marks in its residue class are equal before reduction. Cancel p in
the equation at that root. A binary calculation eliminates all but one
pattern, in degree twelve. The second witness then satisfies a product
identity allowing a further cancellation of 11, a contradiction.

3. Elimination of coefficients (interpolate, counterchart, necessary)

Take s to be the last nonzero coefficient index. Its mark is nonzero
and can be scaled to one. Encode the other nonzero marked roots by
distinct letters. The mark w_j gives a unit triangular recursion for
b_i in binomial coordinates. It is independent of d. The entire
remaining system evaluates a polynomial of degree s at the letters

    Q(z) = z^s + sum binom(d,i) b_i z^(s-i).

With one nonzero mark, the Pascal triangle of forward differences
has constant weak sign in each row and distinct endpoints in every
positive row. Hence Q(1) is a nonzero integer. H1 asks for univariate
coprimality for two nonzero marks. H2 asks for a finite rational
linear test with more marks. It says the row space of monomial
multiples of the Q values contains the constant coordinate vector
at some finite cutoff. The proof of finite_test gives both directions
including a rational null vector from any complex point. A false
test would give a genuine counterexample via unclip and no_chart,
even if some letter values coincided.

Background and related methods
  Graf von Bothmer, Labs, Schicho and van de Woestijne, arXiv math/0605090.
  Chellali, arXiv 1211.2059. Schaub and Spivakovsky, arXiv 2307.05997.
  Castryck, Laterveer and Ounaïes, verification in degree twelve.
  Marashdeh, arXiv 2608.14726, descent sets and triangular elimination.
  Niedbala Giraudin, Hexagon 2611.00040, recycled roots and reduction.
-/

namespace OMA.R_mo_286210_R1

open OMA.S_mo_286210 MvPolynomial

namespace Resultants

variable {m : ℕ}

lemma coeff_main (m : ℕ) : (f m).coeff (m+1) = 1 := by
  simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  have hs : (∑ i : Fin m, if m+1 = m-i.val then (X i : MvPolynomial (Fin m) ℚ) ^ (i.val+1) else 0) = 0 :=
    Finset.sum_eq_zero (fun i _ => if_neg (by omega))
  rw [hs, add_zero]

lemma coeff_at (j : Fin m) :
    (f m).coeff (m - j.val) = X j ^ (j.val + 1) := by
  simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    if_neg (by omega : m - j.val ≠ m + 1),
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    apply if_neg
    omega
  · simp

lemma coeff_free (m : ℕ) : (f m).coeff 0 = 0 := by
  simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [if_neg (by omega : 0 ≠ m+1), zero_add]
  exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))

lemma deg_main (m : ℕ) : (f m).natDegree = m+1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [coeff_main]; exact one_ne_zero)
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega),
    Polynomial.finsetSum_coeff, zero_add]
  exact Finset.sum_eq_zero (fun i _ => by rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)])

lemma deg_deriv (j : Fin m) :
    (Polynomial.derivative^[m - j.val] (f m)).natDegree = j.val + 1 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply (Polynomial.natDegree_iterate_derivative _ _).trans
    rw [deg_main]
    omega
  rw [Polynomial.coeff_iterate_derivative, show j.val+1+(m-j.val) = m+1 by omega,
    coeff_main, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : m - j.val ≤ m+1)).ne'

lemma g_explicit (j : Fin m) :
    g m j = Polynomial.resultant (f m) (Polynomial.derivative^[m-j.val] (f m))
      (m+1) (j.val+1) := by
  rw [g, deg_main, deg_deriv]

lemma variable_divides (j : Fin m) : (X j : MvPolynomial (Fin m) ℚ) ∣ g m j := by
  obtain ⟨a,b,_,_,he⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (f m)
    (Polynomial.derivative^[m - j.val] (f m)) le_rfl le_rfl (Or.inl (by rw [deg_main]; omega))
  have h := congrArg (fun w => Polynomial.coeff w 0) he
  simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, coeff_free, zero_mul, zero_add,
    Polynomial.coeff_iterate_derivative, coeff_at, nsmul_eq_mul, Polynomial.coeff_C_zero] at h
  rw [g, ← h]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero j.val)) _) _

lemma coeff_hom (m n : ℕ) : ((f m).coeff n).IsHomogeneous (m+1-n) := by
  by_cases h : n = 0
  · rw [h, coeff_free]
    exact isHomogeneous_zero _ _ _
  by_cases h' : n ≤ m
  · let j : Fin m := ⟨m-n,by omega⟩
    have h₁ := coeff_at j
    rw [show m - j.val = n by dsimp [j]; omega] at h₁
    rw [h₁, show m+1-n = j.val+1 by dsimp [j]; omega]
    simpa using (isHomogeneous_X ℚ j).pow (j.val+1)
  by_cases he : n = m+1
  · rw [he, coeff_main, Nat.sub_self]
    exact isHomogeneous_one _ _
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [deg_main]; omega)]
  exact isHomogeneous_zero _ _ _

lemma deriv_hom (j : Fin m) (n : ℕ) :
    ((Polynomial.derivative^[m-j.val] (f m)).coeff n).IsHomogeneous (j.val+1-n) := by
  rw [Polynomial.coeff_iterate_derivative, nsmul_eq_mul, ← map_natCast (C : ℚ →+* _)]
  have h := (isHomogeneous_C (Fin m) (((n+(m-j.val)).descFactorial (m-j.val)):ℚ)).mul
    (coeff_hom m (n+(m-j.val)))
  rwa [show 0+(m+1-(n+(m-j.val))) = j.val+1-n by omega] at h

end Resultants

namespace Resultants

/-- The degrees in each nonzero determinant product add to the same number.
This applies even before knowing that the resultant is nonzero. -/
lemma det_hom {a n : ℕ} (A : Matrix (Fin a) (Fin a) (MvPolynomial (Fin n) ℚ))
    (w : Fin a → ℕ) (d : ℕ) (hw : ∑ j, w j = d + ∑ j : Fin a, j.val)
    (h : ∀ i j, A i j ≠ 0 →
      i.val ≤ w j ∧ (A i j).IsHomogeneous (w j - i.val)) :
    A.det.IsHomogeneous d := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  by_cases hz : ∏ i, A (σ i) i = 0
  · rw [hz, mul_zero]
    exact isHomogeneous_zero _ _ _
  have hσ (j : Fin a) := h (σ j) j ((Finset.prod_ne_zero_iff.mp hz) j (Finset.mem_univ j))
  have hprod := IsHomogeneous.prod Finset.univ (fun j => A (σ j) j)
    (fun j => w j - (σ j).val) (fun j _ => (hσ j).2)
  have he : ∑ j, (w j - (σ j).val) = d := by
    apply Nat.add_right_cancel (m := ∑ j, (σ j).val)
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ j, w j := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hσ j).1
      _ = _ := by rw [hw, Equiv.sum_comp σ (fun j => j.val)]
  rw [he] at hprod
  rw [← map_intCast (C : ℚ →+* _)]
  simpa only [zero_add] using (isHomogeneous_C (Fin n) ((↑(Equiv.Perm.sign σ) : ℤ) : ℚ)).mul hprod

lemma res_hom {n a b : ℕ} (P Q : Polynomial (MvPolynomial (Fin n) ℚ))
    (hP : ∀ l, (P.coeff l).IsHomogeneous (a-l)) (hQ : ∀ l, (Q.coeff l).IsHomogeneous (b-l)) :
    (Polynomial.resultant P Q a b).IsHomogeneous (a*b) := by
  let w : Fin (a+b) → ℕ := fun j =>
    j.addCases (fun k => k.val + b) (fun k => k.val + a)
  have hw : ∑ j, w j = a*b + ∑ j : Fin (a+b), j.val := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add (fun j => j.val)]
    simp only [w, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    ring
  apply det_hom (P.sylvester Q a b) w (a*b) hw
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, w, Set.mem_Icc]
    split
    · intro _
      refine ⟨by omega, ?_⟩
      rw [show j.val + b - i.val = b - (i.val-j.val) by omega]
      apply hQ
    · simp
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, w, Set.mem_Icc]
    split
    · intro _
      refine ⟨by omega, ?_⟩
      rw [show j.val + a - i.val = a - (i.val-j.val) by omega]
      apply hP
    · simp

lemma g_hom {m : ℕ} (j : Fin m) :
    (g m j).IsHomogeneous ((m+1)*(j.val+1)) := by
  rw [g_explicit]
  exact res_hom _ _ (coeff_hom m) (deriv_hom j)

end Resultants

namespace Resultants

variable {n m : ℕ}

/-- Killing the indicated variables maps onto a polynomial subring of a domain. -/
lemma radical_vars (U : Set (Fin n)) :
    (Ideal.span ((X : Fin n → MvPolynomial (Fin n) ℚ) '' U)).IsRadical := by
  classical
  let J := Ideal.span ((X : Fin n → MvPolynomial (Fin n) ℚ) '' U)
  let q := Ideal.Quotient.mk J
  let h : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
    aeval fun i => if i ∈ U then 0 else X i
  have hJ : J ≤ RingHom.ker h := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, show h (X i) = 0 by simp [h,hi]]
  have hh : q.comp h.toRingHom = q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [h]
    · intro i
      change q (h (X i)) = q (X i)
      by_cases hi : i ∈ U
      · rw [show h (X i) = 0 by simp [h,hi], map_zero]
        symm
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.subset_span ⟨i,hi,rfl⟩
      · simp [h,hi]
  intro p hp
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hp
  have he := RingHom.mem_ker.mp (hJ hk)
  rw [map_pow] at he
  have hz : h p = 0 := eq_zero_of_pow_eq_zero he
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p = 0
  calc
    _ = q (h p) := (DFunLike.congr_fun hh p).symm
    _ = 0 := by rw [hz, map_zero]

lemma upper_vars (U : Set (Fin n)) {I : Ideal (MvPolynomial (Fin n) ℚ)}
    (hI : I ≤ Ideal.span (X '' U)) :
    (leadingIdeal I).radical ≤ Ideal.span (X '' U) := by
  apply le_trans _ (radical_vars U)
  apply Ideal.radical_mono
  apply Ideal.span_le.mpr
  rintro _ ⟨p,hp,u,hu,rfl⟩
  rw [SetLike.mem_coe, mem_ideal_span_X_image]
  intro v hv
  have e : v = u := by simpa [support_monomial] using hv
  subst v
  exact mem_ideal_span_X_image.mp (hI hp) _ hu.1

lemma upper_family (b : Fin m → Fin n) (P : Fin m → MvPolynomial (Fin n) ℚ)
    (hdiv : ∀ i, X (b i) ∣ P i) (s : ℕ) :
    (leadingIdeal (Ideal.span {q | ∃ j : Fin m, j.val < s ∧ q = P j})).radical ≤
      Ideal.span {q | ∃ i : Fin m, i.val < s ∧ q = X (b i)} := by
  let U := b '' {i : Fin m | i.val < s}
  have hu : {q : MvPolynomial (Fin n) ℚ | ∃ i : Fin m, i.val < s ∧ q = X (b i)} =
      X '' U := by
    ext q
    simp [U, eq_comm]
  rw [hu]
  apply upper_vars
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact Ideal.mem_of_dvd _ (hdiv i) (Ideal.subset_span ⟨b i,⟨i,hi,rfl⟩,rfl⟩)

lemma divides_rename (i : Fin m) :
    X i.succ ∣ rename Fin.succ (g m i) := by
  simpa only [rename_X] using map_dvd (rename (R := ℚ) Fin.succ) (variable_divides i)

lemma upper_both (m s : ℕ) :
    (leadingIdeal (idealS m s)).radical ≤
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical ≤
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} :=
  ⟨upper_family id (g m) variable_divides s,
    upper_family Fin.succ _ divides_rename s⟩

end Resultants

namespace Resultants

variable {n : ℕ}

lemma order_axis {i : Fin n} {v : Fin n →₀ ℕ} {k : ℕ} (h : v.degree = k) :
    GrevlexLT v (Finsupp.single i k) ↔ ∃ j, i < j ∧ v j ≠ 0 := by
  have hs : ∑ l, v l = k := by simpa only [Finsupp.degree_eq_sum] using h
  have ht : ∑ l : Fin n, (Finsupp.single i k) l = k := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_single]
  rw [GrevlexLT, hs, ht]
  constructor
  · rintro (he|⟨_,j,hj,hafter⟩)
    · exact False.elim ((lt_irrefl _) he)
    rcases lt_trichotomy i j with hij|hij|hij
    · exact ⟨j,hij,by omega⟩
    · subst j
      rw [Finsupp.single_eq_same] at hj
      have hh : v i ≤ ∑ l, v l := Finset.single_le_sum (fun l _ => Nat.zero_le (v l))
        (Finset.mem_univ i)
      omega
    · have hi := hafter i hij
      rw [Finsupp.single_eq_same] at hi
      have hh : Finsupp.single i k ≤ v := Finsupp.single_le_iff.mpr hi.ge
      have hlt := Finset.sum_lt_sum (fun l (_ : l ∈ Finset.univ) => hh l)
        ⟨j,Finset.mem_univ _,hj⟩
      omega
  · rintro ⟨j,hj,hv⟩
    let s := v.support
    have hn : s.Nonempty := ⟨j,Finsupp.mem_support_iff.mpr hv⟩
    let t := s.max' hn
    have hi : i < t := hj.trans_le (s.le_max' _ (Finsupp.mem_support_iff.mpr hv))
    have hv' : v t ≠ 0 := Finsupp.mem_support_iff.mp (s.max'_mem hn)
    refine Or.inr ⟨rfl,t,?_,?_⟩
    · rw [Finsupp.single_eq_of_ne hi.ne']
      exact Nat.pos_of_ne_zero hv'
    · intro l hl
      rw [Finsupp.single_eq_of_ne (hi.trans hl).ne']
      by_contra ha
      exact hl.not_ge (s.le_max' _ (Finsupp.mem_support_iff.mpr ha))

lemma axis_leads {i : Fin n} {k : ℕ} {p t : MvPolynomial (Fin n) ℚ}
    (ht : t ∈ Ideal.span (X '' Set.Ioi i)) (he : p+t = X i ^ k) :
    IsLeading (homogeneousComponent k p) (Finsupp.single i k) := by
  have hz : coeff (Finsupp.single i k) t = 0 := by
    apply notMem_support_iff.mp
    intro hs
    obtain ⟨j,hj,hne⟩ := mem_ideal_span_X_image.mp ht _ hs
    exact hne (Finsupp.single_eq_of_ne (show i < j from hj).ne')
  rw [X_pow_eq_monomial] at he
  constructor
  · have ha := congrArg (coeff (Finsupp.single i k)) he
    rw [coeff_add, hz, add_zero, coeff_monomial, if_pos rfl] at ha
    rw [mem_support_iff, coeff_homogeneousComponent, Finsupp.degree_single, if_pos rfl, ha]
    exact one_ne_zero
  · intro v hv hne
    rw [mem_support_iff, coeff_homogeneousComponent] at hv
    split at hv
    next h =>
      apply (order_axis h).mpr
      have ha := congrArg (coeff v) he
      rw [coeff_add, coeff_monomial, if_neg hne.symm] at ha
      apply mem_ideal_span_X_image.mp ht
      rw [mem_support_iff]
      intro hz'
      exact hv (by simpa [hz'] using ha)
    next => exact False.elim (hv rfl)

end Resultants

namespace Resultants

variable {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℚ)} {i : Fin n}

lemma axis_witness (hi : X i ∈ (leadingIdeal I).radical) :
    ∃ p ∈ I, ∃ e : ℕ, IsLeading p (Finsupp.single i e) := by
  let U := {u : Fin n →₀ ℕ | ∃ p ∈ I, IsLeading p u}
  have he : leadingIdeal I = Ideal.span ((fun u => monomial u 1) '' U) := by
    unfold leadingIdeal
    congr 1
    ext q
    constructor
    · rintro ⟨p,hp,u,hu,rfl⟩
      exact ⟨u,⟨p,hp,hu⟩,rfl⟩
    · rintro ⟨u,⟨p,hp,hu⟩,rfl⟩
      exact ⟨p,hp,u,hu,rfl⟩
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hi
  rw [he, X_pow_eq_monomial, mem_ideal_span_monomial_image] at hk
  obtain ⟨u,⟨p,hp,hu⟩,hle⟩ := hk (Finsupp.single i k) (by simp [support_monomial])
  refine ⟨p,hp,u i,?_⟩
  have eq : Finsupp.single i (u i) = u := by
    ext l
    by_cases h : l = i
    · subst l
      rw [Finsupp.single_eq_same]
    have h' := hle l
    rw [Finsupp.single_eq_of_ne h] at h' ⊢
    omega
  rwa [eq]

lemma after_axis {p : MvPolynomial (Fin n) ℚ} {k : ℕ}
    (h : IsLeading p (Finsupp.single i k)) :
    homogeneousComponent k p - monomial (Finsupp.single i k) (coeff (Finsupp.single i k) p)
        ∈ Ideal.span (X '' Set.Ioi i) := by
  rw [mem_ideal_span_X_image]
  intro v hv
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent, coeff_monomial] at hv
  by_cases he : Finsupp.single i k = v
  · subst v
    simp at hv
  rw [if_neg he, sub_zero] at hv
  split at hv
  next hd => exact (order_axis hd).mp (h.2 v (mem_support_iff.mpr hv) (Ne.symm he))
  next => exact False.elim (hv rfl)

/-- A pure power occurs in the initial ideal exactly when it can be obtained
after setting every later variable to zero. -/
lemma axis_test (hI : ∀ p ∈ I, ∀ k, homogeneousComponent k p ∈ I) (i : Fin n) :
    X i ∈ (leadingIdeal I).radical ↔
    X i ∈ (I ⊔ Ideal.span (X '' Set.Ioi i)).radical := by
  constructor
  · intro h
    obtain ⟨p,hp,k,hk⟩ := axis_witness h
    have hc := mem_support_iff.mp hk.1
    let J := I ⊔ Ideal.span (X '' Set.Ioi i)
    have ha : homogeneousComponent k p ∈ J := (show I ≤ J from le_sup_left) (hI p hp k)
    have hb := J.sub_mem ha ((show Ideal.span (X '' Set.Ioi i) ≤ J from le_sup_right) (after_axis hk))
    rw [sub_sub_cancel] at hb
    have hd := J.mul_mem_left (C (coeff (Finsupp.single i k) p)⁻¹) hb
    rw [C_mul_monomial, inv_mul_cancel₀ hc] at hd
    exact Ideal.mem_radical_iff.mpr ⟨k,by rw [X_pow_eq_monomial]; exact hd⟩
  · intro h
    obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp h
    obtain ⟨p,hp,t,ht,he⟩ := Submodule.mem_sup.mp hk
    apply Ideal.mem_radical_iff.mpr
    refine ⟨k,?_⟩
    rw [X_pow_eq_monomial]
    exact Ideal.subset_span ⟨_,hI _ hp k,_,axis_leads ht he,rfl⟩

end Resultants

namespace Resultants

variable {n m : ℕ}

lemma component_closed {W : Set (MvPolynomial (Fin n) ℚ)}
    (hW : ∀ p ∈ W, ∃ d, p.IsHomogeneous d) :
    ∀ p ∈ Ideal.span W, ∀ k, homogeneousComponent k p ∈ Ideal.span W := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin n) (R := ℚ)
  intro p hp k
  apply homogeneousComponent_mem_of_mem _ hp k
  apply Ideal.homogeneous_span
  intro q hq
  obtain ⟨d,hd⟩ := hW q hq
  exact ⟨d,(mem_homogeneousSubmodule _ _).mpr hd⟩

lemma lower_family (b : Fin m → Fin n) (hb : StrictMono b) (s : ℕ)
    (i : Fin m) (hi : i.val < s)
    (hi' : X i ∈ (idealS m m ⊔
      Ideal.span (X '' {j : Fin m | s ≤ j.val})).radical) :
    X (b i) ∈ (leadingIdeal (Ideal.span
      {q | ∃ j : Fin m, j.val < s ∧ q = rename b (g m j)})).radical := by
  let I : Ideal (MvPolynomial (Fin n) ℚ) := Ideal.span
    {q | ∃ j : Fin m, j.val < s ∧ q = rename b (g m j)}
  let J := Ideal.span ((X : Fin n → MvPolynomial (Fin n) ℚ) '' Set.Ioi (b i))
  have ch : ∀ p ∈ I, ∀ k, homogeneousComponent k p ∈ I := by
    apply component_closed
    rintro _ ⟨j,_,rfl⟩
    exact ⟨_, (g_hom j).rename_isHomogeneous⟩
  have hl : I ≤ I ⊔ J := le_sup_left
  have hr : J ≤ I ⊔ J := le_sup_right
  have ht (j : Fin m) (hj : s ≤ j.val) : X (b j) ∈ I ⊔ J :=
    hr (Ideal.subset_span ⟨b j,hb (show i < j by omega),rfl⟩)
  have hd : idealS m m ⊔ Ideal.span (X '' {j : Fin m | s ≤ j.val}) ≤
      Ideal.comap (rename b) (I ⊔ J) := by
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,_,rfl⟩
      change rename b (g m j) ∈ I ⊔ J
      by_cases hj : j.val < s
      · exact hl (Ideal.subset_span ⟨j,hj,rfl⟩)
      apply Ideal.mem_of_dvd _ _ (ht j (Nat.le_of_not_gt hj))
      simpa only [rename_X] using map_dvd (rename (R := ℚ) b) (variable_divides j)
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change rename b (X j) ∈ I ⊔ J
      rw [rename_X]
      exact ht j hj
  apply (axis_test ch (b i)).mpr
  obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hi'
  have hmem : rename b (X i ^ k) ∈ I ⊔ J := hd hk
  rw [map_pow, rename_X] at hmem
  exact Ideal.mem_radical_iff.mpr ⟨k,hmem⟩

lemma from_section (m s : ℕ)
    (h : ∀ i : Fin m, X i ∈ (idealS m m ⊔
      Ideal.span (X '' {j : Fin m | s ≤ j.val})).radical) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  obtain ⟨hu,hv⟩ := upper_both m s
  refine ⟨le_antisymm hu ?_,le_antisymm hv ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    simpa only [SetLike.mem_coe, id_eq, rename_id, AlgHom.id_apply, idealS] using
      lower_family id strictMono_id s i hi (h i)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact lower_family Fin.succ Fin.strictMono_succ s i hi (h i)

end Resultants

namespace Resultants

lemma to_section (m s : ℕ)
    (h : (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i}) :
    ∀ i : Fin m, X i ∈ (idealS m m ⊔ Ideal.span (X '' {j : Fin m | s ≤ j.val})).radical := by
  classical
  let J : Ideal (MvPolynomial (Fin m) ℚ) :=
    idealS m m ⊔ Ideal.span (X '' {j : Fin m | s ≤ j.val})
  let B := Finset.univ.filter (fun i : Fin m => X i ∉ J.radical)
  intro j
  by_contra hj
  have hn : B.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := B.max' hn
  have hi : X i ∉ J.radical := (Finset.mem_filter.mp (B.max'_mem hn)).2
  have hsi : i.val < s := by
    by_contra! hh
    have he : Ideal.span (X '' {j : Fin m | s ≤ j.val}) ≤ J := le_sup_right
    exact hi (Ideal.le_radical (he (Ideal.subset_span ⟨i,hh,rfl⟩)))
  have hle : idealS m s ⊔ Ideal.span (X '' Set.Ioi i) ≤ J.radical := by
    apply sup_le
    · apply le_trans _ Ideal.le_radical
      apply le_trans _ (show idealS m m ≤ J from le_sup_left)
      apply Ideal.span_mono
      rintro _ ⟨k,_,rfl⟩
      exact ⟨k,k.isLt,rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨l,hl,rfl⟩
      by_contra hh
      have hli : l ≤ i := B.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
      exact (show i < l from hl).not_ge hli
  have ch : ∀ p ∈ idealS m s, ∀ k, homogeneousComponent k p ∈ idealS m s := by
    apply component_closed
    rintro _ ⟨l,_,rfl⟩
    exact ⟨_,g_hom l⟩
  have ha : X i ∈ (leadingIdeal (idealS m s)).radical := by
    rw [h]
    exact Ideal.subset_span ⟨i,hsi,rfl⟩
  exact hi ((Ideal.radical_le_radical_iff.mpr hle) ((axis_test ch i).mp ha))

theorem section_iff (m s : ℕ) :
    ((leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
      (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ}) ↔
    ∀ i : Fin m, X i ∈ (idealS m m ⊔ Ideal.span (X '' {j : Fin m | s ≤ j.val})).radical :=
  ⟨fun h => to_section m s h.1,from_section m s⟩

theorem prefixes (m : ℕ)
    (h : (leadingIdeal (idealS m m)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < m ∧ q = X i}) (s : ℕ) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply from_section
  intro i
  have hle : {j : Fin m | m ≤ j.val} ⊆ {j : Fin m | s ≤ j.val} :=
    fun j hj => False.elim (j.isLt.not_ge hj)
  exact (Ideal.radical_mono (sup_le_sup_left (Ideal.span_mono (Set.image_mono hle)) _))
    (to_section m m h i)

end Resultants

namespace Resultants

variable {m : ℕ}

lemma section_points (m s : ℕ) :
    (∀ i : Fin m, X i ∈ (idealS m m ⊔ Ideal.span (X '' {j : Fin m | s ≤ j.val})).radical) ↔
    (∀ a : Fin m → ℂ, (∀ j, aeval a (g m j) = 0) →
      (∀ j : Fin m, s ≤ j.val → a j = 0) → ∀ i, a i = 0) := by
  simp only [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff,
    idealS, ← Ideal.span_union, zeroLocus_span, Set.mem_ofPred_eq, aeval_X]
  constructor
  · intro h a ha ht i
    apply h i a
    rintro _ (⟨j,_,rfl⟩|⟨j,hj,rfl⟩)
    · exact ha j
    · rw [aeval_X]
      exact ht j hj
  · intro h i a ha
    apply h a _ _ i
    · intro j
      exact ha _ (Or.inl ⟨j,j.isLt,rfl⟩)
    · intro j hj
      simpa only [aeval_X] using ha _ (Or.inr ⟨j,hj,rfl⟩)

lemma monic_main (m : ℕ) : (f m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, deg_main, coeff_main]

lemma res_point (a : Fin m → ℂ) (j : Fin m) :
    aeval a (g m j) = 0 ↔
      ∃ r : ℂ, let P := (f m).map (aeval (R := ℚ) a).toRingHom
        P.eval r = 0 ∧ (Polynomial.derivative^[m-j.val] P).eval r = 0 := by
  let e : MvPolynomial (Fin m) ℚ →+* ℂ := (aeval a).toRingHom
  let P := (f m).map e
  let Q := (Polynomial.derivative^[m-j.val] (f m)).map e
  have hP : P.Monic := (monic_main m).map e
  have hd : P.natDegree = (f m).natDegree := (monic_main m).natDegree_map e
  change e (g m j) = 0 ↔ ∃ r : ℂ,
    P.eval r = 0 ∧ (Polynomial.derivative^[m-j.val] P).eval r = 0
  rw [g, ← Polynomial.resultant_map_map, ← hd,
    Polynomial.resultant_eq_prod_eval P Q _ Polynomial.natDegree_map_le
      (IsAlgClosed.splits _), hP.leadingCoeff, one_pow, one_mul,
    Multiset.prod_eq_zero_iff, Multiset.mem_map]
  simp only [Polynomial.mem_roots hP.ne_zero, Polynomial.IsRoot.def, P, Q,
    Polynomial.iterate_derivative_map]

end Resultants

namespace Resultants

variable {m : ℕ}

lemma hasse_at (a : Fin m → ℂ) (x : ℂ) (k : ℕ) :
    (Polynomial.hasseDeriv k ((f m).map (aeval (R := ℚ) a).toRingHom)).eval x =
      (↑((m+1).choose k) * x^(m+1-k) +
    ∑ i : Fin m, ↑((m-i.val).choose k) * a i^(i.val+1) * x^(m-i.val-k)) := by
  simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.X_pow_eq_monomial, map_add, map_sum, Polynomial.hasseDeriv_monomial,
    Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_one, map_pow, aeval_X]

lemma hasse_test (P : Polynomial ℂ) (x : ℂ) (k : ℕ) :
    (Polynomial.derivative^[k] P).eval x = 0 ↔ (Polynomial.hasseDeriv k P).eval x = 0 := by
  have hc : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply,
    Polynomial.eval_smul, nsmul_eq_mul, mul_eq_zero, or_iff_right hc]

lemma common_iff (a : Fin m → ℂ) :
    (∀ j, aeval a (g m j) = 0) ↔
    ∃ r : Fin m → ℂ, (∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) ∧
      ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0 := by
  have hp (x : ℂ) : ((f m).map (aeval (R := ℚ) a).toRingHom).eval x =
      x^(m+1) + ∑ i : Fin m, a i^(i.val+1) * x^(m-i.val) := by
    simpa using hasse_at a x 0
  have hq (j : Fin m) (x : ℂ) :
      (Polynomial.hasseDeriv (m-j.val) ((f m).map (aeval (R := ℚ) a).toRingHom)).eval x =
        (↑((m+1).choose (m-j.val)) * x^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * x^(j.val-i.val)) := by
    rw [hasse_at, show m+1-(m-j.val) = j.val+1 by omega]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show m-i.val-(m-j.val) = j.val-i.val by omega]
  simp only [res_point, hp, hasse_test, hq]
  constructor
  · intro h
    choose r hr ht using h
    exact ⟨r,hr,ht⟩
  · rintro ⟨r,hr,ht⟩ j
    exact ⟨r j,hr j,ht j⟩

/-- Exact system of ordinary polynomial equations. The second line of
equations uses divided derivatives and has integer coefficients. -/
theorem equations (m s : ℕ) :
    ((leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
      (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ}) ↔
    ∀ a r : Fin m → ℂ, (∀ i : Fin m, s ≤ i.val → a i = 0) →
      (∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) →
      (∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) → ∀ i, a i = 0 := by
  rw [section_iff, section_points]
  constructor
  · intro h a r ht hr hq
    exact h a ((common_iff a).mpr ⟨r,hr,hq⟩) ht
  · intro h a ha ht
    obtain ⟨r,hr,hq⟩ := (common_iff a).mp ha
    exact h a r ht hr hq

end Resultants

namespace Resultants

/-- A place at a given rational prime, with no algebraicity hypothesis
on the coefficients or on the chosen roots. -/
lemma place_over {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℂ, (p : IsLocalRing.ResidueField V) = 0 := by
  let A := (Int.castRingHom ℂ).range
  let I : Ideal A := Ideal.span {(p : A)}
  have hI : I ≠ ⊤ := by
    apply Ideal.span_singleton_ne_top
    rintro ⟨u,hu⟩
    have h : (p : A) * (↑(u⁻¹) : A) = 1 := by rw [← hu]; simp
    have hc := congrArg A.subtype h
    obtain ⟨z,hz⟩ := RingHom.mem_range.mp (show (↑(↑(u⁻¹) : A) : ℂ) ∈ A from (↑(u⁻¹) : A).2)
    change (z : ℂ) = A.subtype (↑(u⁻¹) : A) at hz
    rw [map_mul, map_natCast, ← hz, map_one] at hc
    have ht : (p : ℤ) * z = 1 := by exact_mod_cast hc
    have hn := Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨z,ht⟩)
    have := hp.two_le
    omega
  obtain ⟨V,_,hV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have ha : (p : ℂ) ∈ (V.nonunits : Set ℂ) :=
    hV ⟨(p : A),Ideal.mem_span_singleton_self _,map_natCast A.subtype p⟩
  rw [← ValuationSubring.image_maximalIdeal] at ha
  obtain ⟨x,hx,e⟩ := ha
  have ex : x = (p : V) := by
    apply Subtype.ext
    exact e.trans (map_natCast V.subtype p).symm
  subst x
  exact ⟨V,by simpa only [map_natCast] using (IsLocalRing.residue_eq_zero_iff (p : V)).mpr hx⟩

lemma normalize {ι : Type} [Fintype ι] (V : ValuationSubring ℂ)
    (v : ι → ℂ) (h : ∃ i, v i ≠ 0) :
    ∃ (c : ℂ) (w : ι → V), c ≠ 0 ∧ (∀ i, (w i : ℂ) = v i / c) ∧ ∃ j, w j = 1 := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => V.valuation (v k))
    ⟨i,Finset.mem_univ i⟩
  have hpos : 0 < V.valuation (v j) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hi)) (hj i (Finset.mem_univ _))
  have hne := V.valuation.ne_zero_iff.mp hpos.ne'
  have hv (k : ι) : v k / v j ∈ V := by
    rw [← V.valuation_le_one_iff, Valuation.map_div, div_le_one₀ hpos]
    exact hj k (Finset.mem_univ _)
  refine ⟨v j,fun k => ⟨_,hv k⟩,hne,fun _ => rfl,j,?_⟩
  exact Subtype.ext (div_self hne)

end Resultants

namespace Resultants

variable {m : ℕ}

lemma divide_root (a r : Fin m → ℂ) (c : ℂ) (j : Fin m)
    (hr : ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) :
    ((r j / c)^(m+1) + ∑ i : Fin m, (a i / c)^(i.val+1) * (r j / c)^(m-i.val)) = 0 := by
  have h := congrArg (fun x : ℂ => x / c^(m+1)) hr
  simp only [add_div, Finset.sum_div, zero_div] at h
  rw [← h, div_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, show i.val+1+(m-i.val) = m+1 by omega]

lemma divide_deriv (a r : Fin m → ℂ) (c : ℂ) (j : Fin m)
    (hq : (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) :
    (↑((m+1).choose (m-j.val)) * (r j / c)^(j.val+1) +
      ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) *
        (a i / c)^(i.val+1) * (r j / c)^(j.val-i.val)) = 0 := by
  have h := congrArg (fun x : ℂ => x / c^(j.val+1)) hq
  simp only [add_div, Finset.sum_div, zero_div] at h
  rw [← h, div_pow, ← mul_div_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val ≤ j.val
  · rw [div_pow, div_pow, ← mul_div_assoc _ (a i ^ (i.val+1)) _, div_mul_div_comm, ← pow_add,
      show i.val+1+(j.val-i.val) = j.val+1 by omega]
  · simp [Nat.choose_eq_zero_of_lt (by omega : m-i.val < m-j.val)]

lemma normalized_system (V : ValuationSubring ℂ) {a r : Fin m → ℂ}
    (h : ∃ i, a i ≠ 0)
    (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0)
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) :
    ∃ b u : Fin m → V, ((∃ i, b i = 1) ∨ ∃ i, u i = 1) ∧
      (∀ i : Fin m, a i = 0 → b i = 0) ∧
      (∀ j, ((u j)^(m+1) + ∑ i : Fin m, b i^(i.val+1) * (u j)^(m-i.val)) = 0) ∧
      (∀ j, (↑((m+1).choose (m-j.val)) * (u j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * b i^(i.val+1) * (u j)^(j.val-i.val)) = 0) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨c,w,_,hw,j,hj⟩ := normalize V (Sum.elim a r) ⟨Sum.inl i,hi⟩
  let b (i : Fin m) := w (Sum.inl i)
  let u (i : Fin m) := w (Sum.inr i)
  have hb (i : Fin m) : V.subtype (b i) = a i / c := hw (Sum.inl i)
  have hu (i : Fin m) : V.subtype (u i) = r i / c := hw (Sum.inr i)
  refine ⟨b,u,?_,?_,?_,?_⟩
  · cases j with
    | inl j => exact Or.inl ⟨j,hj⟩
    | inr j => exact Or.inr ⟨j,hj⟩
  · intro i hsi
    apply V.subtype_injective
    rw [hb, hsi, zero_div, map_zero]
  · intro l
    apply V.subtype_injective
    simp only [map_add, map_pow, map_sum, map_mul, hb, hu, map_zero]
    exact divide_root a r c l (hr l)
  · intro l
    apply V.subtype_injective
    simp only [map_add, map_pow, map_sum, map_mul, map_natCast, hb, hu, map_zero]
    exact divide_deriv a r c l (hq l)

end Resultants

namespace Resultants

/-- A residue-field certificate for either ambient ring at a fixed prefix. -/
theorem specialize {m s p : ℕ} (hp : p.Prime)
    (test : ∀ (K : Type) [Field K], (p : K) = 0 → ∀ a r : Fin m → K,
      (∀ i : Fin m, s ≤ i.val → a i = 0) →
      (∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) →
      (∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) → ∀ i, a i = 0) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply (equations m s).mpr
  intro a r ht hr hq i
  by_contra hi
  obtain ⟨V,hV⟩ := place_over hp
  obtain ⟨b,u,hone,hb,hu,hv⟩ := normalized_system V ⟨i,hi⟩ hr hq
  let K := IsLocalRing.ResidueField V
  let e : V →+* K := IsLocalRing.residue V
  let B := e ∘ b
  let U := e ∘ u
  have hz (j : Fin m) : ((U j)^(m+1) + ∑ i : Fin m, B i^(i.val+1) * (U j)^(m-i.val)) = 0 := by
    simpa only [B, U, Function.comp_apply, map_add, map_mul, map_pow, map_sum, map_zero]
      using congrArg e (hu j)
  have hzero : ∀ i, B i = 0 := by
    refine test K hV B U ?_ hz ?_
    · intro l hl
      simp only [B,Function.comp_apply,hb l (ht l hl),map_zero]
    · intro j
      simpa only [B, U, Function.comp_apply, map_add, map_mul, map_pow, map_sum, map_natCast,
        map_zero] using congrArg e (hv j)
  rcases hone with ⟨l,hl⟩ | ⟨l,hl⟩
  · have h1 : B l = 1 := by simp [B,hl]
    exact one_ne_zero (h1.symm.trans (hzero l))
  · have h1 : U l = 1 := by simp [U,hl]
    have h2 := hz l
    simp [hzero,h1] at h2

end Resultants

namespace Resultants

variable {m : ℕ} {K : Type} [Field K] {a r : Fin m → K}

lemma symmetric_binom (i : Fin m) :
    (m+1).choose (m-i.val) = (m+1).choose (i.val+1) := by
  rw [show m-i.val = m+1-(i.val+1) by omega, Nat.choose_symm (by omega)]

lemma nested_binom (i j : Fin m) :
    (m+1).choose (m-i.val) * (m-i.val).choose (m-j.val) =
    (m+1).choose (m-j.val) * (j.val+1).choose (i.val+1) := by
  by_cases h : i.val ≤ j.val
  · rw [Nat.choose_mul (by omega : m-j.val ≤ m-i.val),
      show m+1-(m-j.val) = j.val+1 by omega,
      show m-i.val-(m-j.val) = j.val+1-(i.val+1) by omega, Nat.choose_symm (by omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m-i.val < m-j.val),
      Nat.choose_eq_zero_of_lt (by omega : j.val+1 < i.val+1), mul_zero, mul_zero]

/-- A coefficient can survive only on the nonzero part of Pascal's row. -/
lemma supported (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) (j : Fin m) :
    ((m+1).choose (m-j.val) : K) = 0 → a j = 0 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro hz
    have h := hq j
    rw [hz, zero_mul, zero_add, Finset.sum_eq_single j] at h
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at h
      exact eq_zero_of_pow_eq_zero h
    · intro i _ hij
      by_cases hi : i < j
      · have he : ((m+1).choose (m-i.val) : K) * ((m-i.val).choose (m-j.val) : K) =
            ((m+1).choose (m-j.val) : K) * ((j.val+1).choose (i.val+1) : K) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, nested_binom]
        rw [hz, zero_mul] at he
        rcases mul_eq_zero.mp he with he | he
        · simp [ih i hi he]
        · rw [he, zero_mul, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : m-i.val < m-j.val), Nat.cast_zero,
          zero_mul, zero_mul]
    · simp

lemma roots_zero (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) (ha : ∀ i, a i = 0) :
    ∀ j, r j = 0 := by
  intro j
  apply eq_zero_of_pow_eq_zero (n := m+1)
  simpa [ha] using hr j

lemma lone_index (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0)
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) (j : Fin m) (hj : a j ≠ 0)
    (honly : ∀ i, i ≠ j → a i = 0) :
    ((m+1).choose (m-j.val) : K) = 1 := by
  have h₁ := hr j
  have h₂ := hq j
  rw [Finset.sum_eq_single j] at h₁ h₂
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at h₂
    have hne : r j ≠ 0 := by
      intro hz
      simp [hz,hj] at h₂
    rw [show m+1 = j.val+1+(m-j.val) by omega, pow_add, ← add_mul] at h₁
    replace h₁ := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero _ hne)
    apply mul_right_cancel₀ (pow_ne_zero (j.val+1) hne)
    rw [one_mul]
    exact add_right_cancel (h₂.trans h₁.symm)
  all_goals first | (intro i _ h; simp [honly i h]) | simp

end Resultants

namespace Resultants

lemma row_support {p d q k i : ℕ} (hp : p.Prime) (hq : q = p^k) (hd : q ∣ d)
    (hi : ¬ p ∣ d.choose i) : q ∣ i := by
  cases i with
  | zero => exact dvd_zero q
  | succ i =>
    have hc : q.Coprime (d.choose (i+1)) := hq ▸
      (hp.coprime_iff_not_dvd.mpr hi).pow_left k
    apply hc.dvd_of_dvd_mul_right
    rw [mul_comm]
    cases d with
    | zero => exact False.elim (hi (by simp))
    | succ d =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _

lemma residue_support {p m k t : ℕ} (hp : p.Prime) (hd : m+1 = p^k * t)
    {K : Type} [Field K] [CharP K p] {a r : Fin m → K}
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) {j : Fin m} (hj : a j ≠ 0) :
    p^k ∣ j.val+1 := by
  apply row_support hp rfl (show p^k ∣ m+1 by rw [hd]; exact dvd_mul_right _ _)
  intro he
  apply hj
  apply supported hq
  rw [symmetric_binom]
  exact (CharP.cast_eq_zero_iff K p _).mpr he

lemma row_entry {p k t l : ℕ} (hp : p.Prime)
    (K : Type) [Field K] [CharP K p] :
    (((p^k * t).choose (p^k * l)) : K) = (t.choose l : K) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact CharP.natCast_eq_natCast' K p Choose.choose_pow_mul_pow_mul_modEq_choose_nat

/-- A prefix with at most one possible surviving index. Even that index
is excluded unless the cofactor is one modulo the prime. -/
theorem short_section {p m s k t : ℕ} (hp : p.Prime) (hd : m+1 = p^k * t)
    (hs : s < 2*p^k) (hc : s < p^k ∨ ¬ t ≡ 1 [MOD p]) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply specialize hp
  intro K _ he a r ht hr hq j
  let _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr he
  have hf (i : Fin m) (hi : a i ≠ 0) : i.val+1 = p^k := by
    have hdv := residue_support hp hd hq hi
    have hl : i.val < s := lt_of_not_ge fun h => hi (ht i h)
    have hp' : 0 < p^k := pow_pos hp.pos _
    obtain ⟨b,hb⟩ := hdv
    rcases Nat.lt_trichotomy b 1 with h | h | h
    · rw [show b=0 by omega, mul_zero] at hb
      omega
    · rwa [h, mul_one] at hb
    · have := Nat.mul_le_mul_left (p^k) (show 2 ≤ b by omega)
      omega
  by_contra hj
  have hg := hf j hj
  rcases hc with hc | hc
  · exact hj (ht j (by omega))
  have hu := lone_index hr hq j hj (fun i h => by
    by_contra hi
    exact h (Fin.ext (by have := hf i hi; omega)))
  rw [symmetric_binom, hd, hg] at hu
  have hv := row_entry (k := k) (t := t) (l := 1) hp K
  rw [mul_one, Nat.choose_one_right] at hv
  apply hc
  apply (CharP.natCast_eq_natCast K p).mp
  rw [← hv, hu, Nat.cast_one]

theorem prime_power {p m k : ℕ} (hp : p.Prime) (hd : m+1 = p^k)
    (s : ℕ) (hs : s ≤ m) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} :=
  short_section (t := 1) (k := k) hp (by simpa using hd) (by omega) (Or.inl (by omega))

theorem twice_prime_power {p m k : ℕ} (hp : p.Prime) (hd : m+1 = 2*p^k)
    (s : ℕ) (hs : s ≤ m) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply short_section (t := 2) (k := k) hp (hd.trans (mul_comm ..)) (by omega)
  right
  intro he
  have hdv := he.dvd
  rw [show ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = -1 by norm_num, dvd_neg] at hdv
  exact hp.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hdv))

end Resultants

namespace Resultants

variable {m n q : ℕ}

lemma compressed_indices (hq : 0 < q) (hm : m+1 = q*(n+1)) :
    ∃ e : Fin n → Fin m, Function.Injective e ∧
      (∀ i, (e i).val+1 = q*(i.val+1)) ∧
      (∀ i, m-(e i).val = q*(n-i.val)) ∧
      (∀ i j, (e j).val-(e i).val = q*(j.val-i.val)) ∧
      ∀ j : Fin m, q ∣ j.val+1 → ∃ i, e i = j := by
  have hl (i : Fin n) : q*(i.val+1)-1 < m := by
    have hh := Nat.mul_lt_mul_of_pos_left (show i.val+1 < n+1 by omega) hq
    have hp := Nat.mul_pos hq (Nat.succ_pos i.val)
    change 0 < q*(i.val+1) at hp
    omega
  let e (i : Fin n) : Fin m := ⟨q*(i.val+1)-1,hl i⟩
  have he (i : Fin n) : (e i).val+1 = q*(i.val+1) := by
    exact Nat.sub_add_cancel (Nat.mul_pos hq (by omega))
  refine ⟨e,?_,he,?_,?_,?_⟩
  · intro i j h
    have hh := Nat.eq_of_mul_eq_mul_left hq ((he i).symm.trans (by rw [h,he]))
    exact Fin.ext (by omega)
  · intro i
    have h := he i
    rw [Nat.mul_sub]
    simp only [mul_add, mul_one] at h hm
    omega
  · intro i j
    have h := he i
    have h' := he j
    rw [Nat.mul_sub]
    simp only [mul_add, mul_one] at h h'
    omega
  · rintro j ⟨b,hb⟩
    have hz : 0 < b := Nat.pos_of_ne_zero fun he' => by rw [he',mul_zero] at hb; omega
    have hb' := (Nat.mul_lt_mul_left hq).mp (show q*b < q*(n+1) by omega)
    let i : Fin n := ⟨b-1,by omega⟩
    refine ⟨i,Fin.ext ?_⟩
    have hh := he i
    rw [show i.val+1=b by dsimp [i]; omega, ← hb] at hh
    omega

lemma compress_sum {K : Type} [Field K] {a : Fin m → K}
    {e : Fin n → Fin m} (he : Function.Injective e)
    (hc : ∀ i, a i ≠ 0 → ∃ l, e l = i)
    (P : Fin m → K) (u : Fin n → K)
    (hz : ∀ i, a i = 0 → P i = 0) (h : ∀ j, u j = P (e j)) :
    ∑ j, u j = ∑ i, P i := by
  apply Finset.sum_of_injOn e he.injOn (fun _ _ => Finset.mem_univ _)
  · intro i _ hn
    apply hz
    by_contra hi
    obtain ⟨l,hl⟩ := hc i hi
    exact hn ⟨l,Finset.mem_univ _,hl⟩
  · exact fun j _ => h j

end Resultants

namespace Resultants

/-- Lucas descent with an arbitrary power of the characteristic. It also
divides the number of coefficients that are allowed to be nonzero. -/
theorem compress {m n k p s : ℕ} (hp : p.Prime) (hd : m+1 = p^k*(n+1))
    (test : ∀ (K : Type) [Field K] [CharP K p], ∀ a r : Fin n → K,
      (∀ i : Fin n, s / p^k ≤ i.val → a i = 0) →
      (∀ j, ((r j)^(n+1) + ∑ i : Fin n, a i^(i.val+1) * (r j)^(n-i.val)) = 0) →
      (∀ j, (↑((n+1).choose (n-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin n, ↑((n-i.val).choose (n-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) → ∀ i, a i = 0) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply specialize hp
  intro K _ hK a r ht hr hq
  let _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hK
  have hpos : 0 < p^k := pow_pos hp.pos _
  obtain ⟨e,he,he₁,he₂,he₃,he₄⟩ := compressed_indices hpos hd
  have hc (i : Fin m) (hi : a i ≠ 0) : ∃ l, e l = i := he₄ i (residue_support hp hd hq hi)
  let b (i : Fin n) := a (e i) ^ (p^k)
  let u (i : Fin n) := r (e i) ^ (p^k)
  have hb : ∀ i, b i = 0 := by
    apply test K b u
    · intro i hi
      have hs' : s < p^k * (i.val+1) := by
        rw [mul_comm, ← Nat.div_lt_iff_lt_mul hpos]
        omega
      rw [← he₁] at hs'
      dsimp [b]
      rw [ht (e i) (by omega), zero_pow hpos.ne']
    · intro j
      refine Eq.trans ?_ (hr (e j))
      apply congrArg₂ (· + ·)
      · dsimp [u]
        rw [← pow_mul, hd]
      · apply compress_sum he hc
        · intro i hi
          simp [hi]
        · intro i
          dsimp [u,b]
          rw [← pow_mul, ← pow_mul, he₁, he₂]
    · intro j
      refine Eq.trans ?_ (hq (e j))
      apply congrArg₂ (· + ·)
      · dsimp [u]
        rw [hd, he₂, he₁, row_entry hp K, ← pow_mul]
      · apply compress_sum he hc
        · intro i hi
          simp [hi]
        · intro i
          dsimp [b,u]
          rw [he₂, he₂, he₁, he₃, row_entry hp K, ← pow_mul, ← pow_mul]
  intro i
  by_contra hi
  obtain ⟨l,rfl⟩ := hc i hi
  exact pow_ne_zero _ hi (hb l)

end Resultants

namespace Resultants

variable {K : Type} [Field K]

lemma cubic_test (h2 : (2:K) ≠ 0) (A B x y : K)
    (hx : x^3+A*x^2+B*x=0) (hdx : 3*x+A=0)
    (hy : y^3+A*y^2+B*y=0) (hdy : 3*y^2+2*A*y+B=0) :
    A = 0 ∧ B = 0 := by
  by_cases hz : x = 0
  · subst x
    simp at hdx
    subst A
    refine ⟨rfl,?_⟩
    by_cases h : y = 0
    · simpa [h] using hdy
    have hb : 2*y^3 = 0 := by linear_combination y*hdy - hy
    exact False.elim (mul_ne_zero h2 (pow_ne_zero _ h) hb)
  exfalso
  have hB : B-2*x^2=0 := by
    apply mul_left_cancel₀ hz
    rw [mul_zero]
    linear_combination hx - x^2*hdx
  have he : y*(y-x)*(y-2*x) = 0 := by
    linear_combination hy - y^2*hdx - y*hB
  have hb : 2*x^2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ hz)
  rcases mul_eq_zero.mp he with hy' | hy'
  · rcases mul_eq_zero.mp hy' with hy' | hy'
    · subst y
      apply hb
      linear_combination hdy - hB
    · rw [sub_eq_zero.mp hy'] at hdy
      apply pow_ne_zero 2 hz
      linear_combination hB + 2*x*hdx - hdy
  · rw [sub_eq_zero.mp hy'] at hdy
    apply hb
    linear_combination hdy - 4*x*hdx - hB

theorem thrice_odd_prime_power {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : m+1 = 3*p^k) (s : ℕ) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply compress (n := 2) (k := k) hp (hd.trans (mul_comm ..))
  intro K _ _ a r _ hr hq
  have h2 : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := K) (n := 2), ne_eq, CharP.cast_eq_zero_iff K p]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have h := cubic_test h2 (a 0) (a 1 ^ 2) (r 0) (r 1)
  have ha := hr 0
  have hb := hr 1
  have hc := hq 0
  have he := hq 1
  norm_num [Fin.sum_univ_succ, Nat.choose] at ha hb hc he
  obtain ⟨h₁,h₂⟩ := h (by linear_combination ha) (by linear_combination hc)
    (by linear_combination hb) (by linear_combination he)
  intro i
  fin_cases i
  · exact h₁
  · exact eq_zero_of_pow_eq_zero h₂

end Resultants

namespace Resultants

variable {K : Type} [Field K]

/-- If only the first two coefficients can occur, the test reduces to
evaluating one quadratic on at most three points. -/
lemma two_test (D A B x y : K)
    (h1 : D-1 ≠ 0) (h2 : D-2 ≠ 0) (h3 : D+1 ≠ 0) (h4 : D^2-2*D-1 ≠ 0)
    (htwo : (2:K) ≠ 0)
    (hx : x = 0 ∨ x^2+A*x+B=0) (hdx : D*x+A=0)
    (hy : y = 0 ∨ y^2+A*y+B=0)
    (hdy : D*(D-1)*y^2+2*(D-1)*A*y+2*B=0) :
    A = 0 ∧ B = 0 := by
  rcases hx with hx|hx
  · subst x
    simp at hdx
    subst A
    refine ⟨rfl,?_⟩
    rcases hy with hy | hy
    · subst y
      exact (mul_eq_zero.mp (by simpa using hdy : 2*B=0)).resolve_left htwo
    · by_cases hz : y = 0
      · simpa [hz] using hy
      exfalso
      apply mul_ne_zero (mul_ne_zero h2 h3) (pow_ne_zero 2 hz)
      linear_combination hdy - 2*hy
  by_cases hz : x = 0
  · simp [hz] at hx hdx
    exact ⟨hdx,hx⟩
  exfalso
  have hB : B-(D-1)*x^2=0 := by linear_combination hx - x*hdx
  have hb : (D-1)*x^2 ≠ 0 := mul_ne_zero h1 (pow_ne_zero _ hz)
  rcases hy with hy|hy
  · subst y
    apply mul_ne_zero htwo hb
    linear_combination hdy - 2*hB
  have hf : (y-x)*(y-(D-1)*x) = 0 := by linear_combination hy - y*hdx - hB
  rcases mul_eq_zero.mp hf with he | he
  · rw [sub_eq_zero.mp he] at hdy
    apply mul_ne_zero h2 hb
    linear_combination 2*hB + 2*(D-1)*x*hdx - hdy
  · rw [sub_eq_zero.mp he] at hdy
    apply mul_ne_zero (mul_ne_zero h2 h4) hb
    linear_combination hdy - 2*(D-1)^2*x*hdx - 2*hB

end Resultants

namespace Resultants

variable {K : Type} [Field K] {m : ℕ} {a r : Fin m → K}

lemma first_two (hm : 2 ≤ m) (ha : ∀ i : Fin m, 2 ≤ i.val → a i = 0)
    (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0)
    (h1 : (m:K)+1-1 ≠ 0) (h2 : (m:K)+1-2 ≠ 0)
    (h3 : (m:K)+1+1 ≠ 0) (h4 : ((m:K)+1)^2-2*(m+1)-1 ≠ 0)
    (htwo : (2:K) ≠ 0) : ∀ i, a i = 0 := by
  let l : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hl : l.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hne : l ≠ b := by omega
  have cut (g : Fin m → K) (h : ∀ i, 2 ≤ i.val → g i = 0) :
      ∑ i, g i = g l + g b := by
    have hsub : {l,b} ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
    rw [← Finset.sum_subset (f := g) hsub, Finset.sum_pair hne]
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply h
    omega
  have hroot (j : Fin m) : r j = 0 ∨ (r j)^2 + a l * r j + (a b)^2 = 0 := by
    by_cases hz : r j = 0
    · exact Or.inl hz
    right
    have he := hr j
    rw [cut _ (by intro i h; simp [ha i h]), hl, hb,
      Nat.sub_zero, zero_add, pow_one] at he
    rw [show m+1 = (m-1)+2 by omega, pow_add, show (r j)^m = (r j)^(m-1)*r j by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]] at he
    apply mul_left_cancel₀ (pow_ne_zero (m-1) hz)
    rw [mul_zero]
    linear_combination he
  have hdx := hq l
  rw [cut _ (by intro i h; simp [ha i h]), symmetric_binom, hl, hb] at hdx
  simp only [zero_add, Nat.choose_one_right, Nat.sub_zero, Nat.choose_self,
    Nat.choose_eq_zero_of_lt (by omega : m-1 < m), Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    one_mul, mul_one, zero_mul, add_zero, pow_one, pow_zero] at hdx
  have hdy := hq b
  rw [cut _ (by intro i h; simp [ha i h]), symmetric_binom, hl, hb] at hdy
  rw [Nat.sub_zero, Nat.choose_symm (by omega : 1 ≤ m), Nat.choose_one_right] at hdy
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, zero_add, Nat.sub_zero, one_mul,
    mul_one, pow_one, pow_zero] at hdy
  have he : ((m:K)+1)*m = ((m+1).choose 2 : K)*2 := by
    have h := Nat.add_one_mul_choose_eq m 1
    rw [Nat.choose_one_right] at h
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,one_add_one_eq_two,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → K) h
  obtain ⟨hu,hv⟩ := two_test ((m:K)+1) (a l) (a b ^ 2) (r l) (r b) h1 h2 h3 h4 htwo
    (hroot l) hdx (hroot b) (by linear_combination 2*hdy + (r b)^2*he)
  intro i
  by_cases h : 2 ≤ i.val
  · exact ha i h
  rcases (show i=l ∨ i=b by omega) with h|h
  · exact h.symm ▸ hu
  · rw [h]; exact eq_zero_of_pow_eq_zero hv

theorem first_two_prefixes {m s : ℕ} (hm : 1 ≤ m) (hsm : s ≤ m) (hs : s ≤ 2) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  by_cases h : m = 1
  · subst m
    exact twice_prime_power (p := 2) (k := 0) Nat.prime_two (by decide) s (by omega)
  have hl : 2 ≤ m := by omega
  apply (equations m s).mpr
  intro a r ht hr hq
  apply first_two hl (fun i hi => ht i (hs.trans hi)) hr hq
  · simp [show m ≠ 0 by omega]
  · intro hh
    have he : (m:ℂ)+1 = 2 := sub_eq_zero.mp hh
    exact (by omega : m+1 ≠ 2) (by exact_mod_cast he)
  · rw [add_assoc, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, ← Nat.cast_add]
    exact_mod_cast (by omega : m+(1+1) ≠ 0)
  · rw [show ((m:ℂ)+1)^2-2*(m+1)-1 = (m:ℂ)^2-2 by ring]
    intro hh
    have he : (m:ℂ)^2 = 2 := sub_eq_zero.mp hh
    have hh' : m^2 = 2 := by exact_mod_cast he
    nlinarith
  · norm_num

theorem two_blocks {p n m k s : ℕ} (hp : p.Prime) (hd : m+1 = p^k*(n+1))
    (hn : 2 ≤ n) (hs : s < 3*p^k)
    (h2 : ¬ p ∣ 2) (h0 : ¬ p ∣ n) (h1 : ¬ n ≡ 1 [MOD p])
    (h3 : ¬ p ∣ n+2) (h4 : ¬ n^2 ≡ 2 [MOD p]) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply compress hp hd
  intro L _ _ a r ht hr hq
  apply first_two hn (fun i hi => ht i (by
    have hp' : 0 < p^k := pow_pos hp.pos _
    have h := (Nat.div_lt_iff_lt_mul hp').mpr hs
    omega)) hr hq
  · rw [add_sub_cancel_right]
    exact fun h => h0 ((CharP.cast_eq_zero_iff L p _).mp h)
  · rw [show (n:L)+1-2 = (n:L)-1 by ring]
    intro h
    apply h1
    rw [← CharP.natCast_eq_natCast L p, Nat.cast_one, ← sub_eq_zero]
    exact h
  · intro h
    apply h3
    rw [← CharP.cast_eq_zero_iff L p, Nat.cast_add, Nat.cast_ofNat]
    linear_combination h
  · intro h
    apply h4
    rw [← CharP.natCast_eq_natCast L p, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination h
  · intro h
    apply h2
    rw [← CharP.cast_eq_zero_iff L p, Nat.cast_ofNat]
    exact h

end Resultants

namespace Resultants

variable {K : Type} [Field K]

/-- Move the common root with the first derivative to zero. The translated
quartic has a double root at zero and is controlled by the two-coefficient test. -/
lemma quartic_test (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0)
    (h7 : (7:K) ≠ 0) (A B C x y z : K)
    (hx : x^4+A*x^3+B*x^2+C*x=0) (hdx : 4*x+A=0)
    (hy : y^4+A*y^3+B*y^2+C*y=0) (hdy : 6*y^2+3*A*y+B=0)
    (hz : z^4+A*z^3+B*z^2+C*z=0) (hdz : 4*z^3+3*A*z^2+2*B*z+C=0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have shift (u : K) (hu : u^4+A*u^3+B*u^2+C*u=0) :
      u-z=0 ∨ (u-z)^2+(A+4*z)*(u-z)+(B+3*A*z+6*z^2)=0 := by
    by_cases h : u-z=0
    · exact Or.inl h
    right
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    rw [mul_zero]
    linear_combination hu - hz - (u-z)*hdz
  obtain ⟨hp,hq⟩ := two_test 4 (A+4*z) (B+3*A*z+6*z^2) (x-z) (y-z)
    (by convert h3 using 1; ring) (by convert h2 using 1; ring)
    (by convert h5 using 1; ring) (by convert h7 using 1; ring)
    h2 (shift x hx) (by linear_combination hdx)
    (shift y hy) (by linear_combination 2*hdy)
  have hz0 : z^4=0 := by
    linear_combination -hz + z*hdz - z^2*hq + z^3*hp
  have e := eq_zero_of_pow_eq_zero hz0
  subst z
  exact ⟨by simpa using hp,by simpa using hq,by simpa using hdz⟩

lemma prime_num_ne {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (h : p ≠ l)
    (L : Type) [Field L] [CharP L p] : (l : L) ≠ 0 :=
  fun he => h ((Nat.prime_dvd_prime_iff_eq hp hl).mp ((CharP.cast_eq_zero_iff L p l).mp he))

theorem four_times {p m k : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7)
    (hd : m+1 = 4*p^k) (s : ℕ) (hs : s ≤ m) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  by_cases hp2 : p = 2
  · subst p
    exact prime_power (k := k+2) Nat.prime_two
      (hd.trans (by rw [pow_add]; ring)) s hs
  apply compress (n := 3) (k := k) hp (hd.trans (mul_comm ..))
  intro L _ _ a r _ hr hq
  have h := quartic_test (K := L)
    (by simpa using prime_num_ne hp (by decide : Nat.Prime 2) hp2 L)
    (by simpa using prime_num_ne hp (by decide : Nat.Prime 3) hp3 L)
    (by simpa using prime_num_ne hp (by decide : Nat.Prime 5) hp5 L)
    (by simpa using prime_num_ne hp (by decide : Nat.Prime 7) hp7 L)
    (a 0) (a 1 ^ 2) (a 2 ^ 3) (r 0) (r 1) (r 2)
  have h₁ := hr 0
  have h₂ := hr 1
  have h₃ := hr 2
  have h₄ := hq 0
  have h₅ := hq 1
  have h₆ := hq 2
  norm_num [Fin.sum_univ_succ, Nat.choose] at h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨ha,hb,hc⟩ := h (by linear_combination h₁) (by linear_combination h₄)
    (by linear_combination h₂) (by linear_combination h₅)
    (by linear_combination h₃) (by linear_combination h₆)
  intro i
  fin_cases i
  · exact ha
  · exact eq_zero_of_pow_eq_zero hb
  · exact eq_zero_of_pow_eq_zero hc

end Resultants

namespace Resultants

variable {K : Type} [Field K]

lemma lin_obstruction {a b c e f z : K} (hp : a*z^2+b*z+c=0) (hq : e*z+f=0) :
    a*f^2 - b*e*f + c*e^2 = 0 := by
  rw [show f = -(e*z) by linear_combination hq]
  linear_combination e^2*hp

lemma quad_obstruction {a b c u v w z : K} (hp : a*z^2+b*z+c=0) (hq : u*z^2+v*z+w=0) :
    (a*w-c*u)^2 - (a*v-b*u)*(b*w-c*v) = 0 := by
  rw [show c = -(a*z^2+b*z) by linear_combination hp,
    show w = -(u*z^2+v*z) by linear_combination hq]
  ring

/- The first two witnesses after normalizing the third to one. The
nonlinear branch has just one quadratic, so two distinct roots there
must sum to d*x - 1. -/
set_option maxHeartbeats 1200000 in
lemma nine_cases (d x y : K)
    (hs : (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      d-1 ≠ 0 ∧
      d-2 ≠ 0 ∧
      d-3 ≠ 0 ∧
      d+1 ≠ 0 ∧
      2*d+1 ≠ 0 ∧
      d^2+2 ≠ 0 ∧
      d^2-2*d-1 ≠ 0 ∧
      4*d^5-13*d^4+10*d^3-10*d^2+4*d-4 ≠ 0 ∧
      3*d^4-17*d^3+18*d^2+12*d+2 ≠ 0 ∧
      d^7-11*d^5-2*d^4+4*d^3-20*d^2-8 ≠ 0 ∧
      d^5-10*d^4+31*d^3-26*d^2-10*d-2 ≠ 0 ∧
      d^6-9*d^5+30*d^4-48*d^3+36*d^2+8 ≠ 0 ∧
      d^10-13*d^9+59*d^8-89*d^7-80*d^6+312*d^5-142*d^4-92*d^3+112*d^2-40*d+8 ≠ 0)
    (hx : x = 0 ∨ x = 1 ∨ 6*x^2+6*(1-d*x)*x+(6*(1-d*x)+3*d^2*x-d^2-2)=0)
    (hy : y = 0 ∨ y = 1 ∨ 6*y^2+6*(1-d*x)*y+(6*(1-d*x)+3*d^2*x-d^2-2)=0)
    (hd : 3*d*(d-1)*y^2+(-6*(d-1)*d*x)*y+(3*d^2*x-d^2-2)=0) : False := by
  obtain ⟨h2,h3,hA,hB,hC,hL,hM,hN,hR,hE,hF,hG,hH,hI,hJ⟩ := hs
  have h6 : (6:K) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; ring
  have h9 : (9:K) ≠ 0 := by convert mul_ne_zero h3 h3 using 1; ring
  have h36 : (36:K) ≠ 0 := by convert mul_ne_zero h6 h6 using 1; ring
  rcases hx with hx|hx|hx
  · subst x
    rcases hy with hy|hy|hy
    · subst y
      apply hN
      linear_combination -hd
    · subst y
      apply mul_ne_zero hB hM
      linear_combination hd
    · have he := quad_obstruction hy hd
      apply mul_ne_zero (mul_ne_zero h9 hB) hG
      convert he using 1
      ring
  · subst x
    rcases hy with hy|hy|hy
    · subst y
      apply mul_ne_zero (mul_ne_zero h2 hA) hL
      linear_combination hd
    · subst y
      apply mul_ne_zero hB hA
      linear_combination -hd
    · have he := quad_obstruction hy hd
      apply mul_ne_zero (mul_ne_zero (mul_ne_zero h36 hB) (pow_ne_zero 2 hA)) hH
      convert he using 1
      ring
  · have hq : (6-6*d)*x^2+(3*d^2-6*d+6)*x+(4-d^2) = 0 := by linear_combination hx
    rcases hy with hy|hy|hy
    · subst y
      have hh : (3*d^2)*x+(-d^2-2)=0 := by linear_combination hd
      have he := lin_obstruction hq hh
      apply neg_ne_zero.mpr (mul_ne_zero h6 hE)
      convert he using 1
      ring
    · subst y
      have hh : (-3*d*(d-2))*x+(d-2)*(2*d+1)=0 := by linear_combination hd
      have he := lin_obstruction hq hh
      apply mul_ne_zero (mul_ne_zero h3 (pow_ne_zero 2 hB)) hF
      convert he using 1
      ring
    · have hh : 6*((y-x)*(y+x+1-d*x))=0 := by linear_combination hy - hx
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h6) with e|e
      · rw [sub_eq_zero.mp e] at hd
        have ht : (-3*d^2+3*d)*x^2+(3*d^2)*x+(-d^2-2)=0 := by linear_combination hd
        have he := quad_obstruction hq ht
        apply mul_ne_zero (mul_ne_zero (mul_ne_zero h9 hB) hA) hI
        convert he using 1
        ring
      · rw [show y = d*x-1-x by linear_combination e] at hd
        have ht : (3*d^4-15*d^3+21*d^2-9*d)*x^2+(-6*d^3+21*d^2-12*d)*x+
            (2*d^2-3*d-2)=0 := by linear_combination hd
        have he := quad_obstruction hq ht
        apply mul_ne_zero (mul_ne_zero (mul_ne_zero h9 hB) hA) hJ
        convert he using 1
        ring

end Resultants

namespace Resultants

variable {K : Type} [Field K]

lemma at_one (d A B C x y : K) (hs : (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      d-1 ≠ 0 ∧
      d-2 ≠ 0 ∧
      d-3 ≠ 0 ∧
      d+1 ≠ 0 ∧
      2*d+1 ≠ 0 ∧
      d^2+2 ≠ 0 ∧
      d^2-2*d-1 ≠ 0 ∧
      4*d^5-13*d^4+10*d^3-10*d^2+4*d-4 ≠ 0 ∧
      3*d^4-17*d^3+18*d^2+12*d+2 ≠ 0 ∧
      d^7-11*d^5-2*d^4+4*d^3-20*d^2-8 ≠ 0 ∧
      d^5-10*d^4+31*d^3-26*d^2-10*d-2 ≠ 0 ∧
      d^6-9*d^5+30*d^4-48*d^3+36*d^2+8 ≠ 0 ∧
      d^10-13*d^9+59*d^8-89*d^7-80*d^6+312*d^5-142*d^4-92*d^3+112*d^2-40*d+8 ≠ 0)
    (hx : x=0 ∨ x^3+A*x^2+B*x+C=0) (hdx : d*x+A=0)
    (hy : y=0 ∨ y^3+A*y^2+B*y+C=0)
    (hdy : d*(d-1)*y^2+2*(d-1)*A*y+2*B=0)
    (hz : 1+A+B+C=0) (hdz : d*(d-1)*(d-2)+3*(d-1)*(d-2)*A+6*(d-2)*B+6*C=0) :
    False := by
  have h3 := hs.2.2.2.2.1
  have hB : 6*B-(3*d^2*x-d^2-2) = 0 := by
    apply mul_left_cancel₀ h3
    rw [mul_zero]
    linear_combination hdz - 6*hz - 3*d*(d-3)*hdx
  have cut (u : K) (hu : u=0 ∨ u^3+A*u^2+B*u+C=0) :
      u=0 ∨ u=1 ∨ 6*u^2+6*(1-d*x)*u+(6*(1-d*x)+3*d^2*x-d^2-2)=0 := by
    rcases hu with hu|hu
    · exact Or.inl hu
    right
    by_cases he : u=1
    · exact Or.inl he
    right
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    rw [mul_zero]
    linear_combination 6*hu - 6*hz - 6*(u^2-1)*hdx - (u-1)*hB
  apply nine_cases d x y hs (cut x hx) (cut y hy)
  linear_combination 3*hdy - 6*(d-1)*y*hdx - hB

lemma three_test (d A B C x y z : K) (hs : (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      d-1 ≠ 0 ∧
      d-2 ≠ 0 ∧
      d-3 ≠ 0 ∧
      d+1 ≠ 0 ∧
      2*d+1 ≠ 0 ∧
      d^2+2 ≠ 0 ∧
      d^2-2*d-1 ≠ 0 ∧
      4*d^5-13*d^4+10*d^3-10*d^2+4*d-4 ≠ 0 ∧
      3*d^4-17*d^3+18*d^2+12*d+2 ≠ 0 ∧
      d^7-11*d^5-2*d^4+4*d^3-20*d^2-8 ≠ 0 ∧
      d^5-10*d^4+31*d^3-26*d^2-10*d-2 ≠ 0 ∧
      d^6-9*d^5+30*d^4-48*d^3+36*d^2+8 ≠ 0 ∧
      d^10-13*d^9+59*d^8-89*d^7-80*d^6+312*d^5-142*d^4-92*d^3+112*d^2-40*d+8 ≠ 0)
    (hx : x=0 ∨ x^3+A*x^2+B*x+C=0) (hdx : d*x+A=0)
    (hy : y=0 ∨ y^3+A*y^2+B*y+C=0)
    (hdy : d*(d-1)*y^2+2*(d-1)*A*y+2*B=0)
    (hz : z=0 ∨ z^3+A*z^2+B*z+C=0)
    (hdz : d*(d-1)*(d-2)*z^3+3*(d-1)*(d-2)*A*z^2+6*(d-2)*B*z+6*C=0) :
    A=0 ∧ B=0 ∧ C=0 := by
  have h2 := hs.1
  have h3 := hs.2.1
  have h6 : (6:K) ≠ 0 := by convert mul_ne_zero h2 h3 using 1; ring
  by_cases h : z = 0
  · subst z
    have hc := (mul_eq_zero.mp (by simpa using hdz : 6*C=0)).resolve_left h6
    subst C
    have cut (u : K) (hu : u=0 ∨ u^3+A*u^2+B*u+0=0) :
        u=0 ∨ u^2+A*u+B=0 := by
      rcases hu with hu|hu
      · exact Or.inl hu
      apply mul_eq_zero.mp
      linear_combination hu
    obtain ⟨_,_,ha,hb,_,hl,_,_,hr,_⟩ := hs
    have t := two_test d A B x y ha hb hl hr h2 (cut x hx) hdx (cut y hy) hdy
    exact ⟨t.1,t.2,rfl⟩
  exfalso
  have cut (u : K) (hu : u=0 ∨ u^3+A*u^2+B*u+C=0) :
      u/z=0 ∨ (u/z)^3+(A/z)*(u/z)^2+(B/z^2)*(u/z)+C/z^3=0 := by
    rcases hu with hu|hu
    · exact Or.inl (by rw [hu,zero_div])
    right
    field_simp
    linear_combination hu
  apply at_one d (A/z) (B/z^2) (C/z^3) (x/z) (y/z) hs (cut x hx) _ (cut y hy)
  · field_simp
    linear_combination hdy
  · field_simp
    linear_combination hz.resolve_left h
  · field_simp
    linear_combination hdz
  · field_simp
    linear_combination hdx

end Resultants

namespace Resultants

/- The fifteen integer tests in degree five have these nine prime factors. -/
set_option maxHeartbeats 700000 in
lemma degree_five_arithmetic {p : ℕ}
    (hp : ¬ p ∣ 2^4*3^3*7*11*131*193*599*3541*8009)
    (K : Type) [Field K] [CharP K p] :
    (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      (5:K)-1 ≠ 0 ∧
      (5:K)-2 ≠ 0 ∧
      (5:K)-3 ≠ 0 ∧
      (5:K)+1 ≠ 0 ∧
      2*(5:K)+1 ≠ 0 ∧
      (5:K)^2+2 ≠ 0 ∧
      (5:K)^2-2*(5:K)-1 ≠ 0 ∧
      4*(5:K)^5-13*(5:K)^4+10*(5:K)^3-10*(5:K)^2+4*(5:K)-4 ≠ 0 ∧
      3*(5:K)^4-17*(5:K)^3+18*(5:K)^2+12*(5:K)+2 ≠ 0 ∧
      (5:K)^7-11*(5:K)^5-2*(5:K)^4+4*(5:K)^3-20*(5:K)^2-8 ≠ 0 ∧
      (5:K)^5-10*(5:K)^4+31*(5:K)^3-26*(5:K)^2-10*(5:K)-2 ≠ 0 ∧
      (5:K)^6-9*(5:K)^5+30*(5:K)^4-48*(5:K)^3+36*(5:K)^2+8 ≠ 0 ∧
      (5:K)^10-13*(5:K)^9+59*(5:K)^8-89*(5:K)^7-80*(5:K)^6+312*(5:K)^5-142*(5:K)^4-92*(5:K)^3+112*(5:K)^2-40*(5:K)+8 ≠ 0 := by
  have h (x : ℕ) (hx : x ∣ 14286772181014713072) : (x:K) ≠ 0 := by
    intro hz
    apply hp
    apply dvd_trans ((CharP.cast_eq_zero_iff K p x).mp hz)
    exact dvd_trans hx (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert h 2 (by decide) using 1
    norm_num
  · convert h 3 (by decide) using 1
    norm_num
  · convert h 4 (by decide) using 1
    norm_num
  · convert h 3 (by decide) using 1
    norm_num
  · convert h 2 (by decide) using 1
    norm_num
  · convert h 6 (by decide) using 1
    norm_num
  · convert h 11 (by decide) using 1
    norm_num
  · convert h 27 (by decide) using 1
    norm_num
  · convert h 14 (by decide) using 1
    norm_num
  · convert h 5391 (by decide) using 1
    norm_num
  · convert h 262 (by decide) using 1
    norm_num
  · convert h 42492 (by decide) using 1
    norm_num
  · convert h 48 (by decide) using 1
    norm_num
  · convert h 1158 (by decide) using 1
    norm_num
  · convert h 96108 (by decide) using 1
    norm_num

end Resultants

namespace Resultants

variable {K : Type} [Field K]

set_option maxHeartbeats 750000 in
lemma quintic_test (hs : (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      (5:K)-1 ≠ 0 ∧
      (5:K)-2 ≠ 0 ∧
      (5:K)-3 ≠ 0 ∧
      (5:K)+1 ≠ 0 ∧
      2*(5:K)+1 ≠ 0 ∧
      (5:K)^2+2 ≠ 0 ∧
      (5:K)^2-2*(5:K)-1 ≠ 0 ∧
      4*(5:K)^5-13*(5:K)^4+10*(5:K)^3-10*(5:K)^2+4*(5:K)-4 ≠ 0 ∧
      3*(5:K)^4-17*(5:K)^3+18*(5:K)^2+12*(5:K)+2 ≠ 0 ∧
      (5:K)^7-11*(5:K)^5-2*(5:K)^4+4*(5:K)^3-20*(5:K)^2-8 ≠ 0 ∧
      (5:K)^5-10*(5:K)^4+31*(5:K)^3-26*(5:K)^2-10*(5:K)-2 ≠ 0 ∧
      (5:K)^6-9*(5:K)^5+30*(5:K)^4-48*(5:K)^3+36*(5:K)^2+8 ≠ 0 ∧
      (5:K)^10-13*(5:K)^9+59*(5:K)^8-89*(5:K)^7-80*(5:K)^6+312*(5:K)^5-142*(5:K)^4-92*(5:K)^3+112*(5:K)^2-40*(5:K)+8 ≠ 0)
    (A B C D x y z t : K)
    (hx : x^5+A*x^4+B*x^3+C*x^2+D*x=0) (hdx : 5*x+A=0)
    (hy : y^5+A*y^4+B*y^3+C*y^2+D*y=0) (hdy : 10*y^2+4*A*y+B=0)
    (hz : z^5+A*z^4+B*z^3+C*z^2+D*z=0) (hdz : 10*z^3+6*A*z^2+3*B*z+C=0)
    (ht : t^5+A*t^4+B*t^3+C*t^2+D*t=0) (hdt : 5*t^4+4*A*t^3+3*B*t^2+2*C*t+D=0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have shift (u : K) (hu : u^5+A*u^4+B*u^3+C*u^2+D*u=0) :
      u-t=0 ∨ (u-t)^3+(A+5*t)*(u-t)^2+(B+4*A*t+10*t^2)*(u-t)+
        (C+3*B*t+6*A*t^2+10*t^3)=0 := by
    by_cases h : u-t=0
    · exact Or.inl h
    right
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    rw [mul_zero]
    linear_combination hu - ht - (u-t)*hdt
  obtain ⟨hp,hq,hr⟩ := three_test 5 (A+5*t) (B+4*A*t+10*t^2)
    (C+3*B*t+6*A*t^2+10*t^3) (x-t) (y-t) (z-t) hs
    (shift x hx) (by linear_combination hdx)
    (shift y hy) (by linear_combination 2*hdy)
    (shift z hz) (by linear_combination 6*hdz)
  have ht0 : t^5=0 := by
    linear_combination ht - t*hdt + t^2*hr - t^3*hq + t^4*hp
  have e := eq_zero_of_pow_eq_zero ht0
  subst t
  exact ⟨by simpa using hp,by simpa using hq,by simpa using hr,by simpa using hdt⟩

set_option maxHeartbeats 650000 in
theorem five_times {p m k : ℕ} (hp : p.Prime)
    (he : ¬ p ∣ 2^4*3^3*7*11*131*193*599*3541*8009)
    (hd : m+1 = 5*p^k) (s : ℕ) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply compress (n := 4) (k := k) hp (hd.trans (mul_comm ..))
  intro L _ _ a r _ hr hq
  have h := quintic_test (degree_five_arithmetic he L)
    (a 0) (a 1 ^ 2) (a 2 ^ 3) (a 3 ^ 4) (r 0) (r 1) (r 2) (r 3)
  have h₁ := hr 0
  have h₂ := hr 1
  have h₃ := hr 2
  have h₄ := hr 3
  have h₅ := hq 0
  have h₆ := hq 1
  have h₇ := hq 2
  have h₈ := hq 3
  norm_num [Fin.sum_univ_succ, Nat.choose] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [show Fin.succ (2:Fin 3) = (3:Fin 4) by decide] at h₁ h₂ h₃ h₄ h₈
  obtain ⟨ha,hb,hc,hd'⟩ := h (by linear_combination h₁) (by linear_combination h₅)
    (by linear_combination h₂) (by linear_combination h₆)
    (by linear_combination h₃) (by linear_combination h₇)
    (by linear_combination h₄) (by linear_combination h₈)
  intro i
  fin_cases i
  · exact ha
  · exact eq_zero_of_pow_eq_zero hb
  · exact eq_zero_of_pow_eq_zero hc
  · exact eq_zero_of_pow_eq_zero hd'

end Resultants

namespace Resultants

set_option maxHeartbeats 1400000 in
lemma all_degrees (d : ℕ) (hd : 4 ≤ d) :
    (2:ℂ) ≠ 0 ∧
      (3:ℂ) ≠ 0 ∧
      (d:ℂ)-1 ≠ 0 ∧
      (d:ℂ)-2 ≠ 0 ∧
      (d:ℂ)-3 ≠ 0 ∧
      (d:ℂ)+1 ≠ 0 ∧
      2*(d:ℂ)+1 ≠ 0 ∧
      (d:ℂ)^2+2 ≠ 0 ∧
      (d:ℂ)^2-2*(d:ℂ)-1 ≠ 0 ∧
      4*(d:ℂ)^5-13*(d:ℂ)^4+10*(d:ℂ)^3-10*(d:ℂ)^2+4*(d:ℂ)-4 ≠ 0 ∧
      3*(d:ℂ)^4-17*(d:ℂ)^3+18*(d:ℂ)^2+12*(d:ℂ)+2 ≠ 0 ∧
      (d:ℂ)^7-11*(d:ℂ)^5-2*(d:ℂ)^4+4*(d:ℂ)^3-20*(d:ℂ)^2-8 ≠ 0 ∧
      (d:ℂ)^5-10*(d:ℂ)^4+31*(d:ℂ)^3-26*(d:ℂ)^2-10*(d:ℂ)-2 ≠ 0 ∧
      (d:ℂ)^6-9*(d:ℂ)^5+30*(d:ℂ)^4-48*(d:ℂ)^3+36*(d:ℂ)^2+8 ≠ 0 ∧
      (d:ℂ)^10-13*(d:ℂ)^9+59*(d:ℂ)^8-89*(d:ℂ)^7-80*(d:ℂ)^6+312*(d:ℂ)^5-142*(d:ℂ)^4-92*(d:ℂ)^3+112*(d:ℂ)^2-40*(d:ℂ)+8 ≠ 0 := by
  by_cases h : d = 4
  · subst d
    norm_num
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 5 ≤ d by omega)
  rw [hn, Nat.cast_add, Nat.cast_ofNat]
  refine ⟨by norm_num,by norm_num,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ht : n+4 ≠ (0:ℕ) := by positivity
    have he : ((n+4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n+3 ≠ (0:ℕ) := by positivity
    have he : ((n+3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n+2 ≠ (0:ℕ) := by positivity
    have he : ((n+2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n+6 ≠ (0:ℕ) := by positivity
    have he : ((n+6 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : 2*n+11 ≠ (0:ℕ) := by positivity
    have he : ((2*n+11 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n^2+10*n+27 ≠ (0:ℕ) := by positivity
    have he : ((n^2+10*n+27 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n^2+8*n+14 ≠ (0:ℕ) := by positivity
    have he : ((n^2+8*n+14 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : 4*n^5+87*n^4+750*n^3+3190*n^2+6654*n+5391 ≠ (0:ℕ) := by positivity
    have he : ((4*n^5+87*n^4+750*n^3+3190*n^2+6654*n+5391 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : 3*n^4+43*n^3+213*n^2+417*n+262 ≠ (0:ℕ) := by positivity
    have he : ((3*n^4+43*n^3+213*n^2+417*n+262 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n^7+35*n^6+514*n^5+4098*n^4+19089*n^3+51615*n^2+74100*n+42492 ≠ (0:ℕ) := by positivity
    have he : ((n^7+35*n^6+514*n^5+4098*n^4+19089*n^3+51615*n^2+74100*n+42492 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n^5+15*n^4+81*n^3+189*n^2+180*n+48 ≠ (0:ℕ) := by positivity
    have he : ((n^5+15*n^4+81*n^3+189*n^2+180*n+48 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n^6+21*n^5+180*n^4+802*n^3+1941*n^2+2385*n+1158 ≠ (0:ℕ) := by positivity
    have he : ((n^6+21*n^5+180*n^4+802*n^3+1941*n^2+2385*n+1158 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring
  · have ht : n^10+37*n^9+599*n^8+5571*n^7+32855*n^6+127937*n^5+332033*n^4+565693*n^3+604932*n^2+366930*n+96108 ≠ (0:ℕ) := by positivity
    have he : ((n^10+37*n^9+599*n^8+5571*n^7+32855*n^6+127937*n^5+332033*n^4+565693*n^3+604932*n^2+366930*n+96108 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ht
    convert he using 1
    push_cast
    ring

end Resultants

namespace Resultants

variable {K : Type} [Field K] {m : ℕ} {a r : Fin m → K}

lemma choose_two (n : ℕ) : ((n+1).choose 2 : K)*2 = ((n:K)+1)*n := by
  have h := Nat.add_one_mul_choose_eq n 1
  rw [Nat.choose_one_right] at h
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat]
    using congrArg (Nat.cast : ℕ → K) h.symm

lemma choose_two' (hm : 1 ≤ m) : (m.choose 2 : K)*2 = (m:K)*(m-1) := by
  have h := choose_two (K := K) (m-1)
  rw [Nat.sub_add_cancel hm, Nat.cast_sub hm, Nat.cast_one, sub_add_cancel] at h
  exact h

lemma choose_three (hm : 1 ≤ m) :
    ((m+1).choose 3 : K)*6 = ((m:K)+1)*m*(m-1) := by
  have h : ((m:K)+1) * (m.choose 2 : K) = ((m+1).choose 3 : K)*3 := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,show (2:ℕ)+1=3 by rfl]
      using congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq m 2)
  linear_combination ((m:K)+1)*(choose_two' (K := K) hm) - 2*h

set_option maxHeartbeats 1100000 in
lemma first_three (hm : 3 ≤ m) (ha : ∀ i : Fin m, 3 ≤ i.val → a i = 0)
    (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0) (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0)
    (hs : (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      ((m:K)+1)-1 ≠ 0 ∧
      ((m:K)+1)-2 ≠ 0 ∧
      ((m:K)+1)-3 ≠ 0 ∧
      ((m:K)+1)+1 ≠ 0 ∧
      2*((m:K)+1)+1 ≠ 0 ∧
      ((m:K)+1)^2+2 ≠ 0 ∧
      ((m:K)+1)^2-2*((m:K)+1)-1 ≠ 0 ∧
      4*((m:K)+1)^5-13*((m:K)+1)^4+10*((m:K)+1)^3-10*((m:K)+1)^2+4*((m:K)+1)-4 ≠ 0 ∧
      3*((m:K)+1)^4-17*((m:K)+1)^3+18*((m:K)+1)^2+12*((m:K)+1)+2 ≠ 0 ∧
      ((m:K)+1)^7-11*((m:K)+1)^5-2*((m:K)+1)^4+4*((m:K)+1)^3-20*((m:K)+1)^2-8 ≠ 0 ∧
      ((m:K)+1)^5-10*((m:K)+1)^4+31*((m:K)+1)^3-26*((m:K)+1)^2-10*((m:K)+1)-2 ≠ 0 ∧
      ((m:K)+1)^6-9*((m:K)+1)^5+30*((m:K)+1)^4-48*((m:K)+1)^3+36*((m:K)+1)^2+8 ≠ 0 ∧
      ((m:K)+1)^10-13*((m:K)+1)^9+59*((m:K)+1)^8-89*((m:K)+1)^7-80*((m:K)+1)^6+312*((m:K)+1)^5-142*((m:K)+1)^4-92*((m:K)+1)^3+112*((m:K)+1)^2-40*((m:K)+1)+8 ≠ 0) :
    ∀ i, a i = 0 := by
  let l : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  have hl : l.val = 0 := rfl
  have hb : b.val = 1 := rfl
  have hc : c.val = 2 := rfl
  have cut (g : Fin m → K) (h : ∀ i, 3 ≤ i.val → g i = 0) :
      ∑ i, g i = g l + (g b + g c) := by
    have hsub : {l,b,c} ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
    rw [← Finset.sum_subset (f := g) hsub, Finset.sum_insert, Finset.sum_pair (by omega : b ≠ c)]
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    apply h
    omega
  have hroot (j : Fin m) : r j = 0 ∨ (r j)^3+a l*(r j)^2+(a b)^2*r j+(a c)^3=0 := by
    by_cases hz : r j = 0
    · exact Or.inl hz
    right
    have he := hr j
    rw [cut _ (by intro i h; simp [ha i h]), hl, hb, hc,
      Nat.sub_zero, zero_add, pow_one] at he
    have hpow (k t : ℕ) (h : k = (m-2)+t) : r j^k = r j^(m-2)*r j^t := by rw [h,pow_add]
    rw [hpow (m+1) 3 (by omega), hpow m 2 (by omega), hpow (m-1) 1 (by omega), pow_one] at he
    apply mul_left_cancel₀ (pow_ne_zero (m-2) hz)
    rw [mul_zero]
    linear_combination he
  have hdx := hq l
  have hdy := hq b
  have hdz := hq c
  rw [cut _ (by intro i h; simp [ha i h]), symmetric_binom, hl, hb, hc] at hdx hdy hdz
  have h1 : m.choose (m-1) = m := by rw [Nat.choose_symm (by omega),Nat.choose_one_right]
  have h2 : m.choose (m-2) = m.choose 2 := Nat.choose_symm (by omega)
  have h3 : (m-1).choose (m-2) = m-1 := by
    rw [show m-2=m-1-1 by omega, Nat.choose_symm (by omega),Nat.choose_one_right]
  norm_num [Nat.choose_eq_zero_of_lt (by omega : m-1 < m),
    Nat.choose_eq_zero_of_lt (by omega : m-2 < m), Nat.choose_eq_zero_of_lt (by omega : m-2 < m-1),
    h1,h2,h3,Nat.cast_sub (by omega : 1 ≤ m)] at hdx hdy hdz
  obtain ⟨hu,hv,hw⟩ := three_test ((m:K)+1) (a l) (a b ^ 2) (a c ^ 3) (r l) (r b)
    (r c) hs (hroot l) (by linear_combination hdx) (hroot b)
    (by linear_combination 2*hdy - (r b)^2*(choose_two (K := K) m)) (hroot c)
    (by linear_combination 6*hdz - (r c)^3*(choose_three (K := K) (by omega : 1 ≤ m)) -
      3*a l*(r c)^2*(choose_two' (K := K) (by omega : 1 ≤ m)))
  intro i
  by_cases h : 3 ≤ i.val
  · exact ha i h
  rcases (show i=l ∨ i=b ∨ i=c by omega) with h|h|h
  · rwa [h]
  · rw [h]; exact eq_zero_of_pow_eq_zero hv
  · rw [h]; exact eq_zero_of_pow_eq_zero hw

/-- First three prefixes in both rings, without restrictions on the degree. -/
theorem first_three_prefixes {m s : ℕ} (hm : 1 ≤ m) (hsm : s ≤ m) (hs : s ≤ 3) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  by_cases hh : s ≤ 2
  · exact first_two_prefixes hm hsm hh
  apply (equations m s).mpr
  intro a r ht hr hq
  apply first_three (by omega) (fun i hi => ht i (hs.trans hi)) hr hq
  simpa only [Nat.cast_add, Nat.cast_one] using all_degrees (m+1) (by omega)

theorem three_blocks {p n m k s : ℕ} (hp : p.Prime) (hd : m+1 = p^k*(n+1))
    (hn : 3 ≤ n) (hs : s < 4*p^k)
    (htest : ∀ (K : Type) [Field K] [CharP K p],
      (2:K) ≠ 0 ∧
      (3:K) ≠ 0 ∧
      ((n:K)+1)-1 ≠ 0 ∧
      ((n:K)+1)-2 ≠ 0 ∧
      ((n:K)+1)-3 ≠ 0 ∧
      ((n:K)+1)+1 ≠ 0 ∧
      2*((n:K)+1)+1 ≠ 0 ∧
      ((n:K)+1)^2+2 ≠ 0 ∧
      ((n:K)+1)^2-2*((n:K)+1)-1 ≠ 0 ∧
      4*((n:K)+1)^5-13*((n:K)+1)^4+10*((n:K)+1)^3-10*((n:K)+1)^2+4*((n:K)+1)-4 ≠ 0 ∧
      3*((n:K)+1)^4-17*((n:K)+1)^3+18*((n:K)+1)^2+12*((n:K)+1)+2 ≠ 0 ∧
      ((n:K)+1)^7-11*((n:K)+1)^5-2*((n:K)+1)^4+4*((n:K)+1)^3-20*((n:K)+1)^2-8 ≠ 0 ∧
      ((n:K)+1)^5-10*((n:K)+1)^4+31*((n:K)+1)^3-26*((n:K)+1)^2-10*((n:K)+1)-2 ≠ 0 ∧
      ((n:K)+1)^6-9*((n:K)+1)^5+30*((n:K)+1)^4-48*((n:K)+1)^3+36*((n:K)+1)^2+8 ≠ 0 ∧
      ((n:K)+1)^10-13*((n:K)+1)^9+59*((n:K)+1)^8-89*((n:K)+1)^7-80*((n:K)+1)^6+312*((n:K)+1)^5-142*((n:K)+1)^4-92*((n:K)+1)^3+112*((n:K)+1)^2-40*((n:K)+1)+8 ≠ 0) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply compress hp hd
  intro L _ _ a r ht hr hq
  apply first_three hn (fun i hi => ht i (by
    have hp' : 0 < p^k := pow_pos hp.pos _
    have h := (Nat.div_lt_iff_lt_mul hp').mpr hs
    omega)) hr hq (htest L)

end Resultants

namespace Resultants

variable {m s p : ℕ}

/-- Keep the integral equations as well as the nonzero point in the residue field.
Zeros of individual coefficients are preserved. -/
lemma integral_witness {a r : Fin m → ℂ}
    (hn : ∃ i, a i ≠ 0) (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0)
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) (hp : p.Prime) :
    ∃ (V : ValuationSubring ℂ) (b u : Fin m → V),
      (p : IsLocalRing.ResidueField V) = 0 ∧
      (∀ i, a i = 0 → b i = 0) ∧
      (∃ i, IsLocalRing.residue V (b i) ≠ 0) ∧
      (∀ j, ((u j)^(m+1) + ∑ i : Fin m, b i^(i.val+1) * (u j)^(m-i.val)) = 0) ∧
      (∀ j, (↑((m+1).choose (m-j.val)) * (u j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * b i^(i.val+1) * (u j)^(j.val-i.val)) = 0) := by
  obtain ⟨V,hV⟩ := place_over hp
  obtain ⟨b,u,hone,hb,hu,hv⟩ := normalized_system V hn hr hq
  refine ⟨V,b,u,hV,hb,?_,hu,hv⟩
  by_contra! ha
  rcases hone with ⟨i,hi⟩|⟨i,hi⟩
  · have he := ha i
    simp [hi] at he
  · have he := congrArg (IsLocalRing.residue V) (hu i)
    simp [hi,ha] at he

lemma forced_support {a r : Fin m → ℂ}
    (hn : ∃ i, a i ≠ 0) (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0)
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) (hp : p.Prime) :
    ∃ j : Fin m, a j ≠ 0 ∧ ¬ p ∣ (m+1).choose (j.val+1) := by
  obtain ⟨V,b,u,hV,hb,⟨j,hj⟩,_,hv⟩ := integral_witness hn hr hq hp
  let K := IsLocalRing.ResidueField V
  let _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hV
  let e : V →+* K := IsLocalRing.residue V
  refine ⟨j,fun he => hj (by rw [hb j he, map_zero]),?_⟩
  intro hd
  apply hj
  apply supported (K := K) (a := e ∘ b) (r := e ∘ u) _ j
  · rw [symmetric_binom]
    exact (CharP.cast_eq_zero_iff K p _).mpr hd
  · intro l
    simpa only [Function.comp_apply, map_add, map_mul, map_pow, map_sum, map_natCast, map_zero]
      using congrArg e (hv l)

/-- In fact the degree must divide the least common multiple of the indices
of the nonzero coefficients, using indices one through m. -/
theorem support_lcm {a r : Fin m → ℂ}
    (hn : ∃ i, a i ≠ 0) (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0)
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) :
    m+1 ∣ (Finset.univ.filter (fun i => a i ≠ 0)).lcm (fun i => i.val+1) := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
  intro p k hp hk
  obtain ⟨j,hj,hc⟩ := forced_support hn hr hq hp
  exact (row_support hp rfl hk hc).trans (Finset.dvd_lcm
    (f := fun i : Fin m => i.val+1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))

theorem outside_lcm (h : ¬ m+1 ∣ Nat.lcmUpto s) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply (equations m s).mpr
  intro a r ht hr hq i
  by_contra hi
  apply h
  apply (support_lcm ⟨i,hi⟩ hr hq).trans
  apply Finset.lcm_dvd
  intro j hj
  have hne := (Finset.mem_filter.mp hj).2
  have hl : j.val < s := lt_of_not_ge fun h' => hne (ht j h')
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr
    ⟨(by omega : 1 ≤ j.val+1), (by omega : j.val+1 ≤ s)⟩)

end Resultants

namespace Resultants

variable {m s p : ℕ} {L : Type} [CommRing L] [IsDomain L]

lemma clip (hsm : s ≤ m) (a r : Fin m → L) (ht : ∀ i : Fin m, s ≤ i.val → a i = 0)
    (hr : ∀ j, ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0)
    (hq : ∀ j, (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0) :
    let b (i : Fin s) := a (Fin.castLE hsm i) ^ (i.val+1)
    let u (j : Fin s) := r (Fin.castLE hsm j)
    (∀ j, u j = 0 ∨ ((u j)^s + ∑ i : Fin s, b i * (u j)^(s-(i.val+1))) = 0) ∧
      (∀ j, (↑((m+1).choose (j.val+1)) * (u j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * b i * (u j)^(j.val-i.val)) = 0) := by
  let e := Fin.castLE hsm
  have cut (f : Fin m → L) (h : ∀ i, s ≤ i.val → f i = 0) :
      ∑ i : Fin s, f (e i) = ∑ j : Fin m, f j := by
    apply Finset.sum_of_injOn e (Fin.castLE_injective hsm).injOn (fun _ _ => Finset.mem_univ _)
    · intro j _ hj
      apply h
      by_contra! h'
      exact hj ⟨⟨j.val,h'⟩,Finset.mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  constructor
  · intro j
    by_cases hz : r (e j) = 0
    · exact Or.inl hz
    right
    apply mul_left_cancel₀ (pow_ne_zero (m+1-s) hz)
    rw [mul_zero, mul_add, Finset.mul_sum]
    have hh := hr (e j)
    rw [← cut _ (by intro i h; simp [ht i h])] at hh
    refine Eq.trans ?_ hh
    apply congrArg₂ (· + ·)
    · change r (e j)^(m+1-s) * r (e j)^s = r (e j)^(m+1)
      rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ m+1)]
    · apply Finset.sum_congr rfl
      intro i _
      change r (e j)^(m+1-s) * (a (e i)^(i.val+1) * r (e j)^(s-(i.val+1))) =
        a (e i)^(i.val+1) * r (e j)^(m-i.val)
      rw [mul_left_comm, ← pow_add, show m+1-s+(s-(i.val+1))=m-i.val by omega]
  · intro j
    have hh := hq (e j)
    rw [← cut _ (by intro i h; simp [ht i h]), symmetric_binom] at hh
    exact hh

/-- A two-stage test. First reduce modulo p, and then use identities
between the integral lifts before reducing again. -/
theorem integral_test (hsm : s ≤ m) (hp : p.Prime)
    (test : ∀ (L K : Type) [CommRing L] [IsDomain L] [CharZero L] [Field K] [CharP K p]
      (e : L →+* K) (a r : Fin s → L),
      (∀ j, r j = 0 ∨ ((r j)^s + ∑ i : Fin s, a i * (r j)^(s-(i.val+1))) = 0) →
      (∀ j, (↑((m+1).choose (j.val+1)) * (r j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (r j)^(j.val-i.val)) = 0) → ∀ i, e (a i) = 0) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply (equations m s).mpr
  intro a r ht hr hq i
  by_contra hi
  obtain ⟨V,b,u,hV,hb,⟨j,hj⟩,hu,hv⟩ := integral_witness ⟨i,hi⟩ hr hq hp
  let K := IsLocalRing.ResidueField V
  let _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hV
  have ht' (i : Fin m) (h : s ≤ i.val) := hb i (ht i h)
  have hl : j.val < s := lt_of_not_ge fun h => hj (by rw [ht' j h, map_zero])
  have h' := clip hsm b u ht' hu hv
  have h := test V K (IsLocalRing.residue V) (fun l => b (Fin.castLE hsm l) ^ (l.val+1))
    (fun l => u (Fin.castLE hsm l)) h'.1 h'.2 ⟨j.val,hl⟩
  change IsLocalRing.residue V (b j ^ (j.val+1)) = 0 at h
  rw [map_pow] at h
  exact pow_ne_zero _ hj h

end Resultants

namespace Resultants

variable {L K : Type} [CommRing L] [Field K]
  {p : ℕ} (e : L →+* K)

/-- The unit class has just one root. Equality in the residue field can
therefore be promoted to equality in the original domain. -/
lemma lift_simple [IsDomain L] [CharP K p] (x P Q R S u : L)
    (hf : -x^5 + P*x^3 + Q*x^2 + R*x + S = 0)
    (hu : u=0 ∨ u^5 + -(↑p+1)*x*u^4 + ↑p*P*u^3 + ↑p*Q*u^2 + ↑p*R*u + ↑p*S=0) :
    e u = 0 ∨ u = x := by
  rcases hu with hu | hu
  · left
    rw [hu, map_zero]
  by_cases he : u = x
  · exact Or.inr he
  let q := -x*(u^3+u^2*x+u*x^2+x^3) + P*(u^2+u*x+x^2) + Q*(u+x) + R
  have hz : (u-x)*(u^4 + ↑p*q)=0 := by
    dsimp [q]
    linear_combination hu - (p:L)*hf
  have hv := congrArg e ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he))
  rw [map_add, map_pow, map_mul, map_natCast, CharP.cast_eq_zero K p,
    zero_mul, add_zero, map_zero] at hv
  exact Or.inl (eq_zero_of_pow_eq_zero hv)

lemma patterns {x u : L} (hu : e u = 0 ∨ u = x) :
    ∃ b : Bool, e u = if b then e x else 0 := by
  rcases hu with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,congrArg e h⟩

lemma main_identity [IsDomain L] [CharZero L] (hp : 0 < p) (x P Q R S : L)
    (hx : e x ≠ 0)
    (hu : x=0 ∨ x^5 + -(↑p+1)*x*x^4 + ↑p*P*x^3 + ↑p*Q*x^2 + ↑p*R*x + ↑p*S=0) :
    -x^5 + P*x^3 + Q*x^2 + R*x + S = 0 := by
  apply mul_left_cancel₀ (show (p:L) ≠ 0 by exact_mod_cast hp.ne')
  rw [mul_zero]
  linear_combination hu.resolve_left (fun h => hx (by rw [h,map_zero]))

end Resultants

namespace Resultants

lemma table11 : ∀ Y Z W T : Bool,
    let u : ℤ := if Y then 12-6 else 0
    let v : ℤ := if Z then 60-20-10*u else 0
    let l : ℤ := if W then 180-45-45*u-9*v else 0
    let n : ℤ := if T then 360-72-120*u-36*v-8*l else 0
    (11 : ℤ) ∣ -1+u+v+l+n → Y = false ∧ Z = true ∧ W = true ∧ T = true := by
  decide +kernel

set_option maxHeartbeats 650000 in
lemma bits11 {L K : Type} [CommRing L] [Field K] [CharP K 11] (e : L →+* K)
    (x y z w t P Q R S : L) (hx : e x ≠ 0)
    (hP : P = 12*x*y-6*y^2)
    (hQ : Q = 60*x*z^2-20*z^3-10*P*z)
    (hR : R = 180*x*w^3-45*w^4-45*P*w^2-9*Q*w)
    (hS : S = 360*x*t^4-72*t^5-120*P*t^3-36*Q*t^2-8*R*t)
    (hf : -x^5+P*x^3+Q*x^2+R*x+S=0) (Y Z W T : Bool)
    (hY : e y = if Y then e x else 0)
    (hZ : e z = if Z then e x else 0)
    (hW : e w = if W then e x else 0)
    (hT : e t = if T then e x else 0) :
    Y = false ∧ Z = true ∧ W = true ∧ T = true := by
  let u : ℤ := if Y then 12-6 else 0
  let v : ℤ := if Z then 60-20-10*u else 0
  let l : ℤ := if W then 180-45-45*u-9*v else 0
  let n : ℤ := if T then 360-72-120*u-36*v-8*l else 0
  have eP : e P = (u : K)*(e x)^2 := by
    rw [hP]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hY]
    cases Y <;> simp [u]; ring
  have eQ : e Q = (v : K)*(e x)^3 := by
    rw [hQ]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hZ, eP]
    cases Z <;> simp [v]; ring
  have eR : e R = (l : K)*(e x)^4 := by
    rw [hR]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hW, eP, eQ]
    cases W <;> simp [l]; ring
  have eS : e S = (n : K)*(e x)^5 := by
    rw [hS]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hT, eP, eQ, eR]
    cases T <;> simp [n]; ring
  have he := congrArg e hf
  simp only [map_add,map_neg,map_mul,map_pow,eP,eQ,eR,eS,map_zero] at he
  have hv : ((-1+u+v+l+n : ℤ) : K)=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 5 hx)
    push_cast
    linear_combination he
  exact table11 Y Z W T ((CharP.intCast_eq_zero_iff K 11 _).mp hv)

end Resultants

namespace Resultants

lemma table29 : ∀ Y Z W T : Bool,
    let u : ℤ := if Y then 30-15 else 0
    let v : ℤ := if Z then 420-140-28*u else 0
    let l : ℤ := if W then 3780-945-378*u-27*v else 0
    let n : ℤ := if T then 24570-4914-3276*u-351*v-26*l else 0
    (29 : ℤ) ∣ -1+u+v+l+n → False := by
  decide +kernel

set_option maxHeartbeats 650000 in
lemma bits29 {L K : Type} [CommRing L] [Field K] [CharP K 29] (e : L →+* K)
    (x y z w t P Q R S : L) (hx : e x ≠ 0)
    (hP : P = 30*x*y-15*y^2)
    (hQ : Q = 420*x*z^2-140*z^3-28*P*z)
    (hR : R = 3780*x*w^3-945*w^4-378*P*w^2-27*Q*w)
    (hS : S = 24570*x*t^4-4914*t^5-3276*P*t^3-351*Q*t^2-26*R*t)
    (hf : -x^5+P*x^3+Q*x^2+R*x+S=0) (Y Z W T : Bool)
    (hY : e y = if Y then e x else 0)
    (hZ : e z = if Z then e x else 0)
    (hW : e w = if W then e x else 0)
    (hT : e t = if T then e x else 0) :
    False := by
  let u : ℤ := if Y then 30-15 else 0
  let v : ℤ := if Z then 420-140-28*u else 0
  let l : ℤ := if W then 3780-945-378*u-27*v else 0
  let n : ℤ := if T then 24570-4914-3276*u-351*v-26*l else 0
  have eP : e P = (u : K)*(e x)^2 := by
    rw [hP]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hY]
    cases Y <;> simp [u]; ring
  have eQ : e Q = (v : K)*(e x)^3 := by
    rw [hQ]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hZ, eP]
    cases Z <;> simp [v]; ring
  have eR : e R = (l : K)*(e x)^4 := by
    rw [hR]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hW, eP, eQ]
    cases W <;> simp [l]; ring
  have eS : e S = (n : K)*(e x)^5 := by
    rw [hS]
    simp only [map_sub, map_mul, map_ofNat, map_pow, hT, eP, eQ, eR]
    cases T <;> simp [n]; ring
  have he := congrArg e hf
  simp only [map_add,map_neg,map_mul,map_pow,eP,eQ,eR,eS,map_zero] at he
  have hv : ((-1+u+v+l+n : ℤ) : K)=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 5 hx)
    push_cast
    linear_combination he
  exact table29 Y Z W T ((CharP.intCast_eq_zero_iff K 29 _).mp hv)

end Resultants

namespace Resultants

set_option maxHeartbeats 800000 in
/-- A final cancellation rules out the exceptional binary pattern
in degree twelve. The second witness would have to be both small and
a zero of a polynomial with invertible constant term. -/
lemma exceptional11 {L K : Type} [CommRing L] [IsDomain L] [CharZero L] [Field K] [CharP K 11]
    (e : L →+* K) (x y P Q R S : L) (hx : e x ≠ 0) (hy : e y = 0)
    (hP : P = 12*x*y-6*y^2)
    (hQ : Q = 60*x*x^2-20*x^3-10*P*x)
    (hR : R = 180*x*x^3-45*x^4-45*P*x^2-9*Q*x)
    (hS : S = 360*x*x^4-72*x^5-120*P*x^3-36*Q*x^2-8*R*x)
    (hf : -x^5+P*x^3+Q*x^2+R*x+S=0)
    (hu : y=0 ∨ y^5 + -(↑(11:ℕ)+1)*x*y^4 + ↑(11:ℕ)*P*y^3 +
      ↑(11:ℕ)*Q*y^2 + ↑(11:ℕ)*R*y + ↑(11:ℕ)*S=0) : False := by
  have qq : Q=40*x^3-10*P*x := by linear_combination hQ
  have rr : R= -225*x^4+45*P*x^2 := by linear_combination hR - 9*x*qq
  have ss : S=648*x^5-120*P*x^3 := by linear_combination hS - 36*x^2*qq - 8*x*rr
  have hxp : 11*x^2 = 2*P := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (42:L) ≠ 0) (pow_ne_zero 3
      (show x ≠ 0 by intro h; exact hx (by rw [h,map_zero]))))
    linear_combination hf - x^2*qq - x*rr - ss
  let U := 12*(2*x-y)
  have hmul : U*y=11*x^2 := by
    dsimp [U]
    linear_combination -hxp - 2*hP
  have ny : y ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact mul_ne_zero (by norm_num : (11:L) ≠ 0)
      (pow_ne_zero 2 (show x ≠ 0 by intro v; exact hx (by rw [v,map_zero]))) hmul.symm
  have h := hu.resolve_left ny
  norm_num at h
  have key : x^2*y^4-12*x^3*y^3+U*(P*y^3+Q*y^2+R*y+S)=0 := by
    apply mul_left_cancel₀ (by norm_num : (11:L) ≠ 0)
    rw [mul_zero]
    linear_combination U*h - (y^4-12*x*y^3)*hmul
  have he := congrArg e key
  simp [U,ss,hP,hy] at he
  have nz (n : ℕ) (hn : ¬11 ∣ n) : (n:K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K 11 n).mp hn
  have n12 : (12:K) ≠ 0 := by exact_mod_cast nz 12 (by decide)
  have n2 : (2:K) ≠ 0 := by exact_mod_cast nz 2 (by decide)
  have n648 : (648:K) ≠ 0 := by exact_mod_cast nz 648 (by decide)
  simp [map_ofNat,hx,n12,n2,n648] at he

end Resultants

namespace Resultants

lemma lift11 {L K : Type} [CommRing L] [IsDomain L] [CharZero L] [Field K] [CharP K 11]
    (e : L →+* K) (x y z w t P Q R S : L) (hx : e x ≠ 0)
    (hP : P = 12*x*y-6*y^2)
    (hQ : Q = 60*x*z^2-20*z^3-10*P*z)
    (hR : R = 180*x*w^3-45*w^4-45*P*w^2-9*Q*w)
    (hS : S = 360*x*t^4-72*t^5-120*P*t^3-36*Q*t^2-8*R*t)
    (hux : x=0 ∨ x^5 + -(↑(11:ℕ)+1)*x*x^4 + ↑(11:ℕ)*P*x^3 + ↑(11:ℕ)*Q*x^2 + ↑(11:ℕ)*R*x + ↑(11:ℕ)*S=0)
    (huy : y=0 ∨ y^5 + -(↑(11:ℕ)+1)*x*y^4 + ↑(11:ℕ)*P*y^3 + ↑(11:ℕ)*Q*y^2 + ↑(11:ℕ)*R*y + ↑(11:ℕ)*S=0)
    (huz : z=0 ∨ z^5 + -(↑(11:ℕ)+1)*x*z^4 + ↑(11:ℕ)*P*z^3 + ↑(11:ℕ)*Q*z^2 + ↑(11:ℕ)*R*z + ↑(11:ℕ)*S=0)
    (huw : w=0 ∨ w^5 + -(↑(11:ℕ)+1)*x*w^4 + ↑(11:ℕ)*P*w^3 + ↑(11:ℕ)*Q*w^2 + ↑(11:ℕ)*R*w + ↑(11:ℕ)*S=0)
    (hut : t=0 ∨ t^5 + -(↑(11:ℕ)+1)*x*t^4 + ↑(11:ℕ)*P*t^3 + ↑(11:ℕ)*Q*t^2 + ↑(11:ℕ)*R*t + ↑(11:ℕ)*S=0) : False := by
  have hf := main_identity (p:=11) e (by decide) x P Q R S hx hux
  have ly := lift_simple (p:=11) e x P Q R S y hf huy
  obtain ⟨Y,hY⟩ := patterns e ly
  have lz := lift_simple (p:=11) e x P Q R S z hf huz
  obtain ⟨Z,hZ⟩ := patterns e lz
  have lw := lift_simple (p:=11) e x P Q R S w hf huw
  obtain ⟨W,hW⟩ := patterns e lw
  have lt := lift_simple (p:=11) e x P Q R S t hf hut
  obtain ⟨T,hT⟩ := patterns e lt
  obtain ⟨rfl,rfl,rfl,rfl⟩ := bits11 e x y z w t P Q R S hx hP hQ hR hS hf Y Z W T hY hZ hW hT
  change e y=0 at hY
  have ez : z=x := lz.resolve_left (ne_of_eq_of_ne hZ hx)
  subst z
  have ew : w=x := lw.resolve_left (ne_of_eq_of_ne hW hx)
  subst w
  have et : t=x := lt.resolve_left (ne_of_eq_of_ne hT hx)
  subst t
  exact exceptional11 e x y P Q R S hx hY hP hQ hR hS hf huy

lemma lift29 {L K : Type} [CommRing L] [IsDomain L] [CharZero L] [Field K] [CharP K 29]
    (e : L →+* K) (x y z w t P Q R S : L) (hx : e x ≠ 0)
    (hP : P = 30*x*y-15*y^2)
    (hQ : Q = 420*x*z^2-140*z^3-28*P*z)
    (hR : R = 3780*x*w^3-945*w^4-378*P*w^2-27*Q*w)
    (hS : S = 24570*x*t^4-4914*t^5-3276*P*t^3-351*Q*t^2-26*R*t)
    (hux : x=0 ∨ x^5 + -(↑(29:ℕ)+1)*x*x^4 + ↑(29:ℕ)*P*x^3 + ↑(29:ℕ)*Q*x^2 + ↑(29:ℕ)*R*x + ↑(29:ℕ)*S=0)
    (huy : y=0 ∨ y^5 + -(↑(29:ℕ)+1)*x*y^4 + ↑(29:ℕ)*P*y^3 + ↑(29:ℕ)*Q*y^2 + ↑(29:ℕ)*R*y + ↑(29:ℕ)*S=0)
    (huz : z=0 ∨ z^5 + -(↑(29:ℕ)+1)*x*z^4 + ↑(29:ℕ)*P*z^3 + ↑(29:ℕ)*Q*z^2 + ↑(29:ℕ)*R*z + ↑(29:ℕ)*S=0)
    (huw : w=0 ∨ w^5 + -(↑(29:ℕ)+1)*x*w^4 + ↑(29:ℕ)*P*w^3 + ↑(29:ℕ)*Q*w^2 + ↑(29:ℕ)*R*w + ↑(29:ℕ)*S=0)
    (hut : t=0 ∨ t^5 + -(↑(29:ℕ)+1)*x*t^4 + ↑(29:ℕ)*P*t^3 + ↑(29:ℕ)*Q*t^2 + ↑(29:ℕ)*R*t + ↑(29:ℕ)*S=0) : False := by
  have hf := main_identity (p:=29) e (by decide) x P Q R S hx hux
  have ly := lift_simple (p:=29) e x P Q R S y hf huy
  obtain ⟨Y,hY⟩ := patterns e ly
  have lz := lift_simple (p:=29) e x P Q R S z hf huz
  obtain ⟨Z,hZ⟩ := patterns e lz
  have lw := lift_simple (p:=29) e x P Q R S w hf huw
  obtain ⟨W,hW⟩ := patterns e lw
  have lt := lift_simple (p:=29) e x P Q R S t hf hut
  obtain ⟨T,hT⟩ := patterns e lt
  exact bits29 e x y z w t P Q R S hx hP hQ hR hS hf Y Z W T hY hZ hW hT

end Resultants

namespace Resultants

set_option maxHeartbeats 1400000 in
theorem section12 :
    (leadingIdeal (idealS 11 5)).radical =
        Ideal.span {q | ∃ i : Fin 11, (i : ℕ) < 5 ∧ q = X i} ∧
    (leadingIdeal (idealR 11 5)).radical =
        Ideal.span {q | ∃ i : Fin 11, (i : ℕ) < 5 ∧ q = X i.succ} := by
  apply integral_test (p:=11) (by decide) (by decide)
  intro L K _ _ _ _ _ e a r hr hq
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  have h4 := hq 4
  norm_num [Fin.sum_univ_five, show (0:Fin 5).val=0 by rfl,
    show (1:Fin 5).val=1 by rfl,
    show (2:Fin 5).val=2 by rfl,
    show (3:Fin 5).val=3 by rfl,
    show (4:Fin 5).val=4 by rfl,
    show Nat.choose 12 1 = 12 by decide +kernel,
    show Nat.choose 9 11 = 0 by decide +kernel,
    show Nat.choose 8 11 = 0 by decide +kernel,
    show Nat.choose 7 11 = 0 by decide +kernel,
    show Nat.choose 12 2 = 66 by decide +kernel,
    show Nat.choose 11 10 = 11 by decide +kernel,
    show Nat.choose 8 10 = 0 by decide +kernel,
    show Nat.choose 7 10 = 0 by decide +kernel,
    show Nat.choose 12 3 = 220 by decide +kernel,
    show Nat.choose 11 9 = 55 by decide +kernel,
    show Nat.choose 10 9 = 10 by decide +kernel,
    show Nat.choose 7 9 = 0 by decide +kernel,
    show Nat.choose 12 4 = 495 by decide +kernel,
    show Nat.choose 11 8 = 165 by decide +kernel,
    show Nat.choose 10 8 = 45 by decide +kernel,
    show Nat.choose 9 8 = 9 by decide +kernel,
    show Nat.choose 12 5 = 792 by decide +kernel,
    show Nat.choose 11 7 = 330 by decide +kernel,
    show Nat.choose 10 7 = 120 by decide +kernel,
    show Nat.choose 9 7 = 36 by decide +kernel,
    show Nat.choose 8 7 = 8 by decide +kernel] at h0 h1 h2 h3 h4
  let P := 12*(r 0)*(r 1)-6*(r 1)^2
  let Q := 60*(r 0)*(r 2)^2-20*(r 2)^3-10*P*(r 2)
  let R := 180*(r 0)*(r 3)^3-45*(r 3)^4-45*P*(r 3)^2-9*Q*(r 3)
  let S := 360*(r 0)*(r 4)^4-72*(r 4)^5-120*P*(r 4)^3-36*Q*(r 4)^2-8*R*(r 4)
  have hA : a 0=-(11+1)*r 0 := by
    linear_combination h0
  have hP : a 1=11*P := by
    rw [hA] at h1
    dsimp [P]
    linear_combination h1
  have hQ : a 2=11*Q := by
    rw [hA,hP] at h2
    dsimp [Q]
    linear_combination h2
  have hR : a 3=11*R := by
    rw [hA,hP,hQ] at h3
    dsimp [R]
    linear_combination h3
  have hS : a 4=11*S := by
    rw [hA,hP,hQ,hR] at h4
    dsimp [S]
    linear_combination h4
  by_cases hx : e (r 0) = 0
  · have hp : (11:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 11
    intro i
    fin_cases i <;> simp [hA,hP,hQ,hR,hS,map_ofNat,hx,hp]
  have hu (j : Fin 5) : r j = 0 ∨ (r j)^5 + -(↑(11:ℕ)+1)*r 0*(r j)^4 + ↑(11:ℕ)*P*(r j)^3 +
      ↑(11:ℕ)*Q*(r j)^2 + ↑(11:ℕ)*R*r j + ↑(11:ℕ)*S = 0 := by
    rcases hr j with h|h
    · exact Or.inl h
    right
    norm_num [Fin.sum_univ_five,hA,hP,hQ,hR,hS] at h ⊢
    linear_combination h
  exact (lift11 e (r 0) (r 1) (r 2) (r 3) (r 4) P Q R S hx rfl rfl rfl rfl
    (hu 0) (hu 1) (hu 2) (hu 3) (hu 4)).elim

end Resultants

namespace Resultants

set_option maxHeartbeats 1400000 in
theorem section30 :
    (leadingIdeal (idealS 29 5)).radical =
        Ideal.span {q | ∃ i : Fin 29, (i : ℕ) < 5 ∧ q = X i} ∧
    (leadingIdeal (idealR 29 5)).radical =
        Ideal.span {q | ∃ i : Fin 29, (i : ℕ) < 5 ∧ q = X i.succ} := by
  apply integral_test (p:=29) (by decide) (by decide)
  intro L K _ _ _ _ _ e a r hr hq
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have h3 := hq 3
  have h4 := hq 4
  norm_num [Fin.sum_univ_five, show (0:Fin 5).val=0 by rfl,
    show (1:Fin 5).val=1 by rfl,
    show (2:Fin 5).val=2 by rfl,
    show (3:Fin 5).val=3 by rfl,
    show (4:Fin 5).val=4 by rfl,
    show Nat.choose 30 1 = 30 by decide +kernel,
    show Nat.choose 27 29 = 0 by decide +kernel,
    show Nat.choose 26 29 = 0 by decide +kernel,
    show Nat.choose 25 29 = 0 by decide +kernel,
    show Nat.choose 30 2 = 435 by decide +kernel,
    show Nat.choose 29 28 = 29 by decide +kernel,
    show Nat.choose 26 28 = 0 by decide +kernel,
    show Nat.choose 25 28 = 0 by decide +kernel,
    show Nat.choose 30 3 = 4060 by decide +kernel,
    show Nat.choose 29 27 = 406 by decide +kernel,
    show Nat.choose 28 27 = 28 by decide +kernel,
    show Nat.choose 25 27 = 0 by decide +kernel,
    show Nat.choose 30 4 = 27405 by decide +kernel,
    show Nat.choose 29 26 = 3654 by decide +kernel,
    show Nat.choose 28 26 = 378 by decide +kernel,
    show Nat.choose 27 26 = 27 by decide +kernel,
    show Nat.choose 30 5 = 142506 by decide +kernel,
    show Nat.choose 29 25 = 23751 by decide +kernel,
    show Nat.choose 28 25 = 3276 by decide +kernel,
    show Nat.choose 27 25 = 351 by decide +kernel,
    show Nat.choose 26 25 = 26 by decide +kernel] at h0 h1 h2 h3 h4
  let P := 30*(r 0)*(r 1)-15*(r 1)^2
  let Q := 420*(r 0)*(r 2)^2-140*(r 2)^3-28*P*(r 2)
  let R := 3780*(r 0)*(r 3)^3-945*(r 3)^4-378*P*(r 3)^2-27*Q*(r 3)
  let S := 24570*(r 0)*(r 4)^4-4914*(r 4)^5-3276*P*(r 4)^3-351*Q*(r 4)^2-26*R*(r 4)
  have hA : a 0=-(29+1)*r 0 := by
    linear_combination h0
  have hP : a 1=29*P := by
    rw [hA] at h1
    dsimp [P]
    linear_combination h1
  have hQ : a 2=29*Q := by
    rw [hA,hP] at h2
    dsimp [Q]
    linear_combination h2
  have hR : a 3=29*R := by
    rw [hA,hP,hQ] at h3
    dsimp [R]
    linear_combination h3
  have hS : a 4=29*S := by
    rw [hA,hP,hQ,hR] at h4
    dsimp [S]
    linear_combination h4
  by_cases hx : e (r 0) = 0
  · have hp : (29:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 29
    intro i
    fin_cases i <;> simp [hA,hP,hQ,hR,hS,map_ofNat,hx,hp]
  have hu (j : Fin 5) : r j = 0 ∨ (r j)^5 + -(↑(29:ℕ)+1)*r 0*(r j)^4 + ↑(29:ℕ)*P*(r j)^3 +
      ↑(29:ℕ)*Q*(r j)^2 + ↑(29:ℕ)*R*r j + ↑(29:ℕ)*S = 0 := by
    rcases hr j with h|h
    · exact Or.inl h
    right
    norm_num [Fin.sum_univ_five,hA,hP,hQ,hR,hS] at h ⊢
    linear_combination h
  exact (lift29 e (r 0) (r 1) (r 2) (r 3) (r 4) P Q R S hx rfl rfl rfl rfl
    (hu 0) (hu 1) (hu 2) (hu 3) (hu 4)).elim

end Resultants

namespace Resultants

theorem down_section {m s t : ℕ} (hst : s ≤ t) (h :
    (leadingIdeal (idealS m t)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < t ∧ q = X i} ∧
    (leadingIdeal (idealR m t)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < t ∧ q = X i.succ}) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  apply (equations m s).mpr
  intro a r ht
  exact (equations m t).mp h a r (fun i hi => ht i (hst.trans hi))

/-- Both radical identities hold throughout the first five prefixes,
in every degree. -/
theorem first_five {m s : ℕ} (hm : 1 ≤ m) (hsm : s ≤ m) (hs : s ≤ 5) :
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ} := by
  by_cases h3 : s ≤ 3
  · exact first_three_prefixes hm hsm h3
  by_cases hd : m+1 ∣ Nat.lcmUpto s
  · have hd' : m+1 ∣ 60 := by
      apply hd.trans
      apply Finset.lcm_dvd
      intro i hi
      obtain ⟨hi,hj⟩ := Finset.mem_Icc.mp hi
      have h := hj.trans hs
      change i ∣ 60
      interval_cases i <;> decide
    have hb := Nat.le_of_dvd (by decide : 0 < 60) hd'
    have hc : ∀ v : Fin 61, 4 ≤ v.val → v.val+1 ∣ 60 →
        v.val = 4 ∨ v.val = 5 ∨ v.val = 9 ∨ v.val = 11 ∨ v.val = 14 ∨
        v.val = 19 ∨ v.val = 29 ∨ v.val = 59 := by decide +kernel
    have h := hc ⟨m,by omega⟩ (by simp; omega) hd'
    simp only at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_power (p:=5) (k:=1) (by decide) rfl s hsm
    · exact twice_prime_power (p:=3) (k:=1) (by decide) rfl s hsm
    · exact twice_prime_power (p:=5) (k:=1) (by decide) rfl s hsm
    · exact down_section hs section12
    · exact thrice_odd_prime_power (p:=5) (k:=1) (by decide) (by decide) rfl s
    · exact short_section (p:=5) (k:=1) (t:=4) (by decide) rfl (by omega)
        (Or.inr (by decide))
    · exact down_section hs section30
    · exact short_section (p:=5) (k:=1) (t:=12) (by decide) rfl (by omega)
        (Or.inr (by decide))
  exact outside_lcm hd

end Resultants

namespace Resultants

variable {L K : Type} [CommRing L] [CommRing K] {m s : ℕ}

lemma triangular (w b : Fin s → L) (j : Fin s) :
    (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) =
      ((w j)^(j.val+1) + ∑ i ∈ Finset.Iio j,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val)) + b j := by
  rw [add_assoc]
  apply congrArg (_ + ·)
  have ht (f : Fin s → L) (h : ∀ i, j < i → f i = 0) :
      ∑ i, f i = (∑ i ∈ Finset.Iio j, f i) + f j := by
    rw [add_comm, ← Finset.sum_insert (Finset.notMem_Iio_self)]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      h i (by simp only [Finset.mem_insert, Finset.mem_Iio] at hi; omega)
  rw [ht _ (by intro i hi; simp [Nat.choose_eq_zero_of_lt (by omega : j.val+1 < i.val+1)])]
  simp

/-- In binomial coordinates the interpolation is unit triangular and
independent of the degree. It works over the integers. -/
lemma interpolate (w : Fin s → L) :
    ∃! b : Fin s → L, ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0 := by
  have aux (n : ℕ) (hn : n ≤ s) :
      ∃ b : Fin s → L, ∀ j : Fin s, j.val < n → (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0 := by
    induction n with
    | zero => exact ⟨0,by intro i h; omega⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih (by omega)
      let j : Fin s := ⟨n,hn⟩
      have hj : j.val = n := rfl
      let v := -((w j)^(j.val+1) + ∑ i ∈ Finset.Iio j,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val))
      let c (i : Fin s) := if i = j then v else b i
      refine ⟨c, ?_⟩
      intro k hk
      rw [triangular]
      have ht (i : Fin s) (hi : i ∈ Finset.Iio k) : c i = b i := by
        simp only [Finset.mem_Iio] at hi
        exact if_neg (by omega)
      rw [Finset.sum_congr rfl (fun i hi => by rw [ht i hi] :
        ∀ i ∈ Finset.Iio k, ↑((k.val+1).choose (i.val+1)) * c i * (w k)^(k.val-i.val) =
          ↑((k.val+1).choose (i.val+1)) * b i * (w k)^(k.val-i.val))]
      by_cases he : k = j
      · subst k
        simp [c,v]
      · have hl : k.val < n := by omega
        have h := hb k hl
        rw [triangular] at h
        simpa only [c,if_neg he] using h
  obtain ⟨b,hb⟩ := aux s le_rfl
  refine ⟨b,fun i => hb i i.isLt,?_⟩
  intro c hc
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj := hc j
    have hk := hb j j.isLt
    rw [triangular] at hj hk
    rw [Finset.sum_congr rfl (fun i hi => by rw [ih i (Finset.mem_Iio.mp hi)] :
        ∀ i ∈ Finset.Iio j, ↑((j.val+1).choose (i.val+1)) * c i * (w j)^(j.val-i.val) =
          ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val))] at hj
    exact add_left_cancel (hj.trans hk.symm)

end Resultants

namespace Resultants

variable {L K : Type} [CommRing L] [CommRing K] {m s : ℕ}

lemma cross_choose (hs : s ≤ m) (i j : Fin s) :
    (m-i.val).choose (m-j.val) * (m+1).choose (i.val+1) =
      (m+1).choose (j.val+1) * (j.val+1).choose (i.val+1) := by
  by_cases h : i.val ≤ j.val
  · rw [Nat.choose_mul (by omega : i.val+1 ≤ j.val+1), mul_comm,
      show m+1-(i.val+1) = m-i.val by omega,
      Nat.choose_symm_of_eq_add (by omega : m-i.val = m-j.val+(j.val+1-(i.val+1)))]
  rw [Nat.choose_eq_zero_of_lt (by omega : m-i.val < m-j.val),
    Nat.choose_eq_zero_of_lt (by omega : j.val+1 < i.val+1),zero_mul,mul_zero]

lemma weights (hs : s ≤ m) (a b w : Fin s → L)
    (hc : ∀ i, a i = ↑((m+1).choose (i.val+1)) * b i) (j : Fin s) :
    (↑((m+1).choose (j.val+1)) * (w j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (w j)^(j.val-i.val)) =
      ↑((m+1).choose (j.val+1)) * ((w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val)) := by
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i, ← mul_assoc, ← Nat.cast_mul, cross_choose hs, Nat.cast_mul]
  ring

lemma scale_data (w b : Fin s → L) (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0)
    (e : L →+* K) (x : K) (r : Fin s → K) (hw : ∀ j, r j = x * e (w j)) :
    ∀ j : Fin s, (r j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * (x^(i.val+1) * e (b i)) * (r j)^(j.val-i.val) = 0 := by
  intro j
  have h := congrArg e (hb j)
  simp only [map_add,map_pow,map_mul,map_sum,map_natCast,map_zero] at h
  rw [hw j]
  refine Eq.trans ?_ (show x^(j.val+1) * _ = 0 from (congrArg (x^(j.val+1) * ·) h).trans (mul_zero _))
  rw [mul_pow, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val ≤ j.val
  · rw [mul_pow, show x^(j.val+1) = x^(i.val+1) * x^(j.val-i.val) by
      rw [← pow_add, show i.val+1+(j.val-i.val)=j.val+1 by omega]]
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : j.val+1 < i.val+1)]
  simp

lemma predict (hs : s ≤ m) (w b : Fin s → L) (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0)
    (e : L →+* ℂ) (x : ℂ) (a r : Fin s → ℂ) (hw : ∀ j, r j = x * e (w j))
    (hq : ∀ j, (↑((m+1).choose (j.val+1)) * (r j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (r j)^(j.val-i.val)) = 0) :
    ∀ i, a i = ↑((m+1).choose (i.val+1)) * (x^(i.val+1) * e (b i)) := by
  let c (i : Fin s) := a i / ↑((m+1).choose (i.val+1))
  have hn (i : Fin s) : (↑((m+1).choose (i.val+1)):ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : i.val+1 ≤ m+1)).ne'
  have hc (i : Fin s) : a i = ↑((m+1).choose (i.val+1)) * c i :=
    (mul_div_cancel₀ _ (hn i)).symm
  have h : c = fun i => x^(i.val+1) * e (b i) := by
    apply (interpolate r).unique _ (scale_data w b hb e x r hw)
    intro j
    have h := hq j
    rw [weights hs a c r hc] at h
    exact (mul_eq_zero.mp h).resolve_left (hn j)
  intro i
  rw [hc i, h]

lemma test_at (hs : s ≤ m) (w b : Fin s → L)
    (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0)
    (e : L →+* ℂ) (x : ℂ) (hx : x ≠ 0) (a r : Fin s → ℂ) (hw : ∀ j, r j = x * e (w j))
    (hr : ∀ j, r j = 0 ∨ ((r j)^s + ∑ i : Fin s, a i * (r j)^(s-(i.val+1))) = 0)
    (hq : ∀ j, (↑((m+1).choose (j.val+1)) * (r j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (r j)^(j.val-i.val)) = 0)
    (z : L) (hz : e z ≠ 0) (he : ∃ j, w j = z) :
    e (z^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * z^(s-(i.val+1))) = 0 := by
  obtain ⟨j,hj⟩ := he
  have hj' := hw j
  rw [hj] at hj'
  have h := (hr j).resolve_left (ne_of_eq_of_ne hj' (mul_ne_zero hx hz))
  apply mul_left_cancel₀ (pow_ne_zero s hx)
  rw [mul_zero]
  refine Eq.trans ?_ h
  simp only [map_add,map_pow,map_sum,map_mul,map_natCast,hj',mul_pow]
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [predict hs w b hb e x a r hw hq i,
    show x^s = x^(i.val+1) * x^(s-(i.val+1)) by rw [← pow_add, Nat.add_sub_of_le i.isLt]]
  ring

end Resultants

namespace Resultants

/-- A discrete Rolle argument. A triangle in which the forward
differences are the preceding row cannot have two zero endpoints on
the last row if every intervening row has a zero endpoint. -/
lemma triangle (f : ℕ → ℕ → ℤ) (d : ℕ) (h0 : f 0 0 = 1)
    (hs : ∀ n r, r ≤ n → f (n+1) (r+1) = f (n+1) r + f n r)
    (he : ∀ n, 0 < n → n ≤ d → f n 0 = 0 ∨ f n n = 0) :
    f d 0 ≠ 0 ∨ f d d ≠ 0 := by
  have all (n : ℕ) (hn : n ≤ d) :
      ((∀ r, r ≤ n → 0 ≤ f n r) ∨ (∀ r, r ≤ n → f n r ≤ 0)) ∧
        (f n 0 ≠ 0 ∨ f n n ≠ 0) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      obtain ⟨hg,hw⟩ := ih (by omega)
      have dir :
          (∀ i j, i ≤ j → j ≤ n+1 → f (n+1) i ≤ f (n+1) j) ∨
          (∀ i j, i ≤ j → j ≤ n+1 → f (n+1) j ≤ f (n+1) i) := by
        rcases hg with hg|hg
        · left
          intro i j hij hj
          induction j, hij using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih =>
            rw [hs n k (by omega)]
            exact le_add_of_le_of_nonneg (ih (by omega)) (hg k (by omega))
        · right
          intro i j hij hj
          induction j, hij using Nat.le_induction with
          | base => exact le_rfl
          | succ k _ ih =>
            rw [hs n k (by omega)]
            exact add_le_of_le_of_nonpos (ih (by omega)) (hg k (by omega))
      constructor
      · rcases he (n+1) (by omega) hn with h|h <;> rcases dir with hd|hd
        · left
          intro r hr
          simpa only [h] using hd 0 r (by omega) hr
        · right
          intro r hr
          simpa only [h] using hd 0 r (by omega) hr
        · right
          intro r hr
          simpa only [h] using hd r (n+1) hr le_rfl
        · left
          intro r hr
          simpa only [h] using hd r (n+1) hr le_rfl
      · by_contra! h
        have hz (i : ℕ) (hi : i ≤ n+1) : f (n+1) i = 0 := by
          rcases dir with hd|hd <;>
            have h1 := hd 0 i (by omega) hi <;>
            have h2 := hd i (n+1) hi le_rfl <;> omega
        have hx := hs n 0 (by omega)
        have hy := hs n n le_rfl
        rw [hz 1 (by omega), hz 0 (by omega)] at hx
        rw [hz (n+1) le_rfl, hz n (by omega)] at hy
        omega
  exact (all d le_rfl).2

lemma pascal (t : ℕ → ℤ) (d : ℕ) (h0 : t 0 = 1)
    (he : ∀ n, 0 < n → n ≤ d → t n = 0 ∨
      (∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * t k) = 0) (hd : t d = 0) :
    (∑ k ∈ Finset.range (d+1), (d.choose k : ℤ) * t k) ≠ 0 := by
  let f (n r : ℕ) := ∑ k ∈ Finset.range (n+1), (r.choose (n-k) : ℤ) * t k
  have base (n : ℕ) : f n 0 = t n := by
    dsimp [f]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < n-i)]
  have diag (n : ℕ) : f n n = ∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * t k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have step (n r : ℕ) (_ : r ≤ n) : f (n+1) (r+1) = f (n+1) r + f n r := by
    dsimp [f]
    rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1)]
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [add_right_comm _ (t (n+1)), ← Finset.sum_add_distrib]
    apply congrArg (· + t (n+1))
    apply Finset.sum_congr rfl
    intro k hk
    have hl := Finset.mem_range.mp hk
    rw [show n+1-k=n-k+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
    ring
  have h := triangle f d (by rw [base,h0]) step (by
    intro i hi hj
    rw [base,diag]
    exact he i hi hj)
  rw [base,diag] at h
  exact h.resolve_left (not_not.mpr hd)

end Resultants

namespace Resultants

lemma zero_letter {L : Type} [CommRing L] {s : ℕ} {w b : Fin s → L}
    (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0)
    (j : Fin s) (hj : w j = 0) : b j = 0 := by
  have h := hb j
  rw [triangular, hj, Finset.sum_eq_zero] at h
  · simpa using h
  intro i hi
  have hl := Finset.mem_Iio.mp hi
  rw [zero_pow (by omega : j.val-i.val ≠ 0),mul_zero]

/-- One nonzero letter gives a signed nonzero integer, before
specializing the interpolation to the complex numbers. -/
lemma one_letter {m s : ℕ} (hs : s ≤ m) (w b : Fin s → ℤ)
    (hw : ∀ j, w j = 0 ∨ w j = 1)
    (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) :
    (1:ℤ)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (1:ℤ)^(s-(i.val+1)) ≠ 0 := by
  let t : ℕ → ℤ := fun n => if n = 0 then 1 else if hi : n-1 < s then b ⟨n-1,hi⟩ else 0
  have t0 : t 0 = 1 := by simp [t]
  have te (i : Fin s) : t (i.val+1) = b i := by simp [t]
  have tz (n : ℕ) (hn : s < n) : t n = 0 := by
    unfold t
    rw [if_neg (by omega),dif_neg (by omega)]
  have diag (n : ℕ) :
      (∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * t k) =
        1 + ∑ i : Fin s, (n.choose (i.val+1) : ℤ) * b i := by
    rw [Finset.sum_range_succ',t0,Nat.choose_zero_right,Nat.cast_one,mul_one,add_comm]
    refine congrArg (1 + ·) ?_
    let g (k : ℕ) := (n.choose (k+1) : ℤ) * t (k+1)
    calc
      _ = ∑ k ∈ Finset.range (max n s), g k := by
        apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
        intro k _ hk
        simp only [Finset.mem_range] at hk
        simp [Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
      _ = ∑ k ∈ Finset.range s, g k := by
        symm
        apply Finset.sum_subset (Finset.range_mono (le_max_right _ _))
        intro k _ hk
        simp only [Finset.mem_range] at hk
        simp [g,tz _ (by omega : s < k+1)]
      _ = _ := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [g,te]
  have hh (n : ℕ) (hn : 0 < n) (_ : n ≤ m+1) :
      t n = 0 ∨ (∑ k ∈ Finset.range (n+1), (n.choose k : ℤ) * t k) = 0 := by
    by_cases hi : s < n
    · exact Or.inl (tz _ hi)
    let j : Fin s := ⟨n-1,by omega⟩
    have hj : n = j.val+1 := by dsimp [j]; omega
    rw [diag,hj,te]
    rcases hw j with h|h
    · exact Or.inl (zero_letter hb j h)
    right
    simpa only [h,one_pow,mul_one] using hb j
  have h := pascal t (m+1) t0 hh (tz _ (by omega))
  rw [diag] at h
  simpa only [one_pow,mul_one] using h

end Resultants

namespace Resultants

variable {k : ℕ} {ι : Type}

lemma read_row (p : MvPolynomial (Fin k) ℚ) (u : Fin k →₀ ℕ)
    (c : (Fin k →₀ ℕ) → ℚ) (A : MvPolynomial (Fin k) ℚ →ₗ[ℚ] ℚ)
    (hA : ∀ v, A (monomial v 1) = c v) :
    A (monomial u 1 * p) = ∑ v ∈ p.support, coeff v p * c (u+v) := by
  conv_lhs => rw [p.as_sum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [monomial_mul,one_mul,← hA,← smul_eq_mul,← map_smul,smul_monomial,smul_eq_mul,mul_one]

lemma kernel_of_point (P : ι → MvPolynomial (Fin k) ℚ)
    (x : Fin k → ℂ) (hx : ∀ i, aeval x (P i) = 0) :
    ∃ c : (Fin k →₀ ℕ) → ℚ, c 0 = 1 ∧
      ∀ i (u : Fin k →₀ ℕ), ∑ v ∈ (P i).support, coeff v (P i) * c (u+v) = 0 := by
  obtain ⟨ψ,hψ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:ℂ) ≠ 0)
  let A := ψ.comp (aeval (R := ℚ) x).toLinearMap
  refine ⟨fun v => A (monomial v 1),?_,?_⟩
  · simpa [A,monomial_zero'] using hψ
  intro i u
  rw [← read_row (P i) u _ A (fun _ => rfl)]
  simp [A,hx]

/-- Exact finite rational linear test for absence of a point. Each
row is the coefficient list of a monomial multiple of one input. -/
theorem finite_test [Fintype ι] (P : ι → MvPolynomial (Fin k) ℚ) :
    (¬ ∃ x : Fin k → ℂ, ∀ i, aeval x (P i) = 0) ↔
      ∃ N : ℕ, ∀ c : (Fin k →₀ ℕ) → ℚ,
      (∀ i (u : Fin k →₀ ℕ), u.sum (fun _ n => n) ≤ N →
        ∑ v ∈ (P i).support, coeff v (P i) * c (u+v) = 0) → c 0 = 0 := by
  constructor
  · intro h
    have htop : (1 : MvPolynomial (Fin k) ℚ) ∈ Ideal.span (Set.range P) := by
      have ht : (1 : MvPolynomial (Fin k) ℚ) ∈ (Ideal.span (Set.range P)).radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff,zeroLocus_span]
        intro x hx
        exact (h ⟨x,fun i => hx _ ⟨i,rfl⟩⟩).elim
      obtain ⟨n,hn⟩ := ht
      simpa using hn
    obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp htop
    refine ⟨Finset.univ.sup (fun i => (q i).totalDegree),?_⟩
    intro c hc
    let A := (basisMonomials (Fin k) ℚ).constr ℚ c
    have hA (u : Fin k →₀ ℕ) : A (monomial u 1) = c u := by
      have h := (basisMonomials (Fin k) ℚ).constr_basis ℚ c u
      rw [coe_basisMonomials] at h
      exact h
    rw [← hA,monomial_zero',map_one,← hq,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [(q i).as_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro u hu
    have hb := (le_totalDegree hu).trans
      (Finset.le_sup (f := fun i => (q i).totalDegree) (Finset.mem_univ i))
    have hr := hc i u hb
    rw [← read_row (P i) u c A hA] at hr
    rw [show monomial u (coeff u (q i)) = coeff u (q i) • monomial u (1:ℚ) by
      rw [smul_monomial,smul_eq_mul,mul_one], smul_mul_assoc,map_smul,hr,smul_zero]
  · rintro ⟨N,h⟩ ⟨x,hx⟩
    obtain ⟨c,hc,he⟩ := kernel_of_point P x hx
    exact one_ne_zero (hc.symm.trans (h c (fun i u _ => he i u)))

end Resultants

namespace Resultants

variable {m s : ℕ}

/-- The degree s equations are exact. Extend the coefficients and
derivative marks by zero and take roots of the raw coefficients. -/
theorem unclip (hs : s ≤ m)
    (h : (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ})
    (b u : Fin s → ℂ)
    (hu : ∀ j, u j = 0 ∨ ((u j)^s + ∑ i : Fin s, b i * (u j)^(s-(i.val+1))) = 0)
    (hv : ∀ j, (↑((m+1).choose (j.val+1)) * (u j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * b i * (u j)^(j.val-i.val)) = 0) :
    ∀ j, u j = 0 := by
  let e := Fin.castLE hs
  let B (i : Fin m) := if hi : i.val < s then b ⟨i.val,hi⟩ else 0
  let r (i : Fin m) := if hi : i.val < s then u ⟨i.val,hi⟩ else 0
  choose a ha using fun i : Fin m => IsAlgClosed.exists_pow_nat_eq (B i) (Nat.succ_pos i.val)
  have hb (i : Fin s) : a (e i)^(i.val+1) = b i := by
    change a (e i)^((e i).val+1) = b i
    rw [ha]
    simp [B,e]
  have hm (j : Fin s) : r (e j) = u j := by simp [r,e]
  have ht (i : Fin m) (hi : s ≤ i.val) : a i = 0 := by
    apply eq_zero_of_pow_eq_zero (n := i.val+1)
    rw [ha]
    exact dif_neg (by omega)
  have cut (f : Fin m → ℂ) (h' : ∀ i, s ≤ i.val → f i = 0) :
      ∑ i : Fin s, f (e i) = ∑ j : Fin m, f j := by
    apply Finset.sum_of_injOn e (Fin.castLE_injective hs).injOn (fun _ _ => Finset.mem_univ _)
    · intro j _ hj
      apply h'
      by_contra! h'
      exact hj ⟨⟨j.val,h'⟩,Finset.mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  have ev (i : Fin s) : (e i).val = i.val := rfl
  have hr (j : Fin m) : ((r j)^(m+1) + ∑ i : Fin m, a i^(i.val+1) * (r j)^(m-i.val)) = 0 := by
    rw [← cut _ (by intro i h'; simp [ht i h'])]
    by_cases hz : r j = 0
    · rw [hz,Finset.sum_eq_zero]
      · simp
      intro i _
      rw [zero_pow (by omega : m-(e i).val ≠ 0),mul_zero]
    have hj : j.val < s := by
      by_contra! hn
      exact hz (dif_neg (not_lt.mpr hn))
    let l : Fin s := ⟨j.val,hj⟩
    have hl : r j = u l := hm l
    rw [hl]
    have hh := (hu l).resolve_left (by rwa [← hl])
    refine Eq.trans ?_ ((congrArg (u l^(m+1-s) * ·) hh).trans (mul_zero _))
    rw [mul_add, Finset.mul_sum, ← pow_add, Nat.sub_add_cancel (by omega : s ≤ m+1)]
    refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [ev,hb,mul_left_comm (u l^(m+1-s)),← pow_add,
      show m+1-s+(s-(i.val+1)) = m-i.val by omega]
  have hq (j : Fin m) : (↑((m+1).choose (m-j.val)) * (r j)^(j.val+1) +
    ∑ i : Fin m, ↑((m-i.val).choose (m-j.val)) * a i^(i.val+1) * (r j)^(j.val-i.val)) = 0 := by
    rw [← cut _ (by intro i h'; simp [ht i h']),symmetric_binom]
    simp only [ev,hb]
    by_cases hj : j.val < s
    · let l : Fin s := ⟨j.val,hj⟩
      rw [show r j = u l from hm l]
      exact hv l
    rw [show r j = 0 from dif_neg hj,Finset.sum_eq_zero]
    · simp
    intro i _
    rw [zero_pow (by omega : j.val-i.val ≠ 0),mul_zero]
  have he := (equations m s).mp h a r ht hr hq
  have hz (i : Fin s) : b i = 0 := by rw [← hb i,he]; simp
  intro j
  rcases hu j with hj|hj
  · exact hj
  simp only [hz,zero_mul,Finset.sum_const_zero,add_zero] at hj
  exact eq_zero_of_pow_eq_zero hj

end Resultants

namespace Resultants

variable {L : Type} [CommRing L] {m s : ℕ}

lemma no_chart (hs : s ≤ m)
    (h : (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ}) (w b : Fin s → L)
    (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) (e : L →+* ℂ) (hw : ∃ j, w j = 1)
    (hz : ∀ z, (∃ j, w j = z) → z = 0 ∨ e (z^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * z^(s-(i.val+1))) = 0) :
    False := by
  let a (i : Fin s) : ℂ := ↑((m+1).choose (i.val+1)) * e (b i)
  let r (j : Fin s) := e (w j)
  have hr (j : Fin s) : r j = 0 ∨ ((r j)^s + ∑ i : Fin s, a i * (r j)^(s-(i.val+1))) = 0 := by
    rcases hz (w j) ⟨j,rfl⟩ with hj|hj
    · left
      rw [show r j = e (w j) by rfl, hj, map_zero]
    right
    simpa only [map_add,map_mul,map_pow,map_sum,map_natCast] using hj
  have hq (j : Fin s) : (↑((m+1).choose (j.val+1)) * (r j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (r j)^(j.val-i.val)) = 0 := by
    rw [weights hs a (fun i => e (b i)) r (fun _ => rfl)]
    have hj := congrArg e (hb j)
    simp only [map_add,map_mul,map_sum,map_natCast,map_pow,map_zero] at hj
    rw [show r j = e (w j) by rfl,hj,mul_zero]
  obtain ⟨j,hj⟩ := hw
  have h' := unclip hs h a r hr hq j
  rw [show r j = e (w j) by rfl,hj,map_one] at h'
  exact one_ne_zero h'

lemma binary_converse (hs : s ≤ m)
    (h : (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ})
    (w b : Fin s → Polynomial ℚ)
    (hw : ∀ j, w j = 0 ∨ w j = 1 ∨ w j = Polynomial.X) (ho : ∃ j, w j = 1)
    (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) :
    IsCoprime ((1:Polynomial ℚ)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (1:Polynomial ℚ)^(s-(i.val+1)))
      ((Polynomial.X : Polynomial ℚ)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (Polynomial.X : Polynomial ℚ)^(s-(i.val+1))) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro x
  by_contra! hh
  apply no_chart hs h w b hb (Polynomial.aeval x).toRingHom ho
  rintro z ⟨j,rfl⟩
  rcases hw j with hj|hj|hj
  · exact Or.inl hj
  · rw [hj]; exact Or.inr hh.1
  · rw [hj]; exact Or.inr hh.2

lemma matrix_converse {k : ℕ} (hs : s ≤ m)
    (h : (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ})
    (w b : Fin s → MvPolynomial (Fin k) ℚ)
    (hw : ∀ j, w j = 0 ∨ w j = 1 ∨ ∃ l, w j = X l) (ho : ∃ j, w j = 1)
    (hb : ∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) :
    let P (i : Option (Fin k)) :=
      let z : MvPolynomial (Fin k) ℚ := i.elim 1 X
      z^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * z^(s-(i.val+1))
    ∃ N : ℕ, ∀ c : (Fin k →₀ ℕ) → ℚ,
      (∀ i (u : Fin k →₀ ℕ), u.sum (fun _ n => n) ≤ N →
        ∑ v ∈ (P i).support, coeff v (P i) * c (u+v) = 0) → c 0 = 0 := by
  intro P
  apply (finite_test P).mp
  rintro ⟨x,hx⟩
  apply no_chart hs h w b hb (aeval x).toRingHom ho
  rintro z ⟨j,rfl⟩
  rcases hw j with hj|hj|⟨l,hj⟩
  · exact Or.inl hj
  · rw [hj]; exact Or.inr (hx none)
  · rw [hj]; exact Or.inr (hx (some l))

end Resultants

namespace Resultants

variable {m s k : ℕ}

lemma enumerate (r : Fin s → ℂ) (x : ℂ) (hx : x ≠ 0) (h : ∃ j, r j = x) :
    ∃ k, k < s ∧ ∃ y : Fin k → ℂ,
      (∀ j, r j = 0 ∨ r j = x ∨ ∃ l, r j = x * y l) ∧
      (∀ l, y l ≠ 0 ∧ y l ≠ 1 ∧ ∃ j, r j = x * y l) ∧ Function.Injective y := by
  classical
  let U := Finset.univ.image r
  let T := (U.erase x).erase 0
  let d := T.equivFin.symm
  have hm (j : Fin s) : r j ∈ U := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  obtain ⟨j,hj⟩ := h
  have hc : T.card < s := by
    have hu : U.card ≤ s := by simpa using (Finset.card_image_le (f := r) (s := Finset.univ))
    exact (Finset.card_erase_le).trans_lt ((Finset.card_erase_lt_of_mem
      (show x ∈ U from hj ▸ hm j)).trans_le hu)
  refine ⟨T.card,hc,fun i => (d i).val / x,?_,?_,?_⟩
  · intro j
    by_cases hz : r j = 0
    · exact Or.inl hz
    by_cases he : r j = x
    · exact Or.inr (Or.inl he)
    have ht : r j ∈ T := Finset.mem_erase.mpr ⟨hz,Finset.mem_erase.mpr ⟨he,hm j⟩⟩
    refine Or.inr (Or.inr ⟨d.symm ⟨r j,ht⟩,?_⟩)
    dsimp only
    rw [d.apply_symm_apply, mul_div_cancel₀ _ hx]
  · intro l
    obtain ⟨hz,ht⟩ := Finset.mem_erase.mp (d l).property
    obtain ⟨he,hm'⟩ := Finset.mem_erase.mp ht
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm'
    refine ⟨div_ne_zero hz hx,mt (div_eq_one_iff_eq hx).mp he,j,?_⟩
    rw [mul_div_cancel₀ _ hx,hj]
  · intro i l he
    exact d.injective (Subtype.ext ((div_left_inj' hx).mp he))

lemma encode {L : Type} [CommRing L] (r : Fin s → ℂ) (x : ℂ) (hx : x ≠ 0)
    (y : Fin k → ℂ) (hy : (∀ j, r j = 0 ∨ r j = x ∨ ∃ l, r j = x * y l) ∧
      (∀ l, y l ≠ 0 ∧ y l ≠ 1 ∧ ∃ j, r j = x * y l) ∧ Function.Injective y) (v : Fin k → L)
    (e : L →+* ℂ) (he : ∀ i, e (v i) = y i) :
    ∃ w : Fin s → L, (∀ j, w j = 0 ∨ w j = 1 ∨ ∃ i, w j = v i) ∧
      (∀ j, r j = x * e (w j)) ∧ (∀ j, r j = x → w j = 1) ∧
      ∀ i, ∃ j, w j = v i := by
  obtain ⟨hr,ht,hin⟩ := hy
  have h (j : Fin s) : ∃ z : L, (z = 0 ∨ z = 1 ∨ ∃ i, z = v i) ∧ r j = x * e z := by
    rcases hr j with h|h|⟨i,h⟩
    · exact ⟨0,Or.inl rfl,by rw [h,map_zero,mul_zero]⟩
    · exact ⟨1,Or.inr (Or.inl rfl),by rw [h,map_one,mul_one]⟩
    · exact ⟨v i,Or.inr (Or.inr ⟨i,rfl⟩),by rw [he,h]⟩
  choose w hw hm using h
  refine ⟨w,hw,hm,?_,?_⟩
  · intro j hj
    have h : e (w j) = 1 := mul_left_cancel₀ hx ((hm j).symm.trans (hj.trans (mul_one x).symm))
    rcases hw j with h'|h'|⟨i,h'⟩
    · simp [h'] at h
    · exact h'
    · rw [h',he] at h
      exact ((ht i).2.1 h).elim
  · intro i
    obtain ⟨hn,ho,j,hj⟩ := ht i
    have h : e (w j) = y i := mul_left_cancel₀ hx ((hm j).symm.trans hj)
    refine ⟨j,?_⟩
    rcases hw j with h'|h'|⟨l,h'⟩
    · rw [h',map_zero] at h; exact (hn h.symm).elim
    · rw [h',map_one] at h; exact (ho h.symm).elim
    · rw [h',he] at h
      rw [h',hin h]

end Resultants

namespace Resultants

variable {m s : ℕ}

lemma last_nonzero {a r : Fin s → ℂ} (j : Fin s) (hj : a j ≠ 0) (hs : s ≤ m)
    (hq : ∀ j, (↑((m+1).choose (j.val+1)) * (r j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (r j)^(j.val-i.val)) = 0) : r j ≠ 0 := by
  intro hz
  have h := hq j
  rw [hz,Finset.sum_eq_single j] at h
  · simp at h
    exact hj h
  · intro i _ hi
    by_cases hn : i < j
    · rw [zero_pow (by omega : j.val-i.val ≠ 0),mul_zero]
    rw [Nat.choose_eq_zero_of_lt (by omega : m-i.val < m-j.val)]
    simp
  · simp

lemma convert_point (hs : s ≤ m) (a r : Fin s → ℂ)
    (hl : ∃ j : Fin s, j.val+1 = s ∧ a j ≠ 0)
    (hp : ∀ p : ℕ, p.Prime → ∃ i : Fin s, a i ≠ 0 ∧ ¬ p ∣ (m+1).choose (i.val+1))
    (hr : ∀ j, r j = 0 ∨ ((r j)^s + ∑ i : Fin s, a i * (r j)^(s-(i.val+1))) = 0)
    (hq : ∀ j, (↑((m+1).choose (j.val+1)) * (r j)^(j.val+1) +
        ∑ i : Fin s, ↑((m-i.val).choose (m-j.val)) * a i * (r j)^(j.val-i.val)) = 0) :
    ∃ k, k < s ∧ ∃ y : Fin k → ℂ,
        ∀ (L : Type) [CommRing L] (v : Fin k → L) (e : L →+* ℂ), (∀ i, e (v i) = y i) →
          ∃ w b : Fin s → L,
            (∀ j, w j = 0 ∨ w j = 1 ∨ ∃ i, w j = v i) ∧
            (∃ j, j.val+1 = s ∧ w j = 1) ∧ (∀ i, ∃ j, w j = v i) ∧
            (∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) ∧
            (∀ p : ℕ, p.Prime → ∃ i : Fin s, b i ≠ 0 ∧ ¬ p ∣ (m+1).choose (i.val+1)) ∧
            e ((1:L)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (1:L)^(s-(i.val+1))) = 0 ∧
            ∀ l, e ((v l)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (v l)^(s-(i.val+1))) = 0 := by
  obtain ⟨j,hj,ha⟩ := hl
  have hx := last_nonzero j ha hs hq
  obtain ⟨k,hk,y,hy⟩ := enumerate r (r j) hx ⟨j,rfl⟩
  refine ⟨k,hk,y,?_⟩
  intro L _ v e he
  obtain ⟨w,hw,hv,ho,ht⟩ := encode r (r j) hx y hy v e he
  obtain ⟨b,hb,_⟩ := interpolate w
  refine ⟨w,b,hw,⟨j,hj,ho j rfl⟩,ht,hb,?_,?_,?_⟩
  · intro p h
    obtain ⟨i,hi,hd⟩ := hp p h
    refine ⟨i,?_,hd⟩
    intro hz
    apply hi
    rw [predict hs w b hb e (r j) a r hv hq i, hz,map_zero,mul_zero,mul_zero]
  · exact test_at hs w b hb e _ hx a r hv hr hq 1 (by simp) ⟨j,ho j rfl⟩
  · intro i
    exact test_at hs w b hb e _ hx a r hv hr hq (v i)
      (ne_of_eq_of_ne (he i) (hy.2.1 i).1) (ht i)

end Resultants

namespace Resultants

lemma counterchart {m t : ℕ} (hn : ¬ ((leadingIdeal (idealS m t)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < t ∧ q = X i} ∧
    (leadingIdeal (idealR m t)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < t ∧ q = X i.succ})) :
    ∃ s, (6 ≤ s ∧ s ≤ m ∧ m+1 ∣ Nat.lcmUpto s ∧
      ∀ p n t : ℕ, p.Prime → m+1 = p^n * t → p^n ≤ s ∧ (2*p^n ≤ s ∨ t ≡ 1 [MOD p])) ∧
      ∃ k, k < s ∧ ∃ y : Fin k → ℂ,
        ∀ (L : Type) [CommRing L] (v : Fin k → L) (e : L →+* ℂ), (∀ i, e (v i) = y i) →
          ∃ w b : Fin s → L,
            (∀ j, w j = 0 ∨ w j = 1 ∨ ∃ i, w j = v i) ∧
            (∃ j, j.val+1 = s ∧ w j = 1) ∧ (∀ i, ∃ j, w j = v i) ∧
            (∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) ∧
            (∀ p : ℕ, p.Prime → ∃ i : Fin s, b i ≠ 0 ∧ ¬ p ∣ (m+1).choose (i.val+1)) ∧
            e ((1:L)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (1:L)^(s-(i.val+1))) = 0 ∧
            ∀ l, e ((v l)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (v l)^(s-(i.val+1))) = 0 := by
  rw [equations] at hn
  push Not at hn
  obtain ⟨a,r,_,hr,hq,i,hi⟩ := hn
  let D := Finset.univ.filter (fun j => a j ≠ 0)
  have hD : D.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let j := D.max' hD
  have hj : a j ≠ 0 := (Finset.mem_filter.mp (D.max'_mem hD)).2
  let s := j.val+1
  have hs : s ≤ m := j.isLt
  have hcut (l : Fin m) (h : s ≤ l.val) : a l = 0 := by
    by_contra he
    have hh : l ≤ j := Finset.le_max' D l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
    exact Nat.not_le.mpr (show l.val < j.val+1 by omega) h
  have no : ¬ ((leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ}) :=
    fun h => hi ((equations m s).mp h a r hcut hr hq i)
  have h6 : 6 ≤ s := by
    by_contra! he
    exact no (first_five (by omega) hs (by omega))
  have hd : m+1 ∣ Nat.lcmUpto s := by
    by_contra he
    exact no (outside_lcm he)
  refine ⟨s,⟨h6,hs,hd,?_⟩,?_⟩
  · intro p n u hp he
    constructor
    · by_contra! h
      exact no (short_section hp he (by omega) (Or.inl h))
    by_cases h : 2*p^n ≤ s
    · exact Or.inl h
    right
    by_contra hc
    exact no (short_section hp he (by omega) (Or.inr hc))
  obtain ⟨hu,hv⟩ := clip hs a r hcut hr hq
  apply convert_point hs (fun l => a (Fin.castLE hs l)^(l.val+1))
    (fun l => r (Fin.castLE hs l)) _ _ hu hv
  · exact ⟨⟨j.val,by dsimp [s]; omega⟩,rfl,pow_ne_zero _ hj⟩
  intro p hp
  obtain ⟨l,hl,hc⟩ := forced_support ⟨i,hi⟩ hr hq hp
  have hl' : l.val < s := lt_of_not_ge fun h => hl (hcut l h)
  exact ⟨⟨l.val,hl'⟩,pow_ne_zero _ hl,hc⟩

end Resultants

open Resultants

/-- Two nonzero marks. The two univariate polynomials for the
normalized marks one and T should be relatively prime. -/
def H1 : Prop :=
  ∀ m s : ℕ, (6 ≤ s ∧ s ≤ m ∧ m+1 ∣ Nat.lcmUpto s ∧
      ∀ p n t : ℕ, p.Prime → m+1 = p^n * t → p^n ≤ s ∧ (2*p^n ≤ s ∨ t ≡ 1 [MOD p])) →
    ∀ w b : Fin s → Polynomial ℚ,
      (∀ j, w j = 0 ∨ w j = 1 ∨ w j = Polynomial.X) →
      (∃ j, j.val+1 = s ∧ w j = 1) → (∃ j, w j = Polynomial.X) →
      (∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) →
      (∀ p : ℕ, p.Prime → ∃ i : Fin s, b i ≠ 0 ∧ ¬ p ∣ (m+1).choose (i.val+1)) →
    IsCoprime ((1:Polynomial ℚ)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (1:Polynomial ℚ)^(s-(i.val+1)))
      ((Polynomial.X : Polynomial ℚ)^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * (Polynomial.X : Polynomial ℚ)^(s-(i.val+1)))

/-- At least three nonzero marks. For each word in the remaining
range find a finite shift bound such that the constant coordinate
is forced to vanish by the stated rational linear equations. -/
def H2 : Prop :=
  ∀ m s : ℕ, (6 ≤ s ∧ s ≤ m ∧ m+1 ∣ Nat.lcmUpto s ∧
      ∀ p n t : ℕ, p.Prime → m+1 = p^n * t → p^n ≤ s ∧ (2*p^n ≤ s ∨ t ≡ 1 [MOD p])) →
    ∀ k : ℕ, 2 ≤ k → k < s →
    ∀ w b : Fin s → MvPolynomial (Fin k) ℚ,
      (∀ j, w j = 0 ∨ w j = 1 ∨ ∃ i, w j = X i) →
      (∃ j, j.val+1 = s ∧ w j = 1) → (∀ i, ∃ j, w j = X i) →
      (∀ j : Fin s, (w j)^(j.val+1) + ∑ i : Fin s,
      ↑((j.val+1).choose (i.val+1)) * b i * (w j)^(j.val-i.val) = 0) →
      (∀ p : ℕ, p.Prime → ∃ i : Fin s, b i ≠ 0 ∧ ¬ p ∣ (m+1).choose (i.val+1)) →
    let P (i : Option (Fin k)) :=
      let z : MvPolynomial (Fin k) ℚ := i.elim 1 X
      z^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * z^(s-(i.val+1))
    ∃ N : ℕ, ∀ c : (Fin k →₀ ℕ) → ℚ,
      (∀ i (u : Fin k →₀ ℕ), u.sum (fun _ n => n) ≤ N →
        ∑ v ∈ (P i).support, coeff v (P i) * c (u+v) = 0) → c 0 = 0

/-- Both proposed tests are also necessary. -/
theorem necessary (h : ∀ m s : ℕ, 1 ≤ s → s ≤ m →
    (leadingIdeal (idealS m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i} ∧
    (leadingIdeal (idealR m s)).radical =
        Ideal.span {q | ∃ i : Fin m, (i : ℕ) < s ∧ q = X i.succ}) : H1 ∧ H2 := by
  constructor
  · rintro m s ⟨hl,hs,_⟩ w b hw ⟨j,_,hj⟩ _ hb _
    exact binary_converse hs (h m s (by omega) hs) w b hw ⟨j,hj⟩ hb
  rintro m s ⟨hl,hs,_⟩ k _ _ w b hw ⟨j,_,hj⟩ _ hb _
  exact matrix_converse hs (h m s (by omega) hs) w b hw ⟨j,hj⟩ hb

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_286210.main := by
  intro h₁ h₂ m t _ _
  by_contra hn
  obtain ⟨s,hd,k,hk,y,he⟩ := counterchart hn
  rcases k with _|k
  · obtain ⟨w,b,hw,_,_,hb,_,hc,_⟩ :=
      he ℤ (fun _ => 0) (Int.castRingHom ℂ) (fun i => Fin.elim0 i)
    have h0 (j : Fin s) : w j = 0 ∨ w j = 1 := by
      rcases hw j with h|h|⟨i,_⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact Fin.elim0 i
    apply one_letter hd.2.1 w b h0 hb
    exact (Int.cast_injective (α := ℂ)) (hc.trans (map_zero (Int.castRingHom ℂ)).symm)
  rcases k with _|k
  · let e := (Polynomial.aeval (R := ℚ) (y 0)).toRingHom
    obtain ⟨w,b,hw,hl,ht,hb,hp,hc,hv⟩ :=
      he (Polynomial ℚ) (fun _ => Polynomial.X) e (by
        intro i
        rw [show i = 0 by omega]
        simp [e])
    have h0 (j : Fin s) : w j = 0 ∨ w j = 1 ∨ w j = Polynomial.X := by
      rcases hw j with h|h|⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h := h₁ m s hd w b h0 hl (ht 0) hb hp
    exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ _ _).mp h (y 0)).elim
      (fun g => g hc) (fun g => g (hv 0))
  obtain ⟨w,b,hw,hl,ht,hb,hp,hc,hv⟩ :=
    he (MvPolynomial (Fin (k+2)) ℚ) X (aeval y).toRingHom (by intro i; simp)
  let P (i : Option (Fin (k+2))) :=
    let z : MvPolynomial (Fin (k+2)) ℚ := i.elim 1 X
    z^s + ∑ i : Fin s, ↑((m+1).choose (i.val+1)) * b i * z^(s-(i.val+1))
  apply (finite_test P).mpr (h₂ m s hd (k+2) (by omega) hk w b hw hl ht hb hp)
  refine ⟨y,?_⟩
  rintro (_|l)
  · exact hc
  exact hv l

end OMA.R_mo_286210_R1
