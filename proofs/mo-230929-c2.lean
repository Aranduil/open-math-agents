import OMAStatements.S_mo_230929_c2
import Mathlib
namespace TP
open Polynomial OMA.S_mo_230929_c2

/-- derivations of a commutative ring -/
structure Der (R : Type*) [CommRing R] where
  f : R →+ R
  leib : ∀ a b, f (a * b) = a * f b + b * f a

instance {R : Type*} [CommRing R] : FunLike (Der R) R R where
  coe d := d.f
  coe_injective d e h := by
    obtain ⟨d, _⟩ := d
    obtain ⟨e, _⟩ := e
    have : d = e := DFunLike.coe_injective h
    subst this; rfl

instance {R : Type*} [CommRing R] : AddMonoidHomClass (Der R) R R where
  map_add d := map_add d.f
  map_zero d := map_zero d.f

theorem Der.leibniz {R : Type*} [CommRing R] (d : Der R) (a b : R) :
    d (a * b) = a * d b + b * d a := d.leib a b

theorem Der.one {R : Type*} [CommRing R] (d : Der R) : d 1 = 0 := by
  have := d.leibniz 1 1
  simpa using this

section ring
variable {R : Type*} [CommRing R] (d : Der R)

theorem xMul_coeff (q : R[X]) (j : ℕ) : (xMul d q).coeff j = (X * q).coeff j + d (q.coeff j) := by
  unfold xMul
  rw [coeff_add, Polynomial.sum_def, finsetSum_coeff]
  congr 1
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' q.support j]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

noncomputable def D : R[X] →+ R[X] where
  toFun := xMul d
  map_zero' := by ext j; rw [xMul_coeff]; simp
  map_add' p q := by
    ext j; rw [coeff_add, xMul_coeff, xMul_coeff, xMul_coeff, mul_add, coeff_add, coeff_add, map_add]; ring

theorem D_coeff (q : R[X]) (j : ℕ) : (D d q).coeff j = (X * q).coeff j + d (q.coeff j) := xMul_coeff d q j

theorem D_C_mul (a : R) (q : R[X]) : D d (C a * q) = C a * D d q + C (d a) * q := by
  ext j
  rw [D_coeff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, D_coeff, Der.leibniz,
    mul_left_comm, coeff_C_mul]
  ring

theorem mul_mono (i : ℕ) (a : R) (q : R[X]) : mul d (monomial i a) q = C a * (D d)^[i] q := by
  unfold mul
  rw [sum_monomial_index]
  · rfl
  · simp

theorem mul_add_left (p q r : R[X]) : mul d (p + q) r = mul d p r + mul d q r := by
  unfold mul
  rw [sum_add_index]
  · intro i; simp
  · intro i a b; rw [C_add, add_mul]

theorem mul_add_right (p q r : R[X]) : mul d p (q + r) = mul d p q + mul d p r := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [mul_add_left, mul_add_left, mul_add_left, h1, h2]; ring
  | monomial i a =>
    rw [mul_mono, mul_mono, mul_mono, ← mul_add]
    congr 1
    exact iterate_map_add (D d) i q r

theorem mul_C_left (a : R) (p q : R[X]) : mul d (C a * p) q = C a * mul d p q := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [mul_add, mul_add_left, mul_add_left, h1, h2]; ring
  | monomial i b => rw [C_mul_monomial, mul_mono, mul_mono, C_mul, mul_assoc]

theorem D_X_pow (i : ℕ) : D d (X ^ i : R[X]) = X ^ (i + 1) := by
  ext j
  have : d ((X ^ i : R[X]).coeff j) = 0 := by
    rw [coeff_X_pow]
    split_ifs <;> simp [Der.one]
  rw [D_coeff, ← pow_succ', this, add_zero]

theorem D_mul (p q : R[X]) : D d (mul d p q) = mul d (D d p) q := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [mul_add_left, map_add, map_add, mul_add_left, h1, h2]
  | monomial i a =>
    have : D d (monomial i a) = monomial (i + 1) a + monomial i (d a) := by
      have h := D_C_mul d a (X ^ i)
      rwa [D_X_pow, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial] at h
    rw [this, mul_add_left, mul_mono, mul_mono, mul_mono, D_C_mul, Function.iterate_succ_apply']

theorem mul_assoc' (p q r : R[X]) : mul d (mul d p q) r = mul d p (mul d q r) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [mul_add_left, mul_add_left, mul_add_left, h1, h2]
  | monomial i a =>
    rw [mul_mono, mul_mono, mul_C_left]
    congr 1
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, D_mul]

theorem D_iter_one (i : ℕ) : (D d)^[i] (1 : R[X]) = X ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, D_X_pow]

theorem one_mul' (p : R[X]) : mul d 1 p = p := by
  have := mul_mono d 0 1 p
  simpa using this

theorem mul_one' (p : R[X]) : mul d p 1 = p := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 => rw [mul_add_left, h1, h2]
  | monomial i a => rw [mul_mono, D_iter_one, C_mul_X_pow_eq_monomial]

theorem X_mul' (p : R[X]) : mul d X p = D d p := by
  have := mul_mono d 1 1 p
  simpa [← X_pow_eq_monomial] using this

theorem C_mul'' (a : R) (p : R[X]) : mul d (C a) p = C a * p := by
  have := mul_mono d 0 a p
  simpa using this

theorem zero_mul' (p : R[X]) : mul d 0 p = 0 := by
  have := C_mul'' d 0 p
  simpa using this

theorem mul_zero' (p : R[X]) : mul d p 0 = 0 := by
  have := mul_add_right d p 0 0
  simpa using this
end ring

/-- the twisted polynomial ring -/
def Tw {R : Type*} [CommRing R] (_ : Der R) : Type _ := R[X]

section tw
variable {R : Type*} [CommRing R] (d : Der R)

noncomputable instance : Ring (Tw d) :=
  { (inferInstance : AddCommGroup R[X]) with
    mul := fun p q => mul d p q
    one := (1 : R[X])
    mul_assoc := mul_assoc' d
    one_mul := one_mul' d
    mul_one := mul_one' d
    zero_mul := zero_mul' d
    mul_zero := mul_zero' d
    left_distrib := mul_add_right d
    right_distrib := mul_add_left d }

noncomputable def toTw : R[X] ≃+ Tw d := AddEquiv.refl _

theorem toTw_mul (p q : R[X]) : toTw d (mul d p q) = toTw d p * toTw d q := rfl
theorem toTw_one : toTw d 1 = 1 := rfl

/-- constants -/
noncomputable def cc : R →+* Tw d where
  toFun a := toTw d (C a)
  map_one' := by rw [C_1]; rfl
  map_mul' a b := by rw [← toTw_mul, C_mul'', C_mul]
  map_zero' := by simp
  map_add' a b := by simp

noncomputable def xx : Tw d := toTw d X

theorem cc_mul (a : R) (p : R[X]) : cc d a * toTw d p = toTw d (C a * p) := by
  change toTw d (mul d (C a) p) = _
  rw [C_mul'']

theorem xx_mul (p : R[X]) : xx d * toTw d p = toTw d (D d p) := by
  change toTw d (mul d X p) = _
  rw [X_mul']

theorem xx_cc (a : R) : xx d * cc d a = cc d a * xx d + cc d (d a) := by
  change xx d * toTw d (C a) = cc d a * toTw d X + toTw d (C (d a))
  rw [xx_mul, cc_mul, ← map_add]
  congr 1
  have h := D_C_mul d a 1
  have h1 := D_X_pow d 0
  rw [pow_zero, zero_add, pow_one] at h1
  rwa [mul_one, mul_one, h1] at h

theorem xx_pow (i : ℕ) : xx d ^ i = toTw d (X ^ i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', ih, xx_mul, D_X_pow]

/-- substitution homomorphism -/
theorem ev_exists {S : Type*} [Ring S] (ι : R →+* S) (z : S)
    (h : ∀ a, z * ι a = ι a * z + ι (d a)) :
    ∃ f : Tw d →+* S, (∀ a, f (cc d a) = ι a) ∧ f (xx d) = z ∧ ∀ p, f (toTw d p) = p.eval₂ ι z := by
  have hC : ∀ a (q : R[X]), (C a * q).eval₂ ι z = ι a * q.eval₂ ι z := by
    intro a q
    induction q using Polynomial.induction_on' with
    | add p q h1 h2 => rw [mul_add, eval₂_add, eval₂_add, h1, h2, mul_add]
    | monomial i b => rw [C_mul_monomial, eval₂_monomial, eval₂_monomial, map_mul, mul_assoc]
  have hX : ∀ (q : R[X]), (D d q).eval₂ ι z = z * q.eval₂ ι z := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q h1 h2 => rw [map_add, eval₂_add, eval₂_add, h1, h2, mul_add]
    | monomial i b =>
      rw [← C_mul_X_pow_eq_monomial, D_C_mul, D_X_pow, eval₂_add, C_mul_X_pow_eq_monomial,
        C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, eval₂_monomial, eval₂_monomial,
        eval₂_monomial, ← mul_assoc, h, add_mul, pow_succ', ← mul_assoc]
  let f : Tw d →+* S :=
    { toFun := fun p => ((toTw d).symm p).eval₂ ι z
      map_one' := eval₂_one _ _
      map_zero' := eval₂_zero _ _
      map_add' := fun p q => eval₂_add _ _
      map_mul' := by
        intro p q
        obtain ⟨p, rfl⟩ := (toTw d).surjective p
        obtain ⟨q, rfl⟩ := (toTw d).surjective q
        rw [← toTw_mul]
        simp only [AddEquiv.symm_apply_apply]
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [mul_add_left, eval₂_add, h1, h2, eval₂_add, add_mul]
        | monomial i a =>
          rw [mul_mono, hC, eval₂_monomial, mul_assoc]
          congr 1
          induction i with
          | zero => simp
          | succ i ih => rw [Function.iterate_succ_apply', hX, ih, pow_succ', mul_assoc] }
  exact ⟨f, fun a => eval₂_C _ _, eval₂_X _ _, fun p => rfl⟩

/-- a hom is determined by its values -/
theorem hom_ext {S : Type*} [Ring S] (f g : Tw d →+* S) (h1 : ∀ a, f (cc d a) = g (cc d a))
    (h2 : f (xx d) = g (xx d)) : f = g := by
  ext p
  obtain ⟨p, rfl⟩ := (toTw d).surjective p
  induction p using Polynomial.induction_on' with
  | add p1 p2 e1 e2 => rw [map_add, map_add, map_add, e1, e2]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, ← cc_mul, ← xx_pow, map_mul, map_mul, map_pow, map_pow, h1, h2]

/-- functoriality -/
theorem map_hom {R' : Type*} [CommRing R'] (d' : Der R') (φ : R →+* R')
    (h : ∀ a, φ (d a) = d' (φ a)) :
    ∃ f : Tw d →+* Tw d', ∀ p, f (toTw d p) = toTw d' (p.map φ) := by
  obtain ⟨f, h1, h2, h3⟩ := ev_exists d ((cc d').comp φ) (xx d') (fun a => by
    simp only [RingHom.comp_apply]; rw [xx_cc, h])
  refine ⟨f, fun p => ?_⟩
  induction p using Polynomial.induction_on' with
  | add p1 p2 e1 e2 => rw [map_add, map_add, e1, e2, Polynomial.map_add, map_add]
  | monomial i a =>
    rw [h3, eval₂_monomial, xx_pow, RingHom.comp_apply, cc_mul, Polynomial.map_monomial,
      C_mul_X_pow_eq_monomial]
end tw
end TP
namespace TP
open Polynomial OMA.S_mo_230929_c2

section degree
variable {R : Type*} [CommRing R] (d : Der R)

theorem iter_coeff (q : R[X]) (n i : ℕ) (hq : q.natDegree ≤ n) :
    ∀ k, i + n ≤ k → ((D d)^[i] q).coeff k = (X ^ i * q).coeff k := by
  induction i with
  | zero => intro k _; simp
  | succ i ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply', D_coeff, coeff_X_mul, ih k (by omega), ih (k + 1) (by omega),
      pow_succ', mul_assoc, coeff_X_mul]
    have : (X ^ i * q).coeff (k + 1) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      calc (X ^ i * q).natDegree ≤ (X ^ i : R[X]).natDegree + q.natDegree := natDegree_mul_le
        _ ≤ i + n := by gcongr; exact natDegree_X_pow_le i
        _ < k + 1 := by omega
    rw [this, map_zero, add_zero]

theorem mul_coeff_top (p q : R[X]) (m n : ℕ) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (k : ℕ)
    (hk : m + n ≤ k) : (mul d p q).coeff k = (p * q).coeff k := by
  conv_rhs => rw [← sum_monomial_eq p]
  unfold mul
  rw [Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  have : i ≤ m := (le_natDegree_of_mem_supp i hi).trans hp
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_C_mul]
  congr 1
  exact iter_coeff d q n i hq k (by omega)
end degree

section hensel

variable (d : Der (PowerSeries ℂ)) (e : ℕ → ℂ)

noncomputable def red : (PowerSeries ℂ)[X] →+* ℂ[X] := mapRingHom (PowerSeries.constantCoeff (R := ℂ))
noncomputable def lif : ℂ[X] →+* (PowerSeries ℂ)[X] := mapRingHom (PowerSeries.C (R := ℂ))

theorem red_coeff (p : (PowerSeries ℂ)[X]) (j : ℕ) : (red p).coeff j = PowerSeries.constantCoeff (p.coeff j) :=
  coeff_map _ _

theorem red_lif (p : ℂ[X]) : red (lif p) = p := by
  ext j; simp [red, lif]

/-- the constant polynomial `s ^ j` -/
noncomputable def cs (j : ℕ) : (PowerSeries ℂ)[X] := C ((PowerSeries.X : PowerSeries ℂ) ^ j)

theorem cs_zero : cs 0 = 1 := by simp [cs]
theorem cs_add (i j : ℕ) : cs (i + j) = cs i * cs j := by simp [cs, pow_add]
theorem red_cs (j : ℕ) (h : 0 < j) : red (cs j) = 0 := by
  simp [red, cs, h.ne']

theorem cs_dvd (j : ℕ) (p : (PowerSeries ℂ)[X]) : cs j ∣ p ↔ ∀ i k, k < j → PowerSeries.coeff k (p.coeff i) = 0 := by
  unfold cs
  rw [C_dvd_iff_dvd_coeff]
  exact forall_congr' fun i => PowerSeries.X_pow_dvd_iff

theorem cs_one_dvd (p : (PowerSeries ℂ)[X]) (h : red p = 0) : cs 1 ∣ p := by
  rw [cs_dvd]
  intro i k hk
  obtain rfl : k = 0 := by omega
  have := congrArg (fun q => q.coeff i) h
  simpa [red] using this

variable (hd : ∀ a, PowerSeries.constantCoeff (d a) = 0)
  (he : ∀ j, ∃ b, d ((PowerSeries.X : PowerSeries ℂ) ^ j) =
    (PowerSeries.X : PowerSeries ℂ) ^ j * PowerSeries.C (e j) + (PowerSeries.X : PowerSeries ℂ) ^ (j + 1) * b)
include hd he

omit he in
theorem red_D (q : (PowerSeries ℂ)[X]) : red (D d q) = X * red q := by
  ext j
  have h1 : (red (D d q)).coeff j = PowerSeries.constantCoeff ((D d q).coeff j) := red_coeff _ _
  have h2 : (red (X * q)).coeff j = PowerSeries.constantCoeff ((X * q).coeff j) := red_coeff _ _
  have h3 : red (X * q) = X * red q := by simp [red]
  rw [h1, D_coeff, map_add, hd, add_zero, ← h2, h3]

theorem D_cs (j : ℕ) (q : (PowerSeries ℂ)[X]) :
    ∃ q', D d (cs j * q) = cs j * q' ∧ red q' = (X + C (e j)) * red q := by
  obtain ⟨b, hb⟩ := he j
  refine ⟨D d q + C (PowerSeries.C (e j) + PowerSeries.X * b) * q, ?_, ?_⟩
  · unfold cs
    rw [D_C_mul, hb]
    simp only [C_mul, C_add, pow_succ]; ring
  · rw [map_add, red_D d hd, map_mul]
    have : red (C (PowerSeries.C (e j) + PowerSeries.X * b)) = C (e j) := by simp [red]
    rw [this]; ring

theorem mul_cs (j : ℕ) (p q : (PowerSeries ℂ)[X]) :
    ∃ r, mul d p (cs j * q) = cs j * r ∧ red r = (red p).comp (X + C (e j)) * red q := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 h1 h2 =>
    obtain ⟨r1, a1, b1⟩ := h1
    obtain ⟨r2, a2, b2⟩ := h2
    exact ⟨r1 + r2, by rw [mul_add_left, a1, a2, mul_add], by
      rw [map_add, map_add, b1, b2, add_comp, add_mul]⟩
  | monomial i a =>
    have : ∃ q', (D d)^[i] (cs j * q) = cs j * q' ∧ red q' = (X + C (e j)) ^ i * red q := by
      induction i with
      | zero => exact ⟨q, rfl, by simp⟩
      | succ i ih =>
        obtain ⟨q', h1, h2⟩ := ih
        obtain ⟨q'', h3, h4⟩ := D_cs d e hd he j q'
        exact ⟨q'', by rw [Function.iterate_succ_apply', h1, h3], by rw [h4, h2, pow_succ']; ring⟩
    obtain ⟨q', h1, h2⟩ := this
    refine ⟨C a * q', by rw [mul_mono, h1]; ring, ?_⟩
    rw [map_mul, h2]
    have h3 : red (C a) = C (PowerSeries.constantCoeff a) := by simp [red]
    have h4 : red (monomial i a) = monomial i (PowerSeries.constantCoeff a) := by simp [red]
    rw [h3, h4, monomial_comp]; ring

theorem red_mul (p q : (PowerSeries ℂ)[X]) : red (mul d p q) = red p * red q := by
  obtain ⟨r, h1, h2⟩ := mul_cs d e hd he 0 p q
  have e0 : e 0 = 0 := by
    obtain ⟨b, hb⟩ := he 0
    have := congrArg PowerSeries.constantCoeff hb
    rw [hd] at this
    simpa using this.symm
  rw [cs_zero, one_mul, one_mul] at h1
  rw [h1, h2, e0]; simp

omit hd he in
theorem solve (f g r : ℂ[X]) (c : ℂ) (hf : f.Monic) (hg : g.Monic)
    (hr : ∀ k, f.natDegree + g.natDegree ≤ k → r.coeff k = 0)
    (hc : IsCoprime (f.comp (X + C c)) g) :
    ∃ u v : ℂ[X], u.degree < f.degree ∧ v.degree < g.degree ∧
      f.comp (X + C c) * v + u * g = r := by
  obtain ⟨a, b, hab⟩ := hc
  set f' := f.comp (X + C c) with hf'
  have hfd : f'.degree = f.degree := by
    have h1 : f'.natDegree = f.natDegree := by rw [hf', natDegree_comp, natDegree_X_add_C, mul_one]
    have h2 : f'.Monic := hf.comp_X_add_C c
    rw [degree_eq_natDegree h2.ne_zero, degree_eq_natDegree hf.ne_zero, h1]
  have hdiv := modByMonic_add_div (a * r) g
  have hv := degree_modByMonic_lt (a * r) hg
  have heq : f' * ((a * r) %ₘ g) + (b * r + f' * ((a * r) /ₘ g)) * g = r := by
    calc _ = f' * ((a * r) %ₘ g + g * ((a * r) /ₘ g)) + b * r * g := by ring
      _ = (a * f' + b * g) * r := by rw [hdiv]; ring
      _ = r := by rw [hab, one_mul]
  refine ⟨b * r + f' * ((a * r) /ₘ g), (a * r) %ₘ g, ?_, hv, heq⟩
  set u := b * r + f' * ((a * r) /ₘ g)
  set v := (a * r) %ₘ g
  have hd : (u * g).degree < (f.natDegree + g.natDegree : ℕ) := by
    have : u * g = r - f' * v := by rw [← heq]; ring
    rw [this]
    apply lt_of_le_of_lt (degree_sub_le _ _)
    rw [max_lt_iff]
    constructor
    · rw [degree_lt_iff_coeff_zero]; exact hr
    · rw [degree_mul, hfd, degree_eq_natDegree hf.ne_zero, Nat.cast_add]
      rw [degree_eq_natDegree hg.ne_zero] at hv
      exact WithBot.add_lt_add_left (WithBot.coe_ne_bot) hv
  by_cases hu : u = 0
  · rw [hu, degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact hf.ne_zero
  · rw [degree_mul, degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hu, ← Nat.cast_add,
      Nat.cast_lt] at hd
    rw [degree_eq_natDegree hf.ne_zero, degree_eq_natDegree hu, Nat.cast_lt]
    omega

/-- the invariant of the approximation -/
structure Inv (P : (PowerSeries ℂ)[X]) (f g : ℂ[X]) (J : ℕ) (F G : (PowerSeries ℂ)[X]) : Prop where
  rf : red F = f
  rg : red G = g
  mf : F.Monic
  mg : G.Monic
  df : F.degree = f.degree
  dg : G.degree = g.degree
  dv : cs J ∣ P - mul d F G

omit d e hd he in
theorem lif_deg (u : ℂ[X]) (J : ℕ) (F : (PowerSeries ℂ)[X]) (h : u.degree < F.degree) (hF : F.Monic) :
    (F + cs J * lif u).Monic ∧ (F + cs J * lif u).degree = F.degree := by
  have h1 : (cs J * lif u).degree < F.degree := by
    refine lt_of_le_of_lt ?_ h
    unfold cs
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans degree_map_le
  exact ⟨hF.add_of_left h1, degree_add_eq_left_of_degree_lt h1⟩

theorem step (P : (PowerSeries ℂ)[X]) (f g : ℂ[X]) (hP : P.Monic) (hPd : P.natDegree = f.natDegree + g.natDegree)
    (hf : f.Monic) (hg : g.Monic)
    (hc : ∀ j, 0 < j → IsCoprime (f.comp (X + C (e j))) g) (J : ℕ) (hJ : 0 < J) (F G : (PowerSeries ℂ)[X])
    (H : Inv d P f g J F G) :
    ∃ F' G', Inv d P f g (J + 1) F' G' ∧ cs J ∣ F' - F ∧ cs J ∣ G' - G := by
  obtain ⟨R, hR⟩ := H.dv
  have hFn : F.natDegree = f.natDegree := natDegree_eq_of_degree_eq H.df
  have hGn : G.natDegree = g.natDegree := natDegree_eq_of_degree_eq H.dg
  have hR0 : ∀ k, f.natDegree + g.natDegree ≤ k → (red R).coeff k = 0 := by
    intro k hk
    have h1 := congrArg (fun p => p.coeff k) hR
    have hFG : (F * G).Monic := H.mf.mul H.mg
    have hFGn : (F * G).natDegree = f.natDegree + g.natDegree := by
      rw [H.mf.natDegree_mul H.mg, hFn, hGn]
    rw [coeff_sub, mul_coeff_top d F G _ _ hFn.le hGn.le k hk] at h1
    have h2 : P.coeff k = (F * G).coeff k := by
      rcases hk.eq_or_lt with h | h
      · rw [← h]
        have a1 := hP.coeff_natDegree
        have a2 := hFG.coeff_natDegree
        rw [hPd] at a1; rw [hFGn] at a2; rw [a1, a2]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [h2, sub_self] at h1
    unfold cs at h1
    rw [coeff_C_mul] at h1
    have h3 : R.coeff k = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have h4 : (red R).coeff k = PowerSeries.constantCoeff (R.coeff k) := red_coeff _ _
    rw [h4, h3, map_zero]
  obtain ⟨u, v, hu, hv, huv⟩ := solve f g (red R) (e J) hf hg hR0 (hc J hJ)
  obtain ⟨r1, a1, b1⟩ := mul_cs d e hd he J F (lif v)
  obtain ⟨r2, a2, b2⟩ := mul_cs d e hd he J (lif u) (lif v)
  obtain ⟨F1, F2⟩ := lif_deg u J F (by rw [H.df]; exact hu) H.mf
  obtain ⟨G1, G2⟩ := lif_deg v J G (by rw [H.dg]; exact hv) H.mg
  refine ⟨F + cs J * lif u, G + cs J * lif v, ⟨?_, ?_, F1, G1, F2.trans H.df, G2.trans H.dg, ?_⟩,
    ⟨lif u, by ring⟩, ⟨lif v, by ring⟩⟩
  · rw [map_add, map_mul, red_cs J hJ, zero_mul, add_zero, H.rf]
  · rw [map_add, map_mul, red_cs J hJ, zero_mul, add_zero, H.rg]
  · have h1 : P - mul d (F + cs J * lif u) (G + cs J * lif v) =
        cs J * (R - r1 - mul d (lif u) G - cs J * r2) := by
      have hl : ∀ q, mul d (cs J * lif u) q = cs J * mul d (lif u) q := fun q => mul_C_left d _ _ _
      rw [mul_add_left, mul_add_right, mul_add_right, hl, hl, a1, a2]
      calc _ = (P - mul d F G) - cs J * r1 - cs J * mul d (lif u) G - cs J * (cs J * r2) := by ring
        _ = _ := by rw [hR]; ring
    rw [h1, cs_add]
    apply mul_dvd_mul_left
    apply cs_one_dvd
    rw [map_sub, map_sub, map_sub, b1, red_mul d e hd he, map_mul, red_cs J hJ, H.rf, H.rg, red_lif, red_lif,
      ← huv]
    ring

omit d e hd he in
/-- limits of coherent sequences of monic polynomials -/
theorem lim (F : ℕ → (PowerSeries ℂ)[X]) (n : ℕ) (hm : ∀ J, (F J).Monic) (hn : ∀ J, (F J).natDegree = n)
    (hc : ∀ J, cs (J + 1) ∣ F (J + 1) - F J) :
    ∃ L : (PowerSeries ℂ)[X], L.Monic ∧ L.natDegree = n ∧ ∀ J, cs (J + 1) ∣ L - F J := by
  have hst : ∀ i k J, k ≤ J → PowerSeries.coeff k ((F J).coeff i) = PowerSeries.coeff k ((F k).coeff i) := by
    intro i k J hJ
    induction J, hJ using Nat.le_induction with
    | base => rfl
    | succ J hJ ih =>
      have := (cs_dvd _ _).mp (hc J) i k (by omega)
      rw [coeff_sub, map_sub, sub_eq_zero] at this
      rw [this, ih]
  let c : ℕ → PowerSeries ℂ := fun i => PowerSeries.mk fun j => PowerSeries.coeff j ((F j).coeff i)
  let L : (PowerSeries ℂ)[X] := ∑ i ∈ Finset.range (n + 1), monomial i (c i)
  have hL : ∀ i, L.coeff i = c i := by
    intro i
    simp only [L, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) i]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h
      ext j
      simp only [c, PowerSeries.coeff_mk]
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hn]; omega)]
  have hLn : L.coeff n = 1 := by
    rw [hL]
    ext j
    simp only [c, PowerSeries.coeff_mk]
    have := (hm j).coeff_natDegree
    rw [hn] at this
    rw [this]
  have hdeg : L.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hL]
    ext j
    simp only [c, PowerSeries.coeff_mk]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [hn]; omega)]
  have hmon := monic_of_natDegree_le_of_coeff_eq_one n hdeg hLn
  refine ⟨L, hmon, le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hLn]; exact one_ne_zero)), ?_⟩
  intro J
  rw [cs_dvd]
  intro i k hk
  rw [coeff_sub, map_sub, hL, sub_eq_zero, hst i k J (by omega)]
  simp [c]

/-- Hensel's lemma for twisted polynomials -/
theorem hensel (P : (PowerSeries ℂ)[X]) (f g : ℂ[X]) (hP : P.Monic) (hf : f.Monic) (hg : g.Monic)
    (hr : red P = f * g) (hc : ∀ j, 0 < j → IsCoprime (f.comp (X + C (e j))) g) :
    ∃ F G : (PowerSeries ℂ)[X], F.natDegree = f.natDegree ∧ G.natDegree = g.natDegree ∧ P = mul d F G := by
  have hPd : P.natDegree = f.natDegree + g.natDegree := by
    rw [← hf.natDegree_mul hg, ← hr]
    exact (hP.natDegree_map _).symm
  have h0 : Inv d P f g 1 (lif f) (lif g) := by
    refine ⟨red_lif _, red_lif _, hf.map _, hg.map _, hf.degree_map _, hg.degree_map _, ?_⟩
    apply cs_one_dvd
    rw [map_sub, red_mul d e hd he, red_lif, red_lif, hr, sub_self]
  choose! φ ψ h1 h2 h3 using step d e hd he P f g hP hPd hf hg hc
  let s : ℕ → (PowerSeries ℂ)[X] × (PowerSeries ℂ)[X] := fun J => Nat.rec (lif f, lif g)
    (fun J p => (φ (J + 1) p.1 p.2, ψ (J + 1) p.1 p.2)) J
  have hs : ∀ J, Inv d P f g (J + 1) (s J).1 (s J).2 := by
    intro J
    induction J with
    | zero => exact h0
    | succ J ih => exact h1 (J + 1) (Nat.succ_pos J) _ _ ih
  obtain ⟨F, _, Fn, Fc⟩ := lim (fun J => (s J).1) f.natDegree (fun J => (hs J).mf)
    (fun J => natDegree_eq_of_degree_eq (hs J).df) (fun J => h2 (J + 1) (Nat.succ_pos J) _ _ (hs J))
  obtain ⟨G, _, Gn, Gc⟩ := lim (fun J => (s J).2) g.natDegree (fun J => (hs J).mg)
    (fun J => natDegree_eq_of_degree_eq (hs J).dg) (fun J => h3 (J + 1) (Nat.succ_pos J) _ _ (hs J))
  refine ⟨F, G, Fn, Gn, ?_⟩
  rw [← sub_eq_zero]
  have key : ∀ J, cs (J + 1) ∣ P - mul d F G := by
    intro J
    obtain ⟨u, hu⟩ := Fc J
    obtain ⟨v, hv⟩ := Gc J
    obtain ⟨w, hw⟩ := (hs J).dv
    obtain ⟨r, hr, _⟩ := mul_cs d e hd he (J + 1) (s J).1 v
    have e1 : F = (s J).1 + cs (J + 1) * u := by rw [← hu]; ring
    have e2 : G = (s J).2 + cs (J + 1) * v := by rw [← hv]; ring
    refine ⟨w - mul d u G - r, ?_⟩
    have hl : mul d (cs (J + 1) * u) G = cs (J + 1) * mul d u G := mul_C_left d _ _ _
    calc P - mul d F G = P - (mul d (s J).1 G + cs (J + 1) * mul d u G) := by
          rw [← hl, ← mul_add_left, ← e1]
      _ = (P - mul d (s J).1 (s J).2) - cs (J + 1) * mul d u G - cs (J + 1) * r := by
          rw [← hr]
          conv_lhs => rw [show mul d (s J).1 G = mul d (s J).1 ((s J).2 + cs (J + 1) * v) by rw [← e2]]
          rw [mul_add_right]; ring
      _ = _ := by rw [hw]; ring
  ext i k
  exact (cs_dvd _ _).mp (key k) i k (Nat.lt_succ_self k)
end hensel
end TP
namespace TP
open Polynomial OMA.S_mo_230929_c2

section laurent

theorem delta_coeff (m : ℕ+) (f : LaurentSeries ℂ) (k : ℤ) :
    (delta m f).coeff k = ((m : ℕ) : ℂ)⁻¹ * k * f.coeff k := by
  unfold delta
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff]
  simp [mul_assoc]

noncomputable def dl (m : ℕ+) : Der (LaurentSeries ℂ) where
  f := AddMonoidHom.mk' (delta m) (fun f g => by
    ext k; rw [HahnSeries.coeff_add, delta_coeff, delta_coeff, delta_coeff, HahnSeries.coeff_add]; ring)
  leib f g := by
    change delta m (f * g) = f * delta m g + g * delta m f
    have hs : ∀ f : LaurentSeries ℂ, (delta m f).support ⊆ f.support := by
      intro f k hk hf
      apply hk
      rw [delta_coeff, hf, mul_zero]
    ext k
    rw [mul_comm g, HahnSeries.coeff_add, delta_coeff, HahnSeries.coeff_mul,
      HahnSeries.coeff_mul_left' f.isPWO_support (hs f),
      HahnSeries.coeff_mul_right' g.isPWO_support (hs g), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_antidiagonal] at hij
    rw [delta_coeff, delta_coeff, ← hij.2.2]
    push_cast; ring

theorem dl_coe (m : ℕ+) : ⇑(dl m) = delta m := rfl
theorem dl_coeff (m : ℕ+) (f : LaurentSeries ℂ) (k : ℤ) :
    (dl m f).coeff k = ((m : ℕ) : ℂ)⁻¹ * k * f.coeff k := delta_coeff m f k

theorem emb_coeff (m : ℕ+) (f : LaurentSeries ℂ) (k : ℤ) :
    (emb m f).coeff (((m : ℕ) : ℤ) * k) = f.coeff k := by
  exact HahnSeries.embDomain_coeff (f := (⟨⟨fun k : ℤ => ((m : ℕ) : ℤ) * k, _⟩, _⟩ : ℤ ↪o ℤ))

theorem emb_coeff_zero (m : ℕ+) (f : LaurentSeries ℂ) (j : ℤ) (h : ∀ k, j ≠ ((m : ℕ) : ℤ) * k) :
    (emb m f).coeff j = 0 := by
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨k, hk⟩
  exact h k hk.symm

theorem emb_ext (m : ℕ+) (f g : LaurentSeries ℂ) (h : ∀ k, (emb m f).coeff (((m : ℕ) : ℤ) * k) = g.coeff (((m : ℕ) : ℤ) * k))
    (h' : ∀ j, (∀ k, j ≠ ((m : ℕ) : ℤ) * k) → g.coeff j = 0) : emb m f = g := by
  ext j
  by_cases hj : ∃ k, j = ((m : ℕ) : ℤ) * k
  · obtain ⟨k, rfl⟩ := hj; exact h k
  · push Not at hj
    rw [emb_coeff_zero m f j hj, h' j hj]

theorem emb_dl (a m : ℕ+) (f : LaurentSeries ℂ) : emb m (dl a f) = dl (a * m) (emb m f) := by
  apply emb_ext
  · intro k
    have : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
    have : ((a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast a.ne_zero
    rw [emb_coeff, dl_coeff, dl_coeff, emb_coeff]
    push_cast [PNat.mul_coe]
    field_simp
  · intro j hj
    rw [dl_coeff, emb_coeff_zero m f j hj, mul_zero]

theorem emb_emb (a m : ℕ+) (f : LaurentSeries ℂ) : emb m (emb a f) = emb (a * m) f := by
  symm
  apply emb_ext
  · intro k
    rw [emb_coeff, PNat.mul_coe, Nat.cast_mul, mul_comm ((a : ℕ) : ℤ), mul_assoc, emb_coeff, emb_coeff]
  · intro j hj
    by_cases h : ∃ k, j = ((m : ℕ) : ℤ) * k
    · obtain ⟨k, rfl⟩ := h
      rw [emb_coeff]
      apply emb_coeff_zero
      rintro l rfl
      exact hj l (by rw [PNat.mul_coe]; push_cast; ring)
    · push Not at h
      exact emb_coeff_zero _ _ _ h

theorem emb_one (f : LaurentSeries ℂ) : emb 1 f = f := by
  apply emb_ext
  · intro k; rw [emb_coeff]; simp
  · intro j hj; exact absurd (by simp) (hj j)

theorem emb_inj (m : ℕ+) : Function.Injective (emb m) := (emb m).injective

noncomputable def sp (j : ℤ) : LaurentSeries ℂ := HahnSeries.single j 1

theorem sp_add (i j : ℤ) : sp (i + j) = sp i * sp j := by simp [sp]
theorem sp_zero : sp 0 = 1 := rfl
theorem sp_ne (j : ℤ) : sp j ≠ 0 := by simp [sp]
theorem sp_mul_coeff (j : ℤ) (f : LaurentSeries ℂ) (k : ℤ) : (sp j * f).coeff k = f.coeff (k - j) := by
  unfold sp; rw [HahnSeries.coeff_single_mul, one_mul]

theorem dl_sp (m : ℕ+) (j : ℤ) : dl m (sp j) = HahnSeries.C (((m : ℕ) : ℂ)⁻¹ * j) * sp j := by
  ext k
  rw [dl_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  unfold sp
  rw [HahnSeries.coeff_single, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

/-- the derivation rescaled by an element -/
def Der.scale {R : Type*} [CommRing R] (u : R) (d : Der R) : Der R where
  f := (AddMonoidHom.mulLeft u).comp d.f
  leib a b := by
    change u * d (a * b) = a * (u * d b) + b * (u * d a)
    rw [d.leibniz]; ring

theorem Der.scale_apply {R : Type*} [CommRing R] (u : R) (d : Der R) (a : R) :
    Der.scale u d a = u * d a := rfl

/-- inclusion of power series -/
noncomputable def io : PowerSeries ℂ →+* LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ

theorem io_coeff_nat (a : PowerSeries ℂ) (k : ℕ) : (io a).coeff (k : ℤ) = PowerSeries.coeff k a :=
  HahnSeries.ofPowerSeries_apply_coeff _ _

theorem io_coeff_neg (a : PowerSeries ℂ) (k : ℤ) (h : k < 0) : (io a).coeff k = 0 := by
  have := PowerSeries.coeff_coe a k
  rw [if_pos h] at this
  exact this

theorem io_ext (a : PowerSeries ℂ) (f : LaurentSeries ℂ)
    (h : ∀ k : ℕ, f.coeff (k : ℤ) = PowerSeries.coeff k a) (h' : ∀ k < 0, f.coeff k = 0) : io a = f := by
  ext k
  rcases lt_or_ge k 0 with hk | hk
  · rw [io_coeff_neg a k hk, h' k hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact (io_coeff_nat a n).trans (h n).symm

theorem io_X_pow (k : ℕ) : io (PowerSeries.X ^ k) = sp k := by
  apply io_ext
  · intro j
    unfold sp
    rw [HahnSeries.coeff_single, PowerSeries.coeff_X_pow]
    simp only [Nat.cast_inj]
  · intro j hj
    unfold sp
    rw [HahnSeries.coeff_single, if_neg (by omega)]

theorem io_C (c : ℂ) : io (PowerSeries.C c) = HahnSeries.C c := HahnSeries.ofPowerSeries_C _

/-- the derivation on power series -/
noncomputable def dp (m : ℕ+) : Der (PowerSeries ℂ) where
  f := AddMonoidHom.mk' (fun a => PowerSeries.mk fun j => ((m : ℕ) : ℂ)⁻¹ * j * PowerSeries.coeff j a)
    (fun a b => by ext j; simp [mul_add])
  leib a b := by
    ext n
    simp only [AddMonoidHom.mk'_apply, PowerSeries.coeff_mk, map_add]
    rw [mul_comm b, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    rw [← hij]; push_cast; ring

theorem dp_coeff (m : ℕ+) (a : PowerSeries ℂ) (j : ℕ) :
    PowerSeries.coeff j (dp m a) = ((m : ℕ) : ℂ)⁻¹ * j * PowerSeries.coeff j a := by
  change PowerSeries.coeff j (PowerSeries.mk fun j => ((m : ℕ) : ℂ)⁻¹ * j * PowerSeries.coeff j a) = _
  rw [PowerSeries.coeff_mk]

theorem io_dp (m : ℕ+) (a : PowerSeries ℂ) : io (dp m a) = dl m (io a) := by
  apply io_ext
  · intro k; rw [dl_coeff, io_coeff_nat, dp_coeff]; simp
  · intro k hk; rw [dl_coeff, io_coeff_neg a k hk, mul_zero]

/-- the derivation `s ^ k * δ` on power series -/
noncomputable def dk (m : ℕ+) (k : ℕ) : Der (PowerSeries ℂ) := Der.scale (PowerSeries.X ^ k) (dp m)

theorem dk_const (m : ℕ+) (k : ℕ) (a : PowerSeries ℂ) : PowerSeries.constantCoeff (dk m k a) = 0 := by
  unfold dk
  rw [Der.scale_apply, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (dp m a), dp_coeff]
  simp

noncomputable def ek (m : ℕ+) (k : ℕ) (j : ℕ) : ℂ := if k = 0 then ((m : ℕ) : ℂ)⁻¹ * j else 0

theorem dk_X (m : ℕ+) (k j : ℕ) : ∃ b, dk m k ((PowerSeries.X : PowerSeries ℂ) ^ j) =
    (PowerSeries.X : PowerSeries ℂ) ^ j * PowerSeries.C (ek m k j) +
      (PowerSeries.X : PowerSeries ℂ) ^ (j + 1) * b := by
  have h : dp m ((PowerSeries.X : PowerSeries ℂ) ^ j) =
      PowerSeries.X ^ j * PowerSeries.C (((m : ℕ) : ℂ)⁻¹ * j) := by
    ext n
    rw [dp_coeff, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow]
    split_ifs with h
    · rw [h]; ring
    · simp
  unfold dk ek
  rw [Der.scale_apply, h]
  rcases k with _ | k
  · exact ⟨0, by simp⟩
  · exact ⟨PowerSeries.X ^ k * PowerSeries.C (((m : ℕ) : ℂ)⁻¹ * j), by simp; ring⟩

theorem io_dk (m : ℕ+) (k : ℕ) (a : PowerSeries ℂ) :
    io (dk m k a) = Der.scale (sp k) (dl m) (io a) := by
  unfold dk
  rw [Der.scale_apply, Der.scale_apply, map_mul, io_dp, io_X_pow]
end laurent
end TP
namespace TP
open Polynomial OMA.S_mo_230929_c2

section good
variable {R : Type*} [CommRing R]

theorem mul_natDegree_le (d : Der R) (p q : R[X]) :
    (mul d p q).natDegree ≤ p.natDegree + q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [mul_coeff_top d p q _ _ le_rfl le_rfl k hk.le]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le hk)

theorem mul_monic [Nontrivial R] (d : Der R) (p q : R[X]) (hp : p.Monic) (hq : q.Monic) :
    (mul d p q).Monic ∧ (mul d p q).natDegree = p.natDegree + q.natDegree := by
  have h1 := mul_natDegree_le d p q
  have h2 : (mul d p q).coeff (p.natDegree + q.natDegree) = 1 := by
    rw [mul_coeff_top d p q _ _ le_rfl le_rfl _ le_rfl, coeff_mul_degree_add_degree, hp, hq, one_mul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ h1 h2,
    le_antisymm h1 (le_natDegree_of_ne_zero (by rw [h2]; exact one_ne_zero))⟩

/-- products of twisted polynomials of degree at most one -/
def Good (d : Der R) (p : R[X]) : Prop :=
  toTw d p ∈ Submonoid.closure {z : Tw d | ∃ q : R[X], q ≠ 0 ∧ q.natDegree ≤ 1 ∧ z = toTw d q}

theorem Good.lin {d : Der R} {p : R[X]} (h0 : p ≠ 0) (h : p.natDegree ≤ 1) : Good d p :=
  Submonoid.subset_closure ⟨p, h0, h, rfl⟩

theorem Good.mul {d : Der R} {p q : R[X]} (hp : Good d p) (hq : Good d q) : Good d (mul d p q) :=
  Submonoid.mul_mem _ hp hq

theorem Good.hom {R' : Type*} [CommRing R'] {d : Der R} {d' : Der R'} (f : Tw d →+* Tw d')
    (hf : ∀ q : R[X], q ≠ 0 → q.natDegree ≤ 1 →
      ∃ q' : R'[X], q' ≠ 0 ∧ q'.natDegree ≤ 1 ∧ f (toTw d q) = toTw d' q')
    {p : R[X]} {p' : R'[X]} (hp : Good d p) (h : f (toTw d p) = toTw d' p') : Good d' p' := by
  unfold Good at *
  rw [← h]
  have : Submonoid.closure {z : Tw d | ∃ q : R[X], q ≠ 0 ∧ q.natDegree ≤ 1 ∧ z = toTw d q} ≤
      (Submonoid.closure {z : Tw d' | ∃ q : R'[X], q ≠ 0 ∧ q.natDegree ≤ 1 ∧ z = toTw d' q}).comap f := by
    rw [Submonoid.closure_le]
    rintro z ⟨q, h0, h1, hz⟩
    rw [hz]
    obtain ⟨q', h0', h1', h2'⟩ := hf q h0 h1
    exact Submonoid.subset_closure ⟨q', h0', h1', h2'⟩
  exact this hp

/-- substitution of a polynomial of degree at most one does not raise the degree -/
theorem subst_degree {d d' : Der R} (f : Tw d →+* Tw d') (hc : ∀ a, f (cc d a) = cc d' a) (w : R[X])
    (hw : w.natDegree ≤ 1) (hx : f (xx d) = toTw d' w) (p : R[X]) :
    ∃ q : R[X], f (toTw d p) = toTw d' q ∧ q.natDegree ≤ p.natDegree := by
  have hpow : ∀ i : ℕ, ∃ q : R[X], f (xx d) ^ i = toTw d' q ∧ q.natDegree ≤ i := by
    intro i
    induction i with
    | zero => exact ⟨1, by rw [pow_zero]; rfl, by simp⟩
    | succ i ih =>
      obtain ⟨q, h1, h2⟩ := ih
      refine ⟨mul d' w q, by rw [pow_succ', h1, hx, ← toTw_mul], ?_⟩
      have := mul_natDegree_le d' w q
      omega
  have : ∀ n, p.natDegree ≤ n → ∃ q : R[X], f (toTw d p) = toTw d' q ∧ q.natDegree ≤ n := by
    intro n hn
    choose q h1 h2 using hpow
    refine ⟨∑ i ∈ Finset.range (n + 1), C (p.coeff i) * q i, ?_, ?_⟩
    · conv_lhs => rw [p.as_sum_range' (n + 1) (by omega)]
      rw [map_sum, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← C_mul_X_pow_eq_monomial, ← cc_mul, ← xx_pow, map_mul, map_pow, h1, hc, cc_mul]
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      rw [Finset.mem_range] at hi
      exact (natDegree_C_mul_le _ _).trans ((h2 i).trans (by omega))
  exact this _ le_rfl

/-- a product of factors of degree at most one, normalised -/
theorem Good.normal {F : Type*} [Field F] {d : Der F} {p : F[X]} (hp : Good d p) :
    ∃ (a : F) (l : List F), a ≠ 0 ∧
      toTw d p = cc d a * toTw d (prod d (l.map fun b => X - C b)) := by
  unfold Good at hp
  generalize toTw d p = z at hp
  induction hp using Submonoid.closure_induction_left with
  | one => exact ⟨1, [], one_ne_zero, by rw [map_one, one_mul]; rfl⟩
  | mul_left x hx y _ ih =>
    obtain ⟨q, h0, h1, hz⟩ := hx
    obtain ⟨a, l, ha, hy⟩ := ih
    rw [hz, hy]
    set P := toTw d (prod d (l.map fun b => X - C b)) with hP
    have hq : toTw d q = cc d (q.coeff 1) * xx d + cc d (q.coeff 0) := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h1]
      rw [map_add, ← cc_mul]; rfl
    by_cases hq1 : q.coeff 1 = 0
    · refine ⟨q.coeff 0 * a, l, mul_ne_zero ?_ ha, ?_⟩
      · intro h; apply h0
        rw [eq_X_add_C_of_natDegree_le_one h1, hq1, h]; simp
      · rw [hq, hq1, map_zero, zero_mul, zero_add, map_mul, mul_assoc]
    · refine ⟨q.coeff 1 * a, (-((d a) / a + q.coeff 0 / q.coeff 1)) :: l, mul_ne_zero hq1 ha, ?_⟩
      have e1 : toTw d (prod d (((-((d a) / a + q.coeff 0 / q.coeff 1)) :: l).map fun b => X - C b)) =
          (xx d + cc d ((d a) / a + q.coeff 0 / q.coeff 1)) * P := by
        rw [List.map_cons, C_neg, sub_neg_eq_add]
        change toTw d (OMA.S_mo_230929_c2.mul d _ _) = _
        rw [toTw_mul, map_add]; rfl
      rw [e1, hq, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [add_mul, mul_assoc, xx_cc, mul_add, mul_add, map_mul, ← mul_assoc, add_assoc]
      congr 1
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
      congr 1
      field_simp

theorem prod_monic [Nontrivial R] (d : Der R) (l : List R) :
    (prod d (l.map fun b => X - C b)).Monic ∧
      (prod d (l.map fun b => X - C b)).natDegree = l.length := by
  induction l with
  | nil => exact ⟨monic_one, natDegree_one⟩
  | cons b l ih =>
    have h := mul_monic d (X - C b) _ (monic_X_sub_C b) ih.1
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [ih.2, natDegree_X_sub_C] at h2
    rw [List.length_cons, add_comm]
    exact h2

theorem Good.monic {F : Type*} [Field F] {d : Der F} {p : F[X]} (hp : Good d p) (hm : p.Monic) :
    ∃ l : List F, l.length = p.natDegree ∧ p = prod d (l.map fun b => X - C b) := by
  obtain ⟨a, l, ha, h⟩ := hp.normal
  rw [cc_mul] at h
  have h := (toTw d).injective h
  obtain ⟨h1, h2⟩ := prod_monic d l
  have h3 : a = 1 := by
    have := congrArg leadingCoeff h
    rw [hm.leadingCoeff, leadingCoeff_mul, leadingCoeff_C, h1.leadingCoeff, mul_one] at this
    exact this.symm
  subst h3
  rw [C_1, one_mul] at h
  exact ⟨l, by rw [h, h2], h⟩
end good

section trans
/-- eventually good, after a ramification -/
def Ev (m : ℕ+) (p : (LaurentSeries ℂ)[X]) : Prop := ∃ a : ℕ+, Good (dl (m * a)) (p.map (emb a))

theorem emb_hom (m a : ℕ+) : ∃ f : Tw (dl m) →+* Tw (dl (m * a)),
    ∀ p, f (toTw (dl m) p) = toTw (dl (m * a)) (p.map (emb a)) :=
  map_hom (dl m) (dl (m * a)) (emb a) (emb_dl m a)

theorem map_emb_mul (m a : ℕ+) (p q : (LaurentSeries ℂ)[X]) :
    (mul (dl m) p q).map (emb a) = mul (dl (m * a)) (p.map (emb a)) (q.map (emb a)) := by
  obtain ⟨f, hf⟩ := emb_hom m a
  apply (toTw (dl (m * a))).injective
  rw [← hf, toTw_mul, map_mul, hf, hf, ← toTw_mul]

theorem map_emb_emb (a b : ℕ+) (p : (LaurentSeries ℂ)[X]) :
    (p.map (emb a)).map (emb b) = p.map (emb (a * b)) := by
  ext1 j; rw [coeff_map, coeff_map, coeff_map]; exact emb_emb a b _

theorem Good.emb {m : ℕ+} {p : (LaurentSeries ℂ)[X]} (h : Good (dl m) p) (a : ℕ+) :
    Good (dl (m * a)) (p.map (emb a)) := by
  obtain ⟨f, hf⟩ := emb_hom m a
  refine h.hom f ?_ (hf p)
  intro q h0 h1
  exact ⟨q.map (OMA.S_mo_230929_c2.emb a), (Polynomial.map_ne_zero_iff (emb_inj a)).mpr h0,
    natDegree_map_le.trans h1, hf q⟩

theorem Ev.ofGood {m : ℕ+} {p : (LaurentSeries ℂ)[X]} (h : Good (dl m) p) : Ev m p := ⟨1, h.emb 1⟩

theorem Ev.ram {m : ℕ+} {p : (LaurentSeries ℂ)[X]} (a : ℕ+) (h : Ev (m * a) (p.map (emb a))) : Ev m p := by
  obtain ⟨b, hb⟩ := h
  refine ⟨a * b, ?_⟩
  rwa [map_emb_emb, mul_assoc] at hb

theorem Ev.mul {m : ℕ+} {p q : (LaurentSeries ℂ)[X]} (hp : Ev m p) (hq : Ev m q) :
    Ev m (mul (dl m) p q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨a * b, ?_⟩
  rw [map_emb_mul]
  apply Good.mul
  · have := ha.emb b
    rwa [map_emb_emb, mul_assoc] at this
  · have := hb.emb a
    rwa [map_emb_emb, mul_assoc, mul_comm b a] at this

/-- the substitution `x ↦ x + w` -/
theorem shift_exists {R : Type*} [CommRing R] (d : Der R) (w : R) : ∃ f : Tw d →+* Tw d,
    (∀ a, f (cc d a) = cc d a) ∧ f (xx d) = toTw d (X + C w) := by
  obtain ⟨f, h1, h2, _⟩ := ev_exists d (cc d) (toTw d (X + C w)) (fun a => by
    rw [map_add]
    change (xx d + cc d w) * _ = _ * (xx d + cc d w) + _
    rw [add_mul, xx_cc, mul_add, ← map_mul, ← map_mul, mul_comm a w]; abel)
  exact ⟨f, h1, h2⟩

theorem Ev.shift {m : ℕ+} {p q : (LaurentSeries ℂ)[X]} (w : LaurentSeries ℂ)
    (f : Tw (dl m) →+* Tw (dl m)) (h1 : ∀ a, f (cc _ a) = cc _ a) (h2 : f (xx _) = toTw _ (X + C w))
    (h : f (toTw _ p) = toTw _ q) (hq : Ev m q) : Ev m p := by
  obtain ⟨a, ha⟩ := hq
  refine ⟨a, ?_⟩
  obtain ⟨g, g1, g2⟩ := shift_exists (dl (m * a)) (-(emb a w))
  obtain ⟨φ, hφ⟩ := emb_hom m a
  have hcomp : g.comp (φ.comp f) = φ := by
    apply hom_ext
    · intro b
      rw [RingHom.comp_apply, RingHom.comp_apply, h1]
      have : φ (cc _ b) = cc _ (OMA.S_mo_230929_c2.emb a b) := by
        change φ (toTw _ (C b)) = _
        rw [hφ, map_C]; rfl
      rw [this, g1]
    · have hx : φ (xx _) = xx _ := by
        change φ (toTw _ X) = _
        rw [hφ, map_X]; rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, h2, hφ, hx, Polynomial.map_add, map_X, map_C, map_add]
      change g (xx _ + cc _ _) = _
      rw [map_add, g1, g2, map_add, C_neg, map_neg]
      change xx _ + -cc _ _ + cc _ _ = _
      abel
  refine ha.hom g ?_ ?_
  · intro q0 h0 hd
    obtain ⟨q', e1, e2⟩ := subst_degree g g1 _ (natDegree_X_add_C _).le g2 q0
    refine ⟨q', ?_, e2.trans hd, e1⟩
    rintro rfl
    obtain ⟨g', g1', g2'⟩ := shift_exists (dl (m * a)) (emb a w)
    have hc : g'.comp g = RingHom.id _ := by
      apply hom_ext
      · intro b; rw [RingHom.comp_apply, g1, g1']; rfl
      · rw [RingHom.comp_apply, g2, map_add, C_neg, map_neg, map_add, map_neg]
        change g' (xx _) + -g' (cc _ _) = xx _
        rw [g1', g2', map_add]
        change xx _ + cc _ _ + -cc _ _ = _
        abel
    apply h0
    have := congrArg (fun f => f (toTw _ q0)) hc
    simp only [RingHom.comp_apply, e1, map_zero, RingHom.id_apply] at this
    exact (toTw _).injective (this.symm.trans (map_zero _).symm)
  · rw [← hφ, ← hφ, ← h]
    exact congrArg (fun f => f (toTw _ p)) hcomp
end trans
end TP
namespace TP
open Polynomial OMA.S_mo_230929_c2

noncomputable def dL (m : ℕ+) (k : ℕ) : Der (LaurentSeries ℂ) := Der.scale (sp k) (dl m)

theorem D_io (m : ℕ+) (k : ℕ) (q : (PowerSeries ℂ)[X]) :
    D (dL m k) (q.map io) = (D (dk m k) q).map io := by
  ext1 j
  rw [D_coeff, coeff_map, coeff_map, D_coeff, map_add, io_dk]
  congr 1
  rw [← coeff_map, Polynomial.map_mul, map_X]

theorem pow_form (m : ℕ+) (k i : ℕ) : ∃ Q : (PowerSeries ℂ)[X], (∀ j, i < j → Q.coeff j = 0) ∧
    Q.coeff i = 1 ∧ red Q = X ^ i ∧
    (cc (dL m k) (sp (-k)) * xx (dL m k)) ^ i =
      cc (dL m k) (sp (-(k * i))) * toTw (dL m k) (Q.map io) := by
  induction i with
  | zero =>
    refine ⟨1, fun j hj => ?_, by simp, by simp, ?_⟩
    · rw [coeff_one, if_neg (by omega)]
    · rw [pow_zero, Polynomial.map_one, toTw_one, mul_one]
      simp [sp_zero]
  | succ i ih =>
    obtain ⟨Q, h1, h2, h3, h4⟩ := ih
    set γ : ℂ := ((m : ℕ) : ℂ)⁻¹ * ((-(k * i) : ℤ) : ℂ) with hγ
    have hγ' : γ = ((m : ℕ) : ℂ)⁻¹ * ((-(k * i) : ℤ) : ℂ) := hγ
    have hXs : ∀ j, (X * Q).coeff (j + 1) = Q.coeff j := fun j => coeff_X_mul _ _
    refine ⟨D (dk m k) Q + C (PowerSeries.X ^ k * PowerSeries.C γ) * Q, ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      rw [coeff_add, D_coeff, coeff_C_mul, hXs, h1 j (by omega), h1 (j + 1) (by omega), map_zero, mul_zero]
      simp
    · rw [coeff_add, D_coeff, coeff_C_mul, hXs, h1 (i + 1) (by omega), h2, map_zero, mul_zero]
      simp
    · rw [map_add, red_D _ (dk_const m k), map_mul, h3, pow_succ']
      have : red (C (PowerSeries.X ^ k * PowerSeries.C γ)) = 0 := by
        rcases k with _ | k
        · simp [red, hγ]
        · simp [red]
      rw [this, zero_mul, add_zero]
    · have e1 : dL m k (sp (-(k * i))) = sp (-(k * i)) * io (PowerSeries.X ^ k * PowerSeries.C γ) := by
        unfold dL
        rw [Der.scale_apply, dl_sp, ← hγ', map_mul io, io_X_pow, io_C]; ring
      have e2 : sp (-(k * (i + 1 : ℕ))) = sp (-k) * sp (-(k * i)) := by
        rw [← sp_add]; congr 1; push_cast; ring
      rw [pow_succ', h4, e2, map_mul, mul_assoc, mul_assoc, ← mul_assoc (xx _), xx_cc, e1, map_mul, add_mul,
        mul_assoc, mul_assoc, ← mul_add, xx_mul, D_io, cc_mul, ← map_add]
      congr 4
      rw [Polynomial.map_add, Polynomial.map_mul, map_C]

theorem coef_form (a : LaurentSeries ℂ) (N : ℕ) (h : ∀ j : ℤ, j < -N → a.coeff j = 0) :
    ∃ α : PowerSeries ℂ, io α = sp N * a ∧ PowerSeries.constantCoeff α = a.coeff (-N) := by
  refine ⟨PowerSeries.mk fun j => a.coeff (j - N), ?_, ?_⟩
  · apply io_ext
    · intro k; rw [sp_mul_coeff, PowerSeries.coeff_mk]
    · intro k hk; rw [sp_mul_coeff, h _ (by omega)]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

theorem newton (m : ℕ+) (k n : ℕ) (p : (LaurentSeries ℂ)[X]) (hm : p.Monic) (hn : p.natDegree = n)
    (hA : ∀ i ≤ n, ∀ j : ℤ, j < -((k * (n - i) : ℕ) : ℤ) → (p.coeff i).coeff j = 0)
    (f : Tw (dl m) →+* Tw (dL m k)) (f1 : ∀ a, f (cc _ a) = cc _ a)
    (f2 : f (xx _) = cc _ (sp (-k)) * xx _) :
    ∃ P : (PowerSeries ℂ)[X], P.Monic ∧ P.natDegree = n ∧
      (∀ i ≤ n, (red P).coeff i = (p.coeff i).coeff (-((k * (n - i) : ℕ) : ℤ))) ∧
      cc _ (sp (k * n)) * f (toTw _ p) = toTw (dL m k) (P.map io) := by
  choose Q q1 q2 q3 q4 using pow_form m k
  have hα : ∀ i, ∃ α : PowerSeries ℂ, i ≤ n → io α = sp ((k * (n - i) : ℕ) : ℤ) * p.coeff i ∧
      PowerSeries.constantCoeff α = (p.coeff i).coeff (-((k * (n - i) : ℕ) : ℤ)) := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨α, h⟩ := coef_form (p.coeff i) (k * (n - i)) (hA i hi)
      exact ⟨α, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose α hα using hα
  have hpn : p.coeff n = 1 := by rw [← hn]; exact hm
  have αn : α n = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    change io _ = io _
    rw [(hα n le_rfl).1, hpn, Nat.sub_self, mul_zero, Nat.cast_zero, sp_zero, map_one, mul_one]
  let P : (PowerSeries ℂ)[X] := ∑ i ∈ Finset.range (n + 1), C (α i) * Q i
  have hdeg : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [Finset.mem_range] at hi
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj; exact q1 i j (by omega)
  have hlead : P.coeff n = 1 := by
    simp only [P, finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_range_succ, q2, αn, mul_one, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [q1 i n hi, mul_zero]
  refine ⟨P, monic_of_natDegree_le_of_coeff_eq_one n hdeg hlead,
    le_antisymm hdeg (le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero)), ?_, ?_⟩
  · intro i hi
    have : red P = ∑ i ∈ Finset.range (n + 1), C (PowerSeries.constantCoeff (α i)) * X ^ i := by
      simp only [P, map_sum, map_mul, q3]
      apply Finset.sum_congr rfl
      intro i _
      simp [red]
    rw [this]
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq (Finset.range (n + 1)) i, if_pos (Finset.mem_range.mpr (by omega)), (hα i hi).2]
  · conv_lhs => rw [p.as_sum_range' (n + 1) (by omega)]
    rw [map_sum, map_sum, Finset.mul_sum]
    simp only [P]
    rw [Polynomial.map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i ≤ n := by rw [Finset.mem_range] at hi; omega
    rw [← C_mul_X_pow_eq_monomial, ← cc_mul, ← xx_pow, map_mul, map_pow, f1, f2, q4,
      Polynomial.map_mul, map_C, ← cc_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, (hα i hi).1]
    congr 2
    have : sp ((k * (n - i) : ℕ) : ℤ) = sp (k * n) * sp (-(k * i)) := by
      rw [← sp_add]; congr 1; push_cast [Nat.cast_sub hi]; ring
    rw [this]; ring

/-- the factorisation of the reduced polynomial, regular case -/
theorem split_reg (c : ℝ) (hc : 0 < c) (P : ℂ[X]) (hP : P.Monic) (h2 : 2 ≤ P.natDegree) :
    ∃ f g : ℂ[X], f.Monic ∧ g.Monic ∧ f.natDegree < P.natDegree ∧ g.natDegree < P.natDegree ∧ P = f * g ∧
      ∀ j : ℕ, 0 < j → IsCoprime (f.comp (X + C ((c : ℂ) * j))) g := by
  have hne : P.roots.toFinset.Nonempty := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by
      rw [degree_eq_natDegree hP.ne_zero]; exact_mod_cast (by omega : P.natDegree ≠ 0))
    exact ⟨z, by rw [Multiset.mem_toFinset, mem_roots hP.ne_zero]; exact hz⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image _ (fun z : ℂ => z.re) hne
  rw [Multiset.mem_toFinset, mem_roots hP.ne_zero] at hz
  obtain ⟨f, hf⟩ := dvd_iff_isRoot.mpr hz
  have hfm : f.Monic := (monic_X_sub_C z).of_mul_monic_left (by rw [← hf]; exact hP)
  have hd : P.natDegree = 1 + f.natDegree := by
    rw [hf, (monic_X_sub_C z).natDegree_mul hfm, natDegree_X_sub_C]
  refine ⟨f, X - C z, hfm, monic_X_sub_C z, by omega, by rw [natDegree_X_sub_C]; omega,
    by rw [hf]; ring, ?_⟩
  intro j hj
  apply IsCoprime.symm
  rw [(irreducible_X_sub_C z).coprime_iff_not_dvd, dvd_iff_isRoot]
  intro h
  have h1 : f.eval (z + (c : ℂ) * j) = 0 := by simpa [IsRoot, eval_comp] using h
  have h3 := hmax (z + (c : ℂ) * j) (by
    rw [Multiset.mem_toFinset, mem_roots hP.ne_zero, IsRoot, hf, eval_mul, h1, mul_zero])
  have h4 : (z + (c : ℂ) * j).re = z.re + c * j := by simp
  rw [h4] at h3
  have : 0 < c * j := by positivity
  linarith

/-- the factorisation of the reduced polynomial, irregular case -/
theorem split_irr (P : ℂ[X]) (hP : P.Monic) (n : ℕ) (hn : P.natDegree = n) (h2 : 2 ≤ n)
    (h1 : P.coeff (n - 1) = 0) (i : ℕ) (hi : i < n) (h3 : P.coeff i ≠ 0) :
    ∃ f g : ℂ[X], f.Monic ∧ g.Monic ∧ f.natDegree < n ∧ g.natDegree < n ∧ P = f * g ∧ IsCoprime f g := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hP.ne_zero]; exact_mod_cast (by omega : P.natDegree ≠ 0))
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP.ne_zero z
  have he : 0 < P.rootMultiplicity z := (rootMultiplicity_pos hP.ne_zero).mpr hz
  generalize P.rootMultiplicity z = e at *
  have hpm : ((X - C z) ^ e).Monic := (monic_X_sub_C z).pow e
  have hqm : q.Monic := hpm.of_mul_monic_left (by rw [← hq]; exact hP)
  have hd : n = e + q.natDegree := by
    rw [← hn, hq, hpm.natDegree_mul hqm, (monic_X_sub_C z).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hq0 : q.natDegree ≠ 0 := by
    intro h0
    have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hqm h0
    rw [hq1, mul_one] at hq
    have hen : e = n := by omega
    subst hen
    have h4 : P.coeff (e - 1) = -(e * z) := by
      have h5 := (monic_X_sub_C z).nextCoeff_pow e
      rw [← hq, nextCoeff_X_sub_C, nextCoeff_of_natDegree_pos (by omega), hn] at h5
      rw [h5]; simp
    rw [h1] at h4
    have hz0 : z = 0 := by
      have : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
      have h6 : (e : ℂ) * z = 0 := by linear_combination h4
      exact (mul_eq_zero.mp h6).resolve_left this
    apply h3
    rw [hq, hz0, C_0, sub_zero, coeff_X_pow, if_neg (by omega)]
  refine ⟨(X - C z) ^ e, q, hpm, hqm, ?_, by omega, hq, ?_⟩
  · rw [(monic_X_sub_C z).natDegree_pow, natDegree_X_sub_C]; omega
  · apply IsCoprime.pow_left
    rwa [(irreducible_X_sub_C z).coprime_iff_not_dvd]

theorem factor_step (m : ℕ+) (k n : ℕ) (hn2 : 2 ≤ n) (p : (LaurentSeries ℂ)[X]) (hm : p.Monic)
    (hn : p.natDegree = n)
    (hA : ∀ i ≤ n, ∀ j : ℤ, j < -((k * (n - i) : ℕ) : ℤ) → (p.coeff i).coeff j = 0)
    (h1 : p.coeff (n - 1) = 0)
    (hB : k = 0 ∨ ∃ i < n, (p.coeff i).coeff (-((k * (n - i) : ℕ) : ℤ)) ≠ 0) :
    ∃ (c : LaurentSeries ℂ) (q1 q2 : (LaurentSeries ℂ)[X]), c ≠ 0 ∧ q1.natDegree < n ∧ q2.natDegree < n ∧
      p = mul (dl m) (C c) (mul (dl m) q1 q2) := by
  obtain ⟨Φ, a1, a2, _⟩ := ev_exists (dl m) (cc (dL m k)) (cc _ (sp (-k)) * xx _) (fun a => by
    rw [mul_assoc, xx_cc, mul_add, ← mul_assoc, ← map_mul, mul_comm (sp _) a, map_mul, mul_assoc]
    congr 1
    rw [← map_mul]; congr 1
    unfold dL
    rw [Der.scale_apply, ← mul_assoc, ← sp_add, neg_add_cancel, sp_zero, one_mul])
  obtain ⟨Ψ, b1, b2, _⟩ := ev_exists (dL m k) (cc (dl m)) (cc _ (sp k) * xx _) (fun a => by
    rw [mul_assoc, xx_cc, mul_add, ← mul_assoc, ← map_mul, mul_comm (sp _) a, map_mul, mul_assoc]
    congr 1
    rw [← map_mul]; rfl)
  have hid : Ψ.comp Φ = RingHom.id _ := by
    apply hom_ext
    · intro a; rw [RingHom.comp_apply, a1, b1]; rfl
    · rw [RingHom.comp_apply, a2, map_mul, b1, b2, ← mul_assoc, ← map_mul, ← sp_add, neg_add_cancel, sp_zero,
        map_one, one_mul]; rfl
  obtain ⟨P, Pm, Pn, Pr, Pe⟩ := newton m k n p hm hn hA Φ a1 a2
  have rm : (red P).Monic := Pm.map _
  have rn : (red P).natDegree = n := (Pm.natDegree_map _).trans Pn
  have : ∃ f g : ℂ[X], f.Monic ∧ g.Monic ∧ f.natDegree < n ∧ g.natDegree < n ∧ red P = f * g ∧
      ∀ j : ℕ, 0 < j → IsCoprime (f.comp (X + C (ek m k j))) g := by
    by_cases hk : k = 0
    · obtain ⟨f, g, f1, f2, f3, f4, f5, f6⟩ := split_reg (((m : ℕ) : ℝ)⁻¹)
        (inv_pos.mpr (by exact_mod_cast m.pos)) (red P) rm (by omega)
      refine ⟨f, g, f1, f2, by omega, by omega, f5, fun j hj => ?_⟩
      have := f6 j hj
      unfold ek
      rw [if_pos hk]
      push_cast at this
      exact this
    · obtain ⟨i, hi, hi'⟩ := hB.resolve_left hk
      obtain ⟨f, g, f1, f2, f3, f4, f5, f6⟩ := split_irr (red P) rm n rn hn2
        (by rw [Pr _ (by omega), h1]; rfl) i hi (by rw [Pr i hi.le]; exact hi')
      refine ⟨f, g, f1, f2, f3, f4, f5, fun j _ => ?_⟩
      unfold ek
      rw [if_neg hk]
      simpa using f6
  obtain ⟨f, g, f1, f2, f3, f4, f5, f6⟩ := this
  obtain ⟨F, G, F1, G1, hFG⟩ := hensel (dk m k) (ek m k) (dk_const m k) (dk_X m k) P f g Pm f1 f2 f5 f6
  obtain ⟨I, hI⟩ := map_hom (dk m k) (dL m k) io (fun a => io_dk m k a)
  have hw : (C (sp k) * X : (LaurentSeries ℂ)[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have b3 : Ψ (xx _) = toTw _ (C (sp k) * X) := by rw [b2, ← cc_mul]; rfl
  obtain ⟨q1, u1, v1⟩ := subst_degree Ψ b1 _ hw b3 (F.map io)
  obtain ⟨q2, u2, v2⟩ := subst_degree Ψ b1 _ hw b3 (G.map io)
  refine ⟨sp (-(k * n)), q1, q2, sp_ne _, ?_, ?_, ?_⟩
  · have := v1.trans natDegree_map_le; omega
  · have := v2.trans natDegree_map_le; omega
  · apply (toTw (dl m)).injective
    rw [toTw_mul, toTw_mul, ← u1, ← u2, ← map_mul, ← hI, ← hI, ← map_mul, ← toTw_mul, ← hFG, hI, ← Pe,
      map_mul, b1]
    change _ = cc _ _ * _
    rw [← mul_assoc, ← map_mul, ← sp_add, neg_add_cancel, sp_zero, map_one, one_mul]
    exact (congrArg (fun f => f (toTw _ p)) hid).symm

/-- the shift kills the next coefficient -/
theorem shift_coeff {R : Type*} [CommRing R] (d : Der R) (w : R) (f : Tw d →+* Tw d)
    (f1 : ∀ a, f (cc d a) = cc d a) (f2 : f (xx d) = toTw d (X + C w)) (p : R[X]) (hm : p.Monic) (n : ℕ)
    (hn : p.natDegree = n + 1) :
    ∃ q : R[X], f (toTw d p) = toTw d q ∧ q.natDegree ≤ n + 1 ∧ q.coeff (n + 1) = 1 ∧
      q.coeff n = p.coeff n + (n + 1) * w := by
  have hpow : ∀ i : ℕ, ∃ q : R[X], toTw d (X + C w) ^ i = toTw d q ∧ (∀ j, i < j → q.coeff j = 0) ∧
      q.coeff i = 1 ∧ ∀ l, i = l + 1 → q.coeff l = i * w := by
    intro i
    induction i with
    | zero =>
      refine ⟨1, rfl, fun j hj => by rw [coeff_one, if_neg (by omega)], by simp, fun l hl => by omega⟩
    | succ i ih =>
      obtain ⟨q, h1, h2, h3, h4⟩ := ih
      refine ⟨D d q + C w * q, ?_, ?_, ?_, ?_⟩
      · rw [pow_succ', h1, map_add]
        change (xx d + cc d w) * _ = _
        rw [add_mul, xx_mul, cc_mul, ← map_add]
      · intro j hj
        obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
        rw [coeff_add, D_coeff, coeff_C_mul, coeff_X_mul, h2 j (by omega), h2 (j + 1) (by omega), map_zero]
        simp
      · rw [coeff_add, D_coeff, coeff_C_mul, coeff_X_mul, h2 (i + 1) (by omega), h3, map_zero]
        simp
      · intro l hl
        obtain rfl : l = i := by omega
        rw [coeff_add, D_coeff, coeff_C_mul, h3, Der.one, add_zero, mul_one]
        rcases l with _ | l
        · simp
        · rw [coeff_X_mul, h4 l rfl]; push_cast; ring
  choose Q q1 q2 q3 q4 using hpow
  have hpn : p.coeff (n + 1) = 1 := by rw [← hn]; exact hm
  refine ⟨∑ i ∈ Finset.range (n + 2), C (p.coeff i) * Q i, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [p.as_sum_range' (n + 2) (by omega)]
    rw [map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← C_mul_X_pow_eq_monomial, ← cc_mul, ← xx_pow, map_mul, map_pow, f1, f2, q1, cc_mul]
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [Finset.mem_range] at hi
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj; exact q2 i j (by omega)
  · simp only [finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_range_succ, q3, hpn, mul_one, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [Finset.mem_range] at hi
    rw [q2 i _ hi, mul_zero]
  · simp only [finsetSum_coeff, coeff_C_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, q3, q4 (n + 1) n rfl, hpn, Finset.sum_eq_zero]
    · push_cast; ring
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [q2 i _ hi, mul_zero]

/-- choice of the slope: after a ramification the Newton polygon has an integral slope -/
theorem slope (n : ℕ) (p : (LaurentSeries ℂ)[X]) (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ (a : ℕ+) (k : ℕ),
      (∀ i ≤ n, ∀ j : ℤ, j < -((k * (n - i) : ℕ) : ℤ) → ((p.map (emb a)).coeff i).coeff j = 0) ∧
      (k = 0 ∨ ∃ i < n, ((p.map (emb a)).coeff i).coeff (-((k * (n - i) : ℕ) : ℤ)) ≠ 0) := by
  have hpn : p.coeff n = 1 := by rw [← hn]; exact hm
  have top : ∀ (a : ℕ+) (j : ℤ), j < 0 → ((p.map (emb a)).coeff n).coeff j = 0 := by
    intro a j hj
    rw [coeff_map, hpn, map_one, HahnSeries.coeff_one, if_neg (by omega)]
  by_cases h : ∀ i < n, 0 ≤ (p.coeff i).order
  · refine ⟨1, 0, ?_, Or.inl rfl⟩
    intro i hi j hj
    simp only [zero_mul, Nat.cast_zero, neg_zero] at hj
    rcases hi.eq_or_lt with rfl | hi
    · exact top 1 j hj
    · rw [coeff_map]
      have := emb_one (p.coeff i)
      rw [this]
      exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hj (h i hi))
  · push Not at h
    obtain ⟨i1, hi1, hneg⟩ := h
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range n)
      (fun i => (-(p.coeff i).order : ℚ) / ((n : ℚ) - i)) ⟨i1, Finset.mem_range.mpr hi1⟩
    rw [Finset.mem_range] at hi0
    have pos : ∀ i < n, (0 : ℚ) < (n : ℚ) - i := fun i hi => by
      have : (i : ℚ) < n := by exact_mod_cast hi
      linarith
    have hneg0 : (p.coeff i0).order < 0 := by
      have h1 := hmax i1 (Finset.mem_range.mpr hi1)
      have h2 : (0 : ℚ) < (-(p.coeff i1).order : ℚ) / ((n : ℚ) - i1) := by
        apply div_pos _ (pos i1 hi1)
        have : ((p.coeff i1).order : ℚ) < 0 := by exact_mod_cast hneg
        linarith
      have h3 := lt_of_lt_of_le h2 h1
      have h4 := (div_pos_iff_of_pos_right (pos i0 hi0)).mp h3
      have : ((p.coeff i0).order : ℚ) < 0 := by linarith
      exact_mod_cast this
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(p.coeff i0).order by omega)
    let a : ℕ+ := ⟨n - i0, by omega⟩
    have ha : ((a : ℕ) : ℤ) = n - i0 := by
      change ((n - i0 : ℕ) : ℤ) = _
      omega
    refine ⟨a, k, ?_, Or.inr ⟨i0, hi0, ?_⟩⟩
    · intro i hi j hj
      rcases hi.eq_or_lt with rfl | hi
      · apply top; simpa using hj
      · rw [coeff_map]
        by_cases hd : ∃ l, j = ((a : ℕ) : ℤ) * l
        · obtain ⟨l, rfl⟩ := hd
          rw [emb_coeff]
          apply HahnSeries.coeff_eq_zero_of_lt_order
          have h1 := hmax i (Finset.mem_range.mpr hi)
          rw [div_le_div_iff₀ (pos i hi) (pos i0 hi0)] at h1
          have h2 : -(p.coeff i).order * ((n : ℤ) - i0) ≤ -(p.coeff i0).order * ((n : ℤ) - i) := by
            exact_mod_cast h1
          rw [hk] at h2
          rw [ha] at hj
          push_cast [Nat.cast_sub hi.le] at hj h2
          have h3 : (0 : ℤ) < (n : ℤ) - i0 := by omega
          by_contra hcon
          push Not at hcon
          nlinarith
        · push Not at hd
          exact emb_coeff_zero a _ j hd
    · rw [coeff_map]
      have : -((k * (n - i0) : ℕ) : ℤ) = ((a : ℕ) : ℤ) * (p.coeff i0).order := by
        rw [ha]
        push_cast [Nat.cast_sub hi0.le]
        have : (k : ℤ) = -(p.coeff i0).order := hk.symm
        rw [this]; ring
      rw [this, emb_coeff]
      rw [Ne, HahnSeries.coeff_order_eq_zero]
      intro h0
      rw [h0, HahnSeries.order_zero] at hneg0
      exact lt_irrefl _ hneg0

theorem all_ev (n : ℕ) : ∀ (m : ℕ+) (p : (LaurentSeries ℂ)[X]), p ≠ 0 → p.natDegree = n → Ev m p := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  -- the monic case with vanishing next coefficient
  have main1 : 2 ≤ n → ∀ (m : ℕ+) (p : (LaurentSeries ℂ)[X]), p.Monic → p.natDegree = n →
      p.coeff (n - 1) = 0 → Ev m p := by
    intro h2 m p hm hn h1
    obtain ⟨a, k, hA, hB⟩ := slope n p hm hn
    apply Ev.ram a
    obtain ⟨c, q1, q2, hc, d1, d2, he⟩ := factor_step (m * a) k n h2 (p.map (emb a)) (hm.map _)
      ((hm.natDegree_map _).trans hn) hA (by rw [coeff_map, h1, map_zero]) hB
    have hne : p.map (emb a) ≠ 0 := (hm.map _).ne_zero
    have hq1 : q1 ≠ 0 := by
      rintro rfl; apply hne; rw [he, zero_mul', mul_zero']
    have hq2 : q2 ≠ 0 := by
      rintro rfl; apply hne; rw [he, mul_zero', mul_zero']
    rw [he]
    exact (Ev.ofGood (Good.lin (C_ne_zero.mpr hc) (by simp))).mul
      ((ih _ d1 _ q1 hq1 rfl).mul (ih _ d2 _ q2 hq2 rfl))
  intro m p h0 hn
  by_cases h2 : n ≤ 1
  · exact Ev.ofGood (Good.lin h0 (by omega))
  · have h2 : 2 ≤ n := by omega
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    -- divide by the leading coefficient
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h0
    set p1 := C p.leadingCoeff⁻¹ * p with hp1
    have p1m : p1.Monic := by
      rw [Monic, hp1, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    have p1n : p1.natDegree = l + 1 := by
      rw [hp1, natDegree_C_mul (inv_ne_zero hlc), hn]
    have hp : p = mul (dl m) (C p.leadingCoeff) p1 := by
      rw [C_mul'', hp1, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc, C_1, one_mul]
    rw [hp]
    apply (Ev.ofGood (Good.lin (C_ne_zero.mpr hlc) (by simp))).mul
    have hl : ((l : LaurentSeries ℂ) + 1) ≠ 0 := by
      have h : ((l + 1 : ℕ) : LaurentSeries ℂ) ≠ 0 := by
        rw [← map_natCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ)]
        exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l))
      push_cast at h; exact h
    obtain ⟨f, f1, f2⟩ := shift_exists (dl m) (-(p1.coeff l) / (l + 1))
    obtain ⟨q, e1, e2, e3, e4⟩ := shift_coeff (dl m) _ f f1 f2 p1 p1m l p1n
    apply Ev.shift _ f f1 f2 e1
    apply main1 h2 m q (monic_of_natDegree_le_of_coeff_eq_one _ e2 e3)
      (le_antisymm e2 (le_natDegree_of_ne_zero (by rw [e3]; exact one_ne_zero)))
    rw [Nat.add_sub_cancel, e4]
    field_simp; ring
end TP

theorem OMA.solution : type_of% @OMA.S_mo_230929_c2.main := by
  refine ⟨fun m => ⟨TP.mul_assoc' (TP.dl m), TP.mul_add_left (TP.dl m), TP.mul_add_right (TP.dl m),
    fun p => ⟨TP.one_mul' (TP.dl m) p, TP.mul_one' (TP.dl m) p⟩, fun a => ?_, fun a i => ?_, fun p q => ?_⟩, ?_⟩
  · exact (TP.toTw (TP.dl m)).injective (TP.xx_cc (TP.dl m) a)
  · have h : OMA.S_mo_230929_c2.prod (TP.dl m) (List.replicate i Polynomial.X) = Polynomial.X ^ i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [List.replicate_succ]
        change OMA.S_mo_230929_c2.mul (TP.dl m) _ (OMA.S_mo_230929_c2.prod (TP.dl m) _) = _
        rw [ih, TP.X_mul', TP.D_X_pow]
    change OMA.S_mo_230929_c2.mul (TP.dl m) _ (OMA.S_mo_230929_c2.prod (TP.dl m) _) = _
    rw [h, TP.C_mul'']
  · have := TP.map_emb_mul 1 m p q
    rwa [one_mul] at this
  · intro n p hm hn
    obtain ⟨m, hg⟩ := TP.all_ev n 1 p hm.ne_zero hn
    rw [one_mul] at hg
    obtain ⟨l, h1, h2⟩ := hg.monic (hm.map _)
    rw [hm.natDegree_map, hn] at h1
    subst h1
    refine ⟨m, fun i => l.get i, h2.trans ?_⟩
    congr 1
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]; rfl
