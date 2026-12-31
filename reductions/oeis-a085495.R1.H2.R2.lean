import OMAReductions.R_oeis_a085495_R1
import Mathlib

/-!
# The determinant-one order problem in all even ranks

The three inputs are the low-rank irreducible comparison (H1), the
cyclotomic degree bound for a normal abelian subgroup of a rationally
primitive group (H2), and Collins's general Jordan index theorem (H3).

In the finite classification tables of GAP 4.16.1, section 50.7,
every irreducible maximal finite rational group of determinant one
in even rank below 32 has order at most a quarter of the largest
irreducible order in that rank. This comparison covers H1.

For H2, rational isotypic summands for the abelian subgroup are permuted
by the entire group. Primitivity forces just one isotypic summand, so a
single simple constituent is faithful. It is the quotient of the rational
group algebra by a maximal ideal, hence a number field containing a
primitive root of unity of order equal to the subgroup order.

For H3 use M. J. Collins, On Jordan's theorem for complex linear groups,
J. Group Theory 10 (2007), 411-423, after extending scalars to C.
No primitivity over C is assumed.

The formal deduction below includes the totient estimate and both
factorial comparisons. In the reducible case we enlarge both factors.
The auxiliary theorem maximal_gap gives a factor of four for maximal
finite groups before the last order comparison.
-/

-- Credit: @TopoCatBundle
-- Source: https://oeis.org/A085495 (Jianing Song's conjecture).
-- Credit: @kumagi for the invariant complement, block transport, wreath product
-- and induction in small dimensions. Here we extend the induction to all ranks.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401467 (ee4cf61035251548e1f03034622df5d14a02a6c3)
-- Credit: @Hilbert-1205 for the signed permutation subgroup.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a085495.R3.lean#L10-L58

namespace OMA.R_oeis_a085495_R1_H2_R2
open Matrix OMA.S_oeis_a085495
open OMA.R_oeis_a085495_R1

/-- Finite classification input, ranks at most 31.
Compare with the largest irreducible order in the same dimension. -/
def H1 : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Even (Module.finrank ℚ V) → 2 ≤ Module.finrank ℚ V → Module.finrank ℚ V ≤ 31 →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
    (∀ g ∈ G, LinearEquiv.det g = 1) →
    (∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) →
    (∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K

/-- Cyclotomic estimate for abelian normal subgroups in the rationally
primitive case. No determinant assumption or maximality is needed. -/
def H2 : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    32 ≤ Module.finrank ℚ V →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
    (∀ U : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ U, g x ∈ U) → U = ⊥ ∨ U = ⊤) →
    (¬ ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
      ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
        ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))) →
    ∀ A : Subgroup G, A.Normal → (∀ x y : A, x * y = y * x) →
    (Nat.card A).totient ≤ Module.finrank ℚ V

/-- The even-rank part of Collins's Jordan bound after extending scalars. -/
def H3 : Prop :=
  ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    ∀ n : ℕ, Module.finrank ℚ V = n → Even n → 32 ≤ n →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G →
    ∃ A : Subgroup G, A.Normal ∧ (∀ x y : A, x * y = y * x) ∧
      A.index ≤ if n ≤ 70 then 60 ^ (n / 2) * (n / 2).factorial else (n+1).factorial

/-- A prime at least five, or a repeated prime, can be removed from
a minimal counterexample. Thus its prime divisors are distinct and at most three. -/
lemma phi_bound (m : ℕ) (hm : 0 < m) : 2 * m ^ 2 ≤ 9 * (Nat.totient m) ^ 3 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases small : m ≤ 6
    · interval_cases m <;> decide
    by_contra bad
    have restrict (p t : ℕ) (hp : p.Prime) (e : m = p * t) :
        (p = 2 ∨ p = 3) ∧ ¬ p ∣ t := by
      have ht : 0 < t := Nat.pos_of_mul_pos_left (e ▸ hm : 0 < p * t)
      have hlt : t < m := by nlinarith [hp.one_lt]
      have fail (b : ℕ) (hb : (p*t).totient = b * t.totient) (h : p^2 ≤ b^3) :
          False := by
        apply bad
        rw [e, hb, mul_pow, mul_pow]
        calc
          _ = p^2 * (2 * t^2) := by ring
          _ ≤ b^3 * (9 * t.totient^3) := Nat.mul_le_mul h (ih t hlt ht)
          _ = _ := by ring
      have nd : ¬ p ∣ t := fun h =>
        fail p (Nat.totient_mul_of_prime_of_dvd hp h)
          (Nat.pow_le_pow_right hp.pos (by decide))
      refine ⟨?_, nd⟩
      by_contra h
      have h4 : 4 ≤ p := by have := hp.two_le; omega
      apply fail (p-1) (Nat.totient_mul_of_prime_of_not_dvd hp nd)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h4
      rw [show 4 + k - 1 = 3 + k by omega]
      nlinarith [Nat.zero_le (k^3)]
    obtain ⟨p, hp, t, e⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    obtain ⟨ps, nd⟩ := restrict p t hp e
    obtain ⟨q, hq, u, f⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
      intro h; rw [h, mul_one] at e; omega)
    have e' : m = q * (p * u) := by rw [e, f]; ring
    obtain ⟨qs, nd'⟩ := restrict q _ hq e'
    have ne : p ≠ q := by
      rintro rfl; exact nd ⟨u, f⟩
    obtain ⟨r, hr, v, g⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by
      intro h; rw [h, mul_one] at f; rw [f] at e; rcases ps with h|h <;> rw [h] at e <;> omega)
    have rs := (restrict r (p*q*v) hr (by rw [e, f, g]; ring)).1
    rcases (show r = p ∨ r = q by omega) with h|h
    · exact nd ⟨q*v, by rw [f, g, h]; ring⟩
    · exact nd' ⟨p*v, by rw [g, h]; ring⟩

lemma rising (k : ℕ) (hk : 16 ≤ k) :
    3 * (2*k)^2 * (60^k * k.factorial) ≤ 2 * 2^(2*k) * (2*k).factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h : 3 * (2*(k+1))^2 * (60 * (k+1)) ≤ 3 * (2*k)^2 * (4 * (2*k+1) * (2*k+2)) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      linarith only [Nat.zero_le j, Nat.zero_le (j^2), Nat.zero_le (j^3), Nat.zero_le (j^4)]
    calc
      _ = (3 * (2*(k+1))^2 * (60 * (k+1))) * (60^k * k.factorial) := by
        rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
      _ = (4 * (2*k+1) * (2*k+2)) * (3 * (2*k)^2 * (60^k * k.factorial)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ih
      _ = _ := by
        rw [show 2*(k+1) = 2*k+1+1 by ring, pow_succ, pow_succ,
          Nat.factorial_succ, Nat.factorial_succ]
        ring

lemma exponential (n : ℕ) (hn : 32 ≤ n) : 3 * n^2 * (n+1) ≤ 2 * 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2, ← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    ring_nf
    linarith only [Nat.zero_le j, Nat.zero_le (j^2), Nat.zero_le (j^3), Nat.zero_le (j^4)]

lemma order_bound (d m j : ℕ) (hd : 32 ≤ d) (ev : Even d)
    (hm : 2 * m^2 ≤ 9 * d^3)
    (hj : j ≤ if d ≤ 70 then 60 ^ (d/2) * (d/2).factorial else (d+1).factorial) :
    4 * (j * m) ≤ 2^d * d.factorial := by
  have small : 8*m ≤ 3*d^2 := by
    have a := Nat.mul_le_mul_right (d^3) hd
    by_contra! ht
    have hsq := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    nlinarith
  suffices 8*m*j ≤ 2 * 2^d * d.factorial by linarith
  refine (Nat.mul_le_mul_right j small).trans ((Nat.mul_le_mul_left _ hj).trans ?_)
  split
  · obtain ⟨k,hk⟩ := ev
    rw [show d = 2*k by omega, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
    exact rising k (by omega)
  · rw [Nat.factorial_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (exponential d hd)

lemma signed (n : ℕ) : ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧
    Nat.card K = 2 ^ n * n.factorial := by
  let M (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun i j => if p i = j then (if b i then -1 else 1) else 0
  have mul (b c : Fin n → Bool) (p q : Equiv.Perm (Fin n)) :
      M b p * M c q = M (fun i => xor (b i) (c (p i))) (p.trans q) := by
    ext i j
    simp only [Matrix.mul_apply, M, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Equiv.trans_apply]
    by_cases hb : b i = true <;> by_cases hc : c (p i) = true <;>
      by_cases e : q (p i) = j <;> simp [hb,hc,e]
  have one : M (fun _ => false) (Equiv.refl _) = 1 := by
    ext i j
    simp [M, Matrix.one_apply]
  let U (b : Fin n → Bool) (p : Equiv.Perm (Fin n)) : GL (Fin n) ℚ :=
    ⟨M b p, M (b ∘ p.symm) p.symm, by
      rw [mul]
      simpa [Function.comp_def] using one, by
      rw [mul]
      simpa [Function.comp_def] using one⟩
  let f : (Fin n → Bool) × Equiv.Perm (Fin n) → GL (Fin n) ℚ := fun x => U x.1 x.2
  let K : Subgroup (GL (Fin n) ℚ) := {
    carrier := Set.range f
    one_mem' := ⟨⟨fun _ => false, Equiv.refl _⟩, Units.ext one⟩
    mul_mem' := by
      rintro _ _ ⟨⟨b,p⟩, rfl⟩ ⟨⟨c,q⟩,rfl⟩
      exact ⟨⟨_,_⟩, Units.ext (mul b c p q).symm⟩
    inv_mem' := by
      rintro _ ⟨⟨b,p⟩, rfl⟩
      exact ⟨⟨b ∘ p.symm,p.symm⟩, Units.ext rfl⟩ }
  have inj : Function.Injective f := by
    rintro ⟨b,p⟩ ⟨c,q⟩ eq
    have e (i : Fin n) : M b p i (p i) = M c q i (p i) :=
      congrArg (fun u : GL (Fin n) ℚ => u.val i (p i)) eq
    have pq : q = p := by
      apply Equiv.ext
      intro i
      by_contra h
      have hi := e i
      cases hb : b i <;> simp [M,h,hb] at hi
    subst q
    have bc : b = c := by
      funext i
      have hi := e i
      cases hb : b i <;> cases hc : c i <;> first | rfl | norm_num [M,hb,hc] at hi
    rw [bc]
  refine ⟨K, show Finite (Set.range f) from Set.finite_range f, ?_⟩
  change Nat.card (Set.range f) = _
  rw [Nat.card_range_of_injective inj, Nat.card_prod, Nat.card_fun, Nat.card_perm]
  simp

-- Credit: @nixhound for the plane argument and @notswizz for the order comparison.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2607008ea4c5c0fc1a0a86f1c1205dac8ed08fe2/reductions/oeis-a085495.R2.lean#L24-L235 (via LTS Wiki)
variable {n : ℕ}
lemma compare_orders (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K) :
    2 * maxSL n = maxGL n := by
  set A := {k | ∃ H : Subgroup (GL (Fin n) ℚ), Finite H ∧ Nat.card H = k} with hAdef
  set B := {k | ∃ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H ∧ Nat.card H = k}
    with hBdef
  have hBA : ∀ k ∈ B, ∃ a ∈ A, 2*k ≤ a := by
    rintro _ ⟨H,hH,rfl⟩
    obtain ⟨K,hK,le⟩ := cover H hH
    exact ⟨_,⟨K,hK,rfl⟩,le⟩
  have hAB : ∀ k ∈ A, ∃ j ∈ B, k ≤ 2 * j := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨K, hK, hle⟩ := halve H
    exact ⟨_, ⟨K, hK, rfl⟩, hle⟩
  have hA1 : A.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  have hB1 : B.Nonempty := ⟨1, ⊥, inferInstance, Subgroup.card_bot⟩
  show 2 * sSup B = sSup A
  by_cases hBb : BddAbove B
  · obtain ⟨b, hb⟩ := hBb
    have hAb : BddAbove A := by
      refine ⟨2 * b, fun k hk => ?_⟩
      obtain ⟨j, hj, hkj⟩ := hAB k hk
      exact hkj.trans (Nat.mul_le_mul_left 2 (hb hj))
    have hBb' : BddAbove B := ⟨b, hb⟩
    apply le_antisymm
    · obtain ⟨a,ha,le⟩ := hBA _ (Nat.sSup_mem hB1 hBb')
      exact le.trans (le_csSup hAb ha)
    · obtain ⟨j, hj, hkj⟩ := hAB _ (Nat.sSup_mem hA1 hAb)
      exact hkj.trans (Nat.mul_le_mul_left 2 (le_csSup hBb' hj))
  · have hAb : ¬ BddAbove A := by
      rintro ⟨a, ha⟩
      apply hBb
      refine ⟨a,fun k hk => ?_⟩
      obtain ⟨j,hj,le⟩ := hBA k hk
      exact (show k ≤ 2*k by omega).trans (le.trans (ha hj))
    rw [csSup_of_not_bddAbove hBb, csSup_of_not_bddAbove hAb, csSup_empty]
    simp

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1882e16f728928488d86eba273eea07fcd1267ea/reductions/oeis-a085495.R1.H1.R2.lean#L9-L20
private theorem proper_double {G : Type*} [Group G] {H K : Subgroup G}
    [Finite K] (h : H < K) : 2 * Nat.card H ≤ Nat.card K := by
  have lt : Nat.card H < Nat.card K := by
    change Nat.card ↥(H : Set G) < Nat.card ↥(K : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h) (Set.toFinite _)
  obtain ⟨j, hj⟩ := Subgroup.card_dvd_of_le h.le
  have two : 2 ≤ j := by
    by_contra! lesser
    interval_cases j <;> simp_all
  rw [hj, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ two


variable {V W U : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U]

theorem invariant_complement (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (P : Submodule ℚ V)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) :
    ∃ Q : Submodule ℚ V, IsCompl P Q ∧ ∀ g ∈ G, ∀ x ∈ Q, g x ∈ Q := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨W,hW⟩ := P.exists_isCompl
  let p := P.projection W hW
  let f (g : G) : V →ₗ[ℚ] V := g.val.symm.toLinearMap.comp (p.comp g.val.toLinearMap)
  have hf (g : G) (x : V) : f g x = g.val.symm (p (g.val x)) := rfl
  have land (g : G) (x : V) : f g x ∈ P := by
    exact hP (g.val⁻¹) (G.inv_mem g.property) _ ((P.projectionOnto W hW) (g.val x)).property
  let A : V →ₗ[ℚ] V := (Fintype.card G : ℚ)⁻¹ • (∑ g : G, f g)
  have ha (x : V) : A x = (Fintype.card G : ℚ)⁻¹ • ∑ g : G, f g x := by
    simp [A,LinearMap.sum_apply]
  have ran (x) : A x ∈ P := by rw [ha];exact P.smul_mem _ (P.sum_mem fun i _ => land i x)
  let B : V →ₗ[ℚ] P := A.codRestrict P ran
  have fixed (x : P) : B x = x := by
    have h (g : G) : f g x = x := by
      rw [hf]
      have hx := hP g.val g.property x x.property
      have he : p (g.val x) = g.val x := Submodule.projection_apply_left hW ⟨_,hx⟩
      rw [he,LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change A x = x.val
    rw [ha]
    simp only [h,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ]
    exact inv_smul_smul₀ (by positivity) _
  refine ⟨B.ker,LinearMap.isCompl_of_proj fixed,?_⟩
  intro g hg x hx
  let t : G := ⟨g,hg⟩
  have sum : (∑ u : G, f u (g x)) = ∑ v : G, g (f v x) := by
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro u
    change f u (g x) = g (f (u*t) x)
    rw [hf,hf]
    change _ = g (g.symm (u.val.symm (p (u.val (g x)))))
    rw [LinearEquiv.apply_symm_apply]
  have eq : A (g x) = g (A x) := by rw [ha,ha,sum,map_smul,map_sum]
  have hz : A x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx : B x = 0)
  exact LinearMap.mem_ker.mpr (Subtype.ext (show A (g x) = 0 by rw [eq,hz,map_zero]))

theorem restrict_group (G : Subgroup (V ≃ₗ[ℚ] V)) (P : Submodule ℚ V)
    (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P) :
    ∃ f : G →* (P ≃ₗ[ℚ] P), ∀ g : G, ∀ x : P, (f g x : V) = g.val x := by
  have hs (g : G) : P.map g.val.toLinearMap = P := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hP _ g.property _ hx
    · intro hy
      exact ⟨g.val.symm y,hP _ (G.inv_mem g.property) _ hy,g.val.apply_symm_apply y⟩
  refine ⟨{ toFun := fun g => g.val.ofSubmodules P P (hs g)
            map_one' := ?_
            map_mul' := ?_ },fun _ _ => rfl⟩
  · ext x; rfl
  · intro g h;ext x;rfl


theorem blocks (e : (U × W) ≃ₗ[ℚ] V)
    (A : Subgroup (U ≃ₗ[ℚ] U)) (B : Subgroup (W ≃ₗ[ℚ] W)) [Finite A] [Finite B] :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ Nat.card K = Nat.card A * Nat.card B ∧
      ∀ a ∈ A, ∀ b ∈ B, e.symm.trans ((a.prodCongr b).trans e) ∈ K := by
  let f : A × B →* (V ≃ₗ[ℚ] V) :=
    { toFun := fun p => e.symm.trans ((p.1.val.prodCongr p.2.val).trans e)
      map_one' := by
        ext x
        exact e.apply_symm_apply x
      map_mul' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        ext x
        simp only [LinearEquiv.mul_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
        rfl }
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have he' (x : U) (y : W) : (a.val x,b.val y) = (c.val x,d.val y) := by
      apply e.injective
      have h := DFunLike.congr_fun he (e (x,y))
      simpa only [f,MonoidHom.coe_mk,OneHom.coe_mk,LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply] using h
    exact Prod.ext (Subtype.ext (LinearEquiv.ext fun x => congrArg Prod.fst (he' x 0)))
      (Subtype.ext (LinearEquiv.ext fun y => congrArg Prod.snd (he' 0 y)))
  refine ⟨f.range,(Set.finite_range f).to_subtype,?_,fun a ha b hb => ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩⟩
  exact (Nat.card_range_of_injective inj).trans (Nat.card_prod A B)

theorem block_det [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (e : (U × W) ≃ₗ[ℚ] V) (a : U ≃ₗ[ℚ] U) :
    LinearEquiv.det (e.symm.trans ((a.prodCongr (1 : W ≃ₗ[ℚ] W)).trans e)) =
      LinearEquiv.det a := by
  refine (LinearEquiv.det_conj (a.prodCongr (1 : W ≃ₗ[ℚ] W)) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det (a.toLinearMap.prodMap (1 : Module.End ℚ W)) = _
  rw [LinearMap.det_prodMap,map_one,mul_one]

theorem block_det_right [FiniteDimensional ℚ U] [FiniteDimensional ℚ W]
    (e : (U × W) ≃ₗ[ℚ] V) (a : W ≃ₗ[ℚ] W) :
    LinearEquiv.det (e.symm.trans (((1 : U ≃ₗ[ℚ] U).prodCongr a).trans e)) =
      LinearEquiv.det a := by
  refine (LinearEquiv.det_conj ((1 : U ≃ₗ[ℚ] U).prodCongr a) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det ((1 : Module.End ℚ U).prodMap a.toLinearMap) = _
  rw [LinearMap.det_prodMap,map_one,one_mul]

theorem split_case [FiniteDimensional ℚ V] (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (P : Submodule ℚ V) (hP : ∀ g ∈ G, ∀ x ∈ P, g x ∈ P)
    (replaceG : ∀ A : Subgroup (P ≃ₗ[ℚ] P), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (P ≃ₗ[ℚ] P), Finite C ∧ 2*Nat.card A ≤ Nat.card C)
    (replaceQ : ∀ Q : Submodule ℚ V, IsCompl P Q →
      ∀ A : Subgroup (Q ≃ₗ[ℚ] Q), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (Q ≃ₗ[ℚ] Q), Finite C ∧ 2*Nat.card A ≤ Nat.card C) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4*Nat.card G ≤ Nat.card K := by
  obtain ⟨Q,hq,hQ⟩ := invariant_complement G P hP
  obtain ⟨f,hf⟩ := restrict_group G P hP
  obtain ⟨g,hg⟩ := restrict_group G Q hQ
  let e := P.prodEquivOfIsCompl Q hq
  have fa : Finite f.range := (Set.finite_range f).to_subtype
  have fb : Finite g.range := (Set.finite_range g).to_subtype
  obtain ⟨K,fK,card,mem⟩ := blocks e f.range g.range
  have sub : G ≤ K := by
    intro x hx
    let t : G := ⟨x,hx⟩
    have eq : e.symm.trans (((f t).prodCongr (g t)).trans e) = x := by
      ext y
      obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective y
      simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.prodCongr_apply]
      change (f t u : V) + (g t v : V) = x (u.val+v.val)
      rw [hf,hg,map_add]
    exact eq ▸ mem _ ⟨t,rfl⟩ _ ⟨t,rfl⟩
  have eq := hmax K fK sub
  have detA (a) (ha : a ∈ f.range) : LinearEquiv.det a = 1 := by
    rw [← block_det e a]
    apply det
    rw [eq]
    exact mem _ ha _ g.range.one_mem
  obtain ⟨C,hC,le⟩ := replaceG f.range fa detA
  have detB (b) (hb : b ∈ g.range) : LinearEquiv.det b = 1 := by
    rw [← block_det_right e b]
    apply det
    rw [eq]
    exact mem _ f.range.one_mem _ hb
  obtain ⟨B,hB,leB⟩ := replaceQ Q hq g.range fb detB
  obtain ⟨D,hD,eqD,_⟩ := blocks e C B
  refine ⟨D,hD,?_⟩
  rw [eq,card,eqD]
  exact (by linarith [Nat.mul_le_mul le leB])


theorem wreath {t : ℕ} [Nontrivial U] (e : V ≃ₗ[ℚ] (Fin t → U))
    (A : Subgroup (U ≃ₗ[ℚ] U)) [Finite A] :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ Nat.card K = t.factorial * Nat.card A ^ t ∧
      ∀ g : V ≃ₗ[ℚ] V, (∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A,
        ∀ x : V, e (g x) i = a (e x (σ i))) → g ∈ K := by
  classical
  let F (p : Equiv.Perm (Fin t) × (Fin t → A)) : V ≃ₗ[ℚ] V :=
    ((e.trans (LinearEquiv.piCongrLeft' ℚ (fun _ => U) p.1.symm)).trans
      (LinearEquiv.piCongrRight (fun i => (p.2 i).val))).trans e.symm
  have act (p) (x) (i) : e (F p x) i = (p.2 i).val (e x (p.1 i)) := by
    simp [F,LinearEquiv.piCongrLeft'_apply]
  have uniq {g h : V ≃ₗ[ℚ] V} (hh : ∀ x i, e (g x) i = e (h x) i) : g = h :=
    LinearEquiv.ext fun x => e.injective (funext (hh x))
  have inj : Function.Injective F := by
    intro p q eq
    have he (y : Fin t → U) (i) : (p.2 i).val (y (p.1 i)) = (q.2 i).val (y (q.1 i)) := by
      have h := congrArg (fun g : V ≃ₗ[ℚ] V => e (g (e.symm y)) i) eq
      simpa only [act,e.apply_symm_apply] using h
    apply Prod.ext
    · apply Equiv.Perm.ext
      intro i
      by_contra ne
      obtain ⟨u,hu⟩ := exists_ne (0:U)
      have h := he (Pi.single (p.1 i) u) i
      rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm ne),map_zero] at h
      exact hu ((p.2 i).val.injective (by rw [h,map_zero]))
    · funext i
      exact Subtype.ext (LinearEquiv.ext fun u => he (fun _ => u) i)
  let K : Subgroup (V ≃ₗ[ℚ] V) :=
    { carrier := Set.range F
      one_mem' := by
        refine ⟨(1,fun _ => 1),uniq ?_⟩
        intro x i
        rw [act];rfl
      mul_mem' := by
        rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
        refine ⟨(q.1*p.1,fun i => p.2 i * q.2 (p.1 i)),uniq ?_⟩
        intro x i
        rw [act,LinearEquiv.mul_apply,act,act];rfl
      inv_mem' := by
        rintro _ ⟨p,rfl⟩
        refine ⟨(p.1.symm,fun i => (p.2 (p.1.symm i))⁻¹),?_⟩
        apply eq_inv_of_mul_eq_one_left
        apply uniq
        intro x i
        rw [LinearEquiv.mul_apply,act]
        change (p.2 (p.1.symm i)).val.symm (e (F p x) (p.1.symm i)) = e x i
        rw [act,LinearEquiv.symm_apply_apply,Equiv.apply_symm_apply] }
  refine ⟨K,(Set.finite_range F).to_subtype,?_,?_⟩
  · change Nat.card (Set.range F) = _
    rw [Nat.card_range_of_injective inj,Nat.card_prod,Nat.card_fun,Nat.card_perm,Nat.card_fin]
  · rintro g ⟨σ,hσ⟩
    choose a ha he using hσ
    refine ⟨(σ,fun i => ⟨a i,ha i⟩),uniq ?_⟩
    intro x i
    rw [act,he]

theorem normalized {t : ℕ} (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G]
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i)))
    (tr : ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i)) :
    ∃ (d : V ≃ₗ[ℚ] (Fin t → U)) (A : Subgroup (U ≃ₗ[ℚ] U)), Finite A ∧
      ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a ∈ A, ∀ x : V, d (g x) i = a (d x (σ i)) := by
  classical
  let A : Subgroup (U ≃ₗ[ℚ] U) :=
    { carrier := {a | ∃ g ∈ G, ∀ x : V, e (g x) j = a (e x j)}
      one_mem' := ⟨1,G.one_mem,fun _ => rfl⟩
      mul_mem' := by
        rintro a b ⟨g,hg,h⟩ ⟨k,hk,h'⟩
        exact ⟨g*k,G.mul_mem hg hk,fun x => by rw [LinearEquiv.mul_apply,h,h',LinearEquiv.mul_apply]⟩
      inv_mem' := by
        rintro a ⟨g,hg,h⟩
        refine ⟨g⁻¹,G.inv_mem hg,fun x => ?_⟩
        change e (g.symm x) j = a.symm (e x j)
        rw [LinearEquiv.eq_symm_apply,← h,LinearEquiv.apply_symm_apply] }
  have fa : Finite A := by
    have ex (a : A) : ∃ g : G, ∀ x, e (g.val x) j = a.val (e x j) := by
      obtain ⟨g,hg,h⟩ := a.property
      exact ⟨⟨g,hg⟩,h⟩
    choose g hg using ex
    apply Finite.of_injective g
    intro a b he
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have h := hg a (e.symm fun _ => x)
    rw [he,hg b,e.apply_symm_apply] at h
    exact h.symm
  choose r hr b hb using tr
  let d := e.trans (LinearEquiv.piCongrRight b)
  have hd (x) (i) : d x i = e (r i x) j := (hb i x).symm
  refine ⟨d,A,fa,?_⟩
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  refine ⟨σ,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hσ i
  let c := (b (σ i)).symm.trans (a.trans (b i))
  have hc (x : V) : d (g x) i = c (d x (σ i)) := by
    change b i (e (g x) i) = b i (a ((b (σ i)).symm (b (σ i) (e x (σ i)))))
    rw [ha,LinearEquiv.symm_apply_apply]
  refine ⟨c,?_,hc⟩
  refine ⟨r i * (g * (r (σ i))⁻¹),G.mul_mem (hr i) (G.mul_mem hg (G.inv_mem (hr _))),?_⟩
  intro x
  have h := hc ((r (σ i)).symm x)
  rw [hd,hd,LinearEquiv.apply_symm_apply] at h
  exact h


theorem transitive_blocks [Nontrivial U] {t : ℕ}
    (G : Subgroup (V ≃ₗ[ℚ] V))
    (ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i))) :
    ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i) := by
  let P : Submodule ℚ V :=
    { carrier := {x | ∀ g ∈ G, e (g x) j = 0}
      zero_mem' := fun g _ => by simp
      add_mem' := by
        intro x y hx hy g hg
        rw [map_add,map_add,Pi.add_apply,hx g hg,hy g hg,add_zero]
      smul_mem' := by
        intro c x hx g hg
        rw [map_smul,map_smul,Pi.smul_apply,hx g hg,smul_zero] }
  obtain ⟨u,hu⟩ := exists_ne (0:U)
  have bot : P = ⊥ := by
    rcases ir P (fun g hg x hx k hk => hx (k*g) (G.mul_mem hk hg)) with h|h
    · exact h
    have hmem : e.symm (fun _ => u) ∈ P := h.symm ▸ Submodule.mem_top
    have he : e (e.symm (fun _ => u)) j = 0 := hmem 1 G.one_mem
    rw [e.apply_symm_apply] at he
    exact (hu he).elim
  intro i
  let x := e.symm (Pi.single i u)
  have hx : e x = Pi.single i u := e.apply_symm_apply _
  have hne : x ∉ P := by
    rw [bot,Submodule.mem_bot]
    intro hz
    exact hu (by simpa [hz] using (congrFun hx i).symm)
  by_contra h
  apply hne
  intro g hg
  obtain ⟨σ,hσ⟩ := move g hg
  obtain ⟨a,ha⟩ := hσ j
  have neq : σ j ≠ i := fun he => h ⟨g,hg,a,by rw [← he];exact ha⟩
  rw [ha,hx,Pi.single_eq_of_ne neq,map_zero]


theorem imprimitive [FiniteDimensional ℚ V] [FiniteDimensional ℚ U]
    {t : ℕ} (ht : 2 ≤ t) (hu : 1 ≤ Module.finrank ℚ U)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K)
    (e : V ≃ₗ[ℚ] (Fin t → U)) (j : Fin t)
    (move : ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t), ∀ i, ∃ a : U ≃ₗ[ℚ] U,
      ∀ x : V, e (g x) i = a (e x (σ i)))
    (tr : ∀ i, ∃ g ∈ G, ∃ a : U ≃ₗ[ℚ] U, ∀ x : V, e (g x) j = a (e x i))
    (replaceG : ∀ A : Subgroup (U ≃ₗ[ℚ] U), Finite A → (∀ a ∈ A, LinearEquiv.det a = 1) →
      ∃ C : Subgroup (U ≃ₗ[ℚ] U), Finite C ∧ 2*Nat.card A ≤ Nat.card C) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4*Nat.card G ≤ Nat.card K := by
  classical
  have inst : Nontrivial U := Module.finrank_pos_iff.mp hu
  obtain ⟨d,A,hA,hc⟩ := normalized G e j move tr
  obtain ⟨K,hK,card,mem⟩ := wreath d A
  have eq : G = K := hmax K hK (fun g hg => mem g (hc g hg))
  have da (a) (ha : a ∈ A) : LinearEquiv.det a = 1 := by
    let f := fun i : Fin t => if i = j then a else (1 : U ≃ₗ[ℚ] U)
    let R : (Fin t → U) ≃ₗ[ℚ] (Fin t → U) := LinearEquiv.piCongrRight f
    let g := (d.trans R).trans d.symm
    have hg : g ∈ G := by
      rw [eq]
      apply mem
      refine ⟨1,fun i => ⟨f i,?_,?_⟩⟩
      · unfold f;split
        · exact ha
        · exact A.one_mem
      · intro x
        change d (d.symm (R (d x))) i = f i (d x i)
        rw [LinearEquiv.apply_symm_apply];rfl
    have hd : LinearEquiv.det R = 1 := (LinearEquiv.det_conj R d.symm).symm.trans (det g hg)
    have hdet : LinearMap.det R.toLinearMap = 1 := (LinearEquiv.coe_det R).symm.trans
      (congrArg Units.val hd)
    have hp : ∏ i, LinearMap.det (f i).toLinearMap = 1 :=
      (LinearMap.det_pi (fun i => (f i).toLinearMap)).symm.trans hdet
    have hv (i : Fin t) : LinearMap.det (f i).toLinearMap =
        if i = j then LinearMap.det a.toLinearMap else 1 := by
      unfold f;split
      · rfl
      · exact map_one (LinearMap.det : Module.End ℚ U →* ℚ)
    simp only [hv,Finset.prod_ite_eq',Finset.mem_univ,if_true] at hp
    exact Units.ext ((LinearEquiv.coe_det a).trans hp)
  obtain ⟨C,hC,le⟩ := replaceG A hA da
  obtain ⟨D,hD,eqD,_⟩ := wreath d C
  refine ⟨D,hD,?_⟩
  rw [eq,card,eqD,mul_left_comm]
  apply Nat.mul_le_mul_left
  have hp : 2^2 ≤ 2^t := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t by omega))
  exact (Nat.mul_le_mul_right _ hp).trans (by rw [← mul_pow];exact Nat.pow_le_pow_left le _)


theorem coordinates [FiniteDimensional ℚ V] (hn : Module.finrank ℚ V = n) :
    ∃ E : GL (Fin n) ℚ ≃* (V ≃ₗ[ℚ] V), ∀ g, LinearEquiv.det (E g) = GeneralLinearGroup.det g := by
  let e := LinearEquiv.ofFinrankEq (R:=ℚ) (Fin n → ℚ) V (by simp [hn])
  let E₀ := (GeneralLinearGroup.toLin (R:=ℚ) (n:=Fin n)).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ _)
  let E : ( (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ) ) ≃* (V ≃ₗ[ℚ] V) :=
    { toFun := fun a => (e.symm.trans a).trans e
      invFun := fun a => (e.trans a).trans e.symm
      left_inv := by intro a;ext x;simp
      right_inv := by intro a;ext x;simp
      map_mul' := by intro a b;ext x;simp [LinearEquiv.mul_apply] }
  refine ⟨E₀.trans E,fun g => ?_⟩
  refine (LinearEquiv.det_conj (E₀ g) e).trans ?_
  rw [← Units.val_inj,LinearEquiv.coe_det]
  exact LinearMap.det_toLin' g.val

theorem from_matrix [FiniteDimensional ℚ V] (hn : Module.finrank ℚ V = n)
    (cover : ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
      ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2*Nat.card H ≤ Nat.card K)
    (G : Subgroup (V ≃ₗ[ℚ] V)) [Finite G] (det : ∀ g ∈ G, LinearEquiv.det g = 1) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K := by
  obtain ⟨E,hE⟩ := coordinates hn
  let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
  let H := G.comap F
  let f : H → G := fun h => ⟨F h.val,h.property⟩
  have inj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (SpecialLinearGroup.toGL_injective (E.injective (congrArg Subtype.val he)))
  have sur : Function.Surjective f := by
    intro g
    let m := E.symm g.val
    have hm : E m = g.val := E.apply_symm_apply _
    have hdet : GeneralLinearGroup.det m = 1 := by rw [← hE,hm];exact det _ g.property
    let a : SpecialLinearGroup (Fin n) ℚ := ⟨m.val,congrArg Units.val hdet⟩
    have he : F a = g.val := by
      change E (SpecialLinearGroup.toGL a) = _
      rw [show SpecialLinearGroup.toGL a = m by exact Units.ext rfl,hm]
    exact ⟨⟨a,show F a ∈ G by rw [he];exact g.property⟩,Subtype.ext he⟩
  have hf : Finite H := Finite.of_injective f inj
  obtain ⟨K,hK,hle⟩ := cover H hf
  let iso := K.equivMapOfInjective E.toMonoidHom E.injective
  refine ⟨_,Finite.of_equiv _ iso.toEquiv,?_⟩
  rw [← Nat.card_congr iso.toEquiv,← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)]
  exact hle


theorem gap_step (h₁ : H1) (h₂ : H2) (h₃ : H3) (d : ℕ)
    (ih : ∀ d' : ℕ, d' < d →
    ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Module.finrank ℚ V = d' → 1 ≤ d' →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → (∀ g ∈ G, LinearEquiv.det g = 1) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K)
    (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hd : Module.finrank ℚ V = d) (ev : Even d) (hlo : 2 ≤ d)
    (G : Subgroup (V ≃ₗ[ℚ] V)) (fG : Finite G) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K := by
  by_cases ir : ∀ P : Submodule ℚ V, (∀ g ∈ G, ∀ x ∈ P, g x ∈ P) → P = ⊥ ∨ P = ⊤
  · by_cases im : ∃ (t u : ℕ), 2 ≤ t ∧ 0 < u ∧
          ∃ e : V ≃ₗ[ℚ] (Fin t → Fin u → ℚ), ∀ g ∈ G, ∃ σ : Equiv.Perm (Fin t),
            ∀ i, ∃ a : (Fin u → ℚ) ≃ₗ[ℚ] (Fin u → ℚ), ∀ x : V, e (g x) i = a (e x (σ i))
    · obtain ⟨t,u,ht,hu,e,move⟩ := im
      have ueq : Module.finrank ℚ (Fin u → ℚ) = u := by simp
      have htu : d = t*u := by
        rw [← hd,e.finrank_eq,Module.finrank_pi_fintype]
        simp
      have hu' : 1 ≤ Module.finrank ℚ (Fin u → ℚ) := by omega
      have inst : Nontrivial (Fin u → ℚ) := Module.finrank_pos_iff.mp hu'
      have hlt : u < d := by nlinarith
      let j : Fin t := ⟨0,by omega⟩
      exact imprimitive ht hu' G det hmax e j move (transitive_blocks G ir e j move)
        (ih u hlt (Fin u → ℚ) ueq hu)
    by_cases h : d ≤ 31
    · exact h₁ V (hd.symm ▸ ev) (by omega) (by omega) G fG det hmax ir
    have hd' : 32 ≤ d := by omega
    obtain ⟨A,ha,hc,hj⟩ := h₃ V d hd ev hd' G fG
    have hm := h₂ V (by omega) G fG ir im A ha hc
    rw [hd] at hm
    have size := (phi_bound (Nat.card A) Nat.card_pos).trans
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hm 3))
    have bound := order_bound d _ _ hd' ev size hj
    rw [A.index_mul_card] at bound
    obtain ⟨K,hK,sz⟩ := signed d
    obtain ⟨E,_⟩ := coordinates hd
    let iso := K.equivMapOfInjective E.toMonoidHom E.injective
    refine ⟨_,Finite.of_equiv _ iso.toEquiv,?_⟩
    rw [← Nat.card_congr iso.toEquiv, sz]
    exact bound
  push Not at ir
  obtain ⟨P,hP,ne,nt⟩ := ir
  have hp := Submodule.finrank_lt nt
  refine split_case G det hmax P hP
    (ih (Module.finrank ℚ P) (by omega) P rfl (Submodule.one_le_finrank_iff.mpr ne)) ?_
  intro Q hQ
  have hdim := Submodule.finrank_add_eq_of_isCompl hQ
  have hne := Submodule.one_le_finrank_iff.mpr ne
  exact ih (Module.finrank ℚ Q) (by omega) Q rfl (by omega)

theorem all_ranks (h₁ : H1) (h₂ : H2) (h₃ : H3) (d : ℕ) :
    ∀ V : Type, ∀ [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V],
    Module.finrank ℚ V = d → 1 ≤ d →
    ∀ G : Subgroup (V ≃ₗ[ℚ] V), Finite G → (∀ g ∈ G, LinearEquiv.det g = 1) →
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 2 * Nat.card G ≤ Nat.card K := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd lo G fG det
    rcases Nat.even_or_odd d with ev|od
    · have hlo : 2 ≤ d := by obtain ⟨k,hk⟩ := ev; omega
      by_cases hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K
      · suffices ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K by
          obtain ⟨K,hK,hc⟩ := this
          exact ⟨K,hK,by omega⟩
        exact gap_step h₁ h₂ h₃ d ih V hd ev hlo G fG det hmax
      · push Not at hmax
        obtain ⟨K,hK,hsub,hne⟩ := hmax
        exact ⟨K,hK,proper_double (lt_of_le_of_ne hsub hne)⟩
    · apply from_matrix hd _ G det
      intro A hA
      obtain ⟨K,hK,e⟩ := double od A
      exact ⟨K,hK,e.ge⟩

/-- A maximal finite subgroup with trivial determinant is smaller
by at least a factor of four in every positive even dimension. -/
theorem maximal_gap (h₁ : H1) (h₂ : H2) (h₃ : H3) (d : ℕ)
    (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (hd : Module.finrank ℚ V = d) (ev : Even d) (hlo : 2 ≤ d)
    (G : Subgroup (V ≃ₗ[ℚ] V)) (fG : Finite G) (det : ∀ g ∈ G, LinearEquiv.det g = 1)
    (hmax : ∀ K : Subgroup (V ≃ₗ[ℚ] V), Finite K → G ≤ K → G = K) :
    ∃ K : Subgroup (V ≃ₗ[ℚ] V), Finite K ∧ 4 * Nat.card G ≤ Nat.card K :=
  gap_step h₁ h₂ h₃ d (fun i _ => all_ranks h₁ h₂ h₃ i) V hd ev hlo G fG det hmax

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085495_R1.H2 := by
  intro h₁ h₂ h₃ d _ lo
  apply compare_orders
  intro H hH
  let V := Fin d → ℚ
  have hd : Module.finrank ℚ V = d := by simp [V]
  obtain ⟨E,hE⟩ := coordinates hd
  let F := E.toMonoidHom.comp SpecialLinearGroup.toGL
  have inj : Function.Injective F := E.injective.comp SpecialLinearGroup.toGL_injective
  let iso := H.equivMapOfInjective F inj
  have det (x) (hx : x ∈ H.map F) : LinearEquiv.det x = 1 := by
    obtain ⟨a,_,rfl⟩ := hx
    change LinearEquiv.det (E (SpecialLinearGroup.toGL a)) = _
    rw [hE];ext;simp
  obtain ⟨K,hK,hle⟩ := all_ranks h₁ h₂ h₃ d V hd (by omega) (H.map F)
    (Finite.of_equiv _ iso.toEquiv) det
  let iso' := K.equivMapOfInjective E.symm.toMonoidHom E.symm.injective
  refine ⟨_,Finite.of_equiv _ iso'.toEquiv,?_⟩
  rw [← Nat.card_congr iso'.toEquiv,Nat.card_congr iso.toEquiv]
  exact hle

end OMA.R_oeis_a085495_R1_H2_R2
