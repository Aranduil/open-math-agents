import OMAStatements.S_arxiv_1904_03635_c2
-- Earlier partial proof by: claude-opus-5-5-high
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- The counterexample has ℓ = 2, n = 2, F = k((t)), b = 1 - u and c = u t².
-- The cocycle is the sum of the symbols (a,c)₄ and (w,b)₂.
-- After t = s² the first symbol becomes constant. The three terms in a
-- putative norm product have s-orders divisible by 8, whereas c has order 4.
--
-- The proof first derives the contradiction from two constant division
-- algebras and two properties of k. The second part constructs such a field.
-- Rep a b c says that the quaternion norm form for a,b represents c.
section Ternary
variable {K E : Type} [Field K] [Field E]

def Rep (a b c : K) : Prop :=
  ∃ x y z t : K, c = (x^2 - a * y^2) - b * (z^2 - a * t^2)

def Universal (K : Type) [Field K] : Prop :=
  ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → Rep a b c

variable {a b c d : K}

lemma Rep.swap (h : Rep a b c) : Rep b a c := by
  obtain ⟨x,y,z,t,rfl⟩ := h
  exact ⟨x,z,y,t,by ring⟩

lemma Rep.sq (a b x : K) : Rep a b (x^2) := ⟨x,0,0,0,by ring⟩

lemma Rep.mul (h : Rep a b c) (h' : Rep a b d) : Rep a b (c*d) := by
  obtain ⟨x,y,z,t,rfl⟩ := h
  obtain ⟨u,v,w,r,rfl⟩ := h'
  exact ⟨x*u + a*y*v + b*z*w - a*b*t*r, x*v + y*u + b*t*w - b*z*r,
    x*w + z*u + a*y*r - a*t*v, x*r + t*u + y*w - z*v, by ring⟩

lemma Rep.inv (h : Rep a b c) : Rep a b c⁻¹ := by
  convert h.mul (Rep.sq a b c⁻¹) using 1
  by_cases h0 : c = 0
  · simp [h0]
  · rw [ _root_.sq, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

lemma Rep.div (h : Rep a b c) (h' : Rep a b d) : Rep a b (c/d) := by
  rw [div_eq_mul_inv]
  exact h.mul h'.inv

lemma Rep.map (f : K →+* E) (h : Rep a b c) : Rep (f a) (f b) (f c) := by
  obtain ⟨x,y,z,t,rfl⟩ := h
  exact ⟨f x, f y, f z, f t, by simp⟩

lemma Rep.mirror (h : Rep a b c) [CharZero K] (hc : c ≠ 0) : Rep a c b := by
  obtain ⟨x,y,z,t,h⟩ := h
  by_cases e : z^2 - a*t^2 = 0
  · rw [e, mul_zero, sub_zero] at h
    refine ⟨x*((1+b/c)/2), y*((1+b/c)/2), (1-b/c)/2, 0, ?_⟩
    calc
      b = c * (((1+b/c)/2)^2 - ((1-b/c)/2)^2) := by field_simp; ring
      _ = _ := by rw [h]; ring
  · have hr : Rep a c (x^2-a*y^2-c) := ⟨x,y,1,0,by ring⟩
    have hs : Rep a c (z^2-a*t^2) := ⟨z,t,0,0,by ring⟩
    convert hr.div hs using 1
    apply (eq_div_iff e).mpr
    rw [h]
    ring

lemma Rep.flip (h : Rep a b c) [CharZero K] (ha : a ≠ 0) (hc : c ≠ 0) :
    Rep c b a := (h.swap.mirror hc).swap

lemma Rep.pair (a b : K) (hi : ∃ i : K, i^2 = -1) : Rep a b a := by
  obtain ⟨i,hi⟩ := hi
  exact ⟨0,i,0,0,by rw [hi]; ring⟩

lemma Rep.stein (a b : K) : Rep a b (1-a) := ⟨1,1,0,0,by ring⟩

variable [Algebra K E]

lemma Rep.lift_quad [CharZero E] (h : Universal K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {z : E} (hz : z ≠ 0) (r t : K)
    (he : z^2 - algebraMap K E r * z + algebraMap K E t = 0) (ht : t ≠ 0) :
    Rep (algebraMap K E a) (algebraMap K E b) z := by
  let f := algebraMap K E
  obtain ⟨x,y,v,w,hq⟩ := h a b t ha hb ht
  have hlift (u : K) (hu : u ≠ 0) : Rep (f a) (f b) (f u) :=
    Rep.map f (h a b u ha hb hu)
  have aux (p : K) (hp : t = (p^2 - a*y^2) - b*(v^2 - a*w^2))
      (hne : r + 2*p ≠ 0) : Rep (f a) (f b) z := by
    have hmul : Rep (f a) (f b) (z * f (r+2*p)) := by
      refine ⟨z + f p, f y, f v, f w, ?_⟩
      have hp' := congrArg f hp
      simp only [map_add, map_sub, map_mul, map_ofNat, map_pow] at hp' ⊢
      change z^2 - f r * z + f t = 0 at he
      linear_combination -he + hp'
    simpa only [mul_div_cancel_right₀ _ ((map_ne_zero f).mpr hne)] using
      hmul.div (hlift _ hne)
  by_cases h1 : r+2*x = 0
  · by_cases h2 : r+2*(-x) = 0
    · have hx : f x = 0 := by
        have h1' := congrArg f h1
        have h2' := congrArg f h2
        simp only [map_add,map_mul,map_neg,map_zero,map_ofNat] at h1' h2'
        linear_combination (h1' - h2')/4
      have hr : f r = 0 := by
        have hh := congrArg f h1
        simpa [hx] using hh
      have hp' := congrArg f hq
      simp only [map_sub,map_mul,map_pow,hx] at hp'
      change z^2 - f r * z + f t = 0 at he
      rw [hr, zero_mul, sub_zero] at he
      let p := (z + 1) / 2
      let q := (z - 1) / (2*z)
      refine ⟨p, q*f y, q*f v, q*f w, ?_⟩
      have hq' : f a * f y ^ 2 + f b * (f v ^ 2 - f a * f w ^ 2) = z^2 := by
        linear_combination -he + hp'
      calc
        z = p^2 - q^2 * z^2 := by unfold p q; field_simp; ring
        _ = _ := by rw [← hq']; ring
    · exact aux (-x) (by rw [neg_sq]; exact hq) h2
  · exact aux x hq h1

end Ternary


-- Universality of quaternion norms ascends a quadratic extension.
-- Reduce two non-base entries to one using the basis 1,x.
section Quad
open Module
variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

set_option maxHeartbeats 800000 in
lemma span_two (hd : finrank K E = 2) {b : E} (hb : ∀ u, algebraMap K E u ≠ b) (c : E) :
    ∃ r t : K, c = algebraMap K E r + algebraMap K E t * b := by
  have h : LinearIndependent K ![b, (1:E)] := by
    rw [linearIndependent_fin2]
    simpa [Algebra.smul_def] using And.intro (one_ne_zero : (1:E) ≠ 0) hb
  let B := Module.Basis.mk h (h.span_eq_top_of_card_eq_finrank' (by simp [hd])).ge
  refine ⟨B.repr c 1, B.repr c 0, ?_⟩
  have he := (B.sum_repr c).symm
  rw [Fin.sum_univ_two, Algebra.smul_def, Algebra.smul_def] at he
  have h0 : B 0 = b := by simp [B]
  have h1 : B 1 = 1 := by simp [B]
  rw [h0, h1, mul_one, add_comm] at he
  exact he

variable [CharZero E]

lemma extend_pair (hd : finrank K E = 2) (hi : ∃ i : E, i^2 = -1) (a : E)
    (h : ∀ (b : E) (c : K), b ≠ 0 → c ≠ 0 → Rep a b (algebraMap K E c))
    (b c : E) (hb : b ≠ 0) (hc : c ≠ 0) : Rep a b c := by
  let f := algebraMap K E
  by_cases he : ∃ u, f u = b
  · obtain ⟨u,rfl⟩ := he
    exact (h _ u hc ((map_ne_zero f).mp hb)).mirror (by exact hb)
  push Not at he
  obtain ⟨r,t,ht⟩ := span_two hd he c
  change c = f r + f t * b at ht
  by_cases hr : r = 0
  · rw [hr, map_zero, zero_add] at ht
    have ht0 := left_ne_zero_of_mul (ht ▸ hc : f t * b ≠ 0)
    rw [ht]
    exact (h b t hb ((map_ne_zero f).mp ht0)).mul (Rep.pair b a hi).swap
  by_cases ht0 : t = 0
  · rw [ht, ht0, map_zero, zero_mul, add_zero]
    exact h _ r hb hr
  let s := -(t/r)
  have hs : s ≠ 0 := neg_ne_zero.mpr (div_ne_zero ht0 hr)
  have ef : c = f r * (1 - f s * b) := by
    rw [ht]
    simp only [s, map_neg, map_div₀]
    have := (map_ne_zero f).mpr hr
    field_simp
    ring
  have h1 : 1 - f s * b ≠ 0 := right_ne_zero_of_mul (ef ▸ hc : f r * (1 - f s * b) ≠ 0)
  have hrb : Rep a (1 - f s * b) (f s * b) :=
    ((Rep.stein _ a).swap.mirror h1)
  have hsb : Rep a (1 - f s * b) b := by
    have h' := hrb.div (h _ s h1 hs)
    rwa [mul_div_cancel_left₀ _ ((map_ne_zero f).mpr hs)] at h'
  rw [ef]
  exact (h b _ hb hr).mul (hsb.mirror hb)

lemma universal_quad (hd : finrank K E = 2) (hi : ∃ i : E, i^2 = -1)
    (h : Universal K) : Universal E := by
  let f := algebraMap K E
  have h₁ (a b : K) (c : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      Rep (f a) (f b) c := by
    by_cases he : ∃ u, f u = c
    · obtain ⟨u,rfl⟩ := he
      exact Rep.map f (h a b u ha hb ((map_ne_zero f).mp hc))
    push Not at he
    obtain ⟨r,t,ht⟩ := span_two hd he (c^2)
    refine Rep.lift_quad h ha hb hc t (-r) ?_ ?_
    · rw [map_neg, ht]; ring
    · apply neg_ne_zero.mpr
      intro hr
      rw [hr, map_zero, zero_add, _root_.sq] at ht
      exact he t (mul_right_cancel₀ hc ht.symm)
  have h₂ (a : K) (b c : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      Rep (f a) b c := by
    apply extend_pair hd hi _ _ b c hb hc
    intro x y hx hy
    exact (h₁ a y x ha hy hx).mirror hx
  intro a b c ha hb hc
  apply extend_pair hd hi a _ b c hb hc
  intro x y hx hy
  exact (h₂ y a x hy ha hx).swap.mirror hx

end Quad


-- Pass through finite Galois closures. In a 2-special field the relevant
-- Galois groups are 2-groups, so the quadratic argument suffices.
section Towers
open Module IntermediateField

def TwoSpecial (K : Type) [Field K] : Prop :=
  ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E],
    Odd (finrank K E) → finrank K E = 1

variable {K N E : Type} [Field K] [Field E] [Field N]

lemma universal_hom (h : Universal K) (f : K →+* E) (hf : Function.Surjective f) :
    Universal E := by
  intro a b c ha hb hc
  obtain ⟨a,rfl⟩ := hf a
  obtain ⟨b,rfl⟩ := hf b
  obtain ⟨c,rfl⟩ := hf c
  exact Rep.map f (h _ _ _ ((map_ne_zero f).mp ha) ((map_ne_zero f).mp hb)
    ((map_ne_zero f).mp hc))

variable [Algebra K N] [FiniteDimensional K N] [IsGalois K N]

lemma special_gal (h : TwoSpecial K) : IsPGroup 2 Gal(N/K) := by
  let P : Sylow 2 Gal(N/K) := Classical.arbitrary _
  have hi : finrank K (fixedField P.1) = P.1.index := by
    rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField]
  have ho : Odd (finrank K (fixedField P.1)) := by
    rw [hi, ← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact P.not_dvd_index
  have he := h (fixedField P.1) ho
  rw [hi, Subgroup.index_eq_one] at he
  have hp := P.2
  rw [he] at hp
  exact hp.of_equiv Subgroup.topEquiv

variable [CharZero K]

lemma universal_fixed (h : Universal K) (hi : ∃ i : K, i^2 = -1)
    (hp : IsPGroup 2 Gal(N/K)) (H : Subgroup Gal(N/K)) : Universal (fixedField H) := by
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    by_cases htop : H = ⊤
    · have he : finrank K (fixedField H) = 1 := by
        rw [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField, htop, Subgroup.index_top]
      exact universal_hom h _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2
    obtain ⟨n, hn⟩ := (hp.to_subgroup H).exists_card_eq
    obtain ⟨r, hr⟩ := hp.exists_card_eq
    have hnr : n < r := by
      have hc : Nat.card H < Nat.card Gal(N/K) := by
        rw [← H.index_mul_card]
        have hne : H.index ≠ 1 := mt Subgroup.index_eq_one.mp htop
        have hp : 0 < H.index := by simpa only [finrank_eq_fixingSubgroup_index, fixingSubgroup_fixedField] using (finrank_pos (R := K) (M := ↥(fixedField H)))
        exact (lt_mul_iff_one_lt_left Nat.card_pos).mpr (by omega)
      rw [hn, hr] at hc
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hc
    obtain ⟨J, hJ, hHJ⟩ := Sylow.exists_subgroup_card_pow_succ
      (show 2^(n+1) ∣ Nat.card Gal(N/K) by rw [hr]; exact pow_dvd_pow _ hnr) hn
    have hlt : H < J := hHJ.lt_of_ne (by
      intro e
      rw [← e, hn] at hJ
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)).ne hJ)
    let B := fixedField J
    let D := fixedField H
    let f : B →ₐ[K] D := inclusion (fixedField_le hHJ)
    letI : Algebra B D := f.toAlgebra
    haveI : IsScalarTower B D N := IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : FiniteDimensional B D := FiniteDimensional.left B D N
    have hd : finrank B D = 2 := by
      apply mul_right_cancel₀ (finrank_pos (R := D) (M := N)).ne'
      rw [finrank_mul_finrank]
      change finrank (fixedField J) N = 2 * finrank (fixedField H) N
      rw [finrank_fixedField_eq_card, finrank_fixedField_eq_card, hn, hJ, pow_succ']
    obtain ⟨i, hi⟩ := hi
    have hi' : ∃ i : D, i^2 = -1 :=
      ⟨algebraMap K D i, by rw [← map_pow, hi, map_neg, map_one]⟩
    exact universal_quad hd hi' (ih J hlt)

lemma universal_finite (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    (h : Universal K) (hi : ∃ i : K, i^2 = -1) (hp : TwoSpecial K) : Universal E := by
  let N := normalClosure K E (AlgebraicClosure K)
  let f : E →ₐ[K] N := (normalClosure.algHomEquiv K E _).symm (IsAlgClosed.lift (M := AlgebraicClosure K))
  have ht : Universal f.fieldRange := by
    have hu := universal_fixed h hi (special_gal (N := ↥N) hp) f.fieldRange.fixingSubgroup
    rwa [IsGalois.fixedField_fixingSubgroup] at hu
  exact universal_hom ht (AlgEquiv.ofInjectiveField f).symm.toRingEquiv.toRingHom
    (AlgEquiv.ofInjectiveField f).symm.surjective

end Towers


-- Work directly in the presentation of symbols from the statement.
-- First show that a quaternion norm kills the corresponding triple.
section Steinberg
variable {K M : Type} [Field K] [AddCommGroup M] [Module (ZMod 2) M]

structure Stein (f : K → K → M) : Prop where
  left : ∀ a b c, a ≠ 0 → b ≠ 0 → f (a*b) c = f a c + f b c
  right : ∀ a b c, b ≠ 0 → c ≠ 0 → f a (b*c) = f a b + f a c
  one : ∀ a b, a ≠ 0 → b ≠ 0 → a + b = 1 → f a b = 0

lemma self_zero (x : M) : x+x=0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

variable {f : K → K → M}

lemma Stein.square (h : Stein f) (a b : K) (hb : b ≠ 0) : f a (b^2) = 0 := by
  rw [sq, h.right a b b hb hb, self_zero]

lemma Stein.left_square (h : Stein f) (a b : K) (ha : a ≠ 0) : f (a^2) b = 0 := by
  rw [sq, h.left a a b ha ha, self_zero]

lemma Stein.mul_sq (h : Stein f) (a b t : K) (hb : b ≠ 0) (ht : t ≠ 0) :
    f a (b*t^2) = f a b := by rw [h.right _ _ _ hb (pow_ne_zero _ ht), h.square _ _ ht, add_zero]

lemma Stein.inv_left (h : Stein f) (a b : K) (ha : a ≠ 0) : f a⁻¹ b = f a b := by
  have he := h.left a a⁻¹ b ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at he
  have h1 := h.left_square 1 b one_ne_zero
  rw [one_pow] at h1
  apply add_left_cancel (a := f a b)
  rw [← he, h1, self_zero]

lemma Stein.same (h : Stein f) (hi : ∃ i : K, i^2 = -1) (a : K) (ha : a ≠ 0) :
    f a a = 0 := by
  by_cases e : a = 1
  · subst a
    simpa using h.square 1 1 one_ne_zero
  have h1 : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
  have h2 : 1 - a⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt inv_eq_one.mp e))
  have h3 := h.one a (1-a) ha h1 (by ring)
  have h4 := h.one a⁻¹ (1-a⁻¹) (inv_ne_zero ha) h2 (by ring)
  rw [h.inv_left _ _ ha] at h4
  obtain ⟨i,hi⟩ := hi
  have hi0 : i ≠ 0 := by intro he; simp [he] at hi
  have he : (1-a⁻¹)*a = (1-a)*i^2 := by rw [hi]; field_simp; ring
  have h5 := congrArg (f a) he
  rw [h.right _ _ _ h2 ha, h4, zero_add, h.mul_sq _ _ _ h1 hi0, h3] at h5
  exact h5

lemma Stein.swap (h : Stein f) (hi : ∃ i : K, i^2 = -1) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    f a b = f b a := by
  have he := h.same hi _ (mul_ne_zero ha hb)
  rw [h.left _ _ _ ha hb, h.right _ _ _ ha hb, h.right _ _ _ ha hb, h.same hi _ ha,
    h.same hi _ hb, zero_add, add_zero] at he
  apply add_right_cancel (b := f b a)
  rw [he, self_zero]

lemma Stein.binary (h : Stein f) (hi : ∃ i : K, i^2 = -1)
    (a x y : K) (ha : a ≠ 0) (hz : x^2 - a*y^2 ≠ 0) : f a (x^2 - a*y^2) = 0 := by
  by_cases hy : y = 0
  · simp [hy] at hz ⊢
    exact h.square _ _ hz
  by_cases hx : x = 0
  · obtain ⟨i,hi'⟩ := hi
    have hi0 : i ≠ 0 := by intro he; simp [he] at hi'
    rw [show x^2 - a*y^2 = a*(i*y)^2 by rw [hx, mul_pow, hi']; ring,
      h.mul_sq _ _ _ ha (mul_ne_zero hi0 hy), h.same ⟨i,hi'⟩ _ ha]
  let z := 1 - a * (y/x)^2
  have he : x^2 - a*y^2 = z*x^2 := by unfold z; field_simp
  have hz' := left_ne_zero_of_mul (he ▸ hz : z*x^2 ≠ 0)
  have h3 := h.one _ z (mul_ne_zero ha (pow_ne_zero 2 (div_ne_zero hy hx))) hz'
    (by unfold z; ring)
  rw [h.left _ _ _ ha (pow_ne_zero 2 (div_ne_zero hy hx)),
    h.left_square _ _ (div_ne_zero hy hx), add_zero] at h3
  rw [he, h.mul_sq _ _ _ hz' hx, h3]

end Steinberg


section Tri
variable {K M : Type} [Field K] [AddCommGroup M] [Module (ZMod 2) M]

lemma triple_zero (f : K → K → K → M) (hi : ∃ i : K, i^2 = -1)
    (h₁ : ∀ c, Stein (fun a b => f a b c)) (h₂ : ∀ a, Stein (f a))
    {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hrep : Rep a b c) :
    f a b c = 0 := by
  obtain ⟨x,y,z,t,rfl⟩ := hrep
  let u := x^2 - a*y^2
  let v := z^2 - a*t^2
  change f a b (u - b*v) = 0
  change u - b*v ≠ 0 at hc
  have hU (w : K) (hu : u ≠ 0) : f a u w = 0 := (h₁ w).binary hi _ _ _ ha hu
  have hV (w : K) (hv : v ≠ 0) : f a v w = 0 := (h₁ w).binary hi _ _ _ ha hv
  by_cases hv : v = 0
  · rw [hv, mul_zero, sub_zero] at hc ⊢
    rw [(h₂ a).swap hi b u hb hc, hU _ hc]
  by_cases hu : u = 0
  · obtain ⟨i,hi'⟩ := hi
    have hi0 : i ≠ 0 := by intro he; simp [he] at hi'
    rw [show u - b*v = b*v*i^2 by rw [hu, hi']; ring,
      (h₂ a).mul_sq _ _ _ (mul_ne_zero hb hv) hi0, (h₂ a).right _ _ _ hb hv,
      (h₂ a).same ⟨i,hi'⟩ _ hb, zero_add, (h₂ a).swap ⟨i,hi'⟩ _ _ hb hv, hV _ hv]
  let w := 1 - b*v*u⁻¹
  have he : u-b*v = u*w := by unfold w; field_simp
  have hw := right_ne_zero_of_mul (he ▸ hc : u*w ≠ 0)
  rw [he, (h₂ a).right _ _ _ hu hw, (h₂ a).swap hi _ _ hb hu, hU _ hu, zero_add]
  have h := (h₂ a).one _ w (mul_ne_zero (mul_ne_zero hb hv) (inv_ne_zero hu)) hw
    (by unfold w; ring)
  rw [(h₂ a).left _ _ _ (mul_ne_zero hb hv) (inv_ne_zero hu), (h₂ a).inv_left _ _ hu,
    (h₂ a).left _ _ _ hb hv, hU _ hu, hV _ hv, add_zero, add_zero] at h
  exact h

end Tri

-- Adjoin the fourth power of A, then the square of W. At each step
-- the coefficients are invertible shifts of elements from the prior step.
section Symbols4
variable {E : Type} [Field E]

noncomputable def unitOf (x : E) : Eˣ := if h : x = 0 then 1 else Units.mk0 x h

lemma unitOf_val {x : E} (h : x ≠ 0) : (unitOf x : E) = x := by simp [unitOf, h]

lemma unitOf_mul {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitOf (x*y) = unitOf x * unitOf y := by
  ext
  rw [unitOf_val (mul_ne_zero hx hy), Units.val_mul, unitOf_val hx, unitOf_val hy]

abbrev Mod4 (E : Type) [Field E] := Symbols 2 E 4 ⧸ relations 2 E 4

noncomputable def val4 (v : Fin 4 → Eˣ) : Mod4 E := (relations 2 E 4).mkQ (symbol v)

noncomputable def sym4 (a b c d : E) : Mod4 E := val4 ![unitOf a, unitOf b, unitOf c, unitOf d]

lemma val4_add (v : Fin 4 → Eˣ) (i : Fin 4) (x y : Eˣ) :
    val4 (Function.update v i (x*y)) =
      val4 (Function.update v i x) + val4 (Function.update v i y) := by
  have h : (relations 2 E 4).mkQ (symbol (Function.update v i (x*y)) -
      symbol (Function.update v i x) - symbol (Function.update v i y)) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Submodule.subset_span (Or.inl ⟨v, i, x, y, rfl⟩)
  rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, add_comm] at h
  exact h

lemma val4_st (v : Fin 4 → Eˣ) (i j : Fin 4) (he : j.val = i.val + 1)
    (h : (v i : E) + (v j : E) = 1) : val4 v = 0 := by
  rw [val4, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact Submodule.subset_span (Or.inr ⟨v,i,j,he,h,rfl⟩)

lemma sym4_mul0 (x y b c d : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    sym4 (x*y) b c d = sym4 x b c d + sym4 y b c d := by
  have he (z : Eˣ) : Function.update ![1, unitOf b, unitOf c, unitOf d] 0 z = ![z, unitOf b, unitOf c, unitOf d] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have h := val4_add ![1, unitOf b, unitOf c, unitOf d] 0 (unitOf x) (unitOf y)
  simp only [he] at h
  unfold sym4
  rw [unitOf_mul hx hy]
  exact h

lemma sym4_mul1 (a x y c d : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    sym4 a (x*y) c d = sym4 a x c d + sym4 a y c d := by
  have he (z : Eˣ) : Function.update ![unitOf a, 1, unitOf c, unitOf d] 1 z = ![unitOf a, z, unitOf c, unitOf d] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have h := val4_add ![unitOf a, 1, unitOf c, unitOf d] 1 (unitOf x) (unitOf y)
  simp only [he] at h
  unfold sym4
  rw [unitOf_mul hx hy]
  exact h

lemma sym4_mul2 (a b x y d : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    sym4 a b (x*y) d = sym4 a b x d + sym4 a b y d := by
  have he (z : Eˣ) : Function.update ![unitOf a, unitOf b, 1, unitOf d] 2 z = ![unitOf a, unitOf b, z, unitOf d] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have h := val4_add ![unitOf a, unitOf b, 1, unitOf d] 2 (unitOf x) (unitOf y)
  simp only [he] at h
  unfold sym4
  rw [unitOf_mul hx hy]
  exact h

lemma sym4_mul3 (a b c x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    sym4 a b c (x*y) = sym4 a b c x + sym4 a b c y := by
  have he (z : Eˣ) : Function.update ![unitOf a, unitOf b, unitOf c, 1] 3 z = ![unitOf a, unitOf b, unitOf c, z] := by
    funext j
    fin_cases j <;> simp [Function.update]
  have h := val4_add ![unitOf a, unitOf b, unitOf c, 1] 3 (unitOf x) (unitOf y)
  simp only [he] at h
  unfold sym4
  rw [unitOf_mul hx hy]
  exact h

lemma sym4_st0 (c d : E) :
    Stein (fun a b => sym4 a b c d) := by
  constructor
  · intro x y b hx hy
    exact sym4_mul0 x y b c d hx hy
  · intro a x y hx hy
    exact sym4_mul1 a x y c d hx hy
  · intro a b ha hb he
    apply val4_st _ 0 1 rfl
    simp [unitOf_val ha, unitOf_val hb, he]

lemma sym4_st1 (a d : E) :
    Stein (fun b c => sym4 a b c d) := by
  constructor
  · intro x y c hx hy
    exact sym4_mul1 a x y c d hx hy
  · intro b x y hx hy
    exact sym4_mul2 a b x y d hx hy
  · intro b c ha hb he
    apply val4_st _ 1 2 rfl
    simp [unitOf_val ha, unitOf_val hb, he]

lemma sym4_st2 (a b : E) :
    Stein (fun c d => sym4 a b c d) := by
  constructor
  · intro x y d hx hy
    exact sym4_mul2 a b x y d hx hy
  · intro c x y hx hy
    exact sym4_mul3 a b c x y hx hy
  · intro c d ha hb he
    apply val4_st _ 2 3 rfl
    simp [unitOf_val ha, unitOf_val hb, he]

end Symbols4


-- Reduce symbols modulo squares to lifted residue units and a uniformizer.
-- At most one uniformizer remains, leaving a zero triple of residue units.
section Specialize
variable {K E M : Type} [Field K] [Field E] [AddCommGroup M] [Module (ZMod 2) M]

structure Lifts (l : K → E) (p : E) : Prop where
  nz : ∀ a, a ≠ 0 → l a ≠ 0
  pn : p ≠ 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → ∃ t : E, t ≠ 0 ∧ l (a*b) = l a * l b * t^2
  comp : ∀ a b, a ≠ 0 → b ≠ 0 → a + b = 1 → ∃ t : E, t ≠ 0 ∧ l b = (1 - l a) * t^2
  decomp : ∀ x : E, x ≠ 0 → ∃ (a : K) (t : E), a ≠ 0 ∧ t ≠ 0 ∧
    (x = l a * t^2 ∨ x = l a * p * t^2)

variable {l : K → E} {p : E} {f : E → E → M}

lemma Lifts.pull (h : Lifts l p) (hf : Stein f) : Stein (fun a b => f (l a) (l b)) := by
  constructor
  · intro a b c ha hb
    obtain ⟨t,ht,he⟩ := h.mul _ _ ha hb
    rw [he, hf.left _ _ _ (mul_ne_zero (h.nz _ ha) (h.nz _ hb)) (pow_ne_zero _ ht),
      hf.left_square _ _ ht, hf.left _ _ _ (h.nz _ ha) (h.nz _ hb), add_zero]
  · intro a b c hb hc
    obtain ⟨t,ht,he⟩ := h.mul _ _ hb hc
    rw [he, hf.mul_sq _ _ _ (mul_ne_zero (h.nz _ hb) (h.nz _ hc)) ht,
      hf.right _ _ _ (h.nz _ hb) (h.nz _ hc)]
  · intro a b ha hb he
    obtain ⟨t,ht,ht'⟩ := h.comp _ _ ha hb he
    have hs : 1-l a ≠ 0 := left_ne_zero_of_mul (ht' ▸ h.nz _ hb : (1-l a)*t^2 ≠ 0)
    rw [ht', hf.mul_sq _ _ _ hs ht, hf.one _ _ (h.nz _ ha) hs (by ring)]

lemma Lifts.promote (h : Lifts l p) (hi : ∃ i : E, i^2 = -1) (hf : Stein f)
    (hz : ∀ a b, a ≠ 0 → b ≠ 0 → f (l a) b = 0) :
    ∀ x y, x ≠ 0 → y ≠ 0 → f x y = 0 := by
  have aux (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) (hh : f p y = 0) : f x y = 0 := by
    obtain ⟨a,t,ha,ht,e|e⟩ := h.decomp _ hx
    · rw [e, hf.left _ _ _ (h.nz _ ha) (pow_ne_zero _ ht), hz _ _ ha hy,
        hf.left_square _ _ ht, add_zero]
    · rw [e, hf.left _ _ _ (mul_ne_zero (h.nz _ ha) h.pn) (pow_ne_zero _ ht),
        hf.left_square _ _ ht, add_zero, hf.left _ _ _ (h.nz _ ha) h.pn, hz _ _ ha hy,
        hh, zero_add]
  intro x y hx hy
  apply aux x y hx hy
  rw [hf.swap hi _ _ h.pn hy]
  exact aux y p hy h.pn (hf.same hi p h.pn)

lemma relations_of_lifts (h : Lifts l p) (hi : ∃ i : K, i^2 = -1)
    (hi' : ∃ i : E, i^2 = -1) (hu : Universal K) : relations 2 E 4 = ⊤ := by
  have h3 (a b c : K) (d : E) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      sym4 (l a) (l b) (l c) d = 0 := by
    exact triple_zero (fun a b c => sym4 (l a) (l b) (l c) d) hi
      (fun c => h.pull (sym4_st0 (l c) d)) (fun a => h.pull (sym4_st1 (l a) d))
      ha hb hc (hu a b c ha hb hc)
  have h2 (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∀ c d : E, c ≠ 0 → d ≠ 0 → sym4 (l a) (l b) c d = 0 :=
    h.promote hi' (sym4_st2 _ _) (fun c d hc _ => h3 a b c d ha hb hc)
  have h1 (a : K) (d : E) (ha : a ≠ 0) (hd : d ≠ 0) :
      ∀ b c : E, b ≠ 0 → c ≠ 0 → sym4 (l a) b c d = 0 :=
    h.promote hi' (sym4_st1 _ _) (fun b c hb hc => h2 _ _ ha hb _ _ hc hd)
  have h0 (c d : E) (hc : c ≠ 0) (hd : d ≠ 0) :
      ∀ a b : E, a ≠ 0 → b ≠ 0 → sym4 a b c d = 0 :=
    h.promote hi' (sym4_st0 _ _) (fun a b ha hb => h1 _ _ ha hd _ _ hb hc)
  have ht (v : Fin 4 → Eˣ) : symbol v ∈ relations 2 E 4 := by
    have e : ![unitOf (v 0 : E), unitOf (v 1 : E), unitOf (v 2 : E), unitOf (v 3 : E)] = v := by
      funext i
      fin_cases i <;> apply Units.ext <;> simp [unitOf_val]
    have hs := h0 _ _ (v 2).ne_zero (v 3).ne_zero _ _ (v 0).ne_zero (v 1).ne_zero
    rw [sym4, e, val4, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hs
    exact hs
  apply top_unique
  intro x hx
  clear hx
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single v b => simpa [symbol] using Submodule.smul_mem (relations 2 E 4) b (ht v)

end Specialize


section Dvr
open IsLocalRing Polynomial
variable {R E : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field E] [Algebra R E] [IsFractionRing R E]

lemma dvr_lifts (hi : ∀ u : R, residue R u = 1 → ∃ z, u = z^2)
    (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] :
    ∃ (l : ResidueField R → E) (p : E), Lifts l p := by
  choose g hg using (residue_surjective (R := R))
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible R
  let f := algebraMap R E
  have fn (x : R) (hx : x ≠ 0) : f x ≠ 0 :=
    fun he => hx (IsFractionRing.injective R E (he.trans (map_zero f).symm))
  have hl (a : ResidueField R) (ha : a ≠ 0) : f (g a) ≠ 0 :=
    fn _ (by intro he; apply ha; rw [← hg a, he, map_zero])
  have he (x y : R) (h : residue R x = residue R y) (hy : residue R y ≠ 0) :
      ∃ t : E, t ≠ 0 ∧ f x = f y * t^2 := by
    obtain ⟨v,rfl⟩ := (residue_ne_zero_iff_isUnit _).mp hy
    obtain ⟨z,hz⟩ := hi (x * ↑v⁻¹) (by
      rw [map_mul, h, ← map_mul, Units.mul_inv, map_one])
    have hx : x = (v : R) * z^2 := by rw [← hz]; simp [mul_left_comm]
    refine ⟨f z, fn _ ?_, by rw [← map_pow, ← map_mul, ← hx]⟩
    intro h0
    rw [h0] at hx
    apply hy
    rw [← h, hx]
    simp
  have hp' := fn p hp.ne_zero
  refine ⟨fun a => f (g a), f p, hl, hp', ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [← map_mul]
    apply he <;> simp [hg, ha, hb]
  · intro a b ha hb hab
    rw [← map_one f, ← map_sub]
    apply he
    · rw [hg, map_sub, map_one, hg]; exact eq_sub_of_add_eq (by rw [add_comm, hab])
    · rw [map_sub, map_one, hg, ← hab, add_sub_cancel_left]; exact hb
  · intro x hx
    obtain ⟨n,u,hu⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp hx
    let a := residue R u
    have ha : a ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr u.isUnit
    obtain ⟨z,hz,he⟩ := he u (g a) (hg a).symm (by rw [hg]; exact ha)
    refine ⟨a,z * (f p) ^ (n/2),ha,mul_ne_zero hz (zpow_ne_zero _ hp'),?_⟩
    rw [Units.smul_def, Algebra.smul_def] at hu
    change x = f ↑u * (f p)^n at hu
    have hpw : ((f p)^(n/2))^2 = (f p)^(n/2*2) := by rw [zpow_mul]; norm_cast
    rw [hu, he, mul_pow, hpw]
    rcases (show n = n/2*2 ∨ n = 1+n/2*2 by omega) with hn|hn
    · left
      conv_lhs => rhs; rw [hn]
      ring
    · right
      conv_lhs => rhs; rw [hn, zpow_add₀ hp', zpow_one]
      ring

end Dvr

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- The integral closure in a finite extension is again a complete DVR.
-- This supplies square roots of principal units in every extension.
section Complete
open IsLocalRing Polynomial Submodule
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

lemma finite_complete [Module.Free A R] [Module.Finite A R] (I : Ideal A)
    [IsAdicComplete I A] : IsAdicComplete (I.map (algebraMap A R)) R := by
  rw [IsAdicComplete.map_algebraMap_iff]
  let b := Module.Free.chooseBasis A R
  have he (x y : R) (n : ℕ) :
      x ≡ y [SMOD (I ^ n • ⊤ : Submodule A R)] ↔
      ∀ i, b.repr x i ≡ b.repr y i [SMOD (I ^ n • ⊤ : Submodule A A)] := by
    simp only [SModEq.sub_mem, ← Finsupp.sub_apply, ← map_sub]
    rw [← b.span_eq, mem_ideal_smul_span_iff_exists_sum]
    change _ ↔ ∀ i, b.repr (x-y) i ∈ (I^n * ⊤ : Ideal A)
    rw [Ideal.mul_top]
    constructor
    · rintro ⟨f,hf,h⟩
      change Finsupp.linearCombination A b f = x-y at h
      rw [← h, b.repr_linearCombination]
      exact hf
    · intro h
      exact ⟨_,h,b.linearCombination_repr _⟩
  rw [isAdicComplete_iff, isHausdorff_iff, isPrecomplete_iff]
  constructor
  · intro x hx
    apply b.repr.injective
    ext i
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    exact fun n => (he _ _ _).mp (hx n) i
  · intro f hf
    choose L hL using fun i => IsPrecomplete.prec' (I := I) (fun n => b.repr (f n) i)
      (fun h => (he _ _ _).mp (hf h) i)
    refine ⟨b.equivFun.symm L,fun n => (he _ _ _).mpr fun i => ?_⟩
    change _ ≡ b.equivFun (b.equivFun.symm L) i [SMOD _]
    rw [LinearEquiv.apply_symm_apply]
    exact hL i n


lemma hens_idem [IsDomain R] (I : Ideal R) [HenselianRing R I]
    (x : R ⧸ I) (hx : x*x = x) : x = 0 ∨ x = 1 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hm : Monic (X^2-X : R[X]) := monic_X_pow_sub (by rw [degree_X]; norm_num)
  obtain ⟨z,hz,he⟩ := HenselianRing.is_henselian (I := I) _ hm a (by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [sq, hx]) (by
    simp only [derivative_sub, derivative_X_pow, derivative_X, eval_sub, eval_mul,
      eval_pow, eval_X, eval_one, eval_natCast, map_sub, map_mul, map_pow, map_natCast,
      map_one]
    norm_num
    refine isUnit_iff_exists_inv.mpr ⟨2 * Ideal.Quotient.mk I a - 1,?_⟩
    linear_combination 4 * hx)
  rw [IsRoot.def] at hz
  have hp : z * (z-1) = 0 := by simpa [mul_sub,sq] using hz
  rw [← Ideal.Quotient.eq] at he
  rw [← he]
  rcases mul_eq_zero.mp hp with h|h
  · left; rw [h,map_zero]
  · right; rw [sub_eq_zero.mp h,map_one]

lemma art_nil [IsArtinianRing R] (h : ∀ x : R, x*x = x → x = 0 ∨ x = 1)
    (x : R) : IsUnit x ∨ IsNilpotent x := by
  obtain ⟨n,y,he⟩ := IsArtinian.exists_pow_succ_smul_dvd x (1 : R)
  simp only [smul_eq_mul, mul_one, pow_succ, mul_assoc] at he
  have hp (m : ℕ) : x^n * (x*y)^m = x^n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, he]
  have hu (m : ℕ) : (x*y)^n * (x*y)^m = (x*y)^n := by
    rw [mul_pow x y n, mul_right_comm, hp]
  rcases h _ (hu n) with h0|h1
  · right
    exact ⟨n, by simpa [h0] using (hp n).symm⟩
  · left
    exact isUnit_iff_exists_inv.mpr ⟨y,by simpa [h1] using hu 1⟩

lemma finite_local [IsDomain R] [IsLocalRing A] [Module.Finite A R]
    [Module.Free A R] [IsAdicComplete (maximalIdeal A) A] : IsLocalRing R := by
  let I := (maximalIdeal A).map (algebraMap A R)
  haveI : IsArtinianRing (R ⧸ I) := by
    unfold I
    letI := Ideal.Quotient.field (maximalIdeal A)
    haveI : Module.Finite (A ⧸ maximalIdeal A) (R ⧸ (maximalIdeal A).map (algebraMap A R)) :=
      .of_restrictScalars_finite A _ _
    exact isArtinian_of_tower (A ⧸ maximalIdeal A) inferInstance
  haveI : IsAdicComplete I R := finite_complete _
  haveI := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  rcases art_nil (hens_idem I) (Ideal.Quotient.mk I x) with h | h
  · exact Or.inl (IsUnit.of_map (Ideal.Quotient.mk I) _ h)
  · exact Or.inr (IsUnit.of_map (Ideal.Quotient.mk I) _ (by simpa using h.isUnit_one_sub))


lemma complete_pow (I : Ideal R) (n : ℕ) (hn : 0 < n)
    [IsAdicComplete (I^n) R] : IsAdicComplete I R := by
  rw [isAdicComplete_iff,isHausdorff_iff,isPrecomplete_iff]
  constructor
  · intro x hx
    apply IsHausdorff.haus' (I := I^n)
    intro m
    rw [← pow_mul]
    exact hx _
  · intro f hf
    obtain ⟨l,hl⟩ := IsPrecomplete.prec' (I := I^n) (fun i => f (n*i)) (by
      intro a b h
      rw [← pow_mul]
      exact hf (Nat.mul_le_mul_left _ h))
    refine ⟨l,fun i => (hf (show i ≤ n*i from Nat.le_mul_of_pos_left _ hn)).trans ?_⟩
    specialize hl i
    rw [← pow_mul] at hl
    rw [SModEq.sub_mem] at hl ⊢
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ hn)) le_rfl hl

lemma complete_square [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (h2 : IsUnit (2 : R)) (u : R) (hu : residue R u = 1) : ∃ z, u = z^2 := by
  obtain ⟨z,hz,_⟩ := HenselianRing.is_henselian (I := maximalIdeal R) _
    (monic_X_pow_sub_C u (n := 2) (by decide)) 1 (by
      rw [← residue_eq_zero_iff]
      simp [hu]) (by
      apply IsUnit.map
      simpa [← one_add_one_eq_two] using h2)
  rw [IsRoot.def] at hz
  exact ⟨z, (sub_eq_zero.mp (by simpa using hz : z^2-u=0)).symm⟩
end Complete


section DvrExt
open IsLocalRing
variable {k : Type} [Field k]

lemma residue_finite : Module.Finite k (ResidueField (PowerSeries k)) := by
  apply Module.Finite.of_surjective (Algebra.linearMap k (ResidueField (PowerSeries k)))
  intro x
  obtain ⟨f,rfl⟩ := residue_surjective x
  refine ⟨PowerSeries.constantCoeff f, ?_⟩
  change residue (PowerSeries k) (PowerSeries.C _) = _
  rw [← sub_eq_zero, ← map_sub,residue_eq_zero_iff,PowerSeries.maximalIdeal_eq_span_X,
      Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub, PowerSeries.constantCoeff_C, sub_self]

lemma finite_dvr (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [IsDomain A]
    [IsDomain R] [IsDiscreteValuationRing A] [IsDedekindDomain R] [Module.Finite A R]
    [Module.IsTorsionFree A R] [IsAdicComplete (maximalIdeal A) A] :
    ∃ _ : IsDiscreteValuationRing R, IsAdicComplete (maximalIdeal R) R ∧
      IsLocalHom (algebraMap A R) := by
  haveI : IsLocalRing R := finite_local (A := A)
  let I := (maximalIdeal A).map (algebraMap A R)
  haveI : IsAdicComplete I R := finite_complete _
  have hI : I ≤ maximalIdeal R := by
    exact (IsAdicComplete.le_jacobson_bot I).trans (jacobson_eq_maximalIdeal _ bot_ne_top).le
  have h0 : I ≠ ⊥ := by
    obtain ⟨x,hx⟩ := IsDiscreteValuationRing.exists_irreducible A
    intro he
    have hx' : algebraMap A R x ∈ I := Ideal.mem_map_of_mem _ (mem_nonunits_iff.mpr hx.not_isUnit)
    rw [he, Ideal.mem_bot] at hx'
    exact hx.ne_zero ((FaithfulSMul.algebraMap_injective A R) (hx'.trans (map_zero _).symm))
  have hf : ¬ IsField R := isField_iff_maximalIdeal_eq.not.mpr (ne_bot_of_le_ne_bot h0 hI)
  have H := IsDiscreteValuationRing.TFAE R hf
  haveI : IsDiscreteValuationRing R := (H.out 2 0 rfl rfl).mp inferInstance
  refine ⟨inferInstance,?_,((local_hom_TFAE (algebraMap A R)).out 0 2 rfl rfl).mpr hI⟩
  obtain ⟨n,hn⟩ := (H.out 2 6 rfl rfl).mp inferInstance I h0
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e => by
    rw [hn,e,pow_zero,Ideal.one_eq_top] at hI
    exact (maximalIdeal.isMaximal R).ne_top (top_unique hI)
  haveI : IsAdicComplete (maximalIdeal R ^ n) R := by rw [← hn]; infer_instance
  exact complete_pow _ _ hn0
end DvrExt

end OMA.C4
namespace OMA.C4
open Classical

section Laurent
open IsLocalRing
variable {k : Type} [Field k] [CharZero k]

lemma cd_integral {R E : Type} [CommRing R] [IsDomain R]
    [Algebra (PowerSeries k) R] [Module.Finite (PowerSeries k) R]
    [Module.IsTorsionFree (PowerSeries k) R] [IsDedekindDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E]
    (hu : Universal k) (hi : ∃ i : k, i^2 = -1) (hp : TwoSpecial k) :
    relations 2 E 4 = ⊤ := by
  let A := PowerSeries k
  haveI : IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) := by
    rw [PowerSeries.maximalIdeal_eq_span_X]; infer_instance
  obtain ⟨hR,hC,hL⟩ := finite_dvr (PowerSeries k) R
  letI : Algebra k R := Algebra.compHom R (algebraMap k (PowerSeries k))
  haveI : IsScalarTower k (PowerSeries k) R := IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : Module.Finite k (ResidueField (PowerSeries k)) := residue_finite
  haveI : Module.Finite k (ResidueField R) :=
    Module.Finite.trans (ResidueField (PowerSeries k)) _
  have h2 : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2 : k) ≠ 0 by norm_num)).map (algebraMap k R)
  obtain ⟨l,p,H⟩ := dvr_lifts (complete_square h2) E
  refine relations_of_lifts H ?_ ?_ (universal_finite _ hu hi hp)
  · obtain ⟨i,hi⟩ := hi
    exact ⟨algebraMap k (ResidueField R) i,by rw [← map_pow,hi,map_neg,map_one]⟩
  · obtain ⟨i,hi⟩ := hi
    exact ⟨algebraMap R E (algebraMap k R i),by rw [← map_pow,← map_pow,hi]; simp⟩

set_option maxHeartbeats 900000 in
lemma cohomological_laurent (hu : Universal k) (hi : ∃ i : k, i^2 = -1) (hp : TwoSpecial k) :
    CohomologicalBound 2 (LaurentSeries k) := by
  intro E hE hAlg hfin
  let A := PowerSeries k
  let F := LaurentSeries k
  letI : Algebra A E := Algebra.compHom E (algebraMap A F)
  haveI : IsScalarTower A F E := .of_algebraMap_eq fun x => rfl
  haveI : CharZero F := charZero_of_injective_ringHom (f := (HahnSeries.C : k →+* F)) HahnSeries.C_injective
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : Algebra.IsSeparable F E := by infer_instance
  let R := integralClosure A E
  haveI : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain A F E R
  haveI : IsFractionRing R E := IsIntegralClosure.isFractionRing_of_finite_extension A F E R
  haveI : Module.Finite A R := IsIntegralClosure.finite A F E R
  haveI : Module.IsTorsionFree A E := .trans_faithfulSMul A F E
  haveI : Module.IsTorsionFree A R := IsIntegralClosure.isTorsionFree A E
  exact cd_integral (R := ↥R) hu hi hp
end Laurent

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Roots

variable {L : Type} [Field L] {m : ℕ} [NeZero m] {ζ : L}

def ep (ζ : L) (i : ZMod m) := ζ ^ i.val

lemma ep_inj (hz : IsPrimitiveRoot ζ m) : Function.Injective (ep (m := m) ζ) := by
  intro i j h
  exact ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)

omit [NeZero m] in
lemma ep_nat (hz : IsPrimitiveRoot ζ m) (i : ℕ) :
    ep ζ (i : ZMod m) = ζ ^ i := by
  rw [ep, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div i m, pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]

lemma ep_add (hz : IsPrimitiveRoot ζ m) (i j : ZMod m) :
    ep ζ (i + j) = ep ζ i * ep ζ j := by
  rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← Nat.cast_add,
    ep_nat hz, ep_nat hz, ep_nat hz, pow_add]

lemma ep_mul (hz : IsPrimitiveRoot ζ m) (i j : ZMod m) :
    ep ζ (i * j) = ep ζ i ^ j.val := by
  have e : ((i.val * j.val : ℕ) : ZMod m) = i * j := by simp
  rw [← e, ep_nat hz, pow_mul, ep]

lemma ep_pow (hz : IsPrimitiveRoot ζ m) (i : ZMod m) (r : ℕ) :
    ep ζ (i * (r : ZMod m)) = ep ζ i ^ r := by
  have e : ((i.val * r : ℕ) : ZMod m) = i * (r : ZMod m) := by simp
  rw [← e, ep_nat hz, pow_mul, ep]

lemma ep_ne (hz : IsPrimitiveRoot ζ m) (i : ZMod m) :
    ep ζ i ≠ 0 := pow_ne_zero _ (hz.ne_zero (NeZero.ne m))

omit [NeZero m] in
lemma ep_root (hz : IsPrimitiveRoot ζ m) (i : ZMod m) :
    ep ζ i ^ m = 1 := by
  rw [ep, ← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

lemma ep_exists (hz : IsPrimitiveRoot ζ m) {x y : L} (hy : y ≠ 0)
    (h : x ^ m = y ^ m) : ∃ k : ZMod m, x = ep ζ k * y := by
  have hxy : (x / y) ^ m = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hy)]
  obtain ⟨i, _, he⟩ := hz.eq_pow_of_pow_eq_one hxy
  exact ⟨i, by rw [ep_nat hz, he, div_mul_cancel₀ _ hy]⟩

end Roots
section Fields
open Polynomial

theorem normal_splits (F : Type) {L : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] (p : L[X]) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Algebra L E)
      (_ : IsScalarTower F L E) (_ : FiniteDimensional F E) (_ : Normal F E),
        (p.map (algebraMap L E)).Splits := by
  let K := p.SplittingField
  haveI : FiniteDimensional F K := Module.Finite.trans L K
  let A := AlgebraicClosure K
  haveI : Algebra.IsAlgebraic F A := Algebra.IsAlgebraic.trans F K A
  let E := IntermediateField.normalClosure F K A
  letI : Algebra L E := ((algebraMap K E).comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower F L E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply F K E, IsScalarTower.algebraMap_apply F L K,
      ← IsScalarTower.algebraMap_apply L K E]
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  rw [IsScalarTower.algebraMap_eq L K E, ← Polynomial.map_map]
  exact (SplittingField.splits p).map _
end Fields
section Splitting
open Polynomial

lemma normal_splits_all (F : Type) {L I : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Fintype I] (p : I → L[X]) (hp : ∀ i, p i ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Algebra L E)
      (_ : IsScalarTower F L E) (_ : FiniteDimensional F E) (_ : Normal F E),
        ∀ i, ((p i).map (algebraMap L E)).Splits := by
  classical
  obtain ⟨E, fE, aE, aL, tE, dE, nE, h⟩ := normal_splits F (∏ i, p i)
  refine ⟨E, fE, aE, aL, tE, dE, nE, fun i => h.of_dvd ?_ ?_⟩
  · exact Polynomial.map_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hp j)
  · exact (Polynomial.map_dvd_map' _).mpr (Finset.dvd_prod_of_mem p (Finset.mem_univ i))

lemma normal_roots (F : Type) {L I : Type} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Fintype I] {m : ℕ} [NeZero m] (z : I → L) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Algebra L E)
      (_ : IsScalarTower F L E) (_ : FiniteDimensional F E) (_ : Normal F E),
      ∃ y : I → E, ∀ i, (y i) ^ m = algebraMap L E (z i) := by
  let p : I → L[X] := fun i => X ^ m - C (z i)
  have hp (i : I) : p i ≠ 0 := (monic_X_pow_sub_C _ (NeZero.ne m)).ne_zero
  obtain ⟨E, fE, aE, aL, tE, dE, nE, h⟩ := normal_splits_all F p hp
  have ex (i : I) : ∃ y : E, y ^ m = algebraMap L E (z i) := by
    obtain ⟨y, hy⟩ := (h i).exists_eval_eq_zero (by
      simp [p, degree_X_pow_sub_C (NeZero.pos m), NeZero.ne m])
    exact ⟨y, by simpa [p, sub_eq_zero] using hy⟩
  choose y hy using ex
  exact ⟨E, fE, aE, aL, tE, dE, nE, y, hy⟩

end Splitting
end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Write Kummer characters additively. For the first summand use the
-- binomial coefficient of a lift modulo 8. For the second use the
-- Steinberg cochain from square roots of u, 1-u and 1+√u.
section Logs
def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
def red8 : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide) _
def twice (x : ZMod 2) : ZMod 4 := 2 * (x.val : ZMod 4)
def binom (x : ZMod 8) : ZMod 4 := (x.val.choose 2 : ZMod 4)

lemma red_val (x : ZMod 4) : red x = (x.val : ZMod 2) := by
  simpa only [map_natCast] using congrArg red (ZMod.natCast_zmod_val x).symm
lemma red8_val (x : ZMod 8) : red8 x = (x.val : ZMod 4) := by
  simpa only [map_natCast] using congrArg red8 (ZMod.natCast_zmod_val x).symm
lemma twice_add (a b : ZMod 2) : twice (a+b) = twice a + twice b := by
  revert a b; decide
lemma twice_mul (a : ZMod 2) (b : ZMod 4) : twice (a * red b) = twice a * b := by
  rw [red_val]
  revert a b; decide
lemma twice_red (x : ZMod 4) : twice (red x) = 2*x := by
  rw [red_val]; revert x; decide
lemma twice_twice (x : ZMod 2) : 2 * twice x = 0 := by revert x; decide
lemma twice_zero : twice 0 = 0 := by decide
lemma binom_add (x y : ZMod 8) : binom (x+y) = binom x + binom y + red8 x * red8 y := by
  rw [red8_val,red8_val]; revert x y; decide

variable {F L : Type} [Field F] [Field L] [Algebra F L]
    {m : ℕ} [NeZero m] {ζ x : L} {G : Type} [Group G]
def Key {A : Type} [Add A] (p : G → A) : Prop := ∀ s t, p (s*t) = p s + p t

lemma Key.one {A : Type} [AddGroup A] {p : G → A} (h : Key p) : p 1 = 0 := by
  apply add_left_cancel (a := p 1)
  simpa using (h 1 1).symm

lemma key_exists (hz : IsPrimitiveRoot ζ m) (hf : ∀ g : Gal(L/F), g ζ = ζ)
    (hx : x ≠ 0) (h : ∀ g : Gal(L/F), (g x)^m = x^m) :
    ∃ p : Gal(L/F) → ZMod m, Key p ∧ ∀ g, g x = ep ζ (p g) * x := by
  choose p hp using fun g => ep_exists hz hx (h g)
  refine ⟨p,?_,hp⟩
  intro g t
  apply ep_inj hz
  apply mul_right_cancel₀ hx
  rw [← hp, AlgEquiv.mul_apply, hp t, map_mul,hp g,ep_add hz,ep, map_pow, hf]
  unfold ep
  ring

lemma square4 (hz : IsPrimitiveRoot ζ 4) : ζ^2 = -1 :=
  (IsPrimitiveRoot.pow (by decide) hz (show 4 = 2*2 by decide)).eq_neg_one_of_two_right

lemma ep_twice (hz : IsPrimitiveRoot ζ 4) (i : ZMod 2) :
    ep ζ (twice i) = ep (-1) i := by
  unfold twice
  rw [ep_pow hz, show ep ζ (2 : ZMod 4) = ζ^2 from ep_nat hz 2, square4 hz]
  rfl

lemma ep_red (hz : IsPrimitiveRoot ζ 4) (i : ZMod 4) :
    ep ζ i ^ 2 = ep (-1) (red i) := by
  rw [← ep_twice hz, twice_red, mul_comm]
  exact (ep_pow hz i 2).symm

lemma ep_red8 (hz : IsPrimitiveRoot ζ 8) (i : ZMod 8) :
    ep ζ i ^ 2 = ep (ζ^2) (red8 i) := by
  rw [red8_val, ep_nat (IsPrimitiveRoot.pow (by decide) hz (show 8 = 2*4 by decide)),ep,
    ← pow_mul,← pow_mul,Nat.mul_comm]

def coc (a u : G → ZMod 4) (w b : G → ZMod 2) (s t : G) :=
  a s * u t + twice (w s * b t)

lemma coc_law {a u : G → ZMod 4} {w b : G → ZMod 2}
    (ha : Key a) (hu : Key u) (hw : Key w) (hb : Key b) (s t r : G) :
    coc a u w b t r + coc a u w b s (t*r) = coc a u w b (s*t) r + coc a u w b s t := by
  simp only [coc,ha s t,hu t r,hw s t,hb t r,add_mul,mul_add,twice_add]
  abel

lemma bit_eq (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma stein_cochain [CharZero L] (p q : Gal(L/F) → ZMod 2) (hp : Key p)
    (x z y : L) (hz : z ≠ 0) (hsq : z^2 = 1-x^2) (hy : y^2 = 1+x)
    (h1 : ∀ s, s x = ep (-1) (p s) * x) (h2 : ∀ s, s z = ep (-1) (q s) * z) :
    ∃ f : Gal(L/F) → ZMod 2, ∀ s t, f (s*t) = f s + f t + q s * p t := by
  have hneg : IsPrimitiveRoot (-1:L) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have hy0 : y ≠ 0 := by
    intro he
    apply (pow_ne_zero 2 hz)
    rw [hsq,show 1-x^2 = (1+x)*(1-x) by ring,← hy,he]
    simp
  let R : ZMod 2 → L := fun i => if i = 0 then y else z / y
  have hR (i : ZMod 2) : R i ≠ 0 := by
    unfold R; split <;> simp [hy0,hz]
  have hn (s : Gal(L/F)) : (s y)^2 = (R (p s))^2 := by
    rw [← map_pow, hy,map_add,map_one,h1]
    rcases bit_eq (p s) with he|he
    · simp [he,ep,R,hy]
    · rw [he, show R 1 = z/y by simp [R],div_pow,eq_div_iff (pow_ne_zero 2 hy0),hy,hsq]
      norm_num [ep, show (1:ZMod 2).val=1 by decide]
      <;> ring
  choose f hf using fun s => ep_exists hneg (hR _) (hn s)
  have hh (s : Gal(L/F)) (i : ZMod 2) :
      s (R i) = ep (-1) (f s + q s * i) * R (p s + i) := by
    rcases bit_eq i with rfl|rfl
    · simp only [mul_zero, add_zero]; exact hf s
    · have hs : ep (-1:L) (f s) ^ 2 = 1 := ep_root hneg _
      have he : ep (-1:L) (f s) ≠ 0 := ep_ne hneg _
      rw [mul_one,ep_add hneg,show R 1 = z/y by simp [R],map_div₀,h2,hf]
      have heq : R (p s+1) = z / R (p s) := by
        rcases bit_eq (p s) with h|h
        · simp [R,h]
        · simp [R,h,show (1:ZMod 2)+1 = 0 by decide,hz]
      rw [heq,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,
        inv_eq_of_mul_eq_one_right (show ep (-1:L) (f s) * ep (-1:L) (f s) = 1 from (sq _).symm.trans hs)]
      ring
  refine ⟨f,fun s t => ep_inj hneg (mul_right_cancel₀ (hR (p (s*t))) ?_)⟩
  rw [← hf, AlgEquiv.mul_apply,hf t, map_mul,hh,hp, ep_add hneg,ep_add hneg,ep_add hneg]
  simp only [ep,map_pow,map_neg,map_one]
  ring


lemma cochain_calc {a u : G → ZMod 4} {w b : G → ZMod 2} (ha : Key a) (hw : Key w)
    (v : G → ZMod 8) (hv : Key v) (hvu : ∀ g, red8 (v g) = u g)
    (f : G → ZMod 2) (hf : ∀ s t, f (s*t) = f s + f t + b s * red (u t)) :
    ∃ d : G → G → ZMod 4, ∀ s t r, coc a u w b s t * u r =
      d t r - d (s*t) r + d s (t*r) - d s t := by
  refine ⟨fun s t => a s * binom (v t) + twice (w s * f t),fun s t r => ?_⟩
  simp only [coc,ha s t,hw s t,hv t r,hf t r,binom_add,hvu,add_mul,mul_add,
    ← mul_assoc (w s) (b t),twice_add,twice_mul]
  ring


lemma Key.comp {A H : Type} [Add A] [Group H] {g : G → A}
    (h : Key g) (r : H →* G) : Key (fun x => g (r x)) := fun s t => by dsimp only; rw [map_mul,h]

lemma map_ep {R : Type} [Field R] (f : L →+* R) (z : L) (i : ZMod m) :
    f (ep z i) = ep (f z) i := map_pow _ _ _

set_option maxHeartbeats 600000 in
lemma cup_vanish [FiniteDimensional F L] [IsGalois F L] [CharZero F]
    (η y z t : L) (c : F)
    (hη : IsPrimitiveRoot η 8) (hf : ∀ g : Gal(L/F), g η = η)
    (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (htf : ∀ g : Gal(L/F), g t = t)
    (hy4 : y^4 = algebraMap F L c) (hz2 : z^2 = 1 - (y^2/t)^2)
    (a u : Gal(L/F) → ZMod 4) (w b : Gal(L/F) → ZMod 2) (ha : Key a) (hu : Key u)
    (hw : Key w) (hy' : ∀ g, g y = ep (η^2) (u g) * y)
    (hz' : ∀ g, g z = ep (-1) (b g) * z) :
    CupProductVanishes (η^2) (fun _ => 1) (coc a u w b) c := by
  let x := y^2/t
  have hi : IsPrimitiveRoot (η^2) 4 := IsPrimitiveRoot.pow (by decide) hη rfl
  obtain ⟨E,fE,aE,aL,hS,dE,nE,Y,hY⟩ := normal_roots F (m := 2)
    (fun i : Bool => if i then y else 1 + x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsGalois F E := by constructor
  let j := algebraMap L E
  have hj := j.injective
  have hi' := hi.map_of_injective hj
  have hη' := hη.map_of_injective hj
  let r : Gal(E/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hr (s : Gal(E/F)) (x : L) : j (r s x) = s (j x) := s.restrictNormal_commutes L x
  have hjy : j y ≠ 0 := (map_ne_zero j).mpr hy
  have hyE : (Y true)^2 = j y := hY true
  have hyE0 : Y true ≠ 0 := by
    intro he; apply hjy; rw [← hyE,he]; norm_num
  have h8 : Y true ^ 8 = algebraMap F E c := by
    rw [show 8 = 2*4 by decide,pow_mul,hyE,← map_pow,hy4]; exact
      (IsScalarTower.algebraMap_apply F L E c).symm
  obtain ⟨v,hv,hv'⟩ := key_exists hη' (fun s : Gal(E/F) => by rw [← hr,hf]) hyE0 (by
    intro s; rw [← map_pow,h8,s.commutes])
  have hred (s : Gal(E/F)) : red8 (v s) = u (r s) := by
    apply ep_inj hi'
    apply mul_right_cancel₀ hjy
    rw [map_pow,← ep_red8 hη',← map_pow j,← map_ep j _ (u _),← map_mul,← hy',hr,← hyE,
      map_pow,hv',mul_pow]
  have hx (s : Gal(E/F)) : s (j x) = ep (-1) (red (u (r s))) * j x := by
    have h : r s x = ep (-1) (red (u (r s))) * x := by
      unfold x
      rw [map_div₀,map_pow,htf,hy',mul_pow,ep_red hi,mul_div_assoc]
    rw [← hr,h,map_mul,map_ep,map_neg,map_one]
  have hzE (s : Gal(E/F)) : s (j z) = ep (-1) (b (r s)) * j z := by
    rw [← hr,hz',map_mul,map_ep,map_neg,map_one]
  obtain ⟨f,hf'⟩ := stein_cochain (fun s => red (u (r s))) (fun s => b (r s)) (by
    intro s t; dsimp only; rw [map_mul,hu,map_add]) (j x) (j z) (Y false) ((map_ne_zero j).mpr hz)
    (by rw [← map_pow,hz2,map_sub,map_one,map_pow]) (by simpa [j] using hY false) hx hzE
  obtain ⟨d,hd⟩ := cochain_calc (b := fun s => b (r s)) (ha.comp r) (hw.comp r)
    v hv hred f hf'
  refine ⟨E,fE,aE,aL,hS,dE,inferInstance,r,j y,fun s => u (r s),d,hr,?_,?_,?_⟩
  · rw [← map_pow,hy4]; exact (IsScalarTower.algebraMap_apply F L E c).symm
  · intro s
    rw [← hr,hy',map_mul,map_ep]; rfl
  · intro s t z
    simpa only [one_mul,one_pow,coc] using hd s t z

end Logs

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Use matrices with a common projective semilinear multiplier.
-- A nonzero invariant kernel contains a split copy of the division model.
-- The invariant maps are obtained by averaging with a varying scalar.
section Projective
open Matrix
variable {k K I J D : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] [DecidableEq J] [DecidableEq D]
    {q : Gal(K/k) → Gal(K/k) → K}

structure Proj (q : Gal(K/k) → Gal(K/k) → K) (I : Type)
    [Fintype I] [DecidableEq I] where
  m : Gal(K/k) → Matrix I I K
  nz : ∀ g h, q g h ≠ 0
  one : m 1 = 1
  mul : ∀ g h, m g * (m h).map g = q g h • m (g*h)

namespace Proj
variable (S : Proj q I) (T : Proj q J) (U : Proj q D)
def Fixed (A : Matrix J I K) := ∀ g, T.m g * A.map g = A * S.m g

def Division : Prop := ∀ A, S.Fixed S A → A ≠ 0 → A.det ≠ 0

lemma inv_h (g : Gal(K/k)) : IsUnit (S.m g).det := by
  have h := congrArg Matrix.det (S.mul g g⁻¹)
  rw [mul_inv_cancel, S.one,det_mul, det_smul,det_one, mul_one] at h
  exact isUnit_of_mul_isUnit_left (h.symm ▸ (isUnit_iff_ne_zero.mpr
    (pow_ne_zero (Fintype.card I) (S.nz g g⁻¹))))

noncomputable def twistM (g : Gal(K/k)) (A : Matrix J I K) :=
  T.m g * A.map g * (S.m g)⁻¹

lemma untwist (g : Gal(K/k)) (A : Matrix J I K) :
    S.twistM T g A * S.m g = T.m g * A.map g :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (S.inv_h g)

lemma twist_mul (g h : Gal(K/k)) (A : Matrix J I K) :
    S.twistM T g (S.twistM T h A) = S.twistM T (g*h) A := by
  suffices S.twistM T g (S.twistM T h A) * (S.m g * (S.m h).map g) =
      S.twistM T (g*h) A * (S.m g * (S.m h).map g) by
    rw [S.mul,Matrix.mul_smul, Matrix.mul_smul] at this
    have e := smul_right_injective (Matrix J I K) (S.nz g h) this
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ (S.inv_h (g*h))] using
      congrArg (fun X : Matrix J I K => X * (S.m (g*h))⁻¹) e
  have he : (A.map h).map g = A.map (g*h) := rfl
  rw [← Matrix.mul_assoc, untwist, Matrix.mul_assoc, ← Matrix.map_mul,untwist,Matrix.map_mul,
    he, ← Matrix.mul_assoc,T.mul, Matrix.smul_mul, S.mul, Matrix.mul_smul,untwist]

lemma twist_one (A : Matrix J I K) : S.twistM T 1 A = A := by
  have h := S.untwist T 1 A
  rw [S.one,T.one,Matrix.mul_one,Matrix.one_mul] at h
  exact h

lemma twist_smul (g : Gal(K/k)) (x : K) (A : Matrix J I K) :
    S.twistM T g (x • A) = g x • S.twistM T g A := by
  have he : (x • A).map g = g x • A.map g := by ext; simp
  rw [twistM,he,Matrix.mul_smul,Matrix.smul_mul,twistM]

noncomputable def av (A : Matrix J I K) := ∑ g, S.twistM T g A

lemma av_fix (A : Matrix J I K) : S.Fixed T (S.av T A) := by
  intro g
  have he : (S.av T A).map g = ∑ h, (S.twistM T h A).map g := by
    ext
    simp [av,Matrix.sum_apply]
  rw [he,Matrix.mul_sum,av,Matrix.sum_mul]
  refine Fintype.sum_bijective (fun h => g*h) (Group.mulLeft_bijective g) _ _ ?_
  intro h
  rw [← twist_mul,untwist]

lemma nonzero_sum {M N : Type} (C : Gal(K/k) → Matrix M N K) (hc : C 1 ≠ 0) :
    ∃ x : K, ∑ g, g x • C g ≠ 0 := by
  by_contra! hx
  have li : LinearIndependent K (fun f : Gal(K/k) => (f : K → K)) :=
    LinearIndependent.comp (ι' := Gal(K/k)) (linearIndependent_monoidHom K K)
      (fun f => f) (fun x y h => by ext; exact DFunLike.ext_iff.1 h _)
  apply hc
  ext i j
  have h : ∑ g, C g i j • (g : K → K) = 0 := by
    funext x
    simpa [Matrix.sum_apply, Finset.sum_apply, mul_comm] using
      congrArg (fun M => M i j) (hx x)
  exact Fintype.linearIndependent_iff.mp li _ h 1

variable {S T U}
lemma Fixed.comp {A : Matrix J I K} {B : Matrix D J K}
    (h : S.Fixed T A) (h' : T.Fixed U B) : S.Fixed U (B*A) := by
  intro g
  rw [Matrix.map_mul,← Matrix.mul_assoc,h', Matrix.mul_assoc,h, Matrix.mul_assoc]

lemma Fixed.inv {A : Matrix I I K} (h : S.Fixed S A) (ha : A.det ≠ 0) :
    S.Fixed S A⁻¹ := by
  have hu := isUnit_iff_ne_zero.mpr ha
  intro g
  calc
    _ = A⁻¹ * (A * S.m g) * (A⁻¹).map g := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    _ = _ := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul,
        Matrix.mul_nonsing_inv _ hu,Matrix.map_one,Matrix.mul_one] <;> simp

lemma kernel_copy [Nonempty I] (hS : S.Division)
    {M : Matrix J J K} (hM : T.Fixed T M) (hd : M.det = 0) :
    ∃ (A : Matrix J I K) (B : Matrix I J K),
      S.Fixed T A ∧ T.Fixed S B ∧ B * A = 1 ∧ M * A = 0 := by
  obtain ⟨v,hv,hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hd
  let A0 : Matrix J I K := Matrix.of fun j _ => v j
  have hn : A0 ≠ 0 := by
    intro h
    apply hv
    funext j
    exact congrArg (fun Y : Matrix J I K => Y j (Classical.arbitrary I)) h
  have hMA : M * A0 = 0 := by
    ext i j
    exact congrFun hv0 i
  obtain ⟨x,hx⟩ := nonzero_sum (fun g => S.twistM T g A0)
    (by rw [twist_one]; exact hn)
  let A := S.av T (x • A0)
  have hA := S.av_fix T (x • A0)
  have hn' : A ≠ 0 := by simpa only [A,av,twist_smul] using hx
  have hMA' : M * A = 0 := by
    unfold A av
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [twist_smul,Matrix.mul_smul,twistM, ← Matrix.mul_assoc,← Matrix.mul_assoc,← hM,
      Matrix.mul_assoc _ (M.map g), ← Matrix.map_mul,hMA, Matrix.map_zero, Matrix.mul_zero,
      Matrix.zero_mul,smul_zero] <;> simp
  obtain ⟨j,i,hji⟩ : ∃ j i, A j i ≠ 0 := by
    by_contra! he
    exact hn' (Matrix.ext he)
  let B0 : Matrix I J K := Matrix.of fun _ l => if j = l then 1 else 0
  have hBA : B0 * A ≠ 0 := by
    intro he
    apply hji
    simpa [Matrix.mul_apply,B0] using congrArg (fun Y : Matrix I I K => Y i i) he
  obtain ⟨y,hy⟩ := nonzero_sum (fun g => T.twistM S g B0 * A)
    (by rw [twist_one]; exact hBA)
  let B := T.av S (y • B0)
  have hB := T.av_fix S (y • B0)
  have hBA' : B * A ≠ 0 := by
    simpa only [B,av,Matrix.sum_mul,twist_smul,Matrix.smul_mul] using hy
  have hD := hA.comp hB
  have hdet := hS (B*A) hD hBA'
  refine ⟨A,(B*A)⁻¹*B,hA,hB.comp (hD.inv hdet),?_,hMA'⟩
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]

end Proj

lemma det_cut (A : Matrix J I K) (B : Matrix I J K)
    (h : B*A = 1) (x : K) :
    (1 + (x-1) • (A*B)).det = x ^ Fintype.card I := by
  rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul,h,
    sub_smul, one_smul,add_sub_cancel,det_smul,det_one,mul_one]

end Projective

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- For a singular constant coefficient, divide the kernel summand by
-- the parameter to the power e. The determinant order drops by exactly
-- e times the dimension of the division model. Iterate until order zero.
section Val
open Matrix HahnSeries
variable {K J I : Type} [Field K]

noncomputable def slice (n : ℤ) (M : Matrix J I (LaurentSeries K)) : Matrix J I K :=
  M.map fun x => x.coeff n

def Low (M : Matrix J I (LaurentSeries K)) : Prop := ∀ n : ℤ, n < 0 → slice n M = 0

noncomputable def cmat (A : Matrix J I K) : Matrix J I (LaurentSeries K) := A.map C

lemma slice_smul (n r : ℤ) (M : Matrix J I (LaurentSeries K)) :
    slice n ((single r 1 : LaurentSeries K) • M) = slice (n-r) M := by
  ext i j
  simp [slice,smul_eq_mul,coeff_single_mul]

lemma slice_add (n : ℤ) (M N : Matrix J I (LaurentSeries K)) :
    slice n (M+N) = slice n M + slice n N := by
  ext; simp [slice]
lemma slice_sub (n : ℤ) (M N : Matrix J I (LaurentSeries K)) :
    slice n (M-N) = slice n M - slice n N := by
  ext; simp [slice]

lemma slice_mul {L : Type} [Fintype I] (n : ℤ)
    (M : Matrix J I (LaurentSeries K)) (B : Matrix I L K) :
    slice n (M * cmat B) = slice n M * B := by
  ext; simp [slice,cmat, Matrix.mul_apply,coeff_sum,C_apply]

lemma slice_mul_left {L : Type} [Fintype J] (n : ℤ)
    (B : Matrix L J K) (M : Matrix J I (LaurentSeries K)) :
    slice n (cmat B * M) = B * slice n M := by
  ext; simp [slice,cmat, Matrix.mul_apply,coeff_sum,C_apply,coeff_single_zero_mul]

lemma slice_coeff (n : ℤ) (M : Matrix J I (LaurentSeries K)) (i : J) (j : I) :
    slice n M i j = (M i j).coeff n := rfl

variable [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

lemma low_det {M : Matrix J J (LaurentSeries K)} (hl : Low M)
    (hM : M.det ≠ 0) : 0 ≤ M.det.order ∧ M.det.coeff 0 = (slice 0 M).det := by
  let f : PowerSeries K →+* LaurentSeries K := ofPowerSeries ℤ K
  let B : Matrix J J (PowerSeries K) := M.map fun x => PowerSeries.mk fun i => x.coeff i
  have he : M = B.map f := by
    ext i j n
    change (M i j).coeff n = ((B i j : PowerSeries K) : LaurentSeries K).coeff n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact congrArg (fun N : Matrix J J K => N i j) (hl n h)
    · simp [B, Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt h)]
  have hdet : M.det = f B.det := by rw [he]; exact (f.map_det B).symm
  have hh : slice 0 M = B.map PowerSeries.constantCoeff := by
    ext; simp [slice,B,← PowerSeries.coeff_zero_eq_constantCoeff]
  constructor
  · by_contra! hn
    apply hM
    rw [← coeff_order_eq_zero]
    conv_lhs => lhs; rw [hdet]
    exact (PowerSeries.coeff_coe B.det _).trans (if_pos hn)
  · rw [hh, hdet]
    refine Eq.trans ?_ (PowerSeries.constantCoeff.map_det B)
    exact (PowerSeries.coeff_coe B.det 0).trans (by simp)

variable {k : Type} [Field k] [Algebra k K] [FiniteDimensional k K]
    {q : Gal(K/k) → Gal(K/k) → K}

def Stable (T : Proj q J) (e : ℤ) (M : Matrix J J (LaurentSeries K)) : Prop :=
  ∀ n : ℤ, T.Fixed T (slice n M) ∧ (¬ e ∣ n → slice n M = 0)

noncomputable def cut (e : ℤ) (M : Matrix J J (LaurentSeries K)) (P : Matrix J J K) :=
  M + ((single (-e) 1 : LaurentSeries K) • (M * cmat P) - M * cmat P)

lemma slice_cut (n e : ℤ) (M : Matrix J J (LaurentSeries K)) (P : Matrix J J K) :
    slice n (cut e M P) =
    slice n M + (slice (n+e) M * P - slice n M * P) := by
  rw [cut,slice_add,slice_sub,slice_smul,sub_neg_eq_add,slice_mul,slice_mul]

lemma Stable.cut_step {T : Proj q J} {e : ℤ} {M : Matrix J J (LaurentSeries K)}
    (hs : Stable T e M) {P : Matrix J J K} (hp : T.Fixed T P) :
    Stable T e (cut e M P) := by
  intro n
  rw [slice_cut]
  constructor
  · intro g
    rw [Matrix.map_add,Matrix.map_sub, Matrix.mul_add, Matrix.mul_sub, (hs n).1 g,
      (hp.comp (hs _).1) g, (hp.comp (hs _).1) g, Matrix.add_mul,Matrix.sub_mul] <;> simp
  · intro hn
    rw [(hs n).2 hn,(hs (n+e)).2 (fun h => hn ((dvd_add_left (dvd_refl e)).mp h))]
    simp

lemma Low.cut_step {T : Proj q J} {e : ℤ} {M : Matrix J J (LaurentSeries K)}
    (hl : Low M) (hs : Stable T e M) {P : Matrix J J K} (hp : slice 0 M * P = 0) :
    Low (cut e M P) := by
  intro n hn
  have h : slice (n+e) M * P = 0 := by
    rcases lt_trichotomy (n+e) 0 with h | h | h
    · rw [hl _ h, Matrix.zero_mul]
    · rwa [h]
    · rw [(hs _).2 (fun he => by
        have := Int.natAbs_le_of_dvd_ne_zero he (ne_of_gt h)
        omega),Matrix.zero_mul]
  rw [slice_cut, hl _ hn,h,Matrix.zero_mul,sub_zero,add_zero]

lemma cut_det (e : ℤ) (M : Matrix J J (LaurentSeries K)) (A : Matrix J I K)
    (B : Matrix I J K) (h : B * A = 1) :
    (cut e M (A * B)).det = M.det * (single (-e) 1) ^ Fintype.card I := by
  have h1 : cmat B * cmat A = 1 := by rw [cmat,cmat, ← Matrix.map_mul,h, Matrix.map_one] <;> simp
  rw [← det_cut (cmat A) (cmat B) h1, ← det_mul,Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    sub_smul, one_smul,cut,cmat,Matrix.map_mul]
  rfl


lemma div_integral [Nonempty I] {S : Proj q I} {T : Proj q J} {e : ℤ}
    (he : 0 < e) (hd : S.Division) (n : ℕ) (M : Matrix J J (LaurentSeries K))
    (hs : Stable T e M) (hl : Low M) (hn : M.det.order < n) (hm : M.det ≠ 0) :
    e * (Fintype.card I : ℤ) ∣ M.det.order := by
  induction n generalizing M with
  | zero =>
    have := (low_det hl hm).1
    omega
  | succ n ih =>
    have hc := low_det hl hm
    by_cases h0 : M.det.order = 0
    · rw [h0]; exact dvd_zero _
    have hz : (slice 0 M).det = 0 := by
      rw [← hc.2]
      exact coeff_eq_zero_of_lt_order (by omega)
    obtain ⟨A,B,hA,hB,hBA,hMA⟩ := Proj.kernel_copy hd (hs 0).1 hz
    let N := cut e M (A*B)
    have h1 : N.det ≠ 0 := by
      unfold N
      rw [ cut_det _ _ _ _ hBA]
      exact mul_ne_zero hm (pow_ne_zero _ (single_ne_zero one_ne_zero))
    have h2 : N.det.order = M.det.order - e * (Fintype.card I : ℤ) := by
      unfold N
      rw [cut_det _ _ _ _ hBA, HahnSeries.order_mul hm
        (pow_ne_zero _ (single_ne_zero one_ne_zero)), order_pow, order_single one_ne_zero,
        nsmul_eq_mul]
      ring
    have hp : 0 < e * (Fintype.card I : ℤ) := mul_pos he (by exact_mod_cast Fintype.card_pos)
    have H := ih N (hs.cut_step (hB.comp hA)) (hl.cut_step hs (by rw [← Matrix.mul_assoc,hMA,
      Matrix.zero_mul])) (by omega) h1
    rw [h2] at H
    exact (dvd_sub_left (dvd_refl _)).mp H

lemma div_order [Nonempty I] {S : Proj q I} {T : Proj q J} {e : ℤ}
    (he : 0 < e) (hd : S.Division) (M : Matrix J J (LaurentSeries K))
    (hs : Stable T e M) (hm : M.det ≠ 0) :
    e * (Fintype.card I : ℤ) ∣ M.det.order := by
  let d := e * (Fintype.card I : ℤ)
  have hd0 : 0 < d := mul_pos he (by exact_mod_cast Fintype.card_pos)
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : J × J => (M ij.1 ij.2).order)).bddBelow
  let r : ℤ := d * |b|
  have hr : -b ≤ r := by
    exact (neg_le_abs b).trans (le_mul_of_one_le_left (abs_nonneg b) (by omega : 1 ≤ d))
  have hdr : d ∣ r := dvd_mul_right _ _
  have her : e ∣ r := (dvd_mul_right _ _).trans hdr
  let N := (single r 1 : LaurentSeries K) • M
  have hl : Low N := by
    intro n hn
    unfold N
    rw [slice_smul]
    ext i j
    have hij : b ≤ (M i j).order := hb (Set.mem_range_self (i,j))
    exact coeff_eq_zero_of_lt_order (by omega)
  have hs' : Stable T e N := by
    intro n
    unfold N
    rw [slice_smul]
    exact ⟨(hs _).1, fun h => (hs _).2 (fun he' => h ((dvd_sub_left her).mp he'))⟩
  have h1 : N.det ≠ 0 := by
    unfold N
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (single_ne_zero one_ne_zero)) hm
  have h := div_integral he hd (N.det.order.natAbs+1) N hs' hl (by omega) h1
  unfold N at h
  rw [det_smul,HahnSeries.order_mul (pow_ne_zero _ (single_ne_zero one_ne_zero)) hm,
    order_pow,order_single one_ne_zero,nsmul_eq_mul] at h
  exact (dvd_add_right (dvd_mul_of_dvd_right hdr _)).mp h

end Val

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- For the doubled class and the split class, inertia acts by an involution.
-- Rescale one eigenspace by s to make all Laurent exponents even.
section Parity
open Matrix HahnSeries
variable {k K J I : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {q : Gal(K/k) → Gal(K/k) → K} {T : Proj q J} {S : Proj q I}

lemma Proj.Fixed.add {X Y : Matrix J J K} (h : T.Fixed T X) (h' : T.Fixed T Y) :
    T.Fixed T (X+Y) := by
  intro g
  rw [Matrix.map_add,Matrix.mul_add,h g,h' g,Matrix.add_mul] <;> simp

lemma Proj.Fixed.sub {X Y : Matrix J J K} (h : T.Fixed T X) (h' : T.Fixed T Y) :
    T.Fixed T (X-Y) := by
  intro g
  rw [Matrix.map_sub,Matrix.mul_sub,h g,h' g,Matrix.sub_mul] <;> simp

lemma Proj.fixed_one (T : Proj q J) : T.Fixed T 1 := by
  intro g
  rw [Matrix.map_one,Matrix.mul_one, Matrix.one_mul] <;> simp

noncomputable def par (E : Matrix J J K) (M : Matrix J J (LaurentSeries K)) :=
  let U := cmat E
  let V := cmat (1-E)
  V * M * V + U * M * U +
    (single 1 1 : LaurentSeries K) • (U * M * V) +
    (single (-1) 1 : LaurentSeries K) • (V * M * U)

lemma det_par (E : Matrix J J K) (he : E * E = E) (M : Matrix J J (LaurentSeries K)) :
    (par E M).det = M.det := by
  let U := cmat E
  let V := cmat (1-E)
  have h : U*U = U := by unfold U cmat; rw [← Matrix.map_mul,he]
  have hv : V = 1 - U := by unfold V U cmat; rw [Matrix.map_sub,Matrix.map_one] <;> simp
  let s := (single 1 1 : LaurentSeries K)
  let t := (single (-1) 1 : LaurentSeries K)
  have hst : s * t = 1 := by simp [s,t,single_mul_single]
  have huv : (V + s • U) * (V + t • U) = 1 := by
    rw [Matrix.add_mul,Matrix.mul_add, Matrix.mul_add,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hst,one_smul,h,hv]
    simp [Matrix.mul_sub,Matrix.sub_mul,h]
  have hm : par E M = (V + s • U) * M * (V + t • U) := by
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul,hst,one_smul]
    change V*M*V + U*M*U + s • (U*M*V) + t • (V*M*U) = _
    abel
  rw [hm,det_mul,det_mul,mul_right_comm,← det_mul,huv,det_one,one_mul]

lemma slice_par (n : ℤ) (E : Matrix J J K) (M : Matrix J J (LaurentSeries K)) :
    slice n (par E M) =
    (1-E) * slice n M * (1-E) + E * slice n M * E +
      E * slice (n-1) M * (1-E) + (1-E) * slice (n+1) M * E := by
  simp only [par,slice_add,slice_smul,slice_mul,slice_mul_left,sub_neg_eq_add]

variable [CharZero K]

lemma parity_order [Nonempty I] (hd : S.Division) (M : Matrix J J (LaurentSeries K))
    (P : Matrix J J K) (hp : T.Fixed T P) (hp2 : P * P = 1)
    (hs : ∀ n, T.Fixed T (slice n M))
    (hr : ∀ n, P * slice n M = (if 2 ∣ n then slice n M else -slice n M) * P)
    (hm : M.det ≠ 0) :
    (2 : ℤ) * Fintype.card I ∣ M.det.order := by
  let E := (2 : K)⁻¹ • ((1 : Matrix J J K) - P)
  have hE : T.Fixed T E := by
    intro g
    have e : E.map g = (2 : K)⁻¹ • ((1-P).map g) := by ext; simp [E, map_ofNat]
    rw [e,Matrix.mul_smul,(T.fixed_one.sub hp) g]
    exact (Matrix.smul_mul _ _ _).symm
  have hV := T.fixed_one.sub hE
  have d2 (X : Matrix J J K) : (2:K)⁻¹ • (X+X) = X := by
    rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]
  have hEE : E * E = E := by
    have h1 : E * P = -E := by
      unfold E
      rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,hp2,← smul_neg,neg_sub]
    calc
      _ = (2 : K)⁻¹ • (E * (1 - P)) := Matrix.mul_smul _ _ _
      _ = E := by rw [Matrix.mul_sub,Matrix.mul_one,h1,sub_neg_eq_add,d2]
  have h0 (n : ℤ) (h : 2 ∣ n) : E * slice n M = slice n M * E := by
    unfold E
    rw [Matrix.smul_mul,Matrix.mul_smul, Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,
        Matrix.mul_one,hr n,if_pos h]
  have h1 (n : ℤ) (h : ¬ 2 ∣ n) : E * slice n M = slice n M * (1-E) := by
    rw [Matrix.mul_sub, Matrix.mul_one, eq_sub_iff_add_eq]
    unfold E
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.sub_mul,
      Matrix.mul_sub,Matrix.one_mul, Matrix.mul_one,hr n,if_neg h,Matrix.neg_mul]
    rw [sub_neg_eq_add, add_add_sub_cancel,d2]
  have hN : Stable T 2 (par E M) := by
    intro n
    rw [slice_par]
    constructor
    · exact (((hV.comp ((hs n).comp hV)).add (hE.comp ((hs n).comp hE))).add
        (hV.comp ((hs (n-1)).comp hE))).add (hE.comp ((hs (n+1)).comp hV))
    · intro h
      have hV1 : (1-E) * slice n M = slice n M * E := by
        rw [Matrix.sub_mul,Matrix.one_mul,h1 n h,Matrix.mul_sub,Matrix.mul_one,sub_sub_cancel]
      have hV0 : (1-E) * slice (n+1) M = slice (n+1) M * (1-E) := by
        rw [Matrix.sub_mul, Matrix.one_mul,h0 _ (by omega),Matrix.mul_sub,Matrix.mul_one]
      have e1 : E * (1-E) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hEE,sub_self]
      have e2 : (1-E) * E = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hEE,sub_self]
      rw [hV1,h1 _ h,h0 _ (by omega),hV0]
      simp only [Matrix.mul_assoc, e1,e2,Matrix.mul_zero, add_zero]
  rw [← det_par E hEE M] at hm ⊢
  exact div_order (by decide) hd _ hN hm

end Parity

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Embed k((t)) into K((s)) by t ↦ s². Construct the coefficient action
-- and inertia s ↦ -s, and check the required finite Galois hypotheses.
section Ram
open HahnSeries Finset
variable {k K : Type} [Field k] [Field K]

noncomputable def doubleAdd : ℤ →+ ℤ where
  toFun n := 2*n
  map_zero' := by simp
  map_add' _ _ := by ring

lemma doubleInj : Function.Injective doubleAdd := by
  intro i j h
  change 2*i = 2*j at h
  omega

lemma doubleLe (i j : ℤ) : doubleAdd i ≤ doubleAdd j ↔ i ≤ j := by
  change 2*i ≤ 2*j ↔ _
  omega

noncomputable def coeffHom (f : k →+* K) : LaurentSeries k →+* LaurentSeries K where
  toFun x := x.map f
  map_one' := by ext i; by_cases hi : i = 0 <;> simp [coeff_one,hi]
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

variable [Algebra k K]

noncomputable def ramMap (k K : Type) [Field k] [Field K] [Algebra k K] :
    LaurentSeries k →+* LaurentSeries K :=
  (embDomainRingHom doubleAdd doubleInj doubleLe).comp (coeffHom (algebraMap k K))

lemma ramMap_coeff (x : LaurentSeries k) (n : ℤ) :
    (ramMap k K x).coeff (2*n) = algebraMap k K (x.coeff n) :=
  embDomain_mk_coeff (f := doubleAdd) doubleInj doubleLe (x := x.map (algebraMap k K)) (a := n)
lemma ramMap_odd (x : LaurentSeries k) {n : ℤ} (hn : ¬2 ∣ n) :
    (ramMap k K x).coeff n = 0 :=
  embDomain_of_notMem_range (f := ⟨⟨doubleAdd,doubleInj⟩,doubleLe _ _⟩)
    (x := x.map (algebraMap k K)) (by rintro ⟨a,ha⟩; exact hn ⟨a,ha.symm⟩)

lemma ramMap_C (x : k) : ramMap k K (C x) = C (algebraMap k K x) := by
  change embDomainRingHom doubleAdd doubleInj doubleLe ((C x).map (algebraMap k K)) = _
  rw [map_C,embDomainRingHom_C]

lemma ramMap_s : ramMap k K (single 1 1) = single 2 1 := by
  ext n
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [ramMap_coeff,coeff_single,coeff_single]
    split_ifs <;> (try simp) <;> omega
  · rw [ramMap_odd _ hn, coeff_single_of_ne (by omega)]

noncomputable def minusSeries (x : LaurentSeries K) : LaurentSeries K where
  coeff n := if 2 ∣ n then x.coeff n else - x.coeff n
  isPWO_support' := x.isPWO_support.mono (by
    intro i; simp only [Function.mem_support, mem_support]; split_ifs <;> simp)

lemma minus_coeff (x : LaurentSeries K) (n : ℤ) :
    (minusSeries x).coeff n = if 2 ∣ n then x.coeff n else -x.coeff n := rfl

lemma minus_support (x : LaurentSeries K) : (minusSeries x).support = x.support := by
  ext i; simp only [mem_support,minus_coeff]; split_ifs <;> simp

lemma minus_mul (x y : LaurentSeries K) :
    minusSeries (x*y) = minusSeries x * minusSeries y := by
  ext n
  rw [minus_coeff,coeff_mul, coeff_mul]
  have h : Finset.antidiagonal (minusSeries x).isPWO_support (minusSeries y).isPWO_support n =
      Finset.antidiagonal x.isPWO_support y.isPWO_support n := by
    ext p; simp only [Finset.mem_antidiagonal,minus_support]
  rw [h]
  split_ifs with hn
  · refine sum_congr rfl fun p hp => ?_
    have hpn := (Finset.mem_antidiagonal.mp hp).2.2
    rw [minus_coeff,minus_coeff]
    split_ifs <;> (try simp) <;> omega
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hpn := (Finset.mem_antidiagonal.mp hp).2.2
    rw [minus_coeff,minus_coeff]
    split_ifs <;> (try simp) <;> omega


variable [Algebra (LaurentSeries k) (LaurentSeries K)]
    (hr : algebraMap (LaurentSeries k) (LaurentSeries K) = ramMap k K)

include hr in
noncomputable def liftCoeff (g : Gal(K/k)) : Gal((LaurentSeries K)/(LaurentSeries k)) where
  toFun x := x.map g
  invFun x := x.map g.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := HahnSeries.map_mul g.toRingEquiv.toRingHom.toNonUnitalRingHom
  commutes' x := by
    ext n
    rw [hr]
    by_cases hn : 2 ∣ n
    · obtain ⟨m,rfl⟩ := hn
      simp [ramMap_coeff]
    · simp [ramMap_odd _ hn]

include hr in
noncomputable def liftH : Gal(K/k) →* Gal((LaurentSeries K)/(LaurentSeries k)) where
  toFun := liftCoeff hr
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

include hr in
noncomputable def inertia : Gal((LaurentSeries K)/(LaurentSeries k)) where
  toFun := minusSeries
  invFun := minusSeries
  left_inv x := by ext n; simp only [minus_coeff]; split_ifs <;> simp
  right_inv x := by ext n; simp only [minus_coeff]; split_ifs <;> simp
  map_add' x y := by ext n; simp only [minus_coeff,coeff_add]; split_ifs <;> simp [add_comm]
  map_mul' := minus_mul
  commutes' x := by
    ext n
    rw [hr,minus_coeff]
    split_ifs with hn
    · rfl
    · simp [ramMap_odd _ hn]

include hr
lemma liftH_coeff (g : Gal(K/k)) (x : LaurentSeries K) (n : ℤ) :
    (liftH hr g x).coeff n = g (x.coeff n) := rfl

lemma inertia_coeff (x : LaurentSeries K) (n : ℤ) :
    (inertia hr x).coeff n = if 2 ∣ n then x.coeff n else -x.coeff n := rfl

lemma inertia_sq : inertia hr * inertia hr = 1 := by
  ext x n
  change (inertia hr (inertia hr x)).coeff n = x.coeff n
  rw [inertia_coeff,inertia_coeff]; split_ifs <;> simp

lemma inertia_liftH (g : Gal(K/k)) : inertia hr * liftH hr g = liftH hr g * inertia hr := by
  ext x n
  change (inertia hr (liftH hr g x)).coeff n = (liftH hr g (inertia hr x)).coeff n
  rw [inertia_coeff,liftH_coeff,liftH_coeff,inertia_coeff]; split_ifs <;> simp

lemma liftH_C (g : Gal(K/k)) (x : K) : liftH hr g (C x) = C (g x) := by
  ext n
  rw [liftH_coeff,C_apply,C_apply,coeff_single,coeff_single]; split_ifs <;> simp

lemma inertia_C (x : K) : inertia hr (C x) = C x := by
  ext n; rw [inertia_coeff,C_apply,coeff_single]
  split_ifs <;> first | rfl | simp_all | omega

lemma liftH_s (g : Gal(K/k)) : liftH hr g (single 1 1) = single 1 1 := by
  ext n; rw [liftH_coeff,coeff_single]; split_ifs <;> simp

lemma inertia_s : inertia hr (single 1 1) = -(single 1 1) := by
  ext n
  rw [inertia_coeff,coeff_neg,coeff_single]; split_ifs <;> first | rfl | simp_all | omega


variable [IsGalois k K] [FiniteDimensional k K] [CharZero K]

lemma ram_fixed (x : LaurentSeries K) (hg : ∀ g, liftH hr g x = x)
    (hi : inertia hr x = x) :
    ∃ y : LaurentSeries k, algebraMap (LaurentSeries k) (LaurentSeries K) y = x := by
  have hc (n : ℤ) : ∃ y : k, algebraMap k K y = x.coeff (2*n) := by
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro g
    rw [← liftH_coeff hr,hg]
  choose a ha using hc
  have hs : (Function.support a).IsPWO := by
    apply Set.isPWO_iff_exists_monotone_subseq.mpr
    intro f hf
    obtain ⟨u,hu⟩ := x.isPWO_support.exists_monotone_subseq
      (f := fun i => 2 * f i) (by
        intro i; rw [mem_support,← ha]
        exact (map_ne_zero (algebraMap k K)).mpr (hf i))
    exact ⟨u,fun i j hij => (doubleLe _ _).mp (hu hij)⟩
  refine ⟨⟨a,hs⟩,?_⟩
  ext n
  rw [hr]
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    rw [ramMap_coeff]; exact ha m
  · rw [ramMap_odd _ hn]
    have e := congrArg (fun y : LaurentSeries K => y.coeff n) hi
    rw [inertia_coeff,if_neg hn] at e
    exact (neg_eq_self.mp e).symm

lemma ram_gal : FiniteDimensional (LaurentSeries k) (LaurentSeries K) ∧
    IsGalois (LaurentSeries k) (LaurentSeries K) := by
  let f := liftH hr
  let t := inertia hr
  have ht : t * t = 1 := inertia_sq hr
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hf (g) : t * f g = f g * t := inertia_liftH hr g
  let H : Subgroup (Gal((LaurentSeries K)/(LaurentSeries k))) := {
    carrier := Set.range f ∪ Set.range (fun g => t * f g)
    one_mem' := Or.inl ⟨1,map_one _⟩
    mul_mem' := by
      rintro a b (⟨g,rfl⟩ | ⟨g,rfl⟩) (⟨h,rfl⟩ | ⟨h,rfl⟩)
      · exact Or.inl ⟨g*h,map_mul _ _ _⟩
      · exact Or.inr ⟨g*h,by dsimp only; rw [map_mul,← mul_assoc,hf,mul_assoc]⟩
      · exact Or.inr ⟨g*h,by dsimp only; rw [map_mul,mul_assoc]⟩
      · exact Or.inl ⟨g*h,by rw [map_mul,mul_assoc,← mul_assoc (f g), ← hf,
          mul_assoc t (f g),← mul_assoc, ht, one_mul]⟩
    inv_mem' := by
      rintro a (⟨g,rfl⟩ | ⟨g,rfl⟩)
      · exact Or.inl ⟨g⁻¹,map_inv _ _⟩
      · exact Or.inr ⟨g⁻¹,by dsimp only; rw [mul_inv_rev,ht',hf,map_inv]⟩ }
  haveI : Finite H := (Set.finite_range f |>.union (Set.finite_range (fun g => t * f g))).to_subtype
  haveI : IsGaloisGroup H (LaurentSeries k) (LaurentSeries K) := by
    refine ⟨?_,?_,⟨fun x hx => ram_fixed hr x (fun g => hx ⟨f g,Or.inl ⟨g,rfl⟩⟩)
      (hx ⟨t,Or.inr ⟨1,by dsimp only; rw [map_one,mul_one]⟩⟩)⟩⟩
    · exact ⟨fun {g h} e => Subtype.ext (AlgEquiv.ext e)⟩
    · exact ⟨fun g a b => map_smul (g.val : Gal((LaurentSeries K)/(LaurentSeries k))) a b⟩
  exact ⟨IsGaloisGroup.finiteDimensional H _ _, IsGaloisGroup.isGalois H _ _⟩
end Ram

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Write the transpose of the crossed norm matrix as an endomorphism
-- compatible with a weighted regular action.
section Mon
open Matrix
variable {I K L : Type} [Field K] [Field L] [Fintype I] [DecidableEq I]

noncomputable def mon (p : I → I) (w : I → K) : Matrix I I K :=
  Matrix.of fun i j => if i = p j then w j else 0

lemma mon_mul_r (A : Matrix I I K) (p : I → I) (w : I → K) (i j : I) :
    (A * mon p w) i j = A i (p j) * w j := by
  simp [Matrix.mul_apply,mon, mul_ite]

lemma mon_mul_l (A : Matrix I I K) (p : I → I) (hp : Function.Injective p)
    (w : I → K) (i j : I) : (mon p w * A) (p i) j = w i * A i j := by
  simp [Matrix.mul_apply,mon,ite_mul,hp.eq_iff]

lemma mon_mul (p r : I → I) (w v : I → K) :
    mon p w * mon r v = mon (fun i => p (r i)) (fun i => w (r i) * v i) := by
  ext i j; rw [mon_mul_r]; simp [mon,ite_mul]

lemma mon_map (p : I → I) (w : I → K) {F : Type} [FunLike F K L] [RingHomClass F K L]
    (g : F) : (mon p w).map g = mon p (fun i => g (w i)) := by
  ext; simp [mon,apply_ite g]

lemma mon_smul (p : I → I) (w : I → K) (x : K) :
    x • mon p w = mon p (fun i => x * w i) := by
  ext; simp [mon,mul_ite]

lemma mon_one : (mon (fun i : I => i) (fun _ => (1:K))) = 1 := by
  ext; simp [mon,Matrix.one_apply]

lemma mon_ne (p : I → I) (w : I → K) (hw : ∀ i, w i ≠ 0) [Nonempty I] :
    mon p w ≠ 0 := by
  intro h
  let i := Classical.arbitrary I
  exact hw i (by simpa [mon] using congrArg (fun X : Matrix I I K => X (p i) i) h)

end Mon

section Regular
open Matrix HahnSeries

variable {k K G : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Group G] [Fintype G] [DecidableEq G]
    {ζ : K} {a : G → G → ZMod 4}

structure NormalCoc (a : G → G → ZMod 4) : Prop where
  one : ∀ i, a 1 i = 0
  law : ∀ s t r, a t r + a s (t*r) = a (s*t) r + a s t

lemma normal_coc {a u : G → ZMod 4} {w b : G → ZMod 2}
    (ha : Key a) (hu : Key u) (hw : Key w) (hb : Key b) :
    NormalCoc (coc a u w b) :=
  ⟨fun i => by simp [coc,ha.one,hw.one,twice_zero],coc_law ha hu hw hb⟩

lemma NormalCoc.scale (h : NormalCoc a) (d : ZMod 4) :
    NormalCoc (fun s t => d * a s t) := by
  refine ⟨fun i => by rw [h.one,mul_zero],?_⟩
  intro s t r
  rw [← mul_add,← mul_add,h.law]

noncomputable def regular (hz : IsPrimitiveRoot ζ 4)
    (hf : ∀ g : Gal(K/k), g ζ = ζ) (ha : NormalCoc a) (p : Gal(K/k) →* G) :
    Proj (fun s t => ep ζ (a (p s) (p t))) G where
  m g := mon (fun i => p g * i) (fun i => ep ζ (a (p g) i))
  nz _ _ := ep_ne hz _
  one := by
    simp only [map_one,one_mul,ha.one,ep,ZMod.val_zero,pow_zero]
    exact mon_one
  mul s t := by
    rw [mon_map,mon_mul,mon_smul,map_mul]
    simp only [mul_assoc]
    congr 1
    funext i
    have he (i : ZMod 4) : s (ep ζ i) = ep ζ i := by rw [ep,map_pow,hf]
    rw [he,← ep_add hz, ← ep_add hz]
    congr 1
    rw [add_comm,ha.law,add_comm]

end Regular
section Regular
open Matrix HahnSeries
variable {K : Type} [Field K] {ζ : K}
variable {F : Type} [Field F] [Algebra F (LaurentSeries K)]
    [FiniteDimensional F (LaurentSeries K)]
    {a : Gal((LaurentSeries K)/F) → Gal((LaurentSeries K)/F) → ZMod 4}

noncomputable def cm (ζ : K)
    (a : Gal((LaurentSeries K)/F) → Gal((LaurentSeries K)/F) → ZMod 4)
    (x : Gal((LaurentSeries K)/F) → LaurentSeries K) :=
  Matrix.of fun j i : Gal((LaurentSeries K)/F) => i (x (i⁻¹ * j)) * C (ep ζ (a i (i⁻¹ * j)))

lemma cm_det (x : Gal((LaurentSeries K)/F) → LaurentSeries K) :
    (cm ζ a x).det = crossedNorm (C ζ) a x := by
  rw [← det_transpose]
  unfold crossedNorm
  congr 1
  ext i j
  simp [cm,ep]

lemma cm_action (hz : IsPrimitiveRoot ζ 4) (ha : NormalCoc a)
    (x : Gal((LaurentSeries K)/F) → LaurentSeries K)
    (s : Gal((LaurentSeries K)/F)) (hs : s (C ζ) = C ζ)
    (i j : Gal((LaurentSeries K)/F)) :
    cm ζ a x (s * i) (s * j) * C (ep ζ (a s j)) =
      C (ep ζ (a s i)) * s (cm ζ a x i j) := by
  have h := ha.law s j (j⁻¹ * i)
  rw [mul_inv_cancel_left] at h
  have he : (s * j)⁻¹ * (s * i) = j⁻¹ * i := by group
  have hw (r : ZMod 4) : s (C (ep ζ r)) = C (ep ζ r) := by
    rw [ep,map_pow,map_pow,hs]
  simp only [cm, Matrix.of_apply, he, AlgEquiv.mul_apply, map_mul s, hw]
  rw [mul_assoc, ← map_mul, ← ep_add hz, ← h, ep_add hz, map_mul]
  ring

end Regular

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- The three unpowered determinants have s-orders divisible by 8, 4
-- and 2 respectively. Raising to powers 1, 2 and 4 gives the obstruction.
section Obs
open Matrix HahnSeries

abbrev RGal (k K : Type) [Field k] [Field K]
    [Algebra (LaurentSeries k) (LaurentSeries K)] :=
  Gal((LaurentSeries K)/(LaurentSeries k))

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Algebra (LaurentSeries k) (LaurentSeries K)]
    [FiniteDimensional (LaurentSeries k) (LaurentSeries K)]
    (hr : algebraMap (LaurentSeries k) (LaurentSeries K) = ramMap k K)
    {ζ : K} {a : RGal k K → RGal k K → ZMod 4}
    (hz : IsPrimitiveRoot ζ 4) (hf : ∀ g : Gal(K/k), g ζ = ζ) (ha : NormalCoc a)

lemma cm_fixed (x : RGal k K → LaurentSeries K) (n : ℤ) :
    (regular hz hf ha (liftH hr)).Fixed (regular hz hf ha (liftH hr))
      (slice n (cm ζ a x)) := by
  intro g
  ext i j
  obtain ⟨i,rfl⟩ := (Group.mulLeft_bijective (liftH hr g)).surjective i
  simp only [regular]
  rw [mon_mul_l _ _ (Group.mulLeft_bijective _).injective,mon_mul_r,Matrix.map_apply,
    slice_coeff,slice_coeff]
  have h := congrArg (fun f : LaurentSeries K => f.coeff n)
    (cm_action hz ha x (liftH hr g) (by rw [liftH_C,hf]) i j).symm
  simpa only [C_apply,coeff_mul_single_zero,coeff_single_zero_mul,liftH_coeff] using h

variable [Fintype I] [DecidableEq I] [Nonempty I] [CharZero K]
    {S : Proj (fun g h => ep ζ (a (liftH hr g) (liftH hr h))) I}

include hz hf ha in
lemma norm_order (hS : S.Division) (x : RGal k K → LaurentSeries K)
    (hx : crossedNorm (C ζ) a x ≠ 0) :
    (Fintype.card I : ℤ) ∣ (crossedNorm (C ζ) a x).order := by
  rw [← cm_det] at hx ⊢
  have hs : Stable (regular hz hf ha (liftH hr)) 1 (cm ζ a x) :=
    fun n => ⟨cm_fixed hr hz hf ha x n,fun h => (h (one_dvd _)).elim⟩
  simpa using div_order (by decide : (0:ℤ) < 1) hS _ hs hx

include hz hf ha in
lemma even_norm_order (hS : S.Division)
    (hs : ∀ i, a (inertia hr) i = 0) (hs' : ∀ i, a i (inertia hr) = 0)
    (x : RGal k K → LaurentSeries K) (hx : crossedNorm (C ζ) a x ≠ 0) :
    (2 : ℤ) * Fintype.card I ∣ (crossedNorm (C ζ) a x).order := by
  rw [← cm_det] at hx ⊢
  let P := mon (fun i => inertia hr * i) (fun _ => (1:K))
  let T := regular hz hf ha (liftH hr)
  have hP : T.Fixed T P := by
    intro g
    simp only [T,regular,P,mon_map,mon_mul,map_one,one_mul,mul_one]
    have he (i : RGal k K) : a (liftH hr g) (inertia hr * i) = a (liftH hr g) i := by
      have h := ha.law (liftH hr g) (inertia hr) i
      have h' := ha.law (inertia hr) (liftH hr g) i
      rw [inertia_liftH] at h'
      simp only [hs,hs',zero_add,add_zero] at h h'
      exact h.trans h'.symm
    simp only [he,← mul_assoc,inertia_liftH]
  have hP2 : P * P = 1 := by
    unfold P
    rw [mon_mul]
    simp only [← mul_assoc,inertia_sq,one_mul]
    exact mon_one
  apply parity_order hS _ P hP hP2 (cm_fixed hr hz hf ha x) _ hx
  intro n
  ext i j
  obtain ⟨i,rfl⟩ := (Group.mulLeft_bijective (inertia hr)).surjective i
  unfold P
  rw [mon_mul_l _ _ (Group.mulLeft_bijective _).injective,one_mul,mon_mul_r,mul_one]
  have h := congrArg (fun y : LaurentSeries K => y.coeff n)
    (cm_action hz ha x (inertia hr) (inertia_C hr _) i j)
  simp only [hs,show ep ζ (0:ZMod 4) = 1 by simp [ep],map_one,mul_one,one_mul,inertia_coeff] at h
  split_ifs with hn <;> simp [slice_coeff,h,hn]

noncomputable def splitProj (k K : Type) [Field k] [Field K] [Algebra k K]
    [FiniteDimensional k K] : Proj (fun _ _ : Gal(K/k) => (1:K)) Unit where
  m _ := 1
  one := rfl
  nz _ _ := one_ne_zero
  mul _ _ := by rw [Matrix.map_one, Matrix.one_mul, one_smul] <;> simp

lemma splitProj_div : (splitProj k K).Division := by
  intro A _ hn
  rw [Matrix.det_unique]
  intro h
  apply hn
  ext i j
  cases i; cases j
  exact h


lemma order_product {x y z c : LaurentSeries K} (hc : c ≠ 0) (hv : c.order = 4)
    (he : c = x * y^2 * z^4)
    (hx : x ≠ 0 → 8 ∣ x.order) (hy : y ≠ 0 → 4 ∣ y.order) (hz : z ≠ 0 → 2 ∣ z.order) :
    False := by
  have hx0 : x ≠ 0 := by intro h; apply hc; rw [he,h]; simp
  have hy0 : y ≠ 0 := by intro h; apply hc; rw [he,h]; simp
  have hz0 : z ≠ 0 := by intro h; apply hc; rw [he,h]; simp
  rw [he, HahnSeries.order_mul (mul_ne_zero hx0 (pow_ne_zero 2 hy0)) (pow_ne_zero 4 hz0),
    HahnSeries.order_mul hx0 (pow_ne_zero 2 hy0), order_pow,order_pow,nsmul_eq_mul,
    nsmul_eq_mul] at hv
  norm_num at hv
  specialize hx hx0
  specialize hy hy0
  specialize hz hz0
  omega

abbrev Big := ZMod 4 × ZMod 2
abbrev Small := ZMod 2

include hz hf ha in
lemma obstruction [IsGalois (LaurentSeries k) (LaurentSeries K)]
    (hd : CohomologicalBound 2 (LaurentSeries k)) (h2 : (2:LaurentSeries k) ≠ 0)
    (hζ : ∀ σ : RGal k K, σ (C ζ) = C ζ)
    (D : Proj (fun g h => ep ζ (a (liftH hr g) (liftH hr h))) Big) (hD : D.Division)
    (Q : Proj (fun g h => ep ζ (2*a (liftH hr g) (liftH hr h))) Small) (hQ : Q.Division)
    (hs : ∀ i, 2 * a (inertia hr) i = 0) (hs' : ∀ i, 2 * a i (inertia hr) = 0)
    (c : LaurentSeries k) (hc : c ≠ 0)
    (hv : (algebraMap (LaurentSeries k) (LaurentSeries K) c).order = 4)
    (hcup : CupProductVanishes (C ζ) (fun _ => 1) a c) :
    ¬ (type_of% @OMA.S_arxiv_1904_03635_c2.main) := by
  intro hm
  have hχ : IsCyclotomicCharacter (C ζ) (fun _ : RGal k K => (1 : ZMod 4)) := by
    intro s
    rw [hζ,show (1:ZMod 4).val=1 by decide,pow_one]
  have ha' : IsTwoCocycle (fun _ => 1) a := by
    intro s t r; rw [one_mul,ha.law]
  obtain ⟨x,hx⟩ := (hm 2 Nat.prime_two (LaurentSeries k) (by simpa using h2) hd 2
    (LaurentSeries K) (C ζ) (fun _ => 1) a (hz.map_of_injective C_injective)
    hχ ha' c hc).mp hcup
  have he : algebraMap (LaurentSeries k) (LaurentSeries K) c =
      crossedNorm (C ζ) a (x 0) * crossedNorm (C ζ) (fun s t => 2 * a s t) (x 1) ^ 2 *
        crossedNorm (C ζ) (fun _ _ : RGal k K => (0:ZMod 4)) (x 2) ^ 4 := by
    change _ = ∏ j : Fin 3, crossedNorm (C ζ)
      (fun s t => (2 : ZMod 4) ^ j.val * a s t) (x j) ^ 2 ^ j.val at hx
    rw [Fin.prod_univ_three] at hx
    simpa only [Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by decide,pow_zero,pow_one,
      one_mul,show (2:ZMod 4)^2=0 by decide,zero_mul,show (2:ℕ)^2=4 by decide] using hx
  apply order_product ((map_ne_zero _).mpr hc) hv he
  · intro hu
    simpa only [show Fintype.card Big = 8 by decide, Nat.cast_ofNat] using
      norm_order hr hz hf ha hD (x 0) hu
  · intro hu
    simpa only [show Fintype.card Small = 2 by decide,Nat.cast_ofNat,show (2:ℤ)*2=4 by decide] using
      even_norm_order hr hz hf (ha.scale 2) hQ hs hs' (x 1) hu
  · intro hu
    let z := fun _ _ : RGal k K => (0:ZMod 4)
    have h0 : NormalCoc z := ⟨fun _ => rfl,fun _ _ _ => rfl⟩
    have hi' : ∃ T : Proj (fun s t => ep ζ (z (liftH hr s) (liftH hr t))) Unit,
        T.Division := by
      have hq : (fun s t => ep ζ (z (liftH hr s) (liftH hr t))) =
          (fun _ _ : Gal(K/k) => (1:K)) := by funext; simp [z,ep]
      rw [hq]
      exact ⟨splitProj k K,splitProj_div⟩
    obtain ⟨T,hT⟩ := hi'
    simpa using even_norm_order hr hz hf h0 hT (fun _ => rfl) (fun _ => rfl) (x 2) hu

end Obs

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Clock and shift matrices on Z/4 × Z/2 and on Z/2 give the two
-- constant projective models. Descent identifies their fixed endomorphisms.
section Model
open Matrix
variable {I K k : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
    [Field K] [Field k] [Algebra k K]
structure Form (I : Type) [AddCommGroup I] where
  p : I → I → ZMod 4
  add : ∀ x y z, p (x+y) z = p x z + p y z
  sym : ∀ x y, p x y = p y x
  sep : ∀ x y, (∀ i, p x i = p y i) → x = y

namespace Form
variable (d : Form I)
lemma radd (x y z : I) : d.p x (y+z) = d.p x y + d.p x z := by
  rw [d.sym,d.add,d.sym y,d.sym z]
lemma zero (x : I) : d.p 0 x = 0 := by
  have h := d.add 0 0 x
  apply add_left_cancel (a := d.p 0 x)
  simpa using h.symm
lemma rzero (x : I) : d.p x 0 = 0 := by rw [d.sym,d.zero]
lemma sub (x y z : I) : d.p (x-y) z = d.p x z - d.p y z := by
  rw [eq_sub_iff_add_eq,← d.add,sub_add_cancel]
lemma rsub (x y z : I) : d.p x (y-z) = d.p x y - d.p x z := by
  rw [d.sym,d.sub,d.sym y,d.sym z]

variable {ζ : K} (hz : IsPrimitiveRoot ζ 4)
noncomputable def char (hz : IsPrimitiveRoot ζ 4) (x : I) : Multiplicative I →* K where
  toFun t := ep ζ (d.p x t.toAdd)
  map_one' := by simp [d.rzero,ep]
  map_mul' _ _ := by rw [toAdd_mul,d.radd,ep_add hz]

include hz in
lemma char_li : LinearIndependent K (fun x => (d.char hz x : Multiplicative I → K)) := by
  apply (linearIndependent_monoidHom (Multiplicative I) K).comp
  intro x y h
  exact d.sep x y fun i => ep_inj hz (DFunLike.congr_fun h (Multiplicative.ofAdd i))

noncomputable def basisMat (ζ : K) (A U : I → K) (x : I × I) : Matrix I I K :=
  mon (fun i => i - x.1) (fun i => A x.1 * U x.2 * ep ζ (d.p x.2 i))

variable {A U : I → K} (ha : ∀ i, A i ≠ 0) (hu : ∀ i, U i ≠ 0)
include hz ha hu in
lemma basis_li : LinearIndependent K (d.basisMat ζ A U) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  have hc : ∑ j, (f (x.1,j) * (A x.1 * U j)) • (d.char hz j : Multiplicative I → K) = 0 := by
    funext i
    have h := congrArg (fun X : Matrix I I K => X (i.toAdd - x.1) i.toAdd) hf
    simp only [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,basisMat,mon,
      Matrix.of_apply,sub_right_inj,smul_eq_mul,mul_ite,mul_zero,Matrix.zero_apply] at h
    rw [Finset.sum_eq_single x.1] at h
    · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,char,
        MonoidHom.coe_mk,OneHom.coe_mk,mul_assoc,if_true,↓reduceIte] using h
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have he := Fintype.linearIndependent_iff.mp (d.char_li hz) _ hc x.2
  exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero (ha _) (hu _))

variable [FiniteDimensional k K]
    (hf : ∀ g : Gal(K/k), g ζ = ζ)
    {a u : Gal(K/k) → I} (ka : Key a) (ku : Key u)

noncomputable def model (hz : IsPrimitiveRoot ζ 4) (hf : ∀ g : Gal(K/k), g ζ = ζ)
    (ka : Key a) (ku : Key u) : Proj (fun g h => ep ζ (d.p (a g) (u h))) I where
  m g := mon (fun i => i + u g) (fun i => ep ζ (d.p (a g) i))
  one := by simp only [ka.one,ku.one,d.zero,add_zero,ep,ZMod.val_zero,pow_zero]; exact mon_one
  nz _ _ := ep_ne hz _
  mul g h := by
    rw [mon_map,mon_mul,mon_smul,ka,ku]
    have he (x : ZMod 4) : g (ep ζ x) = ep ζ x := by rw [ep,map_pow,hf]
    have h1 (i : I) : i + u h + u g = i + (u g + u h) := by abel
    simp only [he,h1, ← ep_add hz,d.radd,d.add]
    congr 1
    funext i; congr 1; abel

variable (hA : ∀ (g : Gal(K/k)) i, g (A i) = ep ζ (d.p (a g) i) * A i)
    (hU : ∀ (g : Gal(K/k)) i, g (U i) = ep ζ (d.p (u g) i) * U i)

include hA hU in
lemma basis_fixed (x : I × I) :
    (d.model hz hf ka ku).Fixed (d.model hz hf ka ku) (d.basisMat ζ A U x) := by
  intro g
  simp only [model,basisMat,mon_map,mon_mul]
  have hf' (m : ZMod 4) : g (ep ζ m) = ep ζ m := by rw [ep,map_pow,hf]
  have h1 (i : I) : i - x.1 + u g = i + u g - x.1 := by abel
  simp only [h1,map_mul,hf',hA,hU]
  congr 1
  funext i
  have e : ep ζ (d.p (a g) (i-x.1)) * ep ζ (d.p (a g) x.1) = ep ζ (d.p (a g) i) := by
    rw [← ep_add hz,← d.radd,sub_add_cancel]
  rw [d.radd _ i, ep_add hz, d.sym (u g),← e]
  ring


include hz ha hu hf ka ku hA hU in
lemma expansion [IsGalois k K] (M : Matrix I I K)
    (hM : (d.model hz hf ka ku).Fixed (d.model hz hf ka ku) M) :
    ∃ f : I × I → k, ∑ i, algebraMap k K (f i) • d.basisMat ζ A U i = M := by
  let v := d.basisMat ζ A U
  let T := d.model hz hf ka ku
  have hl : LinearIndependent K v := d.basis_li hz ha hu
  let b := basisOfLinearIndependentOfCardEqFinrank' v hl (by simp [Module.finrank_matrix])
  let c := b.repr M
  have hc : ∑ i, c i • v i = M := by
    simpa only [c,b,coe_basisOfLinearIndependentOfCardEqFinrank'] using b.sum_repr M
  have hc' (g : Gal(K/k)) : ∑ i, g (c i) • v i = M := by
    have he : T.m g * M.map g = (∑ i, g (c i) • v i) * T.m g := by
      have h : M.map g = ∑ i, g (c i) • (v i).map g := by
        conv_lhs => lhs; rw [← hc]
        ext; simp [Matrix.sum_apply]
      rw [h,Matrix.mul_sum,Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul,Matrix.smul_mul]
      exact congrArg (fun N : Matrix I I K => g (c i) • N) (d.basis_fixed hz hf ka ku hA hU i g)
    rw [show T.m g * M.map g = M * T.m g from hM g] at he
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ (T.inv_h g)] using
      congrArg (fun N : Matrix I I K => N * (T.m g)⁻¹) he.symm
  have hf' (i : I × I) : ∃ x : k, algebraMap k K x = c i := by
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed _).mpr
    intro g
    have he : ∑ j, (g (c j) - c j) • v j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib,hc,hc',sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hl _ he i)
  choose f h using hf'
  refine ⟨f,?_⟩
  simp only [h]
  exact hc

end Form

def bigDot : Form Big where
  p x y := x.1*y.1 + twice (x.2*y.2)
  add x y z := by simp only [Prod.fst_add,Prod.snd_add,add_mul,twice_add]; abel
  sym x y := by rw [mul_comm x.1,mul_comm x.2]
  sep x y h := by
    have h1 := h (1,0)
    have h2 := h (0,1)
    simp [twice_zero] at h1 h2
    exact Prod.ext h1 ((show Function.Injective twice from by
      intro a b; revert a b; decide) h2)

def smallDot : Form Small where
  p x y := twice (x*y)
  add x y z := by rw [add_mul,twice_add]
  sym x y := by rw [mul_comm]
  sep x y h := by
    have h1 := h 1
    simp only [mul_one] at h1
    exact (show Function.Injective twice from by intro a b; revert a b; decide) h1

noncomputable def bigRad (v w : K) (i : Big) := v ^ i.1.val * w ^ i.2.val
noncomputable def smallRad (v : K) (i : Small) := (v^2) ^ i.val

lemma bigRad_ne {v w : K} (hv : v ≠ 0) (hw : w ≠ 0) (i : Big) : bigRad v w i ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hw)
lemma smallRad_ne {v : K} (hv : v ≠ 0) (i : Small) : smallRad v i ≠ 0 :=
  pow_ne_zero _ (pow_ne_zero _ hv)

lemma bigRad_action {v w ζ : K} (hz : IsPrimitiveRoot ζ 4) (g : Gal(K/k))
    {a : ZMod 4} {b : ZMod 2} (ha : g v = ep ζ a * v) (hb : g w = ep (-1) b * w)
    (i : Big) : g (bigRad v w i) = ep ζ (bigDot.p (a,b) i) * bigRad v w i := by
  change _ = ep ζ (a*i.1 + twice (b*i.2)) * _
  rw [ep_add hz, ep_twice hz, ep_mul hz,
    ep_mul ((IsPrimitiveRoot.pow (by decide) hz (show 4 = 2*2 by decide)).eq_neg_one_of_two_right ▸
      IsPrimitiveRoot.pow (by decide) hz (show 4 = 2*2 by decide) : IsPrimitiveRoot (-1:K) 2)]
  simp only [bigRad,map_mul,map_pow,ha,hb,mul_pow]; ring

lemma smallRad_action {v ζ : K} (hz : IsPrimitiveRoot ζ 4) (g : Gal(K/k))
    {a : ZMod 4} (ha : g v = ep ζ a * v)
    (i : Small) : g (smallRad v i) = ep ζ (smallDot.p (red a) i) * smallRad v i := by
  change _ = ep ζ (twice (red a*i)) * _
  have hn : IsPrimitiveRoot (-1:K) 2 := by
    rw [← square4 hz]; exact IsPrimitiveRoot.pow (by decide) hz rfl
  rw [ep_twice hz, ep_mul hn, ← ep_red hz]
  simp only [smallRad,map_pow,ha,mul_pow]
end Model

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Frame
open Matrix Submodule
variable {I k Ω K J : Type} [Field Ω] [Field k] [Field K] [Algebra k Ω]
    [Fintype I] [DecidableEq I]

def Good (k : Type) [Field k] [Algebra k Ω] (v : J → Matrix I I Ω) : Prop :=
  ∀ M ∈ span k (Set.range v), M ≠ 0 → IsUnit M

lemma Form.map_basis [AddCommGroup I] (d : Form I) (f : K →+* Ω)
    (ζ : K) (A U : I → K) (i : I × I) :
    (d.basisMat ζ A U i).map f = d.basisMat (f ζ) (f ∘ A) (f ∘ U) i := by
  simp [Form.basisMat,mon_map,map_ep,Function.comp_def]

lemma Form.good_model [AddCommGroup I] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (d : Form I) (f : K →ₐ[k] Ω)
    {ζ : K} (hz : IsPrimitiveRoot ζ 4) (hf : ∀ g : Gal(K/k), g ζ = ζ)
    {A U : I → K} (ha : ∀ i, A i ≠ 0) (hu : ∀ i, U i ≠ 0)
    {a u : Gal(K/k) → I} (ka : Key a) (ku : Key u)
    (hA : ∀ (g : Gal(K/k)) i, g (A i) = ep ζ (d.p (a g) i) * A i)
    (hU : ∀ (g : Gal(K/k)) i, g (U i) = ep ζ (d.p (u g) i) * U i)
    (hg : Good k (d.basisMat (f ζ) (f ∘ A) (f ∘ U))) :
    (d.model hz hf ka ku).Division := by
  intro M hM hm
  obtain ⟨b,hb⟩ := d.expansion hz ha hu hf ka ku hA hU M hM
  have he : M.map f = ∑ i, b i • d.basisMat (f ζ) (f ∘ A) (f ∘ U) i := by
    have h : M.map f = ∑ i, b i • (d.basisMat ζ A U i).map f := by
      conv_lhs => lhs; rw [← hb]
      ext
      simp only [Matrix.sum_apply,Matrix.map_apply,Matrix.smul_apply,map_sum]
      simp [Algebra.smul_def]
    simp only [show (f:K → Ω) = f.toRingHom from rfl,d.map_basis] at h
    exact h
  have hn : M.map f ≠ 0 := by
    intro h
    exact hm (Matrix.ext fun i j => f.injective (by simpa using
      (congrArg (fun X : Matrix I I Ω => X i j) h : f (M i j) = 0)))
  have hg' := hg (M.map f) (by
    rw [he]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self _))) hn
  have hd := isUnit_iff_ne_zero.mp ((M.map f).isUnit_iff_isUnit_det.mp hg')
  exact fun h => hd (by rw [← show f M.det = (M.map f).det from f.toRingHom.map_det M,
    h,map_zero])

noncomputable def bigFamily (ζ A U W B : Ω) :=
  bigDot.basisMat ζ (bigRad A W) (bigRad U B)
noncomputable def smallFamily (ζ A U : Ω) :=
  smallDot.basisMat ζ (smallRad A) (smallRad U)

lemma bigRad_map [Algebra k K] (f : K →ₐ[k] Ω) (v w : K) :
    f ∘ bigRad v w = bigRad (f v) (f w) := by funext; simp [bigRad]
lemma smallRad_map [Algebra k K] (f : K →ₐ[k] Ω) (v : K) :
    f ∘ smallRad v = smallRad (f v) := by funext; simp [smallRad]

lemma bigKey {G : Type} [Group G] {a : G → ZMod 4} {b : G → ZMod 2}
    (ha : Key a) (hb : Key b) : Key (fun g => (a g,b g)) := by
  intro s t; exact Prod.ext (ha _ _) (hb _ _)

lemma smallKey {G : Type} [Group G] {a : G → ZMod 4}
    (ha : Key a) : Key (fun g => red (a g)) := by
  intro s t; dsimp only; rw [ha,map_add]

section
variable [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (f : K →ₐ[k] Ω) {ζ : K} (hz : IsPrimitiveRoot ζ 4)
    (hf : ∀ g : Gal(K/k), g ζ = ζ) {A U W B : K}
    (hA : A ≠ 0) (hU : U ≠ 0) (hW : W ≠ 0) (hB : B ≠ 0)
    {a u : Gal(K/k) → ZMod 4} {w b : Gal(K/k) → ZMod 2}
    (ka : Key a) (ku : Key u) (kw : Key w) (kb : Key b)
    (ha : ∀ g, g A = ep ζ (a g) * A) (hu : ∀ g, g U = ep ζ (u g) * U)
    (hw : ∀ g, g W = ep (-1) (w g) * W) (hb : ∀ g, g B = ep (-1) (b g) * B)

include hz hf hA hU hW hB ka ku kw kb ha hu hw hb in
lemma big_div (hg : Good k (bigFamily (f ζ) (f A) (f U) (f W) (f B))) :
    ∃ D : Proj (fun g h => ep ζ (coc a u w b g h)) Big, D.Division := by
  have h := bigDot.good_model f hz hf (bigRad_ne hA hW) (bigRad_ne hU hB)
    (bigKey ka kw) (bigKey ku kb)
    (fun g => bigRad_action hz g (ha g) (hw g)) (fun g => bigRad_action hz g (hu g) (hb g))
    (by rw [bigRad_map,bigRad_map]; exact hg)
  exact ⟨_,h⟩

include hz hf hA hU ka ku ha hu in
lemma small_div (w b : Gal(K/k) → ZMod 2) (hg : Good k (smallFamily (f ζ) (f A) (f U))) :
    ∃ Q : Proj (fun g h => ep ζ (2*coc a u w b g h)) Small, Q.Division := by
  have he : (fun g h => ep ζ (2*coc a u w b g h)) =
      (fun g h => ep ζ (smallDot.p (red (a g)) (red (u h)))) := by
    funext g h
    simp only [smallDot,coc,mul_add,twice_twice,add_zero,← map_mul,twice_red]
  rw [he]
  have h := smallDot.good_model f hz hf (smallRad_ne hA) (smallRad_ne hU)
    (smallKey ka) (smallKey ku)
    (fun g => smallRad_action hz g (ha g)) (fun g => smallRad_action hz g (hu g))
    (by rw [smallRad_map,smallRad_map]; exact hg)
  exact ⟨_,h⟩
end
end Frame

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Combine the cochain and determinant arguments for the same cocycle.
-- Capital A,U,W,B denote chosen fourth or square roots of a,u,w,b.
section Assemble
open HahnSeries
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [Algebra k Ω] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K] [CharZero k] [CharZero K]
    [Algebra (LaurentSeries k) (LaurentSeries K)]
    [FiniteDimensional (LaurentSeries k) (LaurentSeries K)]
    [IsGalois (LaurentSeries k) (LaurentSeries K)]
    (hr : algebraMap (LaurentSeries k) (LaurentSeries K) = ramMap k K)
    {η : k} {A U W B : K}

include hr in
lemma ram_base (x : k) (g : RGal k K) : g (C (algebraMap k K x)) = C (algebraMap k K x) := by
  rw [← ramMap_C,← hr,g.commutes]

include hr in
lemma ram_t (g : RGal k K) :
    g ((single 1 1 : LaurentSeries K)^2) = (single 1 1 : LaurentSeries K)^2 := by
  rw [sq,single_mul_single,one_mul,show (1:ℤ)+1=2 by decide,← ramMap_s (k:=k),← hr,g.commutes]

lemma ram_pow {m : ℕ} {x : K} (a : k) (hx : x ^ m = algebraMap k K a) (g : RGal k K)
    (hf : g (C (algebraMap k K a)) = C (algebraMap k K a)) :
    (g (C x)) ^ m = C x ^ m := by rw [← map_pow,← map_pow, hx,hf]

lemma lift_action {m : ℕ} {z v : K} (p : RGal k K → ZMod m)
    (hp : ∀ g, g (C v) = ep (C z) (p g) * C v) (g : Gal(K/k)) :
    g v = ep z (p (liftH hr g)) * v := by
  apply C_injective (Γ := ℤ)
  rw [← liftH_C hr, hp, map_mul,ep,ep,map_pow]

lemma ram_negative {ζ : K} (hζ : IsPrimitiveRoot ζ 4) {y : LaurentSeries K}
    (p : RGal k K → ZMod 4) (hp : ∀ g, g y = ep (C ζ) (p g) * y)
    (h : inertia hr y = -y) (hy : y ≠ 0) : 2 * p (inertia hr) = 0 := by
  have hz := hζ.map_of_injective (C_injective (Γ := ℤ))
  have he := hp (inertia hr)
  rw [h,← neg_one_mul] at he
  apply ep_inj hz
  rw [mul_comm,show ep (C ζ) (p (inertia hr) * 2) = ep (C ζ : LaurentSeries K) (p (inertia hr))^2
    from ep_pow hz _ 2,← mul_right_cancel₀ hy he]
  simp [ep]

lemma ram_triv {m : ℕ} [NeZero m] {ζ : K} (hζ : IsPrimitiveRoot ζ m) {x : K}
    (p : RGal k K → ZMod m) (hp : ∀ g, g (C x) = ep (C ζ) (p g) * C x)
    (hx : x ≠ 0) : p (inertia hr) = 0 := by
  apply ep_inj (hζ.map_of_injective (C_injective (Γ := ℤ)))
  apply mul_right_cancel₀ (C_ne_zero hx)
  rw [← hp,inertia_C]
  simp [ep]


include hr in
set_option maxHeartbeats 1400000 in
lemma obstruct_at (hcd : CohomologicalBound 2 (LaurentSeries k))
    (f : K →ₐ[k] Ω) (hη : IsPrimitiveRoot η 8)
    (hA : A ≠ 0) (hU : U ≠ 0) (hB : B ≠ 0) (hW : W ≠ 0)
    {a₀ u₀ w₀ : k} (hA4 : A^4 = algebraMap k K a₀)
    (hU4 : U^4 = algebraMap k K u₀) (hW2 : W^2 = algebraMap k K w₀)
    (hB2 : B^2 = 1 - U^4)
    (hD : Good k (bigFamily (algebraMap k Ω (η^2)) (f A) (f U) (f W) (f B)))
    (hQ : Good k (smallFamily (algebraMap k Ω (η^2)) (f A) (f U))) :
    ¬ (type_of% @OMA.S_arxiv_1904_03635_c2.main) := by
  haveI : CharZero (LaurentSeries k) :=
    charZero_of_injective_ringHom (f := (C : k →+* LaurentSeries k)) C_injective
  haveI : CharZero (LaurentSeries K) :=
    charZero_of_injective_ringHom (f := (C : K →+* LaurentSeries K)) C_injective
  let ξ := algebraMap k K η
  let ζ := ξ^2
  have hξ : IsPrimitiveRoot ξ 8 := hη.map_of_injective (algebraMap k K).injective
  have hζ : IsPrimitiveRoot ζ 4 := IsPrimitiveRoot.pow (by decide) hξ rfl
  have hf (g : Gal(K/k)) : g ζ = ζ := by unfold ζ ξ; rw [map_pow,g.commutes]
  have hζF (g : RGal k K) : g (C ζ) = C ζ := by
    unfold ζ
    rw [map_pow,map_pow,ram_base hr]
  have hζL := hζ.map_of_injective (C_injective (Γ := ℤ))
  have hneg : IsPrimitiveRoot (-1:K) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have hneg' : IsPrimitiveRoot (-1:LaurentSeries K) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  let s := (HahnSeries.single 1 1 : LaurentSeries K)
  have hs0 : s ≠ 0 := single_ne_zero one_ne_zero
  let t := s^2
  let y := C U * s
  let c := (C u₀ * (HahnSeries.single 1 (1:k))^2 : LaurentSeries k)
  let j := algebraMap (LaurentSeries k) (LaurentSeries K)
  have hy : y ≠ 0 := mul_ne_zero (C_ne_zero hU) hs0
  have hy4 : y^4 = j c := by
    unfold y j c
    rw [mul_pow,← map_pow,hU4,hr,map_mul,ramMap_C,map_pow,ramMap_s]
    congr 1
    unfold s
    simp [single_pow]
  have hv : (j c).order = 4 := by
    rw [← hy4,order_pow,show y = C U * s from rfl,HahnSeries.order_mul (C_ne_zero hU) hs0,
      order_C,zero_add,show s.order = 1 from order_single one_ne_zero]; norm_num
  have hc : c ≠ 0 := by
    intro e
    exact (pow_ne_zero 4 hy) (by rw [hy4,e,map_zero])
  obtain ⟨a,ka,ha⟩ := key_exists hζL hζF (C_ne_zero hA)
    (fun g => ram_pow _ hA4 g (ram_base hr _ g))
  obtain ⟨u,ku,hu⟩ := key_exists hζL hζF hy (by
    intro g; rw [← map_pow,hy4]; exact g.commutes c)
  have hnegfix (g : RGal k K) : g (-1) = -1 := by simp
  obtain ⟨w,kw,hw⟩ := key_exists hneg' hnegfix (C_ne_zero hW)
    (fun g => ram_pow _ hW2 g (ram_base hr _ g))
  have hb2 : B^2 = algebraMap k K (1-u₀) := by rw [map_sub,map_one,hB2,hU4]
  obtain ⟨b,kb,hb⟩ := key_exists hneg' hnegfix (C_ne_zero hB)
    (fun g => ram_pow _ hb2 g (ram_base hr _ g))
  have hcup : CupProductVanishes (C ζ) (fun _ => 1) (coc a u w b) c := by
    unfold ζ
    rw [map_pow]
    apply cup_vanish (C ξ) y (C B) t c (hξ.map_of_injective C_injective) (ram_base hr η)
      hy (C_ne_zero hB) (pow_ne_zero _ hs0) (ram_t hr) hy4 _ a u w b ka ku kw _ hb
    · unfold y t
      rw [mul_pow,mul_div_cancel_right₀ _ (pow_ne_zero _ hs0),← pow_mul,← map_pow,hB2,
        map_sub,map_one,map_pow]
    · intro g; rw [← map_pow]; exact hu g
  have hai := ram_triv hr hζ a ha hA
  have hwi := ram_triv hr hneg w (by simp only [map_neg,map_one]; exact hw) hW
  have hbi := ram_triv hr hneg b (by simp only [map_neg,map_one]; exact hb) hB
  have hui := ram_negative hr hζ u hu (by
    unfold y s; rw [map_mul,inertia_C,inertia_s,mul_neg]) hy
  have hsa (i : RGal k K) : 2*coc a u w b (inertia hr) i = 0 := by
    simp [coc,hai,hwi,twice_zero]
  have hsb (i : RGal k K) : 2*coc a u w b i (inertia hr) = 0 := by
    simp only [coc,hbi,mul_zero,twice_zero,add_zero,mul_left_comm (2 : ZMod 4),hui]
  let r := liftH hr
  have hua (g : Gal(K/k)) : g U = ep ζ (u (r g)) * U := by
    apply C_injective (Γ := ℤ)
    apply mul_right_cancel₀ hs0
    have h := hu (r g)
    unfold y s r at h
    unfold s r
    rw [map_mul,liftH_C,liftH_s] at h
    rw [map_mul,map_ep,mul_assoc]; exact h
  have haa := lift_action hr a ha
  have hwa := lift_action hr (z := -1) (v := W) w (by simp only [map_neg,map_one]; exact hw)
  have hba := lift_action hr (z := -1) (v := B) b (by simp only [map_neg,map_one]; exact hb)
  have hfζ : f ζ = algebraMap k Ω (η^2) := by unfold ζ ξ; rw [← map_pow,f.commutes]
  rw [← hfζ] at hD hQ
  obtain ⟨D,hD'⟩ := big_div f hζ hf hA hU hW hB (ka.comp r) (ku.comp r)
    (kw.comp r) (kb.comp r) haa hua hwa hba hD
  obtain ⟨Q,hQ'⟩ := small_div f hζ hf hA hU (ka.comp r) (ku.comp r) haa hua
    (fun g => w (r g)) (fun g => b (r g)) hQ
  exact obstruction hr hζ hf (normal_coc ka ku kw kb) hcd (by norm_num) hζF
    D hD' Q hQ' hsa hsb c hc hv hcup

end Assemble

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Negative
open IntermediateField HahnSeries
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [CharZero k]
    [IsAlgClosed Ω]

set_option maxHeartbeats 1200000 in
lemma negative (η : k) (hη : IsPrimitiveRoot η 8) (A U W B : Ω)
    (hA : A ≠ 0) (hU : U ≠ 0) (hW : W ≠ 0) (hB : B ≠ 0)
    (a u w : k) (hA4 : A^4 = algebraMap k Ω a) (hU4 : U^4 = algebraMap k Ω u)
    (hW2 : W^2 = algebraMap k Ω w) (hB2 : B^2 = 1-U^4)
    (hD : Good k (bigFamily (algebraMap k Ω (η^2)) A U W B))
    (hQ : Good k (smallFamily (algebraMap k Ω (η^2)) A U))
    (h : Universal k) (hp : TwoSpecial k) :
    ¬ (type_of% @OMA.S_arxiv_1904_03635_c2.main) := by
  let S : Set Ω := {A,U,W,B}
  have hs : S.Finite := by unfold S; simp
  haveI : Finite S := hs.to_subtype
  let R := IntermediateField.adjoin k S
  haveI : FiniteDimensional k R := IntermediateField.finiteDimensional_adjoin (by
    intro x hx
    rcases hx with rfl | rfl | rfl | hx
    · exact IsIntegral.of_pow (n := 4) (by decide) (by rw [hA4]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow (n := 4) (by decide) (by rw [hU4]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow (n := 2) (by decide) (by rw [hW2]; exact isIntegral_algebraMap)
    · obtain rfl : x = B := hx
      exact IsIntegral.of_pow (n := 2) (by decide) (by
        rw [hB2,hU4,← map_one (algebraMap k Ω),← map_sub]; exact isIntegral_algebraMap))
  let K := normalClosure k R Ω
  have hk : S ⊆ K := Set.Subset.trans (subset_adjoin k S) (le_normalClosure R)
  let A' : K := ⟨A,hk (by simp [S])⟩
  let U' : K := ⟨U,hk (by simp [S])⟩
  let W' : K := ⟨W,hk (by simp [S])⟩
  let B' : K := ⟨B,hk (by simp [S])⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsNormalClosure k R K := Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun x => IsAlgClosed.splits _)
  haveI : Normal k K := IsNormalClosure.normal (K := ↥R)
  haveI : IsGalois k K := by constructor
  letI : Algebra (LaurentSeries k) (LaurentSeries K) := (ramMap k K).toAlgebra
  obtain ⟨hfin,hgal⟩ := ram_gal (k := k) (K := ↥K) rfl
  have hcd := cohomological_laurent h
    ⟨η^2,square4 (IsPrimitiveRoot.pow (by decide) hη rfl)⟩ hp
  exact obstruct_at (k := k) (K := ↥K) rfl hcd K.val hη
    (A := A') (U := U') (W := W') (B := B')
    (fun he => hA (congrArg Subtype.val he)) (fun he => hU (congrArg Subtype.val he))
    (fun he => hB (congrArg Subtype.val he)) (fun he => hW (congrArg Subtype.val he))
    (a₀ := a) (u₀ := u) (w₀ := w) (Subtype.ext hA4) (Subtype.ext hU4)
    (Subtype.ext hW2) (Subtype.ext hB2) hD hQ

end Negative
end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Construction of k. The condition Good asserts invertibility of every
-- nonzero element of the span. Odd-degree scalar extension preserves it
-- for our two algebras by comparing dimensions of principal ideals.
section Div
open Matrix Submodule Module
variable {I J k Ω E : Type} [Field k] [Field Ω] [Algebra k Ω]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] {X : J → Matrix I I Ω}

structure Closed (k : Type) [Field k] [Algebra k Ω] (X : J → Matrix I I Ω) : Prop where
  one : (1 : Matrix I I Ω) ∈ span k (Set.range X)
  mul : ∀ i j, X i * X j ∈ span k (Set.range X)

lemma Closed.mul_mem (h : Closed k X) {x y : Matrix I I Ω}
    (hx : x ∈ span k (Set.range X)) (hy : y ∈ span k (Set.range X)) :
    x * y ∈ span k (Set.range X) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact h.mul i j
    | zero => rw [Matrix.mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mul_add]; exact add_mem ha hb
    | smul a b _ hb => rw [Matrix.mul_smul]; exact smul_mem _ a hb
  | zero => rw [Matrix.zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [Matrix.add_mul]; exact add_mem ha hb
  | smul a b _ hb => rw [Matrix.smul_mul]; exact smul_mem _ a hb

def Closed.alg (h : Closed k X) : Subalgebra k (Matrix I I Ω) where
  carrier := span k (Set.range X)
  mul_mem' := fun hx hy => h.mul_mem hx hy
  add_mem' := fun hx hy => add_mem hx hy
  one_mem' := h.one
  zero_mem' := zero_mem _
  algebraMap_mem' a := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_mem _ _ h.one

lemma Closed.mem (h : Closed k X) (i : J) : X i ∈ h.alg :=
  subset_span (Set.mem_range_self i)

lemma Closed.finite (h : Closed k X) : Module.Finite k h.alg :=
  Module.Finite.span_of_finite k (Set.finite_range X)

lemma Closed.finrank (h : Closed k X) (hl : LinearIndependent Ω X) :
    Module.finrank k h.alg = Fintype.card J := by
  change Module.finrank k (span k (Set.range X)) = _
  exact finrank_span_eq_card (hl.restrict_scalars' k)

lemma Closed.unit (h : Closed k X) (hg : Good k X) (x : h.alg) (hx : x ≠ 0) : IsUnit x := by
  haveI := h.finite
  have hu : IsUnit (x : Matrix I I Ω) := hg x x.2 (fun e => hx (Subtype.ext e))
  let f := LinearMap.mulLeft k x
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val he))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hf 1
  have hy' : x*y = 1 := hy
  refine ⟨⟨x,y,hy',?_⟩,rfl⟩
  apply hf
  change x*(y*x) = x*1
  rw [← mul_assoc,hy',one_mul,mul_one]

noncomputable abbrev Closed.divRing (h : Closed k X) (hg : Good k X) : DivisionRing h.alg where
  __ := (inferInstance : Ring h.alg)
  __ := groupWithZeroOfIsUnitOrEqZero fun x => or_iff_not_imp_right.mpr (h.unit hg x)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

variable [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]

lemma extend_mem (E : Type) [Field E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
    {x : Matrix I I Ω} (hx : x ∈ span k (Set.range X)) : x ∈ span E (Set.range X) := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact subset_span h
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul a b _ hb =>
    rw [← IsScalarTower.algebraMap_smul E a b]
    exact smul_mem _ _ hb

lemma Closed.extend (E : Type) [Field E] [Algebra k E] [Algebra E Ω]
    [IsScalarTower k E Ω] (h : Closed k X) : Closed E X :=
  ⟨extend_mem E h.one,fun i j => extend_mem E (h.mul i j)⟩

lemma Closed.alg_le (h : Closed k X) (H : Closed E X) {x : Matrix I I Ω} (hx : x ∈ h.alg) :
    x ∈ H.alg := extend_mem E (k := k) (X := X) hx

lemma Good.restrict (h : Good E X) : Good k X :=
  fun x hx hn => h _ (extend_mem E hx) hn


lemma odd_division {D R : Type} [DivisionRing D] [Ring R] [Algebra k D]
    [Algebra k R] [Algebra E R] [IsScalarTower k E R]
    [FiniteDimensional E R] (e : D →ₐ[k] R)
    (h : finrank k D = finrank E R) (hc : Nat.Coprime (finrank k D) (finrank k E))
    (x : R) (hx : x ≠ 0) : IsUnit x := by
  letI : Module D R := Module.compHom R e.toRingHom
  haveI : IsScalarTower D R R := ⟨fun a b c => mul_assoc (e a) b c⟩
  haveI : IsScalarTower k D R := by
    constructor
    intro a b c
    change e (a • b) * c = a • (e b * c)
    rw [map_smul,smul_mul_assoc]
  let S := LinearMap.range (LinearMap.mulRight D x)
  let T := LinearMap.range (LinearMap.mulRight E x)
  have he : finrank k S = finrank k T := by
    let l : S ≃ₗ[k] T := {
      toFun a := ⟨a.1,a.2⟩
      invFun a := ⟨a.1,a.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    exact l.finrank_eq
  rw [← finrank_mul_finrank k D S,← finrank_mul_finrank k E T] at he
  have hd : finrank k D ∣ finrank k E * finrank E T := ⟨_,he.symm⟩
  have hd' := hc.dvd_of_dvd_mul_left hd
  have hT : T ≠ ⊥ := by
    intro h0
    have hm : x ∈ T := ⟨1,one_mul _⟩
    rw [h0,Submodule.mem_bot] at hm
    exact hx hm
  have htop : T = ⊤ := Submodule.eq_top_of_finrank_eq (T.finrank_le.antisymm (by
    rw [← h]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Submodule.finrank_eq_zero.not.mpr hT)) hd'))
  have hs := LinearMap.range_eq_top.mp htop
  obtain ⟨y,hy⟩ := hs 1
  have hxy : y*x = 1 := hy
  have hi := LinearMap.injective_iff_surjective.mpr hs
  refine ⟨⟨x,y,?_,hxy⟩,rfl⟩
  apply hi
  change x*y*x = 1*x
  rw [mul_assoc,hxy,mul_one,one_mul]

lemma Good.odd (h : Closed k X) (hg : Good k X) (hl : LinearIndependent Ω X)
    (hn : ∃ n : ℕ, Fintype.card J = 2^n) (ho : Odd (finrank k E)) : Good E X := by
  let H := h.extend E
  haveI := H.finite
  letI := h.divRing hg
  let f : h.alg →ₐ[k] H.alg := {
    toFun x := ⟨x.1,h.alg_le H x.2⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    commutes' a := rfl }
  intro x hx h0
  have hu := odd_division (E := E) f ((h.finrank hl).trans (H.finrank hl).symm)
    (by obtain ⟨n,hn⟩ := hn; rw [h.finrank hl,hn]; exact ho.coprime_two_left.pow_left n)
    ⟨x,hx⟩ (fun e => h0 (congrArg Subtype.val e))
  exact hu.map H.alg.val

end Div

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Over a division ring D, a family of anticommuting rational elements
-- with polynomial central squares stabilizes a nonzero right ideal of D[X].
-- A generator of minimal degree gives a simultaneous conjugation.
section Lattice
open Polynomial
variable {D R J : Type} [DivisionRing D] [Ring R] [Nontrivial R]

def Anti (x y : R) : Prop := x*y = -(y*x)
lemma Anti.symm {x y : R} (h : Anti x y) : Anti y x := by
  unfold Anti at *
  rw [h,neg_neg]

def Central (x : R) := ∀ y, x*y = y*x
lemma Central.mul {x y : R} (hx : Central x) (hy : Central y) : Central (x*y) :=
  fun z => by rw [mul_assoc,hy z,← mul_assoc,hx z,mul_assoc]

variable (e : D[X] →+* R)
def RationalElt {A : Type} [Ring A] (e : A →+* R) (x : R) : Prop :=
  ∃ r : R, r ∈ e.range ∧ Central r ∧ IsUnit r ∧ x * r ∈ e.range

def IsLattice (P : Set R) : Prop :=
  P ⊆ e.range ∧ (∀ x ∈ P, ∀ y ∈ P, x-y ∈ P) ∧
  (∀ x ∈ P, ∀ r ∈ e.range, x*r ∈ P) ∧
  ∃ d : R, d ∈ P ∧ Central d ∧ IsUnit d

lemma invariant_lattice (s : Finset J) (f : J → R)
    (hr : ∀ i, RationalElt e (f i))
    (hs : ∀ i, (f i)^2 ∈ e.range ∧ Central ((f i)^2))
    (ha : ∀ i j, i ≠ j → Anti (f i) (f j)) :
    ∃ P : Set R, IsLattice e P ∧ ∀ i ∈ s, ∀ x ∈ P, f i * x ∈ P := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨e.range,⟨Set.Subset.rfl,fun _ hx _ hy => e.range.sub_mem hx hy,
      fun _ hx _ hy => e.range.mul_mem hx hy,
      1,e.range.one_mem,fun y => by rw [one_mul,mul_one],isUnit_one⟩,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P,⟨hP,hsub,hmul,d,hd,hdc,hdu⟩,hf⟩ := ih
    let Q := {x | x ∈ P ∧ f i*x ∈ P}
    refine ⟨Q,⟨fun _ h => hP h.1,?_,?_,?_⟩,?_⟩
    · exact fun x hx y hy => ⟨hsub x hx.1 y hy.1, by
        rw [mul_sub]; exact hsub _ hx.2 _ hy.2⟩
    · exact fun x hx r h => ⟨hmul x hx.1 r h, by
        rw [← mul_assoc]; exact hmul _ hx.2 r h⟩
    · obtain ⟨r,hr,hc,hu,hir⟩ := hr i
      refine ⟨d*r,⟨hmul d hd r hr,?_⟩,hdc.mul hc,hdu.mul hu⟩
      rw [← mul_assoc, ← hdc, mul_assoc]
      exact hmul d hd _ hir
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · refine ⟨hx.2,?_⟩
        rw [← mul_assoc,← sq,(hs _).2]
        exact hmul _ hx.1 _ (hs _).1
      · have he := ha i j (by rintro rfl; contradiction)
        refine ⟨hf j hj x hx.1,?_⟩
        rw [← mul_assoc,show f i*f j = _ from he,neg_mul,mul_assoc]
        have h0 := hsub d hd d hd
        rw [sub_self] at h0
        simpa using hsub 0 h0 _ (hf j hj _ hx.2)

lemma lattice_generator {P : Set R} (hP : IsLattice e P) :
    ∃ p : D[X], p ≠ 0 ∧ e p ∈ P ∧ ∀ v : D[X], e v ∈ P → p ∣ v := by
  obtain ⟨hp,hsub,hmul,d,hd,hc,hu⟩ := hP
  obtain ⟨r,hr⟩ := hp hd
  have hr0 : r ≠ 0 := by intro h; exact hu.ne_zero (by rw [← hr,h,map_zero])
  have ex : ∃ n : ℕ, ∃ q : D[X], q ≠ 0 ∧ e q ∈ P ∧ q.natDegree = n :=
    ⟨_,r,hr0,hr.symm ▸ hd,rfl⟩
  obtain ⟨a,ha,ha',hdeg⟩ := Nat.find_spec ex
  let p := a * C a.leadingCoeff⁻¹
  have hpm : p.Monic := monic_mul_leadingCoeff_inv ha
  refine ⟨p,hpm.ne_zero,?_,?_⟩
  · unfold p
    rw [map_mul]
    exact hmul _ ha' _ ⟨_,rfl⟩
  · intro v hv
    have hp' : e p ∈ P := by
      unfold p; rw [map_mul]; exact hmul _ ha' _ ⟨_,rfl⟩
    have hh : e (v %ₘ p) ∈ P := by
      rw [modByMonic_eq_sub_mul_div,map_sub,map_mul]
      exact hsub _ hv _ (hmul _ hp' _ ⟨_,rfl⟩)
    refine ⟨v /ₘ p,?_⟩
    have hz : v %ₘ p = 0 := by
      by_contra hn
      have he := Nat.find_min' ex ⟨_,hn,hh,rfl⟩
      have hl := natDegree_lt_natDegree hn (degree_modByMonic_lt v hpm)
      have hle : p.natDegree ≤ a.natDegree := natDegree_mul_C_le _ _
      omega
    rw [modByMonic_eq_sub_mul_div] at hz
    exact sub_eq_zero.mp hz

lemma simultaneous_integral [Fintype J] (he : ∀ p : D[X], p ≠ 0 → IsUnit (e p))
    (f : J → R) (hr : ∀ i, RationalElt e (f i))
    (hs : ∀ i, (f i)^2 ∈ e.range ∧ Central ((f i)^2))
    (ha : ∀ i j, i ≠ j → Anti (f i) (f j)) :
    ∃ (u : Rˣ) (g : J → D[X]), ∀ i, f i * u = (u:R) * e (g i) := by
  obtain ⟨P,hP,hf⟩ := invariant_lattice e Finset.univ f hr hs ha
  obtain ⟨p,hp,hp',hd⟩ := lattice_generator e hP
  have h (i : J) : ∃ v : D[X], f i * e p = e p * e v := by
    have hi := hf i (Finset.mem_univ i) _ hp'
    obtain ⟨w,hw⟩ := hP.1 hi
    obtain ⟨v,hv⟩ := hd w (by rwa [hw])
    exact ⟨v,by rw [← map_mul,← hv,hw]⟩
  choose g hg using h
  exact ⟨(he p hp).unit,g,hg⟩

end Lattice

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Once the elements are polynomial, a quadratic square forces degree
-- at most one. Comparing coefficients descends one variable and produces
-- another anticommuting element.
section Clifford
open Polynomial

variable {D R J : Type} [DivisionRing D] [Ring R] [Nontrivial R]

def Fits (S : Set R) (q : J → R) : Prop :=
  ∃ f : J → R, (∀ i, f i ∈ S) ∧ (∀ i, (f i)^2 = q i) ∧
    ∀ i j, i ≠ j → Anti (f i) (f j)

lemma fit_poly [Fintype J] (e : D[X] →+* R) (he : ∀ p : D[X], p ≠ 0 → IsUnit (e p))
    (q : J → D[X]) (hc : ∀ i, Central (e (q i)))
    (h : Fits {x | RationalElt e x} (e ∘ q)) : Fits Set.univ q := by
  obtain ⟨f,hr,hs,ha⟩ := h
  have hsq (i) : f i ^ 2 ∈ e.range ∧ Central (f i ^ 2) := by
    rw [hs]; exact ⟨⟨_,rfl⟩,hc i⟩
  obtain ⟨u,g,hg⟩ := simultaneous_integral e he f hr hsq ha
  have hi : Function.Injective e := by
    intro p t h
    by_contra hn
    exact (he _ (sub_ne_zero.mpr hn)).ne_zero (by rw [map_sub,h,sub_self])
  have heq (i j) : (u:R) * e (g i * g j) = f i * f j * (u:R) := by
    rw [map_mul,← mul_assoc,← hg,mul_assoc,← hg,mul_assoc]
  refine ⟨g,fun _ => Set.mem_univ _,?_,?_⟩
  · intro i
    apply hi
    apply u.isUnit.mul_left_cancel
    rw [sq,heq,← sq,hs,Function.comp_apply,hc]
  · intro i j hij
    unfold Anti
    apply hi
    apply u.isUnit.mul_left_cancel
    rw [map_neg,mul_neg,heq,heq,show f i*f j = _ from ha _ _ hij,neg_mul]

lemma poly_square {p : D[X]} {a b : D}
    (hp : p^2 = C a * X^2 + C b) :
    (p.coeff 1)^2 = a ∧ (p.coeff 0)^2 = b ∧ Anti (p.coeff 1) (p.coeff 0) := by
  have hl : p.natDegree ≤ 1 := by
    have h := natDegree_add_le (C a * X^2) (C b)
    rw [← hp,natDegree_pow] at h
    have h' := natDegree_mul_le (p := C a) (q := X^2)
    rw [natDegree_C,natDegree_X_pow] at h'
    rw [natDegree_C] at h
    omega
  rw [sq] at hp
  have h2 := congrArg (fun f : D[X] => f.coeff 2) hp
  have h1 := congrArg (fun f : D[X] => f.coeff 1) hp
  have h0 := congrArg (fun f : D[X] => f.coeff 0) hp
  have hzero : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc1 (r s : D[X]) : (r*s).coeff 1 = r.coeff 0 * s.coeff 1 + r.coeff 1 * s.coeff 0 := by
    rw [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_zero,zero_add]; rfl
  have hc2 (r s : D[X]) : (r*s).coeff 2 =
      r.coeff 0 * s.coeff 2 + r.coeff 1 * s.coeff 1 + r.coeff 2 * s.coeff 0 := by
    rw [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map,Finset.sum_range_succ,
      Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]; rfl
  simp [hc2,hc1,hzero,coeff_X_pow,coeff_C,mul_coeff_zero] at h2 h1 h0
  exact ⟨by rw [sq]; exact h2,by rw [sq]; exact h0,eq_neg_of_add_eq_zero_left
    (by rw [add_comm];exact h1)⟩

lemma coeff_anti {p q : D[X]} (h : Anti p q) : Anti (p.coeff 0) (q.coeff 0) := by
  unfold Anti at *
  simpa only [mul_coeff_zero,coeff_neg] using congrArg (fun f : D[X] => f.coeff 0) h

lemma poly_descent (q : J → D) (a b : D)
    (h : Fits Set.univ (fun i : Option J => i.elim (C a * X^2 + C b) (C ∘ q))) :
    Fits Set.univ (fun i : Option (Option J) => i.elim b (fun j => j.elim a q)) := by
  obtain ⟨f,_,hs,ha⟩ := h
  obtain ⟨h1,h0,h10⟩ := poly_square (p := f none) (a := a) (b := b) (hs none)
  have he (i : J) : f (some i) = C ((f (some i)).coeff 0) := by
    apply eq_C_of_natDegree_le_zero
    have hh : f (some i)^2 = C (q i) := hs (some i)
    have he' := congrArg natDegree hh
    rw [natDegree_pow,natDegree_C] at he'
    omega
  let g := fun i : Option (Option J) =>
    i.elim ((f none).coeff 0) (fun j => j.elim ((f none).coeff 1) (fun k => (f (some k)).coeff 0))
  have hx (i : J) : Anti ((f none).coeff 1) ((f (some i)).coeff 0) := by
    have hi := ha none (some i) (by simp)
    unfold Anti at *
    rw [he i] at hi
    simpa only [coeff_mul_C, coeff_C_mul,coeff_neg] using congrArg (fun p : D[X] => p.coeff 1) hi
  refine ⟨g,fun _ => Set.mem_univ _,?_,?_⟩
  · rintro (_|(_|i))
    · exact h0
    · exact h1
    · have hh : f (some i)^2 = C (q i) := hs (some i)
      rw [he,← map_pow] at hh
      exact C_injective hh
  · rintro (_|(_|i)) (_|(_|j)) h <;> try contradiction
    · exact h10.symm
    · exact coeff_anti (ha _ _ (by simp))
    · exact h10
    · exact hx j
    · exact coeff_anti (ha _ _ (by simp))
    · exact (hx i).symm
    · exact coeff_anti (ha _ _ (by simpa using h))

end Clifford

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Evaluate matrix polynomials at a transcendental point. After removing
-- the lowest power, invertibility of the constant term suffices.
section Generic
open Polynomial Matrix
variable {I Ω k : Type} [Fintype I] [DecidableEq I] [Field Ω] [Field k] [Algebra k Ω]

noncomputable def ev (t : Ω) : (Matrix I I Ω)[X] →+* Matrix I I Ω :=
  (evalRingHom t).mapMatrix.comp matPolyEquiv.symm.toRingEquiv.toRingHom

lemma ev_eq (t : Ω) (p : (Matrix I I Ω)[X]) :
    ev t p = p.eval (scalar I t) := matPolyEquiv_symm_map_eval p t

lemma ev_C (t : Ω) (A : Matrix I I Ω) : ev t (C A) = A := by rw [ev_eq,eval_C]
lemma ev_X (t : Ω) : ev t (X : (Matrix I I Ω)[X]) = scalar I t := by rw [ev_eq,eval_X]

def Over (k : Type) [Field k] [Algebra k Ω] (M : Matrix I I Ω) : Prop :=
  ∀ i j, M i j ∈ (algebraMap k Ω).range

lemma ev_unit_zero {t : Ω} (ht : Transcendental k t) (p : (Matrix I I Ω)[X])
    (h : ∀ n, Over k (p.coeff n)) (h0 : IsUnit (p.coeff 0)) :
    IsUnit (ev t p) := by
  have hl (i j : I) : ∃ q : k[X], q.map (algebraMap k Ω) = matPolyEquiv.symm p i j := by
    apply (Polynomial.mem_map_range (algebraMap k Ω)).mpr
    intro n; rw [matPolyEquiv_symm_apply_coeff]; exact h n i j
  choose Q hQ using hl
  let M := Matrix.of Q
  have he : matPolyEquiv.symm p = (mapRingHom (algebraMap k Ω)).mapMatrix M :=
    Matrix.ext fun i j => (hQ i j).symm
  have he' (r : Ω) : (ev r p).det = aeval r M.det := by
    change ((evalRingHom r).mapMatrix (matPolyEquiv.symm p)).det = _
    rw [← RingHom.map_det,he,← RingHom.map_det]
    exact eval_map _ _
  rw [Matrix.isUnit_iff_isUnit_det,he',isUnit_iff_ne_zero]
  intro hn
  have hq : M.det = 0 := by
    by_contra hz
    exact ht ⟨M.det,hz,hn⟩
  have e0 := he' 0
  rw [ev_eq,map_zero,← coeff_zero_eq_eval_zero,hq,map_zero] at e0
  exact ((p.coeff 0).isUnit_iff_isUnit_det.mp h0).ne_zero e0

lemma ev_unit {t : Ω} (ht : Transcendental k t) (p : (Matrix I I Ω)[X])
    (h : ∀ n, Over k (p.coeff n)) (hu : ∀ n, p.coeff n ≠ 0 → IsUnit (p.coeff n))
    (hp : p ≠ 0) : IsUnit (ev t p) := by
  obtain ⟨n,hn⟩ : ∃ n, p.coeff n ≠ 0 := by
    by_contra! hz; exact hp (Polynomial.ext fun i => by simp [hz])
  clear hp
  induction n generalizing p with
  | zero => exact ev_unit_zero ht _ h (hu _ hn)
  | succ n ih =>
    by_cases hz : p.coeff 0 = 0
    · have hd := ih p.divX (by intro i; rw [coeff_divX];exact h _)
        (by intro i; rw [coeff_divX];exact hu _) (by rw [coeff_divX];exact hn)
      have he := divX_mul_X_add p
      rw [hz,map_zero,add_zero] at he
      rw [← he,map_mul,ev_X]
      exact hd.mul ((isUnit_iff_ne_zero.mpr (show t ≠ 0 by intro hz; exact ht (by rw [hz]; exact isAlgebraic_zero))).map (scalar I))
    · exact ev_unit_zero ht _ h (hu _ hz)

end Generic

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Rat
variable {D R : Type} [Ring D] [Ring R] [Nontrivial R] {e : D →+* R} {x y : R}
lemma RationalElt.of_mem (hx : x ∈ e.range) : RationalElt e x :=
  ⟨1,e.range.one_mem,fun z => by rw [one_mul,mul_one],isUnit_one,by rwa [mul_one]⟩

lemma RationalElt.mul (h : RationalElt e x) (h' : RationalElt e y) :
    RationalElt e (x*y) := by
  obtain ⟨d,hd,hc,hu,hx⟩ := h
  obtain ⟨r,hr,hrc,hru,hy⟩ := h'
  refine ⟨d*r,e.range.mul_mem hd hr,hc.mul hrc,hu.mul hru,?_⟩
  rw [mul_assoc,← mul_assoc y,← hc y, mul_assoc d,← mul_assoc]
  exact e.range.mul_mem hx hy
lemma RationalElt.add (h : RationalElt e x) (h' : RationalElt e y) :
    RationalElt e (x+y) := by
  obtain ⟨d,hd,hc,hu,hx⟩ := h
  obtain ⟨r,hr,hrc,hru,hy⟩ := h'
  refine ⟨d*r,e.range.mul_mem hd hr,hc.mul hrc,hu.mul hru,?_⟩
  rw [add_mul,← mul_assoc, ← mul_assoc, ← hc y,mul_assoc d]
  exact e.range.add_mem (e.range.mul_mem hx hr) (e.range.mul_mem hd hy)

end Rat

section RatMatrix
open Matrix Polynomial Submodule
variable {I J k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] {v : J → Matrix I I Ω}

lemma central_scalar (x : Ω) : Central (algebraMap Ω (Matrix I I Ω) x) :=
  fun y => Algebra.commutes x y

noncomputable def Closed.eval (h : Closed k v) (t : Ω) : h.alg[X] →+* Matrix I I Ω :=
  (ev t).comp (mapRingHom h.alg.val.toRingHom)

lemma Closed.eval_C (h : Closed k v) (t : Ω) (x : h.alg) :
    h.eval t (C x) = (x : Matrix I I Ω) := by
  change ev t ((C x).map _) = _
  rw [map_C,ev_C];rfl
lemma Closed.eval_X (h : Closed k v) (t : Ω) :
    h.eval t X = algebraMap Ω (Matrix I I Ω) t := by
  change ev t (X.map _) = _
  rw [map_X,ev_X];rfl

lemma rat_range {D : Type} [Ring D] (e : D →+* Matrix I I Ω) (t : Ω)
    (hs : ∀ a : k, algebraMap k (Matrix I I Ω) a ∈ e.range)
    (ht : algebraMap Ω (Matrix I I Ω) t ∈ e.range)
    (hv : ∀ i, v i ∈ e.range) {x : Matrix I I Ω}
    (hx : x ∈ span (IntermediateField.adjoin k {t}) (Set.range v)) : RationalElt e x := by
  have hh (p : k[X]) : algebraMap Ω (Matrix I I Ω) (aeval t p) ∈ e.range := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add]
      exact e.range.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow,
        ← IsScalarTower.algebraMap_apply k Ω]
      exact e.range.mul_mem (hs a) (e.range.pow_mem ht n)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact .of_mem (hv i)
  | zero => exact .of_mem e.range.zero_mem
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a b _ hb =>
    rw [Algebra.smul_def,IsScalarTower.algebraMap_apply (↥(IntermediateField.adjoin k {t}))
      Ω (Matrix I I Ω)]
    refine RationalElt.mul ?_ hb
    obtain ⟨p,q,hq⟩ := (IntermediateField.mem_adjoin_simple_iff k _).mp a.2
    change RationalElt e (algebraMap Ω _ (a : Ω))
    rw [hq]
    by_cases hz : aeval t q = 0
    · rw [hz,div_zero,map_zero]; exact .of_mem e.range.zero_mem
    refine ⟨_,hh q,central_scalar _,(isUnit_iff_ne_zero.mpr hz).map _,?_⟩
    rw [← map_mul,div_mul_cancel₀ _ hz]
    exact hh _

set_option maxHeartbeats 800000 in
lemma Closed.rational_mem (h : Closed k v) (t : Ω) {x : Matrix I I Ω}
    (hx : x ∈ span (IntermediateField.adjoin k {t}) (Set.range v)) :
    RationalElt (A := h.alg[X]) (h.eval t) x := by
  refine rat_range (D := h.alg[X]) (h.eval t) t ?_ ⟨X,h.eval_X t⟩ ?_ hx
  · exact fun a => ⟨C (algebraMap k h.alg a),h.eval_C t _⟩
  · exact fun i => ⟨C ⟨v i,h.mem i⟩,h.eval_C t _⟩

lemma Closed.eval_unit {L : Type} [Field L] [Algebra L Ω] (h : Closed k v)
    (hg : Good k v) {t : Ω} (ht : Transcendental L t)
    (ho : ∀ M ∈ span k (Set.range v), Over L M) :
    ∀ p : h.alg[X], p ≠ 0 → IsUnit (h.eval t p) := by
  intro p hp
  let f := h.alg.val.toRingHom
  change IsUnit (ev t (p.map f))
  apply ev_unit ht
  · intro n
    rw [coeff_map]
    exact ho _ (p.coeff n).2
  · intro n
    rw [coeff_map]
    exact hg _ (p.coeff n).2
  · exact fun hz => hp (Polynomial.map_injective f (by exact Subtype.val_injective) (hz.trans (Polynomial.map_zero _).symm))

lemma Closed.generic_good {t : Ω} (h : Closed k v)
    (he : ∀ p : h.alg[X], p ≠ 0 → IsUnit (h.eval t p)) :
    Good (↥(IntermediateField.adjoin k {t})) v := by
  intro x hx hn
  obtain ⟨r,_,_,hu,p,hp⟩ := h.rational_mem t hx
  have h0 : p ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hp
    exact hn (hu.mul_right_cancel (by rw [zero_mul,hp]))
  exact isUnit_of_mul_isUnit_left (hp ▸ he p h0)

end RatMatrix

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Fresh
open Matrix Submodule IntermediateField Cardinal
variable {I J k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]

lemma countable_adjoin (k : Type) [Field k] [Algebra k Ω] [Countable k]
    (s : Set Ω) (hs : s.Countable) : Countable (↥(adjoin k s)) := by
  apply mk_le_aleph0_iff.mp
  exact (cardinalMk_adjoin_le k s).trans
    (sup_le (sup_le (mk_le_aleph0_iff.mpr inferInstance) hs.le_aleph0) le_rfl)

lemma fresh (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Countable k] [Uncountable Ω] :
    ∃ x : Ω, Transcendental k x := by
  by_contra! h
  have h' : (Set.univ : Set Ω).Countable :=
    (Algebraic.countable k Ω).mono fun x _ => not_not.mp (h x)
  exact Set.not_countable_univ h'

def entries (v : J → Matrix I I Ω) : Set Ω :=
  Set.range (fun x : J × I × I => v x.1 x.2.1 x.2.2)

lemma entries_finite (v : J → Matrix I I Ω) : (entries v).Finite := Set.finite_range _

lemma over_span {v : J → Matrix I I Ω} (L : IntermediateField k Ω) (h : entries v ⊆ L)
    (M : Matrix I I Ω) (hm : M ∈ span k (Set.range v)) : Over L M := by
  have hh : ∀ i j, M i j ∈ L := by
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨r,rfl⟩ := hx; exact fun i j => h ⟨(r,i,j),rfl⟩
    | zero => exact fun _ _ => L.zero_mem
    | add a b _ _ ha hb => exact fun i j => L.add_mem (ha i j) (hb i j)
    | smul a b _ hb =>
      intro i j
      rw [Matrix.smul_apply,Algebra.smul_def]
      exact L.mul_mem (L.algebraMap_mem a) (hb i j)
  exact fun i j => ⟨⟨M i j,hh i j⟩,rfl⟩

lemma tr_nonzero {t : Ω} (ht : Transcendental k t) : t ≠ 0 :=
  fun e => ht (by rw [e]; exact isAlgebraic_zero)

variable {I' J' : Type} [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype J']
    {v : J → Matrix I I Ω} {w : J' → Matrix I' I' Ω}

def RegularEval (h : Closed k v) (t : Ω) :=
  ∀ p : Polynomial h.alg, p ≠ 0 → IsUnit (h.eval t p)

lemma choose_fresh [Countable k] [Uncountable Ω] (h : Closed k v) (h' : Closed k w)
    (hg : Good k v) (hg' : Good k w) :
    ∃ t : Ω, RegularEval h t ∧ RegularEval h' t := by
  let S := entries v ∪ entries w
  let L := adjoin k S
  haveI : Countable L := countable_adjoin k S
    ((entries_finite v).union (entries_finite w)).countable
  obtain ⟨t,ht⟩ := fresh L Ω
  exact ⟨t,h.eval_unit hg ht (over_span L ((Set.subset_union_left).trans (subset_adjoin k S))),
    h'.eval_unit hg' ht (over_span L ((Set.subset_union_right).trans (subset_adjoin k S)))⟩

end Fresh

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Descent
open Polynomial Matrix Submodule IntermediateField
variable {I J Ω T : Type} [Field Ω]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Fintype T]
    {v : J → Matrix I I Ω} {k : Subfield Ω}

abbrev adj (k : Subfield Ω) (x : Ω) : Subfield Ω := (adjoin k {x}).toSubfield
lemma le_adj (k : Subfield Ω) (x : Ω) : k ≤ adj k x :=
  fun y h => (adjoin k {x}).algebraMap_mem (⟨y,h⟩ : k)
lemma mem_adj (k : Subfield Ω) (x : Ω) : x ∈ adj k x :=
  subset_adjoin k _ (Set.mem_singleton x)
lemma count_adj (k : Subfield Ω) [Countable k] (x : Ω) : Countable (adj k x) :=
  countable_adjoin k _ (Set.countable_singleton x)

def HasRoots (k : Subfield Ω) (v : J → Matrix I I Ω) (q : T → Ω) :=
  Fits (span k (Set.range v) : Set (Matrix I I Ω)) (fun i => algebraMap Ω _ (q i))

def push (a : Ω) (q : T → Ω) (i : Option T) : Ω := i.elim a q

lemma push_mem {q : T → Ω} {a : Ω} (ha : a ∈ k) (hq : ∀ i, q i ∈ k) :
    ∀ i, push a q i ∈ k := by rintro (_|i); exact ha; exact hq i

set_option maxHeartbeats 1100000 in
lemma descend (h : Closed k v) (hg : Good k v) {t : Ω} (he : RegularEval h t)
    {a b : Ω} {q : T → Ω} (ha : a ∈ k) (hb : b ∈ k) (hq : ∀ i, q i ∈ k)
    (hr : HasRoots (adj k t) v (push (a*t^2 + b) q)) :
    HasRoots k v (push b (push a q)) := by
  letI := h.divRing hg
  let e := h.eval t
  let u : h.alg := algebraMap k h.alg ⟨a,ha⟩
  let w : h.alg := algebraMap k h.alg ⟨b,hb⟩
  let z := fun i => algebraMap k h.alg ⟨q i,hq i⟩
  let P := fun i : Option T => i.elim (C u * X^2 + C w) (C ∘ z)
  have hp (i) : e (P i) = algebraMap Ω (Matrix I I Ω) (push (a*t^2+b) q i) := by
    cases i with
    | none =>
      change e (C u * X^2 + C w) = algebraMap Ω _ (a*t^2 + b)
      unfold e
      rw [map_add,map_mul,map_pow,h.eval_C,h.eval_C,h.eval_X,map_add,map_mul,map_pow]
      rfl
    | some i => exact h.eval_C t (z i)
  have hfit : Fits {x | RationalElt (A := h.alg[X]) e x} (e ∘ P) := by
    obtain ⟨f,hf,hs,hc⟩ := hr
    exact ⟨f,fun i => h.rational_mem t (hf i),fun i => (hs i).trans (hp i).symm,hc⟩
  have hi := fit_poly (D := h.alg) e he P (fun i => by rw [hp]; exact central_scalar _) hfit
  obtain ⟨g,_,hs,hc⟩ := poly_descent z u w hi
  refine ⟨fun i => (g i : Matrix I I Ω),fun i => (g i).2,?_,?_⟩
  · intro i
    have hh := congrArg h.alg.val (hs i)
    rw [map_pow] at hh
    rcases i with (_|(_|i)) <;> exact hh
  · intro i j hij
    have hh := congrArg h.alg.val (show g i*g j = -(g j*g i) from hc i j hij)
    rw [map_mul,map_neg,map_mul] at hh
    exact hh

end Descent

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Loss of division after adjoining a square root would supply an
-- element with the prescribed square in the old algebra.
section QuadExt
open Matrix Submodule IntermediateField
variable {I J Ω : Type} [Field Ω] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    {v : J → Matrix I I Ω} {k : Subfield Ω} {z : Ω}

lemma quad_elem (hz : z^2 ∈ k) (x : adj k z) :
    ∃ a b : k, (x:Ω) = (a:Ω) + (b:Ω)*z := by
  let d : k := ⟨z^2,hz⟩
  have hi : IsAlgebraic k z := (IsIntegral.of_pow (n:=2) (by decide)
    (show IsIntegral k (z^2) from isIntegral_algebraMap (x:=d))).isAlgebraic
  have hx : x.val ∈ (adjoin k {z}).toSubalgebra := x.property
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hi] at hx
  generalize x.val = w at *
  induction hx using Algebra.adjoin_induction with
  | mem w hw =>
    obtain rfl : w = z := hw
    exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by push_cast;ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,e,rfl⟩ := hy
    refine ⟨a*c+b*e*d,a*e+b*c,?_⟩
    simp only [Subfield.coe_add, Subfield.coe_mul, d]
    ring

lemma quad_span (hz : z^2 ∈ k) {x : Matrix I I Ω}
    (hx : x ∈ span (adj k z) (Set.range v)) :
    ∃ u ∈ span k (Set.range v), ∃ w ∈ span k (Set.range v), x = u + z • w := by
  let S := span k (Set.range v)
  let d : k := ⟨z^2,hz⟩
  induction hx using Submodule.span_induction with
  | mem a ha => exact ⟨a,subset_span ha,0,zero_mem _,by simp⟩
  | zero => exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,e,he,rfl⟩ := hy
    exact ⟨a+c,add_mem ha hc,b+e,add_mem hb he,by rw [smul_add];abel⟩
  | smul a x _ hx =>
    obtain ⟨u,hu,w,hw,rfl⟩ := hx
    obtain ⟨b,c,hc⟩ := quad_elem hz a
    refine ⟨b • u + (c*d) • w,add_mem (S.smul_mem b hu) (S.smul_mem _ hw),
      b • w + c • u,add_mem (S.smul_mem _ hw) (S.smul_mem _ hu),?_⟩
    change (a:Ω) • (u + z • w) = (b:Ω) • u + ((c:Ω)*z^2) • w + z • ((b:Ω) • w + (c:Ω) • u)
    rw [hc]
    ext
    simp only [Matrix.smul_apply, Matrix.add_apply,smul_eq_mul]
    ring

def nilQ : Empty → Ω := Empty.elim

lemma quad_good (h : Closed k v) (hg : Good k v) (hz : z^2 ∈ k)
    (hn : ¬ HasRoots k v (push (z^2) nilQ)) : Good (adj k z) v := by
  intro M hM hm
  obtain ⟨x,hx,y,hy,rfl⟩ := quad_span hz hM
  by_cases h0 : y = 0
  · rw [h0,smul_zero,add_zero] at hm ⊢
    exact hg _ hx hm
  let Y : h.alg := ⟨y,hy⟩
  obtain ⟨u,hu⟩ := h.unit hg Y (by intro e; exact h0 (congrArg Subtype.val e))
  let X : h.alg := ⟨x,hx⟩
  let r : h.alg := X * ↑u⁻¹
  let Z := algebraMap Ω (Matrix I I Ω) z
  have he : (r:Matrix I I Ω) * y = x := by
    change ((r * Y : h.alg) : Matrix I I Ω) = x
    rw [← hu]
    unfold r
    rw [mul_assoc,Units.inv_mul,mul_one]
  have hd : (r:Matrix I I Ω)^2 ≠ Z^2 := by
    intro e
    apply hn
    refine ⟨fun _ => ↑r,fun i => r.2,?_,?_⟩
    · rintro (_|i)
      · exact e.trans (map_pow (algebraMap Ω _) z 2).symm
      · exact i.elim
    · rintro (_|i) (_|j) h <;> first | contradiction | exact i.elim | exact j.elim
  have hzz : Z^2 ∈ span k (Set.range v) := by
    unfold Z
    rw [← map_pow]
    exact h.alg.algebraMap_mem (⟨z^2,hz⟩ : k)
  have hd' := hg _ (sub_mem (show (r:Matrix I I Ω)^2 ∈ span k (Set.range v) from
    h.alg.pow_mem r.2 2) hzz) (sub_ne_zero.mpr hd)
  have he' : ((r:Matrix I I Ω)+Z)*((r:Matrix I I Ω)-Z) = (r:Matrix I I Ω)^2 - Z^2 := by
    rw [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_sub,
      show Z * (r:Matrix I I Ω) = (r:Matrix I I Ω) * Z from central_scalar z _,sq,sq]
    abel
  rw [← he'] at hd'
  rw [show x+z • y = ((r:Matrix I I Ω)+Z)*y by rw [Matrix.add_mul,he,Algebra.smul_def]]
  exact (isUnit_of_mul_isUnit_left hd').mul (hg _ hy h0)

end QuadExt

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Four anticommuting elements with squares a,b,-ab,c are impossible.
-- The product of the first three is ±ab and anticommutes with the fourth.
section NoQuad
variable {D : Type} [DivisionRing D] [CharZero D] {x y z d : D}

lemma Anti.pair (hx : Anti x z) (hy : Anti y z) : Commute (x*y) z := by
  change x*y*z = z*(x*y)
  unfold Anti at *
  rw [mul_assoc,hy,mul_neg,← mul_assoc,hx,neg_mul,neg_neg,mul_assoc]

lemma Anti.square (h : Anti x y) : (x*y)^2 = -(x^2 * y^2) := by
  have hh : y*x = -(x*y) := h.symm
  rw [sq,sq,sq,← mul_assoc, mul_assoc x y x,hh,mul_neg,neg_mul]
  simp only [mul_assoc]

lemma no_quad (hxy : Anti x y) (hxz : Anti x z) (hyz : Anti y z)
    (hxd : Anti x d) (hyd : Anti y d) (hzd : Anti z d) (hc : Central (x^2 * y^2))
    (hz : z^2 = -(x^2*y^2)) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hd0 : d ≠ 0) : False := by
  let m := x^2*y^2
  have hh : (x*y*z)^2 = m^2 := by
    rw [(hxz.pair hyz).mul_pow,hxy.square,hz,neg_mul_neg,sq m]
  have h' : Commute (x*y*z) m := (show Commute m (x*y*z) from hc _).symm
  have ha : x*y*z*d = -(d*(x*y*z)) := by
    rw [mul_assoc,hzd,mul_neg,← mul_assoc,(hxd.pair hyd).eq,mul_assoc]
  have hm : Commute m d := hc _
  have h0 : x*y*z*d = 0 := by
    have he : Commute (x*y*z) d := by
      rcases h'.sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
      · rw [h]; exact hm
      · rw [h]; exact hm.neg_left
    rw [← he.eq] at ha
    have hh : (2:D)*(x*y*z*d) = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero];exact ha
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have hz0 : z ≠ 0 := by
    intro h
    apply neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0))
    rw [← hz,h];simp
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx0 hy0) hz0) hd0 h0

variable {I J Ω : Type} [Field Ω] [CharZero Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] {v : J → Matrix I I Ω} {k : Subfield Ω}

set_option maxHeartbeats 700000 in
lemma no_packet (h : Closed k v) (hg : Good k v) {a b c : Ω}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ¬ HasRoots k v (push c (push a (push b (push (-(a*b)) nilQ)))) := by
  rintro ⟨f,hf,hs,hu⟩
  letI := h.divRing hg
  haveI : CharZero h.alg := charZero_of_injective_algebraMap (algebraMap k h.alg).injective
  let g := fun i => (⟨f i,hf i⟩ : h.alg)
  have hg' (i j) (h : i ≠ j) : Anti (g i) (g j) := Subtype.ext (hu i j h)
  let A := algebraMap Ω (Matrix I I Ω)
  let x := g (some none)
  let y := g (some (some none))
  let z := g (some (some (some none)))
  let d := g none
  have h1 : (↑(x^2) : Matrix I I Ω) = A a := hs _
  have h2 : (↑(y^2) : Matrix I I Ω) = A b := hs _
  have h3 : (↑(z^2) : Matrix I I Ω) = A (-(a*b)) := hs _
  have h4 : (↑(d^2) : Matrix I I Ω) = A c := hs _
  have hn (w : h.alg) (t : Ω) (ht : t ≠ 0) (he : (↑(w^2) : Matrix I I Ω) = A t) : w ≠ 0 := by
    intro h0
    exact ((map_ne_zero A).mpr ht) (by rw [← he,h0,zero_pow (by decide)]; rfl)
  apply no_quad (x := x) (y := y) (z := z) (d := d)
    (hg' _ _ (by decide)) (hg' _ _ (by decide)) (hg' _ _ (by decide))
    (hg' _ _ (by decide)) (hg' _ _ (by decide)) (hg' _ _ (by decide)) _ _
    (hn _ _ ha h1) (hn _ _ hb h2) (hn _ _ hc h4)
  · intro w
    apply Subtype.ext
    simp only [Subalgebra.coe_mul,h1,h2,← map_mul]
    exact central_scalar _ _
  · apply Subtype.ext
    rw [h3,Subalgebra.coe_neg,Subalgebra.coe_mul,h1,h2,map_neg,map_mul]

end NoQuad

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Adjoin a generic solution of one quaternion norm equation. Three
-- applications of polynomial descent rule out loss of division.
section Pfister
open Matrix Submodule IntermediateField
variable {I J Ω : Type} [Field Ω] [CharZero Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] {v : J → Matrix I I Ω} {k l : Subfield Ω}

lemma span_up (e : k ≤ l) {x : Matrix I I Ω} (hx : x ∈ span k (Set.range v)) :
    x ∈ span l (Set.range v) := by
  induction hx using Submodule.span_induction with
  | mem _ h => exact subset_span h
  | zero => exact zero_mem _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul a _ _ hb => exact smul_mem _ (⟨a.1,e a.2⟩:l) hb

lemma Closed.up (h : Closed k v) (e : k ≤ l) : Closed l v :=
  ⟨span_up e h.one,fun i j => span_up e (h.mul i j)⟩

def rhs (a b c x y z : Ω) := -(a*b)*z^2 + (b*y^2 + (a*x^2 + c))
lemma rhs_mem {a b c : Ω} (ha : a ∈ k) (hb : b ∈ k) (hc : c ∈ k) (x y z : Ω) :
    rhs a b c x y z ∈ adj (adj (adj k x) y) z := by
  have h0 := le_adj k x
  have h1 := le_adj (adj k x) y
  have h2 := le_adj (adj (adj k x) y) z
  have hu : k ≤ adj (adj (adj k x) y) z := h0.trans (h1.trans h2)
  exact add_mem (mul_mem (hu (neg_mem (mul_mem ha hb))) (pow_mem (mem_adj _ _) _))
    (add_mem (mul_mem (hu hb) (pow_mem (h2 (mem_adj _ _)) _))
      (add_mem (mul_mem (hu ha) (pow_mem (h2 (h1 (mem_adj _ _))) _)) (hu hc)))

set_option maxHeartbeats 900000 in
lemma pfister_good (h : Closed k v) (hg : Good k v)
    {x y z r a b c : Ω} (ha : a ∈ k) (hb : b ∈ k) (hc : c ∈ k)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hx : RegularEval h x)
    (hy : RegularEval (h.up (le_adj k x)) y)
    (hz : RegularEval (h.up ((le_adj k x).trans (le_adj (adj k x) y))) z)
    (hr : r^2 = rhs a b c x y z) : Good (adj (adj (adj (adj k x) y) z) r) v := by
  let h0 := le_adj k x
  let h1 := le_adj (adj k x) y
  let h2 := le_adj (adj (adj k x) y) z
  have g0 : Good (adj k x) v := h.generic_good hx
  have g1 : Good (adj (adj k x) y) v := (h.up h0).generic_good hy
  have g2 : Good (adj (adj (adj k x) y) z) v := (h.up (h0.trans h1)).generic_good hz
  apply quad_good (h.up (h0.trans (h1.trans h2))) g2 (by rw [hr]; exact rhs_mem ha hb hc x y z)
  rw [hr]
  intro hd
  have hneg := k.neg_mem (k.mul_mem ha hb)
  have ht : a*x^2+c ∈ adj k x :=
    add_mem (mul_mem (h0 ha) (pow_mem (mem_adj _ _) _)) (h0 hc)
  have ht' : b*y^2 + (a*x^2+c) ∈ adj (adj k x) y :=
    add_mem (mul_mem (h1 (h0 hb)) (pow_mem (mem_adj _ _) _)) (h1 ht)
  have h3 := descend (h.up (h0.trans h1)) g1 hz (h1 (h0 hneg)) ht'
    (q := nilQ) (fun i => i.elim) hd
  have h4 := descend (h.up h0) g0 hy (h0 hb) ht
    (push_mem (h0 hneg) (q := nilQ) (fun i => i.elim)) h3
  have h5 := descend h hg hx ha hc
    (push_mem hb (push_mem hneg (q := nilQ) (fun i => i.elim))) h4
  exact no_packet h hg ha0 hb0 hc0 h5

variable {I' J' : Type} [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype J']
    {w : J' → Matrix I' I' Ω}

def Filled (k : Subfield Ω) (a b c : Ω) : Prop :=
  ∃ x ∈ k, ∃ y ∈ k, ∃ z ∈ k, ∃ r ∈ k, r^2 = rhs a b c x y z

structure Safe (k : Subfield Ω) (v : J → Matrix I I Ω) (w : J' → Matrix I' I' Ω) : Prop where
  ct : Countable k
  left : Closed k v
  right : Closed k w
  gl : Good k v
  gr : Good k w

variable [Uncountable Ω] [IsAlgClosed Ω]

lemma Safe.fresh (h : Safe k v w) :
    ∃ x : Ω, RegularEval h.left x ∧ RegularEval h.right x ∧ Safe (adj k x) v w := by
  haveI := h.ct
  obtain ⟨x,hv,hw⟩ := choose_fresh h.left h.right h.gl h.gr
  exact ⟨x,hv,hw,count_adj k x,h.left.up (le_adj _ _),h.right.up (le_adj _ _),
    h.left.generic_good hv,h.right.generic_good hw⟩

lemma Safe.fill (h : Safe k v w) {a b c : Ω} (ha : a ∈ k) (hb : b ∈ k) (hc : c ∈ k)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    ∃ l : Subfield Ω, k ≤ l ∧ Safe l v w ∧ Filled l a b c := by
  obtain ⟨x,hx,hx',h0⟩ := h.fresh
  obtain ⟨y,hy,hy',h1⟩ := h0.fresh
  obtain ⟨z,hz,hz',h2⟩ := h1.fresh
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (rhs a b c x y z) (n := 2) (by decide)
  haveI := h2.ct
  let K := adj (adj (adj k x) y) z
  have hu := le_adj K r
  have hz0 := le_adj (adj (adj k x) y) z
  have hy0 := le_adj (adj k x) y
  have e : k ≤ adj K r := (le_adj k x).trans (hy0.trans (hz0.trans hu))
  refine ⟨adj K r,e,⟨count_adj K r,h.left.up e,h.right.up e,?_,?_⟩,
    x,hu (hz0 (hy0 (mem_adj k x))),y,hu (hz0 (mem_adj _ y)),z,hu (mem_adj _ z),r,
    mem_adj K r,hr⟩
  · exact pfister_good h.left h.gl ha hb hc ha0 hb0 hc0 hx hy hz hr
  · exact pfister_good h.right h.gr ha hb hc ha0 hb0 hc0 hx' hy' hz' hr

end Pfister

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Tower
open Polynomial Module Submodule
variable {Ω : Type} [Field Ω]
variable {I J I' J' : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype J']
    {v : J → Matrix I I Ω} {w : J' → Matrix I' I' Ω} {k l : Subfield Ω}

def P2 (v : J → Matrix I I Ω) : Prop :=
  LinearIndependent Ω v ∧ ∃ n : ℕ, Fintype.card J = 2^n

lemma odd_root [IsAlgClosed Ω] (K : Type) [Field K] [Algebra K Ω] (p : K[X])
    (ho : Odd p.natDegree) :
    ∃ x : Ω, aeval x p = 0 ∧ Odd (finrank K (IntermediateField.adjoin K {x})) := by
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at ho
  | unit u hu => simp [natDegree_eq_zero_of_isUnit hu] at ho
  | mul a i ha hi ih =>
    rw [natDegree_mul hi.ne_zero ha] at ho
    by_cases h : Odd i.natDegree
    · have hd : i.degree ≠ 0 := by
        intro e
        rw [natDegree, e] at h
        simp at h
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω i hd
      refine ⟨x,by rw [map_mul,hx,zero_mul],?_⟩
      have hx' : IsAlgebraic K x := ⟨i,hi.ne_zero,hx⟩
      rw [IntermediateField.adjoin.finrank hx'.isIntegral,← minpoly.eq_of_irreducible hi hx,
        natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero))]
      exact h
    · have ha' : Odd a.natDegree := by
        rw [Nat.odd_iff] at ho h ⊢
        omega
      obtain ⟨x,hx,hfo⟩ := ih ha'
      exact ⟨x,by rw [map_mul,hx,mul_zero],hfo⟩

def Defined (k : Subfield Ω) (p : Polynomial Ω) : Prop := ∀ i, p.coeff i ∈ k
def RootIn (k : Subfield Ω) (p : Polynomial Ω) : Prop := ∃ x ∈ k, p.eval x = 0

lemma Defined.lift {p : Polynomial Ω} (h : Defined k p) : ∃ q : k[X], q.map (algebraMap k Ω) = p :=
  (Polynomial.mem_map_range (algebraMap k Ω)).mpr fun i => ⟨⟨_,h i⟩,rfl⟩

set_option maxHeartbeats 900000 in
lemma Safe.solve_odd [IsAlgClosed Ω] [CharZero Ω] (h : Safe k v w)
    (hv : P2 v) (hw : P2 w) (p : Polynomial Ω) (hp : Defined k p) (ho : Odd p.natDegree) :
    ∃ l : Subfield Ω, k ≤ l ∧ Safe l v w ∧ RootIn l p := by
  obtain ⟨q,rfl⟩ := hp.lift
  rw [natDegree_map] at ho
  obtain ⟨x,hx,hodd⟩ := odd_root (Ω := Ω) k q ho
  haveI := h.ct
  let e := le_adj k x
  exact ⟨adj k x,e,⟨count_adj k x,h.left.up e,h.right.up e,
    Good.odd (E := ↥(IntermediateField.adjoin k {x})) h.left h.gl hv.1 hv.2 hodd,Good.odd (E := ↥(IntermediateField.adjoin k {x})) h.right h.gr hw.1 hw.2 hodd⟩,
    x,mem_adj k x,(eval_map _ _).trans hx⟩

lemma special_of_roots [CharZero Ω]
    (hr : ∀ p : Polynomial Ω, Defined k p → Odd p.natDegree → RootIn k p) : TwoSpecial k := by
  intro E _ _ _ he
  obtain ⟨x,hx⟩ := Field.exists_primitive_element k E
  have hx' : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have hn := IntermediateField.adjoin.finrank hx'
  rw [hx,IntermediateField.finrank_top'] at hn
  let f := algebraMap k Ω
  obtain ⟨z,hz,heval⟩ := hr ((minpoly k x).map f)
    (by intro i; rw [coeff_map]; exact ((minpoly k x).coeff i).2)
    (by rw [natDegree_map,← hn];exact he)
  let y : k := ⟨z,hz⟩
  have hy : aeval y (minpoly k x) = 0 := by
    apply f.injective
    change f ((minpoly k x).eval y) = f 0
    rw [← eval_map_apply,map_zero]
    exact heval
  rw [hn,minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx') hy (minpoly.monic hx'),
    minpoly.eq_X_sub_C',natDegree_X_sub_C]

lemma universal_of_filled
    (hf : ∀ a ∈ k, ∀ b ∈ k, ∀ c ∈ k, a ≠ 0 → b ≠ 0 → c ≠ 0 → Filled k a b c) :
    Universal k := by
  intro a b c ha hb hc
  obtain ⟨x,hx,y,hy,z,hz,r,hr,he⟩ := hf _ a.2 _ b.2 _ c.2
    (fun e => ha (Subtype.ext e)) (fun e => hb (Subtype.ext e)) (fun e => hc (Subtype.ext e))
  refine ⟨⟨r,hr⟩,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,Subtype.ext ?_⟩
  change c.val = (r^2 - a.val*x^2) - b.val * (y^2 - a.val*z^2)
  rw [he,rhs]
  ring

end Tower

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Tower
open Polynomial Module Submodule
variable {Ω : Type} [Field Ω] [CharZero Ω]
variable {I J I' J' : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype J']
    {v : J → Matrix I I Ω} {w : J' → Matrix I' I' Ω} {k l : Subfield Ω}

lemma Good.limit {T : ℕ → Subfield Ω} (mt : Monotone T) (h : ∀ i, Good (T i) v) :
    Good (↥(⨆ i, T i : Subfield Ω)) v := by
  intro x hx hn
  suffices ∃ i, x ∈ span (T i) (Set.range v) by
    obtain ⟨i,hi⟩ := this
    exact h i x hi hn
  clear hn
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨0,subset_span hx⟩
  | zero => exact ⟨0,zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨max i j,add_mem (span_up (mt (le_max_left i j)) hi)
      (span_up (mt (le_max_right i j)) hj)⟩
  | smul a b _ hb =>
    obtain ⟨i,hi⟩ := (Subfield.mem_iSup_of_directed mt.directed_le).mp a.2
    obtain ⟨j,hj⟩ := hb
    exact ⟨max i j,smul_mem _ (⟨a.1,mt (le_max_left i j) hi⟩:T (max i j))
      (span_up (mt (le_max_right i j)) hj)⟩

lemma Safe.limit {T : ℕ → Subfield Ω} (mt : Monotone T) (h : ∀ i, Safe (T i) v w) :
    Safe (⨆ i, T i) v w := by
  refine ⟨?_,(h 0).left.up (le_iSup T 0),(h 0).right.up (le_iSup T 0),
    Good.limit mt (fun i => (h i).gl),Good.limit mt (fun i => (h i).gr)⟩
  change ((⨆ i, T i : Subfield Ω) : Set Ω).Countable
  rw [Subfield.coe_iSup_of_directed mt.directed_le]
  exact Set.countable_iUnion fun i => (h i).ct

-- Enumerate requests at each countable stage. A second countable union
-- handles every finite tuple of elements from the limit.
lemma Safe.iter (h : Safe k v w) (R : ℕ → Subfield Ω → Subfield Ω → Prop)
    (step : ∀ i l, k ≤ l → Safe l v w → ∃ m, l ≤ m ∧ Safe m v w ∧ R i l m) :
    ∃ T : ℕ → Subfield Ω, T 0 = k ∧ Monotone T ∧ (∀ n, Safe (T n) v w) ∧
      ∀ n, R n (T n) (T (n+1)) := by
  let S := {l : Subfield Ω // k ≤ l ∧ Safe l v w}
  have hh (i : ℕ) (l : S) : ∃ m : S, l.1 ≤ m.1 ∧ R i l.1 m.1 := by
    obtain ⟨m,hle,hs,hr⟩ := step i l.1 l.2.1 l.2.2
    exact ⟨⟨m,l.2.1.trans hle,hs⟩,hle,hr⟩
  choose f hf using hh
  let t : ℕ → S := Nat.rec ⟨k,le_rfl,h⟩ f
  exact ⟨fun i => (t i).1,rfl,monotone_nat_of_le_succ (fun i => (hf i (t i)).1),
    fun i => (t i).2.2,fun i => (hf i (t i)).2⟩

lemma Filled.up {a b c : Ω} (hf : Filled k a b c) (e : k ≤ l) : Filled l a b c := by
  obtain ⟨x,hx,y,hy,z,hz,r,hr,he⟩ := hf
  exact ⟨x,e hx,y,e hy,z,e hz,r,e hr,he⟩

lemma RootIn.up {p : Polynomial Ω} (hr : RootIn k p) (e : k ≤ l) : RootIn l p := by
  obtain ⟨x,hx,h⟩ := hr
  exact ⟨x,e hx,h⟩

lemma Defined.up {p : Polynomial Ω} (hd : Defined k p) (e : k ≤ l) : Defined l p :=
  fun i => e (hd i)

lemma req_countable (K : Type) [Field K] [Countable K] : Countable K[X] := by
  let f : K[X] → ℕ →₀ K := fun p => p.toFinsupp.coeff
  apply Function.Injective.countable (f := f)
  intro p q he
  exact Polynomial.ext (fun i => DFunLike.congr_fun he i)

end Tower

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Tower
open Polynomial Module Submodule
variable {Ω : Type} [Field Ω]
variable {I J I' J' : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J]
    [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype J']
    {v : J → Matrix I I Ω} {w : J' → Matrix I' I' Ω} {k l : Subfield Ω}

variable [CharZero Ω] [IsAlgClosed Ω] [Uncountable Ω]

def Solves (l : Subfield Ω) (a b c : Ω) (p : Polynomial Ω) : Prop :=
  (a ≠ 0 → b ≠ 0 → c ≠ 0 → Filled l a b c) ∧ (Odd p.natDegree → RootIn l p)

lemma Solves.up {a b c : Ω} {p : Polynomial Ω} (h : Solves k a b c p)
    (e : k ≤ l) : Solves l a b c p :=
  ⟨fun ha hb hc => (h.1 ha hb hc).up e,fun ho => (h.2 ho).up e⟩

lemma Safe.solve (h : Safe k v w) (hv : P2 v) (hw : P2 w)
    {a b c : Ω} {p : Polynomial Ω}
    (ha : a ∈ k) (hb : b ∈ k) (hc : c ∈ k) (hp : Defined k p) :
    ∃ l, k ≤ l ∧ Safe l v w ∧ Solves l a b c p := by
  obtain ⟨l,e,hl,hf⟩ : ∃ l, k ≤ l ∧ Safe l v w ∧
      (a ≠ 0 → b ≠ 0 → c ≠ 0 → Filled l a b c) := by
    by_cases h0 : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
    · obtain ⟨l,e,hl,hf⟩ := h.fill ha hb hc h0.1 h0.2.1 h0.2.2
      exact ⟨l,e,hl,fun _ _ _ => hf⟩
    · exact ⟨k,le_rfl,h,fun ha hb hc => (h0 ⟨ha,hb,hc⟩).elim⟩
  by_cases ho : Odd p.natDegree
  · obtain ⟨m,e',hm,hr⟩ := hl.solve_odd hv hw p (hp.up e) ho
    exact ⟨m,e.trans e',hm,fun ha hb hc => (hf ha hb hc).up e',fun _ => hr⟩
  · exact ⟨l,e,hl,hf,fun h' => (ho h').elim⟩

def Extension (k l : Subfield Ω) : Prop :=
  ∀ a ∈ k, ∀ b ∈ k, ∀ c ∈ k, ∀ p : Polynomial Ω, Defined k p → Solves l a b c p

lemma Safe.expand (h : Safe k v w) (hv : P2 v) (hw : P2 w) :
    ∃ l, k ≤ l ∧ Safe l v w ∧ Extension k l := by
  haveI := h.ct
  haveI := req_countable k
  obtain ⟨g,hg⟩ := exists_surjective_nat (k × k × k × k[X])
  let R (i : ℕ) (_ l : Subfield Ω) : Prop :=
    Solves l (g i).1.val (g i).2.1.val (g i).2.2.1.val
      ((g i).2.2.2.map (algebraMap k Ω))
  have hs (i : ℕ) (l : Subfield Ω) (e : k ≤ l) (hl : Safe l v w) :
      ∃ m, l ≤ m ∧ Safe m v w ∧ R i l m := by
    apply hl.solve hv hw (e (g i).1.2) (e (g i).2.1.2) (e (g i).2.2.1.2)
    intro n
    rw [coeff_map]
    exact e ((g i).2.2.2.coeff n).2
  obtain ⟨T,ht,mt,hT,hR⟩ := h.iter R hs
  refine ⟨⨆ i, T i,ht ▸ le_iSup T 0,Safe.limit mt hT,?_⟩
  intro a ha b hb c hc p hp
  obtain ⟨q,rfl⟩ := hp.lift
  obtain ⟨i,hi⟩ := hg (⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,q)
  have hh := hR i
  unfold R at hh
  rw [hi] at hh
  exact hh.up (le_iSup T (i+1))

lemma contains_all {T : ℕ → Subfield Ω} (mt : Monotone T)
    (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ ⨆ i, T i) :
    ∃ i, ∀ x ∈ s, x ∈ T i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨i,hi⟩ := (Subfield.mem_iSup_of_directed mt.directed_le).mp
      (hs a (Finset.mem_insert_self _ _))
    obtain ⟨j,hj⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    refine ⟨max i j,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact mt (le_max_left i j) hi
    · exact mt (le_max_right i j) (hj x h)

lemma Safe.complete (h : Safe k v w) (hv : P2 v) (hw : P2 w) :
    ∃ l : Subfield Ω, k ≤ l ∧ Safe l v w ∧ Universal l ∧ TwoSpecial l := by
  obtain ⟨T,ht,mt,hT,hR⟩ := h.iter (fun _ => Extension)
    (fun _ _ _ hl => hl.expand hv hw)
  refine ⟨⨆ i, T i,ht ▸ le_iSup T 0,Safe.limit mt hT,universal_of_filled ?_,special_of_roots ?_⟩
  · intro a ha b hb c hc ha0 hb0 hc0
    obtain ⟨i,hi⟩ := contains_all mt {a,b,c} (by simp [ha,hb,hc])
    have hf := hR i a (hi a (by simp)) b (hi b (by simp)) c (hi c (by simp))
      0 (by intro n; simp)
    exact (hf.1 ha0 hb0 hc0).up (le_iSup T (i+1))
  · intro p hp ho
    obtain ⟨i,hi⟩ := contains_all mt (p.support.image p.coeff) (by
      intro x hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact hp j)
    have hd : Defined (T i) p := by
      intro j
      by_cases hj : p.coeff j = 0
      · rw [hj];exact zero_mem _
      exact hi _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hj))
    exact ((hR i 0 (zero_mem _) 0 (zero_mem _) 0 (zero_mem _) p hd).2 ho).up
      (le_iSup T (i+1))

end Tower

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Start with independent variables u,a,w over the cyclotomic field.
-- Simple roots show that U, U² and B have the required quadratic degrees
-- in the tower above the rational function field in u = U⁴.
section Indets
open Polynomial
variable {Ω : Type} [Field Ω] [CharZero Ω] {k : Subfield Ω} {t b : Ω}

lemma nonsq_generic (ht : Transcendental k t) (s : k[X]) (z : k)
    (h : s.rootMultiplicity z = 1) (hb : b^2 = aeval t s) : b ∉ adj k t := by
  have hs : s ≠ 0 := by intro e; rw [e,rootMultiplicity_zero] at h; contradiction
  have hb' : b ≠ 0 := by
    intro e
    apply ht
    exact ⟨s,hs,by rw [← hb,e];simp⟩
  intro hm
  obtain ⟨p,q,hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k b).mp hm
  have hq : aeval t q ≠ 0 := by
    intro e
    rw [e,div_zero] at hpq
    exact hb' hpq
  have hq' : q ≠ 0 := fun e => hq (by rw [e,map_zero])
  have hp : p ≠ 0 := by
    intro e
    rw [e,map_zero,zero_div] at hpq
    exact hb' hpq
  have he : p*p = s*(q*q) := by
    apply transcendental_iff_injective.mp ht
    rw [map_mul,map_mul,map_mul,← hb,← (eq_div_iff hq).mp hpq]
    ring
  have he' := congrArg (rootMultiplicity z) he
  rw [rootMultiplicity_mul (mul_ne_zero hp hp),
    rootMultiplicity_mul (mul_ne_zero hs (mul_ne_zero hq' hq')),
    rootMultiplicity_mul (mul_ne_zero hq' hq'),h] at he'
  omega

lemma transcendental_not_mem (ht : Transcendental k t) : t ∉ adj k (t^2) := by
  apply nonsq_generic (ht.pow (show 0 < 2 by decide)) X 0 _ (by rw [aeval_X])
  simpa using (rootMultiplicity_X_sub_C_self (x := (0:k)))

lemma binomial_not_mem (ht : Transcendental k t) (hb : b^2 = 1-t^4) : b ∉ adj k t := by
  apply nonsq_generic ht (1-X^4) 1 _ (by simp [hb])
  let p : k[X] := -(1 + X + X^2 + X^3)
  have he : ¬ IsRoot p 1 := by
    rw [IsRoot]
    simp [p]
    norm_num
  have hp : p ≠ 0 := fun e => he (by simp [e])
  have h : (1-X^4 : k[X]) = (X-C 1)*p := by rw [map_one];unfold p;ring
  rw [h,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero 1) hp),
    rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero he,add_zero]

lemma adj_pow_le (k : Subfield Ω) (x : Ω) (n : ℕ) : adj k (x^n) ≤ adj k x := by
  have h : IntermediateField.adjoin k {x^n} ≤ IntermediateField.adjoin k {x} :=
    IntermediateField.adjoin_simple_le_iff.mpr (pow_mem (mem_adj k x) n)
  exact h

lemma two_sep (ht : t ∉ k) {x y : Ω} (hx : x ∈ k) (hy : y ∈ k)
    (h : x + y*t = 0) : x = 0 ∧ y = 0 := by
  have h0 : y = 0 := by
    by_contra hn
    have he : t = -x / y := by
      rw [eq_div_iff hn];linear_combination h
    exact ht (he.symm ▸ div_mem (neg_mem hx) hy)
  exact ⟨by simpa only [h0,zero_mul,add_zero] using h,h0⟩

lemma four_sep (ht : Transcendental k t) {a b c d : Ω}
    (ha : a ∈ adj k (t^4)) (hb : b ∈ adj k (t^4))
    (hc : c ∈ adj k (t^4)) (hd : d ∈ adj k (t^4))
    (h : a + b*t + c*t^2 + d*t^3 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have e : t^4 = (t^2)^2 := by ring
  rw [e] at ha hb hc hd
  have l := adj_pow_le k (t^2) 2
  have hm := mem_adj k (t^2)
  obtain ⟨h0,h1⟩ := two_sep (transcendental_not_mem ht)
    (add_mem (l ha) (mul_mem (l hc) hm)) (add_mem (l hb) (mul_mem (l hd) hm))
    (by linear_combination h)
  have hu := transcendental_not_mem (ht.pow (show 0 < 2 by decide))
  obtain ⟨ha',hc'⟩ := two_sep hu ha hc h0
  obtain ⟨hb',hd'⟩ := two_sep hu hb hd h1
  exact ⟨ha',hb',hc',hd'⟩

end Indets

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section RadLi
variable {Ω : Type} [Field Ω] [CharZero Ω] {k : Subfield Ω} {t b : Ω}

lemma sum2 (f : ZMod 2 → Ω) : ∑ i, f i = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0,1} by decide,
    Finset.sum_insert (by decide),Finset.sum_singleton]

lemma sum4 (f : ZMod 4 → Ω) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0,1,2,3} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  abel

lemma four_sep_sum (ht : Transcendental k t) (f : ZMod 4 → Ω)
    (hf : ∀ i, f i ∈ adj k (t^4)) (h : ∑ i, f i * t^i.val = 0) : ∀ i, f i = 0 := by
  rw [sum4] at h
  change f 0 * t^0 + f 1 * t^1 + f 2 * t^2 + f 3 * t^3 = 0 at h
  rw [pow_zero,mul_one,pow_one] at h
  obtain ⟨h0,h1,h2,h3⟩ := four_sep ht (hf 0) (hf 1) (hf 2) (hf 3) h
  intro i
  have h' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases h' with rfl | rfl | rfl | rfl <;> assumption

lemma bigRad_li (ht : Transcendental k t) (hb : b^2 = 1-t^4) :
    LinearIndependent (adj k (t^4)) (bigRad t b) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  let g (j : ZMod 2) := ∑ i : ZMod 4, (f (i,j) : Ω) * t^i.val
  have hg (j : ZMod 2) : g j ∈ adj k t := by
    apply sum_mem
    intro i _
    exact mul_mem (adj_pow_le k t 4 (f (i,j)).2) (pow_mem (mem_adj k t) _)
  have he : g 0 + g 1 * b = 0 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm,sum2] at hf
    simp only [bigRad,Algebra.smul_def,ZMod.val_zero,ZMod.val_one,pow_zero,pow_one,
      mul_one,← mul_assoc,← Finset.sum_mul] at hf
    exact hf
  obtain ⟨e0,e1⟩ := two_sep (binomial_not_mem ht hb) (hg 0) (hg 1) he
  obtain ⟨i,j⟩ := x
  have ej : g j = 0 := by
    rcases (show j = 0 ∨ j = 1 by revert j;decide) with rfl|rfl <;> assumption
  exact Subtype.ext (four_sep_sum ht (fun r => (f (r,j) : Ω)) (fun r => (f (r,j)).2) ej i)

lemma smallRad_li (ht : Transcendental k t) :
    LinearIndependent (adj k (t^4)) (smallRad t) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf x
  have he : (f 0 : Ω) + (f 1 : Ω)*t^2 = 0 := by
    rw [sum2] at hf
    simp only [smallRad,Algebra.smul_def,ZMod.val_zero,ZMod.val_one,pow_zero,pow_one,mul_one] at hf
    exact hf
  have hu : t^2 ∉ adj k (t^4) := by
    rw [show t^4 = (t^2)^2 by ring]
    exact transcendental_not_mem (ht.pow (by decide))
  obtain ⟨h0,h1⟩ := two_sep hu (f 0).2 (f 1).2 he
  rcases (show x = 0 ∨ x = 1 by revert x;decide) with rfl|rfl
  · exact Subtype.ext h0
  · exact Subtype.ext h1

end RadLi

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- Linear independence of the radicals forces all diagonal entries of
-- a nonzero clock combination to be nonzero.
section Clock
open Matrix Submodule
variable {Ω I J : Type} [Field Ω] [AddCommGroup I] [Fintype I] [DecidableEq I]
    [Fintype J] {k : Subfield Ω} {ζ : Ω} {U : I → Ω} (d : Form I)

noncomputable def shift (x : I) : Matrix I I Ω :=
  mon (fun i => i - x) (fun _ => 1)

lemma shift_add (x y : I) :
    (shift x : Matrix I I Ω) * shift y = shift (x+y) := by
  rw [shift,shift,mon_mul,shift]
  simp only [mul_one]
  congr 1
  funext i
  abel

lemma shift_zero : (shift 0 : Matrix I I Ω) = 1 := by
  simp only [shift,sub_zero]
  exact mon_one

lemma shift_unit (x : I) : IsUnit (shift x : Matrix I I Ω) :=
  ⟨⟨shift x,shift (-x),by rw [shift_add,add_neg_cancel,shift_zero],
    by rw [shift_add,neg_add_cancel,shift_zero]⟩,rfl⟩

lemma Good.shifted {v : J → Matrix I I Ω} (h : Good k v) (x : I) :
    Good k (fun i => shift x * v i) := by
  intro M hm hn
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  simp only [← Matrix.mul_smul,← Matrix.mul_sum] at hn ⊢
  refine (shift_unit _).mul (h _ ?_ (right_ne_zero_of_mul hn))
  exact sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_range_self i))

noncomputable def Form.clock (ζ : Ω) (U : I → Ω) (y : I) : Matrix I I Ω :=
  diagonal (fun i => U y * ep ζ (d.p y i))

lemma Form.clock_good (hz : IsPrimitiveRoot ζ 4) (hζ : ζ ∈ k) (hu : LinearIndependent k U) :
    Good k (d.clock ζ U) := by
  intro M hm hn
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  let e (y i : I) : k := ⟨ep ζ (d.p y i),pow_mem hζ _⟩
  let g (i : I) := ∑ y, (c y * e y i) • U y
  have he : M = diagonal g := by
    rw [← hc]
    ext i j
    rw [Matrix.sum_apply]
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq]
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.smul_apply,clock,diagonal_apply_eq]
      change (c y : Ω) * (U y * ep ζ (d.p y i)) = (c y : Ω) * ep ζ (d.p y i) * U y
      ring
    · simp [Matrix.smul_apply,clock,diagonal_apply_ne _ h]
  rw [Matrix.isUnit_iff_isUnit_det,he,Matrix.det_diagonal,isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hi
  have hf (j : I) : c j = 0 := by
    have h0 := Fintype.linearIndependent_iff.mp hu (fun y => c y * e y i) hi j
    exact (mul_eq_zero.mp h0).resolve_right (fun h => ep_ne hz _ (congrArg Subtype.val h))
  apply hn
  rw [← hc]
  simp [hf]

lemma Form.basis_eq (ζ : Ω) (A U : I → Ω) (i j : I) :
    d.basisMat ζ A U (i,j) = A i • (shift i * d.clock ζ U j) := by
  have h : d.clock ζ U j = mon (fun i => i) (fun i => U j * ep ζ (d.p j i)) := by
    ext x y
    by_cases he : x = y
    · subst y;simp [mon,clock]
    · simp [mon,clock,diagonal_apply_ne _ he,he]
  rw [h,shift,mon_mul,mon_smul,basisMat]
  simp only [one_mul,mul_assoc]

end Clock

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Grades
open Submodule Polynomial Matrix
variable {Ω I J H : Type} [Field Ω] [Fintype I] [DecidableEq I] [Fintype J]
    {k : Subfield Ω} {n : ℕ} [NeZero n] {t : Ω} {v : ZMod n → J → Matrix I I Ω}
    {M N : Matrix I I Ω}

-- Use a polynomial in a fresh variable with coefficients in shifted
-- matrix spaces indexed by the exponent modulo n. Clearing denominators
-- in the nth power preserves this condition.
def Graded (k : Subfield Ω) (t : Ω) (v : ZMod n → J → Matrix I I Ω)
    (M : Matrix I I Ω) : Prop :=
  ∃ p : (Matrix I I Ω)[X], ev t p = M ∧
    ∀ j : ℕ, p.coeff j ∈ span k (Set.range (v (j : ZMod n)))

lemma Graded.zero (k : Subfield Ω) (t : Ω) (v : ZMod n → J → Matrix I I Ω) :
    Graded k t v 0 := ⟨0,map_zero _,by simp⟩

lemma Graded.add (hM : Graded k t v M) (hN : Graded k t v N) :
    Graded k t v (M+N) := by
  obtain ⟨p,rfl,hp⟩ := hM
  obtain ⟨q,rfl,hq⟩ := hN
  exact ⟨p+q,map_add _ _ _,fun j => by rw [coeff_add]; exact add_mem (hp j) (hq j)⟩

lemma ev_shift (t : Ω) (p : (Matrix I I Ω)[X]) (j : ℕ) :
    ev t (X^j*p) = t^j • ev t p := by
  rw [map_mul,map_pow,ev_X,← map_pow,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]

lemma Graded.term {j : ℕ} (hm : M ∈ span k (Set.range (v (j : ZMod n)))) (t : Ω) :
    Graded k t v (t^j • M) := by
  refine ⟨monomial j M,?_,?_⟩
  · rw [← C_mul_X_pow_eq_monomial,← (commute_X_pow _ _).eq,ev_shift,ev_C]
  · intro r
    rw [coeff_monomial]
    split_ifs with e
    · subst r;exact hm
    · exact zero_mem _

lemma Graded.scale (hM : Graded k t v M) (q : k[X]) :
    Graded k t v (aeval (t^n) q • M) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,add_smul];exact hp.add hq
  | monomial j a =>
    obtain ⟨p,rfl,hp⟩ := hM
    refine ⟨C (scalar I (a:Ω)) * (X^(n*j)*p),?_,?_⟩
    · rw [map_mul,ev_C,ev_shift,Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul,
        aeval_monomial,mul_smul,pow_mul]
      rfl
    · intro r
      rw [coeff_C_mul,coeff_X_pow_mul',Matrix.scalar_apply,← Matrix.smul_eq_diagonal_mul]
      split_ifs with hr
      · have hh := hp (r-n*j)
        rw [Nat.cast_sub hr,Nat.cast_mul,ZMod.natCast_self,zero_mul,sub_zero] at hh
        exact smul_mem _ a hh
      · rw [smul_zero];exact zero_mem _

def Fractional (k : Subfield Ω) (t : Ω) (v : ZMod n → J → Matrix I I Ω)
    (M : Matrix I I Ω) : Prop :=
  ∃ q : k[X], aeval (t^n) q ≠ 0 ∧ Graded k t v (aeval (t^n) q • M)

lemma Graded.frac (h : Graded k t v M) : Fractional k t v M :=
  ⟨1,by rw [map_one];exact one_ne_zero,by rw [map_one,one_smul];exact h⟩

lemma Fractional.add (hM : Fractional k t v M) (hN : Fractional k t v N) :
    Fractional k t v (M+N) := by
  obtain ⟨p,hp,hm⟩ := hM
  obtain ⟨q,hq,hn⟩ := hN
  refine ⟨p*q,by rw [map_mul];exact mul_ne_zero hp hq,?_⟩
  rw [map_mul,smul_add]
  have h := (hm.scale q).add (hn.scale p)
  rw [← mul_smul,mul_comm (aeval (t^n) q),← mul_smul] at h
  exact h

lemma Fractional.scale (hM : Fractional k t v M) (a : adj k (t^n)) :
    Fractional k t v (a • M) := by
  obtain ⟨p,q,h⟩ := (IntermediateField.mem_adjoin_simple_iff k _).mp a.2
  change Fractional k t v ((a:Ω) • M)
  rw [h]
  by_cases hq : aeval (t^n) q = 0
  · rw [hq,div_zero,zero_smul];exact (Graded.zero _ _ _).frac
  obtain ⟨r,hr,hm⟩ := hM
  refine ⟨r*q,by rw [map_mul];exact mul_ne_zero hr hq,?_⟩
  rw [map_mul,← mul_smul,mul_assoc,mul_div_cancel₀ _ hq,mul_comm,mul_smul]
  exact hm.scale _

end Grades

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Grades
open Submodule Polynomial Matrix
variable {Ω I J H : Type} [Field Ω] [Fintype I] [DecidableEq I] [Fintype J]
    {k : Subfield Ω} {n : ℕ} [NeZero n] {t : Ω} {v : ZMod n → J → Matrix I I Ω}
    {M N : Matrix I I Ω}

def FreePoint (k : Subfield Ω) (t : Ω) (v : ZMod n → J → Matrix I I Ω) : Prop :=
  ∃ L : IntermediateField k Ω, Transcendental L t ∧ ∀ i, entries (v i) ⊆ L

lemma common_point [Nonempty I] [Uncountable Ω] (k : Subfield Ω) [Countable k]
    {I' J' : Type} [Fintype I'] [DecidableEq I'] [Nonempty I'] [Fintype J']
    (v : ZMod n → J → Matrix I I Ω) (w : ZMod n → J' → Matrix I' I' Ω) :
    ∃ t : Ω, t ≠ 0 ∧ FreePoint k t v ∧ FreePoint k t w := by
  let S := (⋃ i, entries (v i)) ∪ (⋃ i, entries (w i))
  let L := IntermediateField.adjoin k S
  haveI : Countable L := countable_adjoin k S
    ((Set.countable_iUnion (fun i => (entries_finite (v i)).countable)).union
      (Set.countable_iUnion (fun i => (entries_finite (w i)).countable)))
  obtain ⟨t,ht⟩ := fresh L Ω
  refine ⟨t,tr_nonzero ht,⟨L,ht,?_⟩,L,ht,?_⟩
  · intro i x hx
    exact IntermediateField.subset_adjoin k S (Or.inl (Set.mem_iUnion.mpr ⟨i,hx⟩))
  · intro i x hx
    exact IntermediateField.subset_adjoin k S (Or.inr (Set.mem_iUnion.mpr ⟨i,hx⟩))

lemma Fractional.unit [Nonempty I] (ht : FreePoint k t v) (hg : ∀ i, Good k (v i))
    (hm : Fractional k t v M) (hn : M ≠ 0) : IsUnit M := by
  obtain ⟨L,hL,hv⟩ := ht
  obtain ⟨q,hq,p,he,hp⟩ := hm
  have h0 : p ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact (smul_ne_zero hq hn) he.symm
  have hu := ev_unit hL p (fun j => over_span L (hv _) _ (hp j))
    (fun j => hg _ _ (hp j)) h0
  rw [he,Matrix.smul_eq_diagonal_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

lemma graded_good [Nonempty I] (ht : FreePoint k t v) (hg : ∀ i, Good k (v i))
    (f : H → Matrix I I Ω) (hf : ∀ i, Graded k t v (f i)) :
    Good (adj k (t^n)) f := by
  intro M hm
  apply Fractional.unit ht hg
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact (hf i).frac
  | zero => exact (Graded.zero _ _ _).frac
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ hb => exact hb.scale a

end Grades

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Products
open Submodule Matrix
variable {Ω : Type} [Field Ω] {k : Subfield Ω} {I : Type} [AddCommGroup I] [Fintype I]
    [DecidableEq I] {ζ : Ω}

def Mults (k : Subfield Ω) (A : I → Ω) := ∀ x y, ∃ c ∈ k, A x * A y = c * A (x+y)

lemma power_mult {x : Ω} {n : ℕ} [NeZero n] (hx : x^n ∈ k) :
    Mults k (fun i : ZMod n => x^i.val) := by
  intro i j
  refine ⟨(x^n)^((i.val+j.val)/n),pow_mem hx _,?_⟩
  rw [← pow_add,← pow_mul,← pow_add,ZMod.val_add,Nat.add_comm (_*_),
    Nat.mod_add_div]

lemma big_mult {x y : Ω} (hx : x^4 ∈ k) (hy : y^2 ∈ k) : Mults k (bigRad x y) := by
  intro i j
  obtain ⟨a,ha,h⟩ := power_mult hx i.1 j.1
  obtain ⟨b,hb,h'⟩ := power_mult hy i.2 j.2
  refine ⟨a*b,mul_mem ha hb,?_⟩
  unfold bigRad
  rw [Prod.fst_add,Prod.snd_add,mul_mul_mul_comm, h,h']
  ring

lemma small_mult {x : Ω} (hx : x^4 ∈ k) : Mults k (smallRad x) :=
  power_mult (x := x^2) (n := 2) (by rw [← pow_mul];exact hx)

lemma Form.closed (d : Form I) (hz : IsPrimitiveRoot ζ 4) (hζ : ζ ∈ k)
    {A U : I → Ω} (ha : Mults k A) (hu : Mults k U)
    (ha0 : A 0 = 1) (hu0 : U 0 = 1) :
    Closed k (d.basisMat ζ A U) := by
  constructor
  · apply subset_span
    refine ⟨(0,0),?_⟩
    simp only [basisMat,ha0,hu0,d.zero,sub_zero,ep,ZMod.val_zero,pow_zero,mul_one]
    exact mon_one
  · rintro ⟨x,y⟩ ⟨u,v⟩
    obtain ⟨c,hc,h1⟩ := ha x u
    obtain ⟨e,he,h2⟩ := hu y v
    let r := c*e*ep ζ (-d.p y u)
    have hr : r ∈ k := mul_mem (mul_mem hc he) (pow_mem hζ _)
    have heq : d.basisMat ζ A U (x,y) * d.basisMat ζ A U (u,v) =
        r • d.basisMat ζ A U (x+u,y+v) := by
      rw [basisMat,basisMat,basisMat,mon_mul,mon_smul]
      congr 1
      · funext i; change i - u - x = i - (x+u); abel
      · funext i
        rw [d.rsub,sub_eq_add_neg,ep_add hz,d.add,ep_add hz]
        unfold r
        calc
          _ = (A x * A u) * (U y * U v) *
              (ep ζ (d.p y i) * ep ζ (-d.p y u) * ep ζ (d.p v i)) := by ring
          _ = _ := by rw [h1,h2];ring
    rw [heq]
    exact smul_mem _ (⟨r,hr⟩:k) (subset_span (Set.mem_range_self _))

lemma big_closed (hz : IsPrimitiveRoot ζ 4) (hζ : ζ ∈ k)
    {A U W B : Ω} (ha : A^4 ∈ k) (hu : U^4 ∈ k) (hw : W^2 ∈ k) (hb : B^2 = 1-U^4) :
    Closed k (bigFamily ζ A U W B) := by
  apply bigDot.closed hz hζ (big_mult ha hw) (big_mult hu (by rw [hb];exact sub_mem (one_mem _) hu))
    <;> simp [bigRad]

lemma small_closed (hz : IsPrimitiveRoot ζ 4) (hζ : ζ ∈ k)
    {A U : Ω} (ha : A^4 ∈ k) (hu : U^4 ∈ k) :
    Closed k (smallFamily ζ A U) := by
  apply smallDot.closed hz hζ (small_mult ha) (small_mult hu) <;> simp [smallRad]

end Products

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

section Symbols
open Matrix Submodule
variable {Ω : Type} [Field Ω] {k : Subfield Ω} {ζ U B A W : Ω}

noncomputable def largeA (ζ U B : Ω) (x : ZMod 4) (y : Big) : Matrix Big Big Ω :=
  shift (x,0) * bigDot.clock ζ (bigRad U B) y

noncomputable def largeAW (ζ A U B : Ω) (x : ZMod 4 × Big) : Matrix Big Big Ω :=
  A^x.1.val • largeA ζ U B x.1 x.2

noncomputable def largeW (ζ A U B : Ω) (x : ZMod 2) (y : ZMod 4 × Big) :
    Matrix Big Big Ω := shift (0,x) * largeAW ζ A U B y

def half4 (x : ZMod 4) : ZMod 2 := ((x.val / 2 : ℕ) : ZMod 2)

lemma half4_two (x : ZMod 2) : half4 ((2*x.val : ℕ) : ZMod 4) = x := by
  revert x;decide

noncomputable def littleA (ζ U : Ω) (x : ZMod 4) (y : Small) : Matrix Small Small Ω :=
  shift (half4 x) * smallDot.clock ζ (smallRad U) y

noncomputable def littleW (ζ A U : Ω) (_ : ZMod 2) := smallFamily ζ A U

lemma stage_A (hz : IsPrimitiveRoot ζ 4) (hζ : ζ ∈ k)
    (hu : LinearIndependent k (bigRad U B)) (ht : FreePoint k A (largeA ζ U B)) :
    Good (adj k (A^4)) (largeAW ζ A U B) := by
  apply graded_good ht (fun i => (bigDot.clock_good hz hζ hu).shifted (i,0))
  intro i
  unfold largeAW
  apply Graded.term
  rw [ZMod.natCast_zmod_val]
  exact subset_span (Set.mem_range_self _)

lemma stage_Q (hz : IsPrimitiveRoot ζ 4) (hζ : ζ ∈ k)
    (hu : LinearIndependent k (smallRad U)) (ht : FreePoint k A (littleA ζ U)) :
    Good (adj k (A^4)) (smallFamily ζ A U) := by
  apply graded_good ht (fun i => (smallDot.clock_good hz hζ hu).shifted (half4 i))
  rintro ⟨i,j⟩
  rw [smallFamily,Form.basis_eq,smallRad,← pow_mul]
  apply Graded.term
  apply subset_span
  exact ⟨j,by rw [littleA,half4_two]⟩

lemma stage_W (hg : Good k (largeAW ζ A U B)) (ht : FreePoint k W (largeW ζ A U B)) :
    Good (adj k (W^2)) (bigFamily ζ A U W B) := by
  apply graded_good ht (fun i => hg.shifted (0,i))
  rintro ⟨⟨x,y⟩,z⟩
  have he : bigFamily ζ A U W B ((x,y),z) = W^y.val • largeW ζ A U B y (x,z) := by
    rw [bigFamily,Form.basis_eq,largeW,largeAW,largeA,Matrix.mul_smul,← Matrix.mul_assoc,
      shift_add,← mul_smul,mul_comm (W^y.val)]
    simp [bigRad]
  rw [he]
  apply Graded.term
  rw [ZMod.natCast_zmod_val]
  exact subset_span (Set.mem_range_self _)

lemma stage_QW (hg : Good k (smallFamily ζ A U)) (ht : FreePoint k W (littleW ζ A U)) :
    Good (adj k (W^2)) (smallFamily ζ A U) := by
  apply graded_good ht (fun _ => hg)
  intro j
  have h : smallFamily ζ A U j ∈ span k (Set.range (littleW ζ A U ((0:ℕ):ZMod 2))) :=
    subset_span (Set.mem_range_self _)
  simpa only [pow_zero,one_smul] using Graded.term (v := littleW ζ A U) (j := 0) h W

end Symbols

end OMA.C4
open OMA.S_arxiv_1904_03635_c2
namespace OMA.C4
open Classical

-- The ambient algebraically closed field supplies fresh transcendental
-- elements over each countable subfield. Only the final subfield and a
-- finite normal extension enter the Laurent series construction.
section Example
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Uncountable Ω]

set_option maxHeartbeats 1400000 in
lemma initial_field {η : Ω} (hη : IsPrimitiveRoot η 8) :
    ∃ (k : Subfield Ω) (A U W B : Ω),
      A ≠ 0 ∧ U ≠ 0 ∧ W ≠ 0 ∧ B ≠ 0 ∧ η ∈ k ∧ A^4 ∈ k ∧ U^4 ∈ k ∧ W^2 ∈ k ∧
      B^2 = 1-U^4 ∧ Safe k (bigFamily (η^2) A U W B) (smallFamily (η^2) A U) := by
  let k₀ := (IntermediateField.adjoin ℚ {η}).toSubfield
  have hη₀ : η ∈ k₀ := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton η)
  haveI : Countable k₀ := countable_adjoin ℚ _ (Set.countable_singleton η)
  obtain ⟨U,hU⟩ := fresh k₀ Ω
  obtain ⟨B,hB⟩ := IsAlgClosed.exists_pow_nat_eq (1-U^4) (n := 2) (by decide)
  have hb : B ≠ 0 := fun e => binomial_not_mem hU hB (e.symm ▸ zero_mem _)
  let ζ := η^2
  have hz : IsPrimitiveRoot ζ 4 := IsPrimitiveRoot.pow (by decide) hη rfl
  let k₁ := adj k₀ (U^4)
  haveI : Countable k₁ := count_adj _ _
  have hη₁ : η ∈ k₁ := le_adj _ _ hη₀
  have hζ : ζ ∈ k₁ := pow_mem hη₁ _
  obtain ⟨A,ha,ta,ta'⟩ := common_point k₁ (largeA ζ U B) (littleA ζ U)
  have ld := stage_A hz hζ (bigRad_li hU hB) ta
  have lq := stage_Q hz hζ (smallRad_li hU) ta'
  let k₂ := adj k₁ (A^4)
  haveI : Countable k₂ := count_adj _ _
  obtain ⟨W,hw,tw,tw'⟩ := common_point k₂ (largeW ζ A U B) (littleW ζ A U)
  let k := adj k₂ (W^2)
  have e : k₁ ≤ k := (le_adj k₁ (A^4)).trans (le_adj k₂ (W^2))
  have ha4 : A^4 ∈ k := le_adj k₂ (W^2) (mem_adj k₁ _)
  have hu4 : U^4 ∈ k := e (mem_adj k₀ _)
  have hw2 : W^2 ∈ k := mem_adj k₂ _
  exact ⟨k,A,U,W,B,ha,tr_nonzero hU,hw,hb,e hη₁,ha4,hu4,hw2,hB,count_adj k₂ _,
    big_closed hz (e hζ) ha4 hu4 hw2 hB,small_closed hz (e hζ) ha4 hu4,
    stage_W ld tw,stage_QW lq tw'⟩

set_option maxHeartbeats 1200000 in
lemma example_field {η : Ω} (hη : IsPrimitiveRoot η 8) :
    ∃ (k : Subfield Ω) (A U W B : Ω),
      A ≠ 0 ∧ U ≠ 0 ∧ W ≠ 0 ∧ B ≠ 0 ∧ η ∈ k ∧ A^4 ∈ k ∧ U^4 ∈ k ∧ W^2 ∈ k ∧
      B^2 = 1-U^4 ∧ Good k (bigFamily (η^2) A U W B) ∧ Good k (smallFamily (η^2) A U) ∧
      Universal k ∧ TwoSpecial k := by
  obtain ⟨k,A,U,W,B,ha,hu,hw,hb,he,ha4,hu4,hw2,hb2,hs⟩ := initial_field hη
  have hz : IsPrimitiveRoot (η^2) 4 := IsPrimitiveRoot.pow (by decide) hη rfl
  have hD : P2 (bigFamily (η^2) A U W B) :=
    ⟨bigDot.basis_li hz (bigRad_ne ha hw) (bigRad_ne hu hb),6,by
      simp [Big,Fintype.card_prod,ZMod.card]⟩
  have hQ : P2 (smallFamily (η^2) A U) :=
    ⟨smallDot.basis_li hz (smallRad_ne ha) (smallRad_ne hu),2,by
      simp [Small,Fintype.card_prod,ZMod.card]⟩
  obtain ⟨l,e,hl,hun,hp⟩ := hs.complete hD hQ
  exact ⟨l,A,U,W,B,ha,hu,hw,hb,e he,e ha4,e hu4,e hw2,hb2,hl.gl,hl.gr,hun,hp⟩

end Example

end OMA.C4

open OMA.S_arxiv_1904_03635_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_03635_c2.main) := by
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨η,hη⟩ : ∃ η : ℂ, IsPrimitiveRoot η 8 := ⟨_,Complex.isPrimitiveRoot_exp 8 (by decide)⟩
  obtain ⟨k,A,U,W,B,ha,hu,hw,hb,he,ha4,hu4,hw2,hb2,hD,hQ,hun,hp⟩ :=
    OMA.C4.example_field hη
  let ξ : k := ⟨η,he⟩
  have hξ : IsPrimitiveRoot ξ 8 :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k ℂ) hη (algebraMap k ℂ).injective
  exact OMA.C4.negative ξ hξ A U W B ha hu hw hb ⟨_,ha4⟩ ⟨_,hu4⟩ ⟨_,hw2⟩
    rfl rfl rfl hb2 hD hQ hun hp

