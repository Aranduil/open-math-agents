import OMAStatements.S_mo_458116

open NumberField ClassGroup OMA.S_mo_458116
open scoped NumberField nonZeroDivisors

namespace Reduction31567
noncomputable section
section Core

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem order_aux : orderOf (2 : ZMod 5261) = 5260 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide +kernel)
  intro r hr hd
  rw [show 5260 = 2 * 2 * 5 * 263 by decide, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul] at hd
  have h : r = 2 ∨ r = 5 ∨ r = 263 := by
    rcases hd with ((h | h) | h) | h
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h)
    · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
  rcases h with rfl | rfl | rfl <;> decide +kernel

variable {A B : Type} [CommGroup A] [CommGroup B] [Finite A] [Finite B]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma exact_obstruction (ka : ∀ x : A, x ^ 2 = 1) (kb : ∀ x : B, x ^ 2 = 1)
    (f : A →* B) (g : B →* A) (hex : g.ker = f.range)
    (hne : g.range < f.ker) (hbound : Nat.card f.ker < 2 ^ 5260)
    (hmod : Nat.card A ≡ Nat.card B [MOD 5261]) : False := by
  have ha := f.ker.card_mul_index
  have hb := g.ker.index_mul_card
  rw [Subgroup.index_ker] at ha
  rw [Subgroup.index_ker, hex] at hb
  have hlt : Nat.card g.range < Nat.card f.ker := by
    exact lt_of_not_ge fun h => hne.ne (Subgroup.eq_of_le_of_card_ge hne.le h)
  have hpa : IsPGroup 2 A := fun x => ⟨1, by simpa using ka x⟩
  have hpb : IsPGroup 2 B := fun x => ⟨1, by simpa using kb x⟩
  obtain ⟨a, ea⟩ := IsPGroup.iff_card.mp hpa
  obtain ⟨b, eb⟩ := IsPGroup.iff_card.mp hpb
  have lt : b < a := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [← ea, ← eb, ← ha, ← hb]
    exact Nat.mul_lt_mul_of_pos_right hlt Nat.card_pos
  have hlim : a < b + 5260 := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add, ← ea, ← eb, ← ha, ← hb, mul_comm _ (2 ^ 5260), ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right
      (hbound.trans_le (Nat.le_mul_of_pos_right _ Nat.card_pos)) Nat.card_pos
  have hz : (2 : ZMod 5261) ≠ 0 := by decide
  haveI : Fact (Nat.Prime 5261) := ⟨by norm_num⟩
  rw [ea, eb, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hmod
  have hd : orderOf (2 : ZMod 5261) ∣ (a-b) := by
    apply orderOf_dvd_of_pow_eq_one
    apply mul_right_cancel₀ (pow_ne_zero b hz)
    rw [← pow_add, Nat.sub_add_cancel lt.le, one_mul, hmod]
  rw [order_aux] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

variable {Γ : Type} [Group Γ]

def torsion2 (H : Subgroup A) : Subgroup A where
  carrier := {x | x ∈ H ∧ x ^ 2 = 1}
  one_mem' := ⟨H.one_mem, one_pow _⟩
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by rw [mul_pow, ha.2, hb.2, one_mul]⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

def fix2 (H : Subgroup A) (s : Γ → A →* A) : Subgroup A where
  carrier := {x | x ∈ torsion2 H ∧ ∀ g, s g x = x}
  one_mem' := ⟨(torsion2 H).one_mem, fun _ => map_one _⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨(torsion2 H).mul_mem ha.1 hb.1, fun g => by rw [map_mul, ha.2, hb.2]⟩
  inv_mem' := fun {a} ha => ⟨(torsion2 H).inv_mem ha.1, fun g => by rw [map_inv, ha.2]⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma orbit_card (hΓ : Nat.card Γ = 5261) (H : Subgroup A) (s : Γ → A →* A)
    (hs1 : ∀ x, s 1 x = x) (hsm : ∀ g h x, s (g*h) x = s g (s h x))
    (hsH : ∀ g x, x ∈ H → s g x ∈ H) :
    Nat.card (torsion2 H) ≡ Nat.card (fix2 H s) [MOD 5261] := by
  letI : MulAction Γ (torsion2 H) := {
    smul := fun g a => ⟨s g a, hsH g a a.property.1, by rw [← map_pow, a.property.2, map_one]⟩
    one_smul := fun a => Subtype.ext (hs1 _)
    mul_smul := fun g h a => Subtype.ext (hsm g h _) }
  let e : (MulAction.fixedPoints Γ (torsion2 H)) ≃ (fix2 H s) := {
    toFun := fun a => ⟨a.val, a.val.property, fun g => congrArg Subtype.val (a.property g)⟩
    invFun := fun a => ⟨⟨a.val, a.property.1⟩, fun g => Subtype.ext (a.property.2 g)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  haveI : Fact (Nat.Prime 5261) := ⟨by norm_num⟩
  have hp : IsPGroup 5261 Γ := IsPGroup.of_card (n := 1) (by rw [pow_one, hΓ])
  rw [← Nat.card_congr e]
  exact hp.card_modEq_card_fixedPoints _

open QuotientGroup
variable {P : Type} [CommGroup P]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma criterion (hΓ : Nat.card Γ = 5261) (i : P →* A) (N : A →* P)
    (ni : ∀ a, N (i a) = a ^ 2)
    (s : Γ → A →* A) (hs1 : ∀ x, s 1 x = x) (hsm : ∀ g h x, s (g*h) x = s g (s h x))
    (hsH : ∀ g x, x ∈ i.range → s g x ∈ i.range)
    (hsK : ∀ g x, N x = 1 → N (s g x) = 1)
    (comm : ∀ g x, s g (i (N x)) = i (N (s g x)))
    (bd : Nat.card (fix2 N.ker s ⊓ i.range : Subgroup A) < 2 ^ 5260)
    (lift : ∀ x, x ^ 2 = i (N x) → (∀ g, s g x / x ∈ i.range) →
      ∃ y, y ^ 2 = 1 ∧ N y = 1 ∧ (∀ g, s g y = y) ∧ y / x ∈ i.range)
    (miss : ∃ z ∈ i.range, N z = 1 ∧ (∀ g, s g z = z) ∧ ∀ x, x ^ 2 / i (N x) ≠ z) :
    ¬ ∃ e : (A ⧸ i.range) ≃ {x : A // N x = 1},
      ∀ a b, (e (a*b)).1 = (e a).1 * (e b).1 := by
  rintro ⟨e, he⟩
  let Q := A ⧸ i.range
  let q : A →* Q := mk' i.range
  have q1 (x : A) : q x = 1 ↔ x ∈ i.range := QuotientGroup.eq_one_iff _
  have qe (x y : A) : q x = q y ↔ x / y ∈ i.range := by
    rw [← q1, map_div, div_eq_one]
  let t : Γ → Q →* Q := fun g => QuotientGroup.map _ _ (s g) (fun {x} hx => hsH g x hx)
  have tq (g : Γ) (x : A) : t g (q x) = q (s g x) := rfl
  have oq := orbit_card hΓ (⊤ : Subgroup Q) t
    (by intro a; obtain ⟨x, rfl⟩ := mk'_surjective i.range a; exact (tq 1 x).trans (congrArg q (hs1 x)))
    (by
      intro g h a
      obtain ⟨x, rfl⟩ := mk'_surjective i.range a
      change q (s (g*h) x) = q (s g (s h x))
      rw [hsm])
    (fun _ _ _ => trivial)
  have ok := orbit_card hΓ N.ker s hs1 hsm hsK
  have h1 : (e 1).1 = 1 := by
    apply mul_left_cancel (a := (e 1).1)
    rw [← he, one_mul, mul_one]
  let ee : torsion2 (⊤ : Subgroup Q) ≃ torsion2 N.ker := {
    toFun := fun x => ⟨(e x).1, (e x).2, by rw [pow_two, ← he, ← pow_two, x.property.2, h1]⟩
    invFun := fun y =>
      let x := e.symm ⟨y.val, y.property.1⟩
      ⟨x, trivial, by
        apply e.injective
        apply Subtype.ext
        have h : (e x).val = y.val := congrArg Subtype.val (e.apply_symm_apply _)
        rw [pow_two, he, h, ← pow_two, y.property.2, h1]⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (congrArg (fun a : {x : A // N x = 1} => a.val) (e.apply_symm_apply ⟨y.val,y.property.1⟩)) }
  rw [Nat.card_congr ee] at oq
  let U := fix2 N.ker s
  let V := fix2 (⊤ : Subgroup Q) t
  let f : U →* V := (q.comp U.subtype).codRestrict V (by
    intro x
    exact ⟨⟨trivial, (map_pow q x.val 2).symm.trans (by rw [x.property.1.2, map_one])⟩,
      fun g => (tq g x).trans (congrArg q (x.property.2 g))⟩)
  let d : A →* A := (powMonoidHom 2) / (i.comp N)
  have dval (x) : d x = x ^ 2 / i (N x) := rfl
  have di (x : P) : d (i x) = 1 := by rw [dval, ni, map_pow, div_self']
  let D : Q →* A := QuotientGroup.lift i.range d (by rintro _ ⟨x,rfl⟩; exact di x)
  have dq (x) : D (q x) = d x := rfl
  have commD (g) (y : Q) : s g (D y) = D (t g y) := by
    obtain ⟨x, rfl⟩ := mk'_surjective i.range y
    change s g (d x) = d (s g x)
    rw [dval, dval, map_div, map_pow, comm]
  have nd (y : Q) : N (D y) = 1 := by
    obtain ⟨x, rfl⟩ := mk'_surjective i.range y
    change N (d x) = 1
    rw [dval, map_div, map_pow, ni, div_self']
  have qd (y : Q) : q (D y) = y ^ 2 := by
    obtain ⟨x, rfl⟩ := mk'_surjective i.range y
    change q (d x) = q x ^ 2
    rw [dval, map_div, map_pow, (q1 _).mpr ⟨N x,rfl⟩, div_one]
  let g : V →* U := (D.comp V.subtype).codRestrict U (by
    intro y
    exact ⟨⟨nd y, (map_pow D y.val 2).symm.trans (by rw [y.property.1.2, map_one])⟩,
      fun a => (commD a y).trans (congrArg D (y.property.2 a))⟩)
  apply exact_obstruction (fun x : U => Subtype.ext x.property.1.2)
    (fun x : V => Subtype.ext x.property.1.2) f g _ _ _ (ok.symm.trans oq)
  · ext y
    constructor
    · intro hy
      have h : D y = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hy)
      obtain ⟨x, hx⟩ := mk'_surjective i.range y.val
      change q x = y.val at hx
      rw [← hx, dq, dval, div_eq_one] at h
      obtain ⟨z,hz,hn,hs,hq⟩ := lift x h (by
        intro a
        rw [← qe, ← tq, hx, y.property.2])
      exact ⟨⟨z, ⟨hn,hz⟩,hs⟩, Subtype.ext (((qe z x).mpr hq).trans hx)⟩
    · rintro ⟨x, rfl⟩
      apply MonoidHom.mem_ker.mpr
      apply Subtype.ext
      change d x = 1
      have h : N x = 1 := x.property.1.1
      rw [dval, x.property.1.2, h, map_one, div_one]
  · constructor
    · rintro _ ⟨y,rfl⟩
      exact MonoidHom.mem_ker.mpr (Subtype.ext ((qd y).trans y.property.1.2))
    · intro h
      obtain ⟨z, hz, hn, hs, hm⟩ := miss
      have hz2 : z ^ 2 = 1 := by
        obtain ⟨x,rfl⟩ := hz
        rw [ni] at hn
        rw [← map_pow, hn, map_one]
      let a : U := ⟨z, ⟨hn,hz2⟩,hs⟩
      have ha : a ∈ f.ker := MonoidHom.mem_ker.mpr (Subtype.ext ((q1 z).mpr hz))
      obtain ⟨y, hy⟩ := h ha
      obtain ⟨x,hx⟩ := mk'_surjective i.range y.val
      apply hm x
      change D (q x) = z
      rw [show q x = y.val from hx]
      exact congrArg Subtype.val hy
  · let k : f.ker → (U ⊓ i.range : Subgroup A) :=
      fun x => ⟨x.val, x.val.property, (q1 _).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))⟩
    exact lt_of_le_of_lt (Nat.card_le_card_of_injective k
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun a : (U ⊓ i.range : Subgroup A) => (a.val : A)) h)))) bd
end Core

section Norm

variable (R S : Type) [CommRing R] [CommRing S]
  [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem norm_mk0 (I : (Ideal S)⁰) :
    classGroupRelNorm R S (mk0 I) = mk0 (relNorm0 R S I) := by
  unfold classGroupRelNorm
  have hc := (mk0_surjective (R := S) (mk0 I)).choose_spec
  obtain ⟨x, y, hx, hy, he⟩ := mk0_eq_mk0_iff.mp hc
  apply mk0_eq_mk0_iff.mpr
  refine ⟨Algebra.intNorm R S x, Algebra.intNorm R S y, ?_, ?_, ?_⟩
  · exact mt Algebra.intNorm_eq_zero.mp hx
  · exact mt Algebra.intNorm_eq_zero.mp hy
  · have h := congrArg (Ideal.relNorm R) he
    rw [map_mul, map_mul, Ideal.relNorm_singleton, Ideal.relNorm_singleton] at h
    exact h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem norm_mul (a b : ClassGroup S) :
    classGroupRelNorm R S (a * b) =
      classGroupRelNorm R S a * classGroupRelNorm R S b := by
  obtain ⟨I, rfl⟩ := mk0_surjective a
  obtain ⟨J, rfl⟩ := mk0_surjective b
  rw [← map_mul, norm_mk0, norm_mk0, norm_mk0, ← map_mul]
  exact congrArg (mk0 (R := R)) (Subtype.ext (map_mul (Ideal.relNorm R) (I : Ideal S) (J : Ideal S)))

def cn : ClassGroup S →* ClassGroup R :=
  MonoidHom.mk' (classGroupRelNorm R S) (norm_mul R S)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma norm_ext (a : ClassGroup R) :
    cn R S (extendedHom R S a) = a ^ Module.finrank R S := by
  obtain ⟨I,rfl⟩ := mk0_surjective a
  change classGroupRelNorm R S _ = _
  rw [extendedHom_mk0, norm_mk0, ← map_pow]
  exact congrArg (mk0 (R := R)) (Subtype.ext (Ideal.relNorm_algebraMap S (I : Ideal R)))

end Norm

section Map
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [IsDedekindDomain R] [IsDedekindDomain S] [IsDedekindDomain T]

def imI (f : R ≃+* S) : (Ideal R)⁰ →* (Ideal S)⁰ where
  toFun I := ⟨Ideal.map f I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (mt (Ideal.map_eq_bot_iff_of_injective f.injective).mp (nonZeroDivisors.coe_ne_zero I))⟩
  map_one' := Subtype.ext (map_one (Ideal.mapHom f))
  map_mul' I J := Subtype.ext (Ideal.map_mul f I.val J.val)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma imI_wd (f : R ≃+* S) {I J : (Ideal R)⁰} (h : mk0 I = mk0 J) :
    mk0 (imI f I) = mk0 (imI f J) := by
  obtain ⟨x,y,hx,hy,e⟩ := mk0_eq_mk0_iff.mp h
  refine mk0_eq_mk0_iff.mpr ⟨f x, f y, by simpa, by simpa, ?_⟩
  have he := congrArg (Ideal.map f) e
  rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton] at he
  exact he

def imC (f : R ≃+* S) : ClassGroup R →* ClassGroup S :=
  MonoidHom.mk' (fun a => mk0 (imI f (mk0_surjective a).choose)) (by
    intro a b
    rw [← map_mul, ← map_mul]
    apply imI_wd
    rw [map_mul, (mk0_surjective a).choose_spec, (mk0_surjective b).choose_spec]
    exact (mk0_surjective _).choose_spec)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma imC_mk (f : R ≃+* S) (I : (Ideal R)⁰) : imC f (mk0 I) = mk0 (imI f I) :=
  imI_wd f (mk0_surjective (mk0 I)).choose_spec

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma imC_comp (f : R ≃+* S) (g : S ≃+* T) (h : R ≃+* T)
    (e : ∀ x, h x = g (f x)) (a : ClassGroup R) : imC h a = imC g (imC f a) := by
  obtain ⟨I,rfl⟩ := mk0_surjective a
  rw [imC_mk, imC_mk, imC_mk]
  apply congrArg mk0
  apply Subtype.ext
  change Ideal.map h.toRingHom I.val = Ideal.map g.toRingHom (Ideal.map f.toRingHom I.val)
  rw [Ideal.map_map, show h.toRingHom = g.toRingHom.comp f.toRingHom from RingHom.ext e]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma imC_id (h : R ≃+* R) (e : ∀ x, h x = x) (a : ClassGroup R) : imC h a = a := by
  obtain ⟨I,rfl⟩ := mk0_surjective a
  rw [imC_mk]
  apply congrArg mk0
  apply Subtype.ext
  change Ideal.map h.toRingHom I.val = I.val
  rw [show h.toRingHom = RingHom.id R from RingHom.ext e, Ideal.map_id]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma imC_ext [Algebra R S] [Module.IsTorsionFree R S] (f : R ≃+* R) (g : S ≃+* S)
    (h : ∀ x, g (algebraMap R S x) = algebraMap R S (f x)) (a : ClassGroup R) :
    imC g (extendedHom R S a) = extendedHom R S (imC f a) := by
  obtain ⟨I,rfl⟩ := mk0_surjective a
  rw [extendedHom_mk0, imC_mk, imC_mk, extendedHom_mk0]
  apply congrArg mk0
  apply Subtype.ext
  change Ideal.map g.toRingHom (Ideal.map (algebraMap R S) I.val) =
    Ideal.map (algebraMap R S) (Ideal.map f.toRingHom I.val)
  rw [Ideal.map_map, Ideal.map_map, show g.toRingHom.comp (algebraMap R S) =
    (algebraMap R S).comp f.toRingHom from RingHom.ext h]

end Map

section Product

variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {ι : Type} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma norm_prod (σ : ι → S ≃+* S)
    (h : ∀ x, algebraMap R S (Algebra.intNorm R S x) = ∏ a, σ a x)
    (I : Ideal S) (hi : I ≠ ⊥) :
    (Ideal.relNorm R I).map (algebraMap R S) = ∏ a, I.map (σ a) := by
  let M (B : Ideal S) := (Ideal.relNorm R B).map (algebraMap R S)
  let D (B : Ideal S) := ∏ a, B.map (σ a)
  have le (B : Ideal S) : M B ≤ D B := by
    unfold M D
    rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.comp_apply, h]
    exact Ideal.prod_mem_prod fun a _ => Ideal.mem_map_of_mem _ hx
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  obtain ⟨J,hj⟩ := Ideal.dvd_span_singleton.mpr hx
  have he : M I * M J = D I * D J := by
    unfold M D
    rw [← Ideal.map_mul, ← map_mul, ← hj, Ideal.relNorm_singleton, Ideal.map_span,
      Set.image_singleton, h, ← Ideal.prod_span_singleton, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Ideal.map_mul, ← hj, Ideal.map_span, Set.image_singleton]
  have nz : M J ≠ ⊥ := by
    intro hh
    have hj0 := (Ideal.relNorm_eq_bot_iff (R := R)).mp
      ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective R S)).mp hh)
    rw [hj0, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hj
    exact hne hj
  refine le_antisymm (le I) ?_
  change D I ≤ M I
  apply Ideal.dvd_iff_le.mp
  apply (mul_dvd_mul_iff_right (show M J ≠ 0 from nz)).mp
  rw [he, Ideal.dvd_iff_le]
  exact Ideal.mul_mono le_rfl (le J)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cn_prod (σ : ι → S ≃+* S)
    (h : ∀ x, algebraMap R S (Algebra.intNorm R S x) = ∏ a, σ a x)
    (c : ClassGroup S) :
    extendedHom R S (cn R S c) = ∏ a, imC (σ a) c := by
  obtain ⟨I,rfl⟩ := mk0_surjective c
  change extendedHom R S (classGroupRelNorm R S _) = _
  rw [norm_mk0, extendedHom_mk0]
  simp_rw [imC_mk]
  rw [← map_prod]
  apply congrArg mk0
  apply Subtype.ext
  rw [Submonoid.coe_finsetProd]
  exact norm_prod σ h I.val (nonZeroDivisors.coe_ne_zero I)

end Product

section Fields
open RingOfIntegers
variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma finrank_int : Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma int_prod [IsGalois K L] (x : 𝓞 L) :
    algebraMap (𝓞 K) (𝓞 L) (Algebra.intNorm (𝓞 K) (𝓞 L) x) =
      ∏ a : Gal(L/K), mapRingEquiv a.toRingEquiv x := by
  apply RingOfIntegers.ext
  change algebraMap K L (algebraMap (𝓞 K) K _) = algebraMap (𝓞 L) L _
  rw [Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms, map_prod]
  rfl

end Fields

section Stable
variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  (j : S ≃+* S) (jj : ∀ x, j (j x) = x)
  (fixed : ∀ x, j x = x → ∃ y : R, algebraMap R S y = x)
  (z : S) (hz : Prime (z - j z))

include jj fixed hz in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma stable (I : (Ideal S)⁰) (h : imI j I = I) : mk0 I ∈ (extendedHom R S).range := by
  let D := Ideal.comap (algebraMap R S) I.val
  let M := Ideal.map (algebraMap R S) D
  have he (x) (hx : x ∈ I.val) : x + j x ∈ M := by
    obtain ⟨y,hy⟩ := fixed (x+j x) (by rw [map_add, jj, add_comm])
    rw [← hy]
    apply Ideal.mem_map_of_mem
    rw [show D = _ from rfl, Ideal.mem_comap, hy]
    refine I.val.add_mem hx ?_
    have hh : j x ∈ (imI j I).val := Ideal.mem_map_of_mem j hx
    rwa [h] at hh
  have hm : M ≤ I.val := Ideal.map_le_iff_le_comap.mpr le_rfl
  have hl : Ideal.span {z-j z} * I.val ≤ M := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro x hx
    have h1 := he (z*x) (Ideal.mul_mem_left _ _ hx)
    rw [map_mul] at h1
    have h2 := M.sub_mem h1 (Ideal.mul_mem_left M (j z) (he x hx))
    convert h2 using 1
    ring
  obtain ⟨E,hE⟩ := Ideal.dvd_iff_le.mpr hm
  have hi := nonZeroDivisors.coe_ne_zero I
  have hd : E ∣ Ideal.span {z-j z} := by
    apply (mul_dvd_mul_iff_right hi).mp
    rw [mul_comm E, ← hE]
    exact Ideal.dvd_iff_le.mpr hl
  have hp := Ideal.prime_span_singleton_iff.mpr hz
  obtain ⟨a,ha,ea⟩ : ∃ a : S, a ≠ 0 ∧ E = Ideal.span {a} := by
    obtain ⟨F,hF⟩ := hd
    rcases hp.irreducible.isUnit_or_isUnit hF with hu | hu
    · exact ⟨1,one_ne_zero, by rw [Ideal.isUnit_iff.mp hu, Ideal.span_singleton_one]⟩
    · rw [isUnit_iff_eq_one.mp hu, mul_one] at hF
      exact ⟨_,hz.ne_zero,hF.symm⟩
  have hd0 : D ≠ 0 := by
    intro h0
    have h0' : M = 0 := by unfold M; rw [h0, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]
    rw [h0',ea,eq_comm,mul_eq_zero,Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hE
    exact hE.elim hi ha
  refine ⟨mk0 ⟨D,mem_nonZeroDivisors_iff_ne_zero.mpr hd0⟩, ?_⟩
  rw [extendedHom_mk0]
  refine mk0_eq_mk0_iff.mpr ⟨1,a,one_ne_zero,ha,?_⟩
  change Ideal.span {1} * M = Ideal.span {a} * I.val
  rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, hE, ea, mul_comm]

include jj fixed hz in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma stable_twist (I : (Ideal S)⁰) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (hn : a * j a = b * j b)
    (h : Ideal.span {a} * I.val = Ideal.span {b} * (imI j I).val) :
    mk0 I ∈ (extendedHom R S).range := by
  obtain ⟨c,hc,ec⟩ : ∃ c : S, c ≠ 0 ∧ b*c = a*j c := by
    by_cases h' : a + j b = 0
    · refine ⟨a * (z-j z),mul_ne_zero ha hz.ne_zero,?_⟩
      have hy := congrArg j h'
      rw [map_add, jj, map_zero] at hy
      rw [map_mul, map_sub, jj, show b = -(j a) from eq_neg_of_add_eq_zero_right hy]
      ring
    · refine ⟨a + j b,h',?_⟩
      rw [map_add,jj,mul_add,mul_add,hn,mul_comm b a,add_comm]
  let J : (Ideal S)⁰ := ⟨Ideal.span {c} * I.val,
    mem_nonZeroDivisors_iff_ne_zero.mpr (mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hc)
      (nonZeroDivisors.coe_ne_zero I))⟩
  have e : imI j J = J := by
    apply Subtype.ext
    change Ideal.map j (Ideal.span {c} * I.val) = Ideal.span {c} * I.val
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    apply mul_left_cancel₀ (show Ideal.span {b} ≠ 0 from mt Ideal.span_singleton_eq_bot.mp hb)
    rw [← mul_assoc, ← mul_assoc, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, ec, ← Ideal.span_singleton_mul_span_singleton a (j c),
      mul_comm (Ideal.span {a}), mul_assoc, h, ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {b}), mul_assoc]
    rfl
  have eq : mk0 J = mk0 I := by
    refine mk0_eq_mk0_iff.mpr ⟨1,c,one_ne_zero,hc,?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul]
  rw [← eq]
  exact stable j jj fixed z hz J e
end Stable

section Repr
variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

def Rep (R S : Type) [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S] (u : R) : Prop :=
  ∃ (v : S) (w : R) (J : (Ideal S)⁰), w ≠ 0 ∧
    Algebra.intNorm R S v = u * w ^ 2 ∧ J.val ^ 2 = Ideal.span {v}

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma rep_mul {u t : R} (h : Rep R S u) (h' : Rep R S t) : Rep R S (u*t) := by
  obtain ⟨v,w,J,hw,hv,hJ⟩ := h
  obtain ⟨a,b,K,hb,ha,hK⟩ := h'
  refine ⟨v*a,w*b,J*K,mul_ne_zero hw hb,?_,?_⟩
  · rw [map_mul, hv,ha,mul_pow]; ring
  · change (J.val * K.val) ^ 2 = _
    rw [mul_pow,hJ,hK,Ideal.span_singleton_mul_span_singleton]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma rep_norm {u w : R} {v : S} (hu : IsUnit u) (J : (Ideal S)⁰)
    (hv : (Algebra.intNorm R S) v = u * w ^ 2) (hJ : J.val ^ 2 = Ideal.span {v}) :
    Ideal.relNorm R J.val = Ideal.span {w} := by
  have h : Ideal.relNorm R J.val ^ 2 = Ideal.span {w} ^ 2 := by
    rw [← map_pow, hJ, Ideal.relNorm_singleton,hv, ← Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_eq_top.mpr hu, ← Ideal.one_eq_top, one_mul, Ideal.span_singleton_pow]
  exact le_antisymm
    (Ideal.dvd_iff_le.mp ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : 2 ≠ 0)).mp (dvd_of_eq h.symm)))
    (Ideal.dvd_iff_le.mp ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : 2 ≠ 0)).mp (dvd_of_eq h)))

variable (j : S ≃+* S) (jj : ∀ x, j (j x) = x)
  (fixed : ∀ x, j x = x → ∃ y : R, (algebraMap R S) y = x)
  (z : S) (hz : Prime (z - j z))
  (hn : ∀ x, (algebraMap R S) ((Algebra.intNorm R S) x) = x * j x)
  (hj : ∀ x, j ((algebraMap R S) x) = (algebraMap R S) x)

include hn in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma norm_pair (I : (Ideal S)⁰) :
    (Ideal.relNorm R I.val).map (algebraMap R S) = I.val * (imI j I).val := by
  let σ : Bool → S ≃+* S := fun b => if b then RingEquiv.refl _ else j
  have h (x) : (algebraMap R S) ((Algebra.intNorm R S) x) = ∏ b, σ b x := by
    rw [Fintype.prod_bool]
    exact hn x
  rw [norm_prod σ h _ (nonZeroDivisors.coe_ne_zero I), Fintype.prod_bool]
  change Ideal.map (RingEquiv.refl S) I.val * _ = _
  have he : Ideal.map (RingEquiv.refl S) I.val = I.val := Ideal.map_id I.val
  rw [he]; rfl

include hn in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma norm_class_pair (x : ClassGroup S) : (extendedHom R S) ((cn R S) x) = x * imC j x := by
  obtain ⟨I,rfl⟩ := mk0_surjective x
  change (extendedHom R S) (classGroupRelNorm R S _) = _
  rw [norm_mk0, extendedHom_mk0, imC_mk, ← map_mul]
  exact congrArg mk0 (Subtype.ext (norm_pair j hn I))

include jj hn in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma twist_unit (I : (Ideal S)⁰) (a b : S)
    (h : Ideal.span {a} * I.val = Ideal.span {b} * (imI j I).val) :
    ∃ u : Rˣ, (Algebra.intNorm R S) a = (Algebra.intNorm R S) b * u.val := by
  have he := congrArg (Ideal.relNorm R) h
  have h1 : Ideal.relNorm R (imI j I).val = Ideal.relNorm R I.val := by
    apply_fun (fun B => B.map (algebraMap R S)) using (by
      intro A B e
      have he := congrArg (Ideal.relNorm R) e
      dsimp at he
      rw [Ideal.relNorm_algebraMap, Ideal.relNorm_algebraMap] at he
      have h0 : Module.finrank R S ≠ 0 := Module.finrank_pos.ne'
      exact le_antisymm
        (Ideal.dvd_iff_le.mp ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd h0).mp
          (dvd_of_eq he.symm)))
        (Ideal.dvd_iff_le.mp ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd h0).mp
          (dvd_of_eq he))))
    dsimp only
    rw [norm_pair j hn, norm_pair j hn, mul_comm]
    have hh : imI j (imI j I) = I := by
      apply Subtype.ext
      change Ideal.map j.toRingHom (Ideal.map j.toRingHom I.val) = I.val
      rw [Ideal.map_map, show j.toRingHom.comp j.toRingHom = RingHom.id S from
        RingHom.ext jj, Ideal.map_id]
    rw [hh]
  rw [map_mul,map_mul,Ideal.relNorm_singleton,Ideal.relNorm_singleton,h1] at he
  have eq := mul_right_cancel₀ (show Ideal.relNorm R I.val ≠ 0 from
    mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.coe_ne_zero I)) he
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp eq.symm
  exact ⟨u,hu.symm⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma principal_mk {v : S} (J : (Ideal S)⁰) (he : J.val = Ideal.span {v}) :
    mk0 J = 1 := by
  rw [← map_one (mk0 (R := S))]
  have hv : v ≠ 0 := by
    intro hz
    exact nonZeroDivisors.coe_ne_zero J (he.trans (Ideal.span_singleton_eq_bot.mpr hz))
  refine mk0_eq_mk0_iff.mpr ⟨1,v,one_ne_zero,hv,?_⟩
  change Ideal.span {1} * J.val = Ideal.span {v} * 1
  rw [he, Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul,mul_one]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma mk0_sq {v : S} (J : (Ideal S)⁰) (he : J.val ^ 2 = Ideal.span {v}) :
    mk0 J ^ 2 = 1 := by
  rw [← map_pow]
  exact principal_mk (J^2) he

include jj fixed hz hn hj in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma twist_lift (I : (Ideal S)⁰) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Ideal.span {a} * I.val = Ideal.span {b} * (imI j I).val)
    (u : Rˣ) (hu : (Algebra.intNorm R S) a = (Algebra.intNorm R S) b * u.val) (hr : Rep R S u.val) :
    ∃ y, y ^ 2 = 1 ∧ (cn R S) y = 1 ∧ y / mk0 I ∈ (extendedHom R S).range := by
  obtain ⟨v,w,J,hw,hv,hJ⟩ := hr
  have e := rep_norm u.isUnit J hv hJ
  have hv0 : v ≠ 0 := by
    intro h0
    apply pow_ne_zero 2 (nonZeroDivisors.coe_ne_zero J)
    rw [hJ,h0,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.zero_eq_bot]
  have hw0 := (map_ne_zero_iff (algebraMap R S) (FaithfulSMul.algebraMap_injective R S)).mpr hw
  have hwJ : Ideal.span {(algebraMap R S) w} = J.val * (imI j J).val := by
    rw [← norm_pair j hn,e,Ideal.map_span,Set.image_singleton]
  have h1 := mk0_sq J hJ
  have h2 : (cn R S) (mk0 J) = 1 := by
    change classGroupRelNorm R S _ = _
    rw [norm_mk0]
    exact principal_mk (relNorm0 R S J) e
  refine ⟨(mk0 J)⁻¹, by rw [inv_pow,h1,inv_one], by rw [map_inv,h2,inv_one], ?_⟩
  rw [div_eq_mul_inv, ← mul_inv, mul_comm, ← map_mul]
  apply Subgroup.inv_mem
  apply stable_twist j jj fixed z hz _ (a * (algebraMap R S) w) (b*v) (mul_ne_zero ha hw0) (mul_ne_zero hb hv0)
  · rw [map_mul, map_mul, hj]
    calc
      _ = (a*j a) * ((algebraMap R S) w)^2 := by ring
      _ = (b*j b) * (v*j v) := by
        rw [← hn,← hn,← hn, hu,hv,map_mul,map_mul,map_pow,mul_assoc]
      _ = _ := by ring
  · rw [map_mul]
    change Ideal.span {a * (algebraMap R S) w} * (I.val * J.val) =
      Ideal.span {b*v} * ((imI j I).val * (imI j J).val)
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_mul_mul_comm, h, hwJ, ← hJ]
    ring
end Repr

section Sign
variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma miss_aux (h2 : Module.finrank R S = 2) (J : (Ideal R)⁰) (c : R)
    (hc : J.val ^ 2 = Ideal.span {c})
    (x : ClassGroup S) (he : x ^ 2 / extendedHom R S (cn R S x) = extendedHom R S (mk0 J)) :
    ∃ (a b : S) (u : Rˣ), a ≠ 0 ∧ b ≠ 0 ∧ Algebra.intNorm R S a =
      Algebra.intNorm R S b * c * u.val := by
  obtain ⟨I,rfl⟩ := mk0_surjective x
  apply div_eq_iff_eq_mul.mp at he
  change mk0 I ^ 2 = extendedHom R S (mk0 J) * extendedHom R S (classGroupRelNorm R S (mk0 I)) at he
  rw [norm_mk0, ← map_mul, ← map_mul,extendedHom_mk0,← map_pow] at he
  obtain ⟨a,b,ha,hb,e⟩ := mk0_eq_mk0_iff.mp he
  have ee := congrArg (Ideal.relNorm R) e
  change Ideal.relNorm R (Ideal.span {a} * I.val ^ 2) =
    Ideal.relNorm R (Ideal.span {b} * Ideal.map (algebraMap R S)
      (J.val * Ideal.relNorm R I.val)) at ee
  rw [map_mul,map_mul,map_pow,Ideal.relNorm_algebraMap,h2,mul_pow,hc,
    Ideal.relNorm_singleton,Ideal.relNorm_singleton,← mul_assoc,
    Ideal.span_singleton_mul_span_singleton] at ee
  have h0 : Ideal.relNorm R I.val ≠ 0 :=
    mt Ideal.relNorm_eq_bot_iff.mp (nonZeroDivisors.coe_ne_zero I)
  obtain ⟨u,h⟩ := Ideal.span_singleton_eq_span_singleton.mp
    (mul_right_cancel₀ (pow_ne_zero 2 h0) ee).symm
  exact ⟨a,b,u,ha,hb,h.symm⟩

end Sign

section Average
variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommGroup A]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma prod_fixed (s : Γ → A →* A) (sm : ∀ g h x, s (g*h) x = s g (s h x))
    (x : A) (a : Γ) : s a (∏ b, s b x) = ∏ b, s b x := by
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft a) _ _ (fun b => (sm a b x).symm)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma prod_coset (s : Γ → A →* A) (H : Subgroup A) (ho : Odd (Nat.card Γ))
    {x : A} (hx : x^2 ∈ H) (hs : ∀ g, s g x / x ∈ H) : (∏ g, s g x) / x ∈ H := by
  let q := QuotientGroup.mk' H
  have h (a : A) : q a = 1 ↔ a ∈ H := QuotientGroup.eq_one_iff _
  have ht (g) := (h _).mpr (hs g)
  simp_rw [map_div, div_eq_one] at ht
  have hq := (h _).mpr hx
  rw [map_pow] at hq
  rw [← h, map_div, div_eq_one, map_prod]
  simp_rw [ht]
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  obtain ⟨k,hk⟩ := ho
  rw [hk,pow_succ,pow_mul,hq,one_pow,one_mul]

variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma commute_imI (j f : S ≃+* S) (h : ∀ x, j (f x) = f (j x)) (I : (Ideal S)⁰) :
    imI j (imI f I) = imI f (imI j I) := by
  apply Subtype.ext
  change Ideal.map j.toRingHom (Ideal.map f.toRingHom I.val) =
    Ideal.map f.toRingHom (Ideal.map j.toRingHom I.val)
  rw [Ideal.map_map, Ideal.map_map, show j.toRingHom.comp f.toRingHom =
    f.toRingHom.comp j.toRingHom from RingHom.ext h]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma prod_twist (j : S ≃+* S) (s : Γ → S ≃+* S)
    (h : ∀ g x, j (s g x) = s g (j x)) (I : (Ideal S)⁰) (a b : S)
    (e : Ideal.span {a} * I.val = Ideal.span {b} * (imI j I).val) :
    Ideal.span {∏ g, s g a} * (∏ g, imI (s g) I).val =
    Ideal.span {∏ g, s g b} * (imI j (∏ g, imI (s g) I)).val := by
  rw [map_prod, Submonoid.coe_finsetProd, Submonoid.coe_finsetProd,
    ← Ideal.prod_span_singleton, ← Ideal.prod_span_singleton,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [commute_imI _ _ (h g)]
  have he := congrArg (Ideal.map (s g)) e
  rw [Ideal.map_mul,Ideal.map_mul,Ideal.map_span,Ideal.map_span,
    Set.image_singleton,Set.image_singleton] at he
  exact he

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma prod_twist_norm (s : Γ → S ≃+* S) (r : Γ → R ≃+* R)
    (h : ∀ g x, Algebra.intNorm R S (s g x) = r g (Algebra.intNorm R S x))
    {a b : S} {u : R} (hu : Algebra.intNorm R S a = Algebra.intNorm R S b * u) :
    Algebra.intNorm R S (∏ g, s g a) =
    Algebra.intNorm R S (∏ g, s g b) * (∏ g, r g u) := by
  simp_rw [map_prod, h, hu, map_mul, Finset.prod_mul_distrib]

end Average

section Bridge
variable {Γ : Type} [Group Γ] [Fintype Γ]
    {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (j : S ≃+* S) (jj : ∀ x, j (j x) = x)
    (fixed : ∀ x, j x = x → ∃ y : R, algebraMap R S y = x)
    (z : S) (hz : Prime (z - j z))
    (hn : ∀ x, algebraMap R S (Algebra.intNorm R S x) = x * j x)
    (hj : ∀ x, j (algebraMap R S x) = algebraMap R S x)
    (s : Γ → S ≃+* S) (r : Γ → R ≃+* R)
    (hs : ∀ g x, s g (algebraMap R S x) = algebraMap R S (r g x))
    (hm : ∀ g h x, s (g*h) x = s g (s h x))
    (hcom : ∀ g x, j (s g x) = s g (j x))

include hn hs hcom in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma norm_equiv (g : Γ) (x : S) :
    Algebra.intNorm R S (s g x) = r g (Algebra.intNorm R S x) := by
  apply FaithfulSMul.algebraMap_injective R S
  rw [← hs,hn,hn,map_mul,hcom]

include hn hs hcom in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cn_equiv (g : Γ) (x : ClassGroup S) :
    cn R S (imC (s g) x) = imC (r g) (cn R S x) := by
  obtain ⟨I,rfl⟩ := mk0_surjective x
  change classGroupRelNorm R S _ = imC _ (classGroupRelNorm R S _)
  rw [imC_mk,norm_mk0,norm_mk0,imC_mk]
  apply congrArg mk0
  apply Subtype.ext
  change Ideal.relNorm R (Ideal.map (s g) I.val) = Ideal.map (r g) (Ideal.relNorm R I.val)
  rw [Ideal.relNorm_apply,Ideal.relNorm_apply,Ideal.map_span]
  change Ideal.span (Algebra.intNorm R S '' (↑(Ideal.map (s g) I.val) : Set S)) = _
  have em : (↑(Ideal.map (s g) I.val) : Set S) = s g '' (I.val : Set S) :=
    Set.ext fun _ => Ideal.mem_map_iff_of_surjective _ (s g).surjective
  rw [em, Set.image_image,Set.image_image]
  exact congrArg (fun f : S → R => Ideal.span (f '' (I.val : Set S)))
    (funext (norm_equiv j hn s r hs hcom g))

include jj fixed hz hn hj hs hm hcom in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma lift_fixed (ho : Odd (Nat.card Γ))
    (hr : ∀ (u : Rˣ) (a b : S), a ≠ 0 → b ≠ 0 →
      Algebra.intNorm R S a = Algebra.intNorm R S b * u.val →
      Rep R S (∏ g, r g u.val))
    (x : ClassGroup S) (e : x ^ 2 = extendedHom R S (cn R S x))
    (hx : ∀ g, imC (s g) x / x ∈ (extendedHom R S).range) :
    ∃ y, y ^ 2 = 1 ∧ cn R S y = 1 ∧ (∀ g, imC (s g) y = y) ∧
      y / x ∈ (extendedHom R S).range := by
  let H := (extendedHom R S).range
  have ex : x ^ 2 ∈ H := ⟨_,e.symm⟩
  have ec := prod_coset (fun g => imC (s g)) H ho ex hx
  rw [norm_class_pair j hn, pow_two, mul_left_cancel_iff] at e
  obtain ⟨I,rfl⟩ := mk0_surjective x
  rw [imC_mk] at e
  obtain ⟨a,b,ha,hb,he⟩ := mk0_eq_mk0_iff.mp e
  obtain ⟨u,hu⟩ := twist_unit j jj hn I a b he
  let U : Rˣ := ∏ g, Units.map (r g).toMonoidHom u
  have eu : U.val = ∏ g, r g u.val := by
    unfold U
    rw [Units.coe_prod]
    rfl
  have en := prod_twist_norm s r (norm_equiv j hn s r hs hcom) hu
  have rep := hr u a b ha hb hu
  rw [← eu] at en rep
  obtain ⟨y,hy,hny,heq⟩ := twist_lift j jj fixed z hz hn hj _ _ _
    (Finset.prod_ne_zero_iff.mpr fun g _ => (map_ne_zero_iff _ (s g).injective).mpr ha)
    (Finset.prod_ne_zero_iff.mpr fun g _ => (map_ne_zero_iff _ (s g).injective).mpr hb)
    (prod_twist j s hcom I a b he) U en rep
  simp_rw [imC_mk] at ec
  rw [← map_prod] at ec
  have hxy : y / mk0 I ∈ H := by
    have h := H.mul_mem heq ec
    rw [div_mul_div_cancel] at h
    exact h
  refine ⟨∏ g, imC (s g) y, ?_, ?_, ?_, ?_⟩
  · rw [← Finset.prod_pow]
    simp only [← map_pow,hy,map_one,Finset.prod_const_one]
  · rw [map_prod]
    exact Finset.prod_eq_one fun g _ => by rw [cn_equiv j hn s r hs hcom,hny,map_one]
  · exact prod_fixed (fun g => imC (s g)) (fun g h => imC_comp _ _ _ (hm g h)) y
  · have hyx : ∀ g, imC (s g) y / y ∈ H := by
      intro g
      have h : imC (s g) (y / mk0 I) ∈ H := by
        obtain ⟨a,ha⟩ := hxy
        rw [← ha, imC_ext _ _ (hs g)]
        exact ⟨_,rfl⟩
      have h' := H.div_mem (H.mul_mem h (hx g)) hxy
      rw [map_div, div_mul_div_cancel, div_div_div_cancel_right] at h'
      exact h'
    have h := H.mul_mem (prod_coset (fun g => imC (s g)) H ho (show y^2 ∈ H by
      rw [hy]; exact H.one_mem) hyx) hxy
    rwa [div_mul_div_cancel] at h
end Bridge

section Bound
open Ideal Module
variable (F : Type) [Field F] [NumberField F]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma discr_small (L : Type) [Field L] [NumberField L] [Algebra F L]
    (hd : (discr L).natAbs = 31567 ^ 31565) (h : finrank F L = 10522) :
    (discr F).natAbs ≤ 31567 ^ 3 := by
  have h0 : (discr L).natAbs ≠ 0 := by rw [hd]; exact pow_ne_zero _ (by decide)
  have hh : (discr F).natAbs ^ finrank F L ∣ (discr L).natAbs :=
    ⟨_, by rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L),mul_comm]⟩
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hh
  rw [h,hd] at hl
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (show 10522 ≠ 0 by decide)).mp
  rw [← pow_mul]
  exact hl.trans (Nat.pow_le_pow_right (by decide) (by decide))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma class_small (hd : (discr F).natAbs ≤ 31567 ^ 3) (hf : finrank ℚ F = 3)
    [IsTotallyReal F] : Nat.card (ClassGroup (𝓞 F)) < 2 ^ 5260 := by
  classical
  let M : ℕ := 2 ^ 50
  have h (c : ClassGroup (𝓞 F)) :
      ∃ (k : Fin M) (y : 𝓞 F) (I : (Ideal (𝓞 F))⁰),
        mk0 I = c ∧ I.val = Ideal.span {((k.val+1 : ℕ) : 𝓞 F), y} := by
    obtain ⟨I,he,hi⟩ := exists_ideal_in_class_of_norm_le c
    have hr : |(discr F : ℝ)| ≤ (31567 : ℝ)^3 := by
      have ht := Int.ofNat_le.mpr hd
      rw [Int.natCast_natAbs] at ht
      exact_mod_cast ht
    have hs : Real.sqrt |(discr F : ℝ)| ≤ (2:ℝ)^50 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hr.trans (by norm_num)⟩
    rw [hf, nrComplexPlaces_eq_zero_iff.mpr (inferInstance : IsTotallyReal F), pow_zero, one_mul] at hi
    have hI : absNorm I.val ≤ M := by
      unfold M
      have hle : (absNorm I.val : ℝ) ≤ (2:ℝ)^50 := hi.trans
        ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (by norm_num [Nat.factorial])).trans hs)
      exact_mod_cast hle
    have h0 := absNorm_pos_of_nonZeroDivisors I
    obtain ⟨y,hy⟩ := IsDedekindDomain.exists_eq_span_pair (absNorm_mem I.val)
      (Nat.cast_ne_zero.mpr h0.ne')
    refine ⟨⟨absNorm I.val - 1, by omega⟩, y,I,he,?_⟩
    simpa only [Nat.sub_add_cancel h0] using hy
  choose k y I he hi using h
  let D (n : Fin M) := Ideal.span {((n.val + 1 : ℕ) : 𝓞 F)}
  have code (n : Fin M) : Nonempty ((𝓞 F ⧸ D n) ↪ Fin (M^3)) := by
    have hc : Nat.card (𝓞 F ⧸ D n) = (n.val + 1)^3 := by
      change Ideal.absNorm (D n) = _
      unfold D
      rw [Ideal.absNorm_span_natCast, ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 F) F,hf]
    have : Finite (𝓞 F ⧸ D n) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    letI := Fintype.ofFinite (𝓞 F ⧸ D n)
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,hc]
    exact Nat.pow_le_pow_left n.isLt _
  let f (n : Fin M) := (code n).some
  let key (n : Fin M) (a : 𝓞 F) := f n (Ideal.Quotient.mk (D n) a)
  let g (c : ClassGroup (𝓞 F)) := (k c, key (k c) (y c))
  have le (a b : ClassGroup (𝓞 F)) (eq : g a = g b) : (I a).val ≤ (I b).val := by
    obtain ⟨e1,e2⟩ := Prod.mk.inj eq
    rw [e1] at e2
    have hsub := Ideal.Quotient.eq.mp ((f (k b)).injective e2)
    rw [hi a,hi b,e1]
    rw [Ideal.span_le]
    rintro x (rfl|hx)
    · exact Ideal.subset_span (by simp)
    · rw [Set.mem_singleton_iff] at hx
      subst x
      have hle : D (k b) ≤ Ideal.span {(((k b).val+1 : ℕ) : 𝓞 F), y b} :=
        Ideal.span_mono (by simp)
      exact (sub_add_cancel (y a) (y b)) ▸
        Ideal.add_mem _ (hle hsub) (Ideal.subset_span (by simp))
  have hinj : Function.Injective g := by
    intro a b e
    have heq : I a = I b := Subtype.ext (le_antisymm (le a b e) (le b a e.symm))
    exact (he a).symm.trans ((congrArg mk0 heq).trans (he b))
  refine lt_of_le_of_lt (Nat.card_le_card_of_injective g hinj) ?_
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin]
  unfold M
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by decide)
end Bound

section CM
open IsCMField RingOfIntegers Module
open scoped ComplexConjugate IsMulCommutative
variable (L : Type) [Field L] [NumberField L] [IsCMField L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cm_two : finrank (𝓞 (maximalRealSubfield L)) (𝓞 L) = 2 := by
  rw [finrank_int, Algebra.IsQuadraticExtension.finrank_eq_two]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cm_norm (x : 𝓞 L) :
    algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) (Algebra.intNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) x) = x * (ringOfIntegersComplexConj L).toRingEquiv x := by
  classical
  have hc : Fintype.card Gal(L/(maximalRealSubfield L)) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have hu : (Finset.univ : Finset Gal(L/(maximalRealSubfield L))) = {1,complexConj L} := by
    symm
    apply Finset.eq_univ_of_card
    simp [hc,(complexConj_ne_one L).symm]
  rw [int_prod,hu,Finset.prod_insert,Finset.prod_singleton]
  · rfl
  · simpa using (complexConj_ne_one L).symm

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cm_prime {p : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ L]
    (h2 : Nat.Coprime 2 p) : ∃ z : 𝓞 L, Prime (z - (ringOfIntegersComplexConj L).toRingEquiv z) := by
  have hz := IsCyclotomicExtension.zeta_spec p ℚ L
  let z := hz.toInteger
  have h : (ringOfIntegersComplexConj L).toRingEquiv z * z = 1 := by
    apply RingOfIntegers.ext
    let φ : L →+* ℂ := Classical.choice inferInstance
    apply φ.injective
    change φ (complexConj L (z : L) * (z : L)) = φ 1
    have hp : (φ (z : L)) ^ p = 1 := by rw [← map_pow, show (z : L)^p = 1 from hz.pow_eq_one,map_one]
    rw [map_mul, map_one,complexEmbedding_complexConj,Complex.conj_mul',
      Complex.norm_eq_one_of_pow_eq_one hp (NeZero.ne _)]
    simp
  have hu : IsUnit z := isUnit_iff_dvd_one.mpr ⟨_,(mul_comm _ _).trans h |>.symm⟩
  refine ⟨z, (associated_mul_unit_left (z-(ringOfIntegersComplexConj L).toRingEquiv z) z hu).prime_iff.mp ?_⟩
  rw [sub_mul, h, ← pow_two]
  have hp := IsPrimitiveRoot.zeta_sub_one_prime' (hz.pow_of_coprime 2 h2)
  exact hp

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma lift_odd {G H : Type} [CommGroup G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) (hg : Nat.card G = 10522)
    (hh : Nat.card H = 5261) :
    ∃ t : H →* G, ∀ x, f (t x) = x := by
  have hk := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,hh,hg] at hk
  have he : Nat.card f.ker = 2 := by omega
  choose u hu using hf
  have sq (x y) (h : f x = f y) : x^2 = y^2 := by
    let a : f.ker := ⟨x/y,MonoidHom.mem_ker.mpr (by rw [map_div,h,div_self'])⟩
    have ht := pow_card_eq_one' (x := a)
    rw [he] at ht
    have hxy : (x/y)^2 = 1 := congrArg (fun a : f.ker => (a.val : G)) ht
    rwa [div_pow,div_eq_one] at hxy
  refine ⟨MonoidHom.mk' (fun x => (u x ^ 2) ^ 2631) (by
    intro x y
    rw [sq (u (x*y)) (u x * u y) (by rw [hu,map_mul,hu,hu]),mul_pow,mul_pow]),?_⟩
  intro x
  have ht := pow_card_eq_one' (x := x)
  rw [hh] at ht
  change f ((u x ^ 2) ^ 2631) = x
  rw [map_pow,map_pow,hu,← pow_mul,show 2*2631 = 5261+1 by decide,pow_succ,ht,one_mul]

variable (F : Type) [Field F] [NumberField F] [Algebra F (maximalRealSubfield L)] [Algebra F L]
    [IsScalarTower F (maximalRealSubfield L) L] [IsAbelianGalois F L] [IsGalois F (maximalRealSubfield L)]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma field_lift (hf : finrank F (maximalRealSubfield L) = 5261) :
    ∃ s : Gal((maximalRealSubfield L)/F) → (𝓞 L ≃+* 𝓞 L),
    (∀ g x, s g (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) x) =
      algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) (mapRingEquiv g.toRingEquiv x)) ∧
    (∀ x, s 1 x = x) ∧ (∀ g h x, s (g*h) x = s g (s h x)) ∧
    ∀ g x, (ringOfIntegersComplexConj L).toRingEquiv (s g x) = s g ((ringOfIntegersComplexConj L).toRingEquiv x) := by
  have hg : Nat.card Gal(L/F) = 10522 := by
    rw [IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank F (maximalRealSubfield L) L, hf,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have hh : Nat.card Gal((maximalRealSubfield L)/F) = 5261 := by rw [IsGalois.card_aut_eq_finrank,hf]
  obtain ⟨t,ht⟩ := lift_odd (AlgEquiv.restrictNormalHom (maximalRealSubfield L) : Gal(L/F) →* Gal((maximalRealSubfield L)/F))
    (AlgEquiv.restrictNormalHom_surjective L) hg hh
  refine ⟨fun g => mapRingEquiv (t g).toRingEquiv,?_,?_,?_,?_⟩
  · intro g x
    apply RingOfIntegers.ext
    change t g (algebraMap (maximalRealSubfield L) L (x : (maximalRealSubfield L))) = algebraMap (maximalRealSubfield L) L (g (x : (maximalRealSubfield L)))
    have h : (t g).restrictNormal (maximalRealSubfield L) = g := ht g
    rw [← AlgEquiv.restrictNormal_commutes,h]
  · intro x
    dsimp only; rw [map_one]
    rfl
  · intro g h x
    dsimp only; rw [map_mul]
    rfl
  · intro g x
    have h := mul_comm ((complexConj L).restrictScalars F) (t g)
    exact RingOfIntegers.ext (DFunLike.congr_fun h (x : L))
end CM

section Finish
variable {Γ : Type} [Group Γ] [Fintype Γ]
    {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    (T : Type) [CommRing T] [IsDedekindDomain T]
    [Algebra T R] [Module.Finite T R] [Module.IsTorsionFree T R]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma count_transfer [Finite (ClassGroup T)] [Finite (ClassGroup S)]
    (hΓ : Nat.card Γ = 5261)
    (s : Γ → S ≃+* S) (r : Γ → R ≃+* R)
    (hs : ∀ g x, s g (algebraMap R S x) = algebraMap R S (r g x))
    (hp : ∀ x, algebraMap T R (Algebra.intNorm T R x) = ∏ g, r g x)
    (hb : Nat.card (ClassGroup T) < 2 ^ 5260) :
    Nat.card (fix2 (cn R S).ker (fun g => imC (s g)) ⊓ (extendedHom R S).range :
        Subgroup (ClassGroup S)) < 2 ^ 5260 := by
  let f := (extendedHom R S).comp (extendedHom T R)
  refine lt_of_le_of_lt (Subgroup.card_le_of_le (K := f.range) ?_)
    (lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (Subgroup.card_range_dvd f)) hb)
  rintro _ ⟨h, a, rfl⟩
  refine ⟨cn T R a, ?_⟩
  unfold f; rw [MonoidHom.comp_apply]
  rw [cn_prod r hp,map_prod]
  have eq (g : Γ) : extendedHom R S (imC (r g) a) = extendedHom R S a := by
    rw [← imC_ext (r g) (s g) (hs g)]
    exact h.2 g
  simp_rw [eq]
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,hΓ,
    show 5261 = 2*2630+1 by decide,pow_succ,pow_mul,h.1.2,one_pow,one_mul]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma fixed_mk {c : R} (J : (Ideal R)⁰) (hc : J.val ^ 2 = Ideal.span {c})
    (f : R ≃+* R) (hf : f c = c) : imC f (mk0 J) = mk0 J := by
  have he : (imI f J).val ^ 2 = J.val ^ 2 := by
    change (Ideal.map f J.val) ^ 2 = _
    rw [← Ideal.map_pow,hc,Ideal.map_span,Set.image_singleton,hf]
  rw [imC_mk]
  apply congrArg mk0
  apply Subtype.ext
  exact le_antisymm
    (Ideal.dvd_iff_le.mp ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : 2 ≠ 0)).mp (dvd_of_eq he.symm)))
    (Ideal.dvd_iff_le.mp ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
      (by decide : 2 ≠ 0)).mp (dvd_of_eq he)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma finish [Finite (ClassGroup T)] [Finite (ClassGroup S)]
    (hΓ : Nat.card Γ = 5261) (h2 : Module.finrank R S = 2)
    (j : S ≃+* S) (jj : ∀ x, j (j x) = x)
    (fixed : ∀ x, j x = x → ∃ y : R, algebraMap R S y = x)
    (z : S) (hz : Prime (z - j z))
    (hn : ∀ x, algebraMap R S (Algebra.intNorm R S x) = x * j x)
    (hj : ∀ x, j (algebraMap R S x) = algebraMap R S x)
    (s : Γ → S ≃+* S) (r : Γ → R ≃+* R)
    (hs : ∀ g x, s g (algebraMap R S x) = algebraMap R S (r g x))
    (hs1 : ∀ x, s 1 x = x)
    (hm : ∀ g h x, s (g*h) x = s g (s h x))
    (hcom : ∀ g x, j (s g x) = s g (j x))
    (hp : ∀ x, algebraMap T R (Algebra.intNorm T R x) = ∏ g, r g x)
    (hb : Nat.card (ClassGroup T) < 2 ^ 5260)
    (hr : ∀ (u : Rˣ) (a b : S), a ≠ 0 → b ≠ 0 →
      Algebra.intNorm R S a = Algebra.intNorm R S b * u.val →
      Rep R S (algebraMap T R (Algebra.intNorm T R u.val)))
    (J : (Ideal R)⁰) (c : R) (hc : J.val ^ 2 = Ideal.span {c})
    (hf : ∀ g, r g c = c)
    (hne : ∀ (a b : S) (u : Rˣ), a ≠ 0 → b ≠ 0 →
      Algebra.intNorm R S a ≠ Algebra.intNorm R S b * c * u.val) :
    ¬ ∃ e : (ClassGroup S ⧸ (extendedHom R S).range) ≃ {x : ClassGroup S // classGroupRelNorm R S x = 1},
      ∀ a b, (e (a*b)).1 = (e a).1 * (e b).1 := by
  have ni (a) : cn R S (extendedHom R S a) = a^2 := by rw [norm_ext,h2]
  apply criterion hΓ (extendedHom R S) (cn R S) ni (fun g => imC (s g))
    (imC_id _ hs1) (fun g h => imC_comp _ _ _ (hm g h)) _ _ _
    (count_transfer T hΓ s r hs hp hb)
  · apply lift_fixed j jj fixed z hz hn hj s r hs hm hcom (by rw [hΓ]; decide)
    intro u a b ha hb h
    rw [← hp]
    exact hr u a b ha hb h
  · refine ⟨extendedHom R S (mk0 J), ⟨_,rfl⟩, (ni _).trans (mk0_sq J hc), ?_, ?_⟩
    · intro g
      rw [imC_ext _ _ (hs g),fixed_mk J hc _ (hf g)]
    · intro x he
      obtain ⟨a,b,u,ha,hb,hab⟩ := miss_aux h2 J c hc x he
      exact hne a b u ha hb hab
  · rintro g _ ⟨x,rfl⟩
    rw [imC_ext _ _ (hs g)]
    exact ⟨_,rfl⟩
  · intro g x hx
    rw [cn_equiv j hn s r hs hcom,hx,map_one]
  · intro g x
    rw [cn_equiv j hn s r hs hcom, imC_ext _ _ (hs g)]
end Finish

section Pos
def Plus (x : ℂ) := ∃ r : ℝ, 0 < r ∧ x = ↑r
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Plus.mul {x y : ℂ} (hx : Plus x) (hy : Plus y) : Plus (x*y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,mul_pos ha hb,(Complex.ofReal_mul _ _).symm⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Plus.cancel {x y : ℂ} (h : Plus (x*y)) (hx : Plus x) : Plus y := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,h⟩ := h
  refine ⟨_,div_pos hb ha,?_⟩
  rw [Complex.ofReal_div,eq_div_iff (by exact_mod_cast ha.ne'),mul_comm,h]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Plus.not_neg {x : ℂ} (hx : Plus x) : ¬ Plus (-x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  rintro ⟨b,hb,h⟩
  rw [← Complex.ofReal_neg,Complex.ofReal_inj] at h
  linarith

variable {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
  {φ : R →+* ℂ}

def Test (S : Type) [CommRing S] [IsDedekindDomain S] [Algebra R S]
    [Module.Finite R S] [Module.IsTorsionFree R S] (φ : R →+* ℂ) :=
  ∀ a : S, a ≠ 0 → Plus (φ (Algebra.intNorm R S a))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma rep_plus (hf : Test S φ) (h2 : ∀ w : R, Algebra.intNorm R S (algebraMap R S w) = w ^ 2)
    (u : Rˣ) (hu : Rep R S u.val) : Plus (φ u.val) := by
  obtain ⟨v,w,J,hw,hv,_⟩ := hu
  have hv' : v ≠ 0 := fun h => (mul_ne_zero u.ne_zero (pow_ne_zero 2 hw))
    (hv.symm.trans (by rw [h,Algebra.intNorm_eq_zero.mpr rfl]))
  have ht := hf v hv'
  rw [hv,mul_comm,map_mul] at ht
  apply ht.cancel
  rw [← h2]
  exact hf _ ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr hw)

variable {Γ : Type} [Fintype Γ]
  (r : Γ → R ≃+* R)
  (ht : ∀ (φ : R →+* ℂ), Test S φ → ∀ g, Test S (φ.comp (r g).toRingHom))

include ht in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma prod_plus (hf : Test S φ) (a b : S) (ha : a ≠ 0) (hb : b ≠ 0)
    (x : R) (he : Algebra.intNorm R S a = Algebra.intNorm R S b * x) :
    Plus (φ (∏ g, r g x)) := by
  rw [map_prod]
  apply Finset.prod_induction _ Plus (fun _ _ => Plus.mul) ⟨1,one_pos, by simp⟩
  intro g _
  let f := φ.comp (r g).toRingHom
  have h := ht φ hf g a ha
  rw [he,map_mul] at h
  exact h.cancel (ht φ hf g b hb)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma square_norm (j : S ≃+* S) (hn : ∀ x, algebraMap R S (Algebra.intNorm R S x) = x * j x)
    (hj : ∀ x, j (algebraMap R S x) = algebraMap R S x) (w : R) :
    Algebra.intNorm R S (algebraMap R S w) = w ^ 2 := by
  apply FaithfulSMul.algebraMap_injective R S
  rw [hn,hj,map_pow,pow_two]

include ht in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma unit_conditions (hΓ : Nat.card Γ = 5261)
    (h2 : ∀ w : R, Algebra.intNorm R S (algebraMap R S w) = w ^ 2)
    (hu : ∀ u : Rˣ, Rep R S (∏ g, r g u.val) ∨ Rep R S (-(∏ g, r g u.val)))
    (c : R) (hc : ∀ g, r g c = c)
    (hpos : ∃ φ : R →+* ℂ, Test S φ ∧ ¬ Plus (φ (-c)))
    (hneg : ∃ φ : R →+* ℂ, Test S φ ∧ ¬ Plus (φ c)) :
    (∀ (u : Rˣ) (a b : S), a ≠ 0 → b ≠ 0 →
      Algebra.intNorm R S a = Algebra.intNorm R S b * u.val → Rep R S (∏ g, r g u.val)) ∧
    (∀ (a b : S) (u : Rˣ), a ≠ 0 → b ≠ 0 →
      Algebra.intNorm R S a ≠ Algebra.intNorm R S b * c * u.val) := by
  have unit (u : Rˣ) : IsUnit (∏ g, r g u.val) :=
    Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun g _ => u.isUnit.map (r g))
  obtain ⟨f,hf,hpf⟩ := hpos
  obtain ⟨k,hk,hpk⟩ := hneg
  constructor
  · intro u a b ha hb he
    refine (hu u).resolve_right fun h => ?_
    have h' := rep_plus hf h2 (-(unit u).unit) h
    change Plus (f (-_)) at h'
    rw [map_neg] at h'
    exact (prod_plus r ht hf a b ha hb _ he).not_neg h'
  · intro a b u ha hb he
    rw [mul_assoc] at he
    have H (ψ : R →+* ℂ) (hψ : Test S ψ) :
        Plus (ψ (∏ g, r g u.val) * ψ c) := by
      have h := prod_plus r ht hψ a b ha hb _ he
      simp_rw [map_mul,hc] at h
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,hΓ,
        show 5261 = 2*2630+1 by decide, map_mul, map_pow, pow_succ,
        mul_assoc, mul_comm (ψ c)] at h
      have h0 : c ≠ 0 := by
        intro e
        apply ha
        apply (Algebra.intNorm_eq_zero (A := R)).mp
        rw [he,e,zero_mul,mul_zero]
      have hh := hψ (algebraMap R S (c ^ 2630))
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mpr (pow_ne_zero _ h0))
      rw [h2,map_pow,map_pow,← pow_mul,mul_comm 2630] at hh
      exact h.cancel hh
    rcases hu u with h|h
    · exact hpk ((H k hk).cancel (rep_plus hk h2 (unit u).unit h))
    · apply hpf
      apply Plus.cancel (x := f (-∏ g, r g u.val)) _ (rep_plus hf h2 (-(unit u).unit) h)
      rw [map_neg,map_neg,neg_mul_neg]
      exact H f hf
end Pos

section CU
open NumberField.Units NumberField.InfinitePlace
variable (F : Type) [Field F] [NumberField F]
def sqT : Subgroup (𝓞 F)ˣ :=
  (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range ⊔ torsion F

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma sqT_card [IsTotallyReal F] (h : Module.finrank ℚ F = 3) :
    Finite ((𝓞 F)ˣ ⧸ sqT F) ∧ Nat.card ((𝓞 F)ˣ ⧸ sqT F) ≤ 4 := by
  let q := QuotientGroup.mk' (sqT F)
  let f (a : Fin (rank F) → Bool) := ∏ i, if a i then q (fundSystem F i) else 1
  have hq (x) : q x ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨x,rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (sqT F) y
    obtain ⟨⟨ζ,a⟩,he,_⟩ := exist_unique_eq_mul_prod F x
    change x = ζ.val * ∏ i, fundSystem F i ^ a i at he
    have hz : q ζ.val = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right ζ.property)
    refine ⟨fun i => decide (Odd (a i)), ?_⟩
    change f _ = q x
    rw [he,map_mul,hz,map_prod]
    refine Eq.trans ?_ (one_mul (∏ i, q (fundSystem F i ^ a i))).symm
    unfold f
    apply Finset.prod_congr rfl
    intro i _
    rw [map_zpow]
    rcases Int.even_or_odd (a i) with he|ho
    · rw [if_neg (by simpa using (Int.not_odd_iff_even.mpr he))]
      obtain ⟨k,hk⟩ := he
      rw [hk,← two_mul,zpow_mul, zpow_ofNat,hq,one_zpow]
    · rw [if_pos (by simpa using ho)]
      obtain ⟨k,hk⟩ := ho
      rw [hk,zpow_add,zpow_one,zpow_mul (q (fundSystem F i)) (2 : ℤ) k,zpow_ofNat,hq,one_zpow]
      exact (one_mul (q (fundSystem F i))).symm
  have : Finite ((𝓞 F)ˣ ⧸ sqT F) := Finite.of_surjective f hf
  refine ⟨this,(Nat.card_le_card_of_surjective f hf).trans ?_⟩
  have hr : rank F = 2 := by
    rw [rank,card_eq_nrRealPlaces_add_nrComplexPlaces,← IsTotallyReal.finrank,
      nrComplexPlaces_eq_zero_iff.mpr (inferInstance : IsTotallyReal F),h]
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hr]
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cover_four {G : Type} [CommGroup G] [Finite G] (hc : Nat.card G ≤ 4)
    (u v w : G) (a : u ≠ 1) (b : v ≠ 1) (c : w ≠ 1)
    (hu : u^2 = 1) (hv : v^2 = 1) (hw : w^2 = 1) (e : u*v*w = 1)
    (x : G) : x = 1 ∨ x = u ∨ x = v ∨ x = w := by
  classical
  simp only [pow_two] at hu hv hw
  have uv : u ≠ v := by intro h; rw [h,hv,one_mul] at e; exact c e
  have uw : u ≠ w := by intro h; rw [h,mul_right_comm,hw,one_mul] at e; exact b e
  have vw : v ≠ w := by intro h; rw [h,mul_assoc,hw,mul_one] at e; exact a e
  letI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hc
  have ht : ({1,u,v,w} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hl := Finset.card_le_univ ({1,u,v,w} : Finset G)
    have hh : ({1,u,v,w} : Finset G).card = 4 := by
      simp [a.symm,b.symm,c.symm,uv,uw,vw]
    omega
  have hx : x ∈ ({1,u,v,w} : Finset G) := ht.symm ▸ Finset.mem_univ _
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hx

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma unit_cover [IsTotallyReal F] (h : Module.finrank ℚ F = 3)
    (u v w : (𝓞 F)ˣ) (e : u*v*w = 1)
    (hn : ∀ a ∈ ({u,v,w} : Set (𝓞 F)ˣ), ∀ t : (𝓞 F)ˣ, t^2 ≠ a ∧ t^2 ≠ -a)
    (x : (𝓞 F)ˣ) :
    ∃ a ∈ ({1,u,v,w} : Set (𝓞 F)ˣ), ∃ t : (𝓞 F)ˣ, x = t^2*a ∨ -x = t^2*a := by
  let q := QuotientGroup.mk' (sqT F)
  have hs (a : (𝓞 F)ˣ) (ha : q a = 1) : ∃ t : (𝓞 F)ˣ, t^2 = a ∨ t^2 = -a := by
    obtain ⟨_,⟨t,rfl⟩,z,hz,he⟩ := Subgroup.mem_sup.mp ((QuotientGroup.eq_one_iff _).mp ha)
    change t^2 * z = a at he
    have ho : Odd (Module.finrank ℚ F) := by rw [h]; decide
    have h1 : z = 1 ∨ z = -1 := torsion_eq_one_or_neg_one_of_odd_finrank ho ⟨z,hz⟩
    refine ⟨t,?_⟩
    rcases h1 with rfl|rfl <;> simp [← he]
  have ne (a) (ha : a ∈ ({u,v,w} : Set (𝓞 F)ˣ)) : q a ≠ 1 := by
    intro hh
    obtain ⟨t, ht⟩ := hs a hh
    exact ht.elim (hn a ha t).1 (hn a ha t).2
  have hq (y) : q y ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨y,rfl⟩)
  obtain ⟨hf,hc⟩ := sqT_card F h
  have he : q u * q v * q w = 1 := by rw [← map_mul,← map_mul,e,map_one]
  obtain ⟨a,ha,hx⟩ : ∃ a ∈ ({1,u,v,w} : Set (𝓞 F)ˣ), q x = q a := by
    rcases cover_four hc _ _ _ (ne u (by simp)) (ne v (by simp))
      (ne w (by simp)) (hq _) (hq _) (hq _) he (q x) with h|h|h|h
    · exact ⟨1,by simp,h.trans (map_one q).symm⟩
    · exact ⟨u,by simp,h⟩
    · exact ⟨v,by simp,h⟩
    · exact ⟨w,by simp,h⟩
  obtain ⟨t,ht⟩ := hs (x/a) (by rw [map_div,hx,div_self'])
  exact ⟨a,ha,t,ht.imp (fun h => by rw [h,div_mul_cancel]) (fun h => by
    rw [h,neg_mul,div_mul_cancel])⟩
end CU

section Period
open Algebra Module Polynomial IsCMField
variable {L : Type} [Field L] [NumberField L] {p : ℕ} [hp : Fact p.Prime]
  [IsCyclotomicExtension {p} ℚ L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma tr_prim {z : L} (hz : IsPrimitiveRoot z p) : trace ℚ L z = -1 := by
  have hp' := hp.out.one_lt
  have hdeg : (cyclotomic p ℚ).natDegree = p-1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
  rw [← hz.powerBasis_gen ℚ,PowerBasis.trace_gen_eq_nextCoeff_minpoly,
    hz.powerBasis_gen ℚ,← cyclotomic_eq_minpoly_rat hz hp.out.pos,
    nextCoeff_of_natDegree_pos (by omega),hdeg,cyclotomic_prime,finsetSum_coeff]
  simp [coeff_X_pow,show p-1-1 < p by omega]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma tr_other {z : L} (hz : z^p = 1) (h : z ≠ 1) : trace ℚ L z = -1 := by
  have h' : IsPrimitiveRoot z p := by
    rw [← orderOf_eq_prime hz h]
    exact IsPrimitiveRoot.orderOf z
  exact tr_prim h'

variable (F : Type) [Field F] [NumberField F] [Algebra F L] [IsGalois F L]
  [IsCMField L] [Algebra F (maximalRealSubfield L)] [IsScalarTower F (maximalRealSubfield L) L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma tr_period {z : L} (hz : IsPrimitiveRoot z p) (hl : finrank ℚ L = 31566)
    (he : finrank F L = 10522) :
    trace ℚ F (trace F L z) = -1 ∧ trace ℚ F (trace F L z ^ 2) = 21045 := by
  classical
  refine ⟨by rw [trace_trace,tr_prim hz],?_⟩
  let j := (complexConj L).restrictScalars F
  have hj : j z * z = 1 := by
    let φ : L →+* ℂ := Classical.choice inferInstance
    apply φ.injective
    have hpz : (φ z)^p = 1 := by rw [← map_pow,hz.pow_eq_one,map_one]
    change φ (complexConj L z * z) = φ 1
    rw [map_mul,map_one,complexEmbedding_complexConj,Complex.conj_mul',
      Complex.norm_eq_one_of_pow_eq_one hpz hp.out.ne_zero]
    simp
  have ht (σ : Gal(L/F)) (h : σ ≠ j) : trace ℚ L (σ z * z) = -1 := by
    apply tr_other (p := p)
    · rw [mul_pow,← map_pow,hz.pow_eq_one,map_one,one_mul]
    intro e
    apply h
    have h' : σ z = j z := mul_right_cancel₀ (hz.ne_zero hp.out.ne_zero) (e.trans hj.symm)
    have hh : (σ.restrictScalars ℚ).toAlgHom = (j.restrictScalars ℚ).toAlgHom := by
      apply (hz.powerBasis ℚ).algHom_ext
      rw [hz.powerBasis_gen ℚ]
      exact h'
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun hh x)
  have hx : trace F L z ^ 2 = trace F L (algebraMap F L (trace F L z) * z) := by
    rw [← Algebra.smul_def, map_smul,smul_eq_mul,pow_two]
  rw [hx,trace_trace, trace_eq_sum_automorphisms, Finset.sum_mul, map_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),hj,← map_one (algebraMap ℚ L),trace_algebraMap,hl]
  have hh : Fintype.card Gal(L/F) = 10522 := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,he]
  rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℚ))
    (fun a ha => ht a (Finset.mem_erase.mp ha).1), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,hh]
  norm_num
end Period

section Three
open Module RingOfIntegers
variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma fixed_int {x : 𝓞 F} (h : ∀ σ : Gal(F/ℚ), mapRingEquiv σ.toRingEquiv x = x) :
    ∃ n : ℤ, x = n := by
  have hm : (x : F) ∈ (⊥ : IntermediateField ℚ F) :=
    (IsGalois.mem_bot_iff_fixed _).mpr fun σ =>
      congrArg (fun a : 𝓞 F => (a : F)) (h σ)
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp hm
  have hi : IsIntegral ℤ a :=
    (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp (ha.symm ▸ x.property)
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨n,RingOfIntegers.ext ?_⟩
  rw [← ha,← hn]
  simp

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma triple {G : Type} [Group G] [Fintype G] [DecidableEq G] (hc : Fintype.card G = 3) :
    ∃ g : G, g ≠ 1 ∧ g^2 ≠ 1 ∧ g ≠ g^2 ∧ g^2*g = 1 ∧
      (Finset.univ : Finset G) = {1,g,g^2} := by
  classical
  haveI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g,hg⟩ := exists_ne (1:G)
  have h3 : g^2*g = 1 := by rw [← pow_succ,show 2+1=3 by decide,← hc]; exact pow_card_eq_one
  have h2 : g^2 ≠ 1 := fun h => hg (by rwa [h,one_mul] at h3)
  have he : g ≠ g^2 := by simpa [pow_two] using hg
  refine ⟨g,hg,h2,he,h3,Eq.symm (Finset.eq_univ_of_card _ ?_)⟩
  simp [hc,hg.symm,h2.symm,he]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma period_triple (hf : finrank ℚ F = 3) (x : 𝓞 F)
    (ht : Algebra.trace ℚ F x.val = -1)
    (hs : Algebra.trace ℚ F (x.val ^ 2) = 21045) :
    ∃ σ : 𝓞 F ≃+* 𝓞 F, (∃ g : Gal(F/ℚ), σ = mapRingEquiv g.toRingEquiv) ∧ (∀ a, σ (σ (σ a)) = a) ∧
      (∀ a, σ a = a → ∃ n : ℤ, a = n) ∧
      x + σ x + σ (σ x) = -1 ∧
      x * σ x + σ x * σ (σ x) + σ (σ x) * x = -10522 := by
  classical
  obtain ⟨g,hg,h2,he,h3,hu⟩ := triple (G := Gal(F/ℚ)) (by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hf])
  let σ := mapRingEquiv g.toRingEquiv
  have ht' (a : F) : algebraMap ℚ F (Algebra.trace ℚ F a) = a + g a + g (g a) := by
    rw [trace_eq_sum_automorphisms,hu,Finset.sum_insert (by simp [hg.symm,h2.symm]),
      Finset.sum_insert (by simp [he]),Finset.sum_singleton,← add_assoc,pow_two]
    rfl
  have h1 : x + σ x + σ (σ x) = -1 := by
    apply RingOfIntegers.ext
    have h := ht' x
    rw [ht,map_neg,map_one] at h
    exact h.symm
  refine ⟨σ,⟨g,rfl⟩,?_,?_,h1,?_⟩
  · intro a
    rw [pow_two] at h3
    exact RingOfIntegers.ext (DFunLike.congr_fun h3 (a:F))
  · intro a ha
    apply fixed_int
    intro f
    have hm := Finset.mem_univ f
    rw [hu,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · rfl
    · exact ha
    · rw [pow_two]
      exact (congrArg σ ha).trans ha
  · have hsq : x^2 + σ x ^ 2 + σ (σ x) ^ 2 = 21045 := by
      have h := ht' (x.val ^ 2)
      rw [hs,map_ofNat,map_pow,map_pow] at h
      exact RingOfIntegers.ext h.symm
    apply mul_left_cancel₀ (show (2 : 𝓞 F) ≠ 0 from two_ne_zero)
    linear_combination (x + σ x + σ (σ x) - 1) * h1 - hsq
end Three

section Div
open Module RingOfIntegers IsCyclotomicExtension
variable {L F : Type} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
  [IsGalois F L] [Fact (Nat.Prime 31567)] [IsCyclotomicExtension {31567} ℚ L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma period_dvd {z : L} (hz : IsPrimitiveRoot z 31567) (hf : finrank F L = 10522)
    (x : 𝓞 F) (hx : (x : F) = Algebra.trace F L z)
    {a : ℤ} (ha : 3*x+1 ∣ (a : 𝓞 F)) : (31567 : ℤ) ∣ a := by
  let t := hz.toInteger
  let D := Ideal.span {t-1}
  let f := Ideal.Quotient.mk D
  have eq : f t = 1 := by
    rw [← sub_eq_zero,← map_one f,← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h (g : Gal(L/F)) : f (mapRingEquiv g.toRingEquiv t) = 1 := by
    have hp : mapRingEquiv g.toRingEquiv t ^ 31567 = 1 := by
      rw [← map_pow,hz.toInteger_isPrimitiveRoot.pow_eq_one,map_one]
    obtain ⟨k,_,he⟩ := hz.toInteger_isPrimitiveRoot.eq_pow_of_pow_eq_one hp
    rw [← he,map_pow,eq,one_pow]
  have he : algebraMap (𝓞 F) (𝓞 L) x =
      ∑ g : Gal(L/F), mapRingEquiv g.toRingEquiv t := by
    apply RingOfIntegers.ext
    change algebraMap F L x.val = algebraMap (𝓞 L) L _
    rw [hx,trace_eq_sum_automorphisms,map_sum]
    rfl
  have hp : f (31567 : 𝓞 L) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    have hh := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 31567 hz
      (n := 31567)).mpr (by norm_num)
    simpa using hh
  have h3 : f (algebraMap (𝓞 F) (𝓞 L) (3*x+1)) = 0 := by
    have hc : Fintype.card Gal(L/F) = 10522 := by
      rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,hf]
    rw [map_add,map_mul,map_ofNat,he,map_one,map_add,map_mul,map_ofNat,map_sum,map_one]
    simp_rw [h]
    rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
    rw [map_ofNat] at hp
    convert hp using 1
    norm_num
  have h1 := map_dvd (f.comp (algebraMap (𝓞 F) (𝓞 L))) ha
  rw [RingHom.comp_apply,h3,zero_dvd_iff,RingHom.comp_apply,map_intCast,
    Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at h1
  exact (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' 31567 hz).mp h1
end Div

def residual (i : Fin 27) : ℕ :=
  ((4 * 31567 ^ 3 - (31567 * (27 * ((i.val : ℤ) - 13) + 4))^2) / 27).natAbs

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma residual_test (i : Fin 27) :
    (residual i).sqrt ^ 2 = residual i → i.val = 26 := by
  revert i
  decide +kernel

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cubic_last (n d : ℤ) (hd : 31567 ∣ 27*n + 1 - 3 * 31567)
    (he : (27*n + 1 - 3 * 31567)^2 + 27*d^2 = 4 * 31567 ^ 3) : n = 418555 := by
  obtain ⟨a,ha⟩ := hd
  rw [ha] at he
  have h1 : a ≤ 355 := by
    by_contra! hn
    have h : 356 ≤ a := by omega
    nlinarith [sq_nonneg d]
  have h2 : -355 ≤ a := by
    by_contra! hn
    have h : a ≤ -356 := by omega
    nlinarith [sq_nonneg d]
  let i : Fin 27 := ⟨((a-4)/27+13).toNat,by omega⟩
  have hi : 27*((i.val:ℤ)-13)+4 = a := by dsimp [i]; omega
  have eq : residual i = d.natAbs ^ 2 := by
    unfold residual
    rw [hi,show 4 * 31567 ^ 3 - (31567 * a)^2 = 27*d^2 by linarith,
      Int.mul_ediv_cancel_left _ (by decide),Int.natAbs_pow]
  have h := residual_test i (by rw [eq,Nat.sqrt_eq'])
  omega

section Cubic
variable {O : Type} [CommRing O] [CharZero O]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma period_product (x : O) (s : O ≃+* O) (h3 : ∀ a, s (s (s a)) = a)
    (hfix : ∀ a, s a = a → ∃ n : ℤ, a = n)
    (h1 : x + s x + s (s x) = -1)
    (h2 : x * s x + s x * s (s x) + s (s x) * x = -10522)
    (hdiv : ∀ a : ℤ, 3*x+1 ∣ (a : O) → (31567 : ℤ) ∣ a) :
    x * s x * s (s x) = 418555 := by
  let y := s x
  let z := s (s x)
  obtain ⟨n,hn⟩ := hfix (x*y*z) (by unfold z y; rw [map_mul,map_mul,h3];ring)
  obtain ⟨d,hd⟩ := hfix ((x-y)*(y-z)*(z-x)) (by
    unfold z y; simp only [map_mul,map_sub,h3];ring)
  have hdiv' : 31567 ∣ 27*n + 1 - 3 * 31567 := by
    apply hdiv
    refine ⟨(3*y+1)*(3*z+1),?_⟩
    push_cast
    rw [← hn]
    change x+y+z = -1 at h1
    change x*y+y*z+z*x = -10522 at h2
    linear_combination -3*h1 - 9*h2
  have hd' : ((d : O))^2 = (x+y+z)^2*(x*y+y*z+z*x)^2 - 4*(x*y+y*z+z*x)^3 -
      4*(x+y+z)^3*(x*y*z) - 27*(x*y*z)^2 + 18*(x+y+z)*(x*y+y*z+z*x)*(x*y*z) := by
    rw [← hd]; ring
  change x+y+z = -1 at h1
  change x*y+y*z+z*x = -10522 at h2
  rw [h1,h2,hn] at hd'
  have he : (27*n + 1 - 3 * 31567)^2 + 27*d^2 = 4 * 31567 ^ 3 := by
    apply Int.cast_injective (α := O)
    push_cast
    rw [hd']
    ring
  rw [cubic_last n d hdiv' he] at hn
  exact hn.trans (by norm_num)
end Cubic

section Equations
variable {O : Type} [CommRing O]

def cu (x : O) : O := -5308114462707551*x^2 + 302829261772357044*x + 38272665758336907864
def cb (x : O) : O := 24308220*x^2 - 1386792741*x - 175267864932
def ccoe (x : O) : O := -115994238470*x^2 + 6617505280422*x + 836343973647020
def cw (x : O) : O := -106442241145494*x^2 + 6391974405038072*x + 729748148428595151
def ca (x : O) : O := 26*x^2 - 1464*x - 186287
def cd (x : O) : O := -1174*x^2 + 70500*x + 8048725
def ct (x : O) : O := x^2 - 60*x - 7036
def cubic (x : O) : Prop := x^3 + x^2 - 10522*x - 418555 = 0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma identity_norm (x : O) (h : cubic x) : 9*31567*(cu x*cw x^2-cb x^2) = ccoe x^2 := by
  unfold cu cw cb ccoe
  unfold cubic at h
  linear_combination (-17086146238627738000841316895954614795372872535108*x^3 + 3043939065284894048523484630342949005701508265371668*x^2 - 4037521573845504002577573246164903244011572766355772*x - 13834325875179103960279761759175458499000974375338613944) * h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma identity_coprime (x : O) (h : cubic x) : IsCoprime (2*cb x) (cw x) := by
  refine ⟨3055493306950004757651970256540361*x^2 - 181633457382421110266150741345740731*x - 20840350455674311502967345919197296010, -10760955001626894583557110805224000674*x^2 + 613744466140332153119561303440855387892*x + 77578415744004101024847442663476189322981, ?_⟩
  unfold cb cw
  unfold cubic at h
  linear_combination (1145420167387526899379020515433516971080210256197796*x - 135257505595479817694283613987504701280366891478673614) * h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma identity_sp (x : O) (h : cubic x) : IsCoprime (ca x+cd x) 5 := by
  refine ⟨359630*x^2 - 16477026*x - 2350311953, -497955832765, ?_⟩
  unfold ca cd
  unfold cubic at h
  linear_combination (44155897768 - 412855240*x) * h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma identity_ad (x : O) (h : cubic x) : ca x*cd x = 225 := by
  unfold ca cd
  unfold cubic at h
  linear_combination (3582260 - 30524*x) * h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cubic_root (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : cubic x := by
  unfold cubic
  linear_combination x^2 * h - x * g + f

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ct_root (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : (ct x - 3*y)*(ct x - 3*z) = 0 := by
  have hc := cubic_root x y z h g f
  unfold cubic at hc
  have hq : x*y+y*(-x-y-1)+(-x-y-1)*x+10522 = 0 := by
    linear_combination g - (x+y)*h
  unfold ct
  linear_combination (-3*x^2 + 180*x + 9*y + 21108) * h + (9) * hq + (x - 118) * hc

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cu_sum (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : cu x + cu y + cu z = 2805899145557955753 := by
  have hc := cubic_root x y z h g f
  unfold cubic at hc
  have hq : x*y+y*(-x-y-1)+(-x-y-1)*x+10522 = 0 := by
    linear_combination g - (x+y)*h
  unfold cu
  linear_combination (5308114462707551*x + 5308114462707551*y - 5308114462707551*z + 308137376235064595) * h + (10616228925415102) * hq + (0) * hc

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cu_pairs (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : cu x*cu y + cu y*cu z + cu z*cu x = 38115409985246381628990 := by
  have hc := cubic_root x y z h g f
  unfold cubic at hc
  have hq : x*y+y*(-x-y-1)+(-x-y-1)*x+10522 = 0 := by
    linear_combination g - (x+y)*h
  unfold cu
  linear_combination (-28176079149205072835905752417601*x^3 - 28176079149205072835905752417601*x^2*y + 28176079149205072835905752417601*x^2*z - 28176079149205072835905752417601*x^2 - 28176079149205072835905752417601*x*y^2 + 3214904768289798648160526653678488*x*y - 1607452384144899324080263326839244*x*z + 499624395446136047908418568071419308*x - 28176079149205072835905752417601*y^3 + 28176079149205072835905752417601*y^2*z - 28176079149205072835905752417601*y^2 - 1607452384144899324080263326839244*y*z + 499624395446136047908418568071419308*y - 406311381276400401262473933328162128*z + 23586477616591067178441115969206950160) * h + (-28176079149205072835905752417601*x^2 - 28176079149205072835905752417601*x*y + 4850533231583903045076695732935333*x - 28176079149205072835905752417601*y^2 - 28176079149205072835905752417601*y + 609467071914600672791492174461583714) * hq + (4878709310733108117912601485352934) * hc

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cu_prod (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : cu x * cu y * cu z = 1 := by
  have hc := cubic_root x y z h g f
  unfold cubic at hc
  have hq : x*y+y*(-x-y-1)+(-x-y-1)*x+10522 = 0 := by
    linear_combination g - (x+y)*h
  unfold cu
  linear_combination (149561853234288115902133875766977282474488005151*x^3*y^2 - 8532541248393274147538578275615938222715161931444*x^3*y - 1078373659657971506688719661855452938758884788914264*x^3 + 149561853234288115902133875766977282474488005151*x^2*y^3 - 149561853234288115902133875766977282474488005151*x^2*y^2*z - 8382979395158986031636444399848960940240673926293*x^2*y^2 + 8532541248393274147538578275615938222715161931444*x^2*y*z - 1086906200906364780836258240131068876981599950845708*x^2*y + 1078373659657971506688719661855452938758884788914264*x^2*z - 1078373659657971506688719661855452938758884788914264*x^2 - 8532541248393274147538578275615938222715161931444*x*y^3 + 8532541248393274147538578275615938222715161931444*x*y^2*z - 1086906200906364780836258240131068876981599950845708*x*y^2 - 486783618824815151019532557576359928177848359034736*x*y*z + 151300886836413565870631689832134652213125585611405552*x*y - 61521487820819513820308004570514421491409895567414816*x*z + 11346647646921178906825794007485424490332894673711550816*x - 1078373659657971506688719661855452938758884788914264*y^3 + 1078373659657971506688719661855452938758884788914264*y^2*z - 1078373659657971506688719661855452938758884788914264*y^2 - 61521487820819513820308004570514421491409895567414816*y*z + 11346647646921178906825794007485424490332894673711550816*y - 7775309844699930735240233865627204324805641268795087296*z + 451358687118142429641045241189271463517603212316180029120) * h + (-149561853234288115902133875766977282474488005151*x^4 + 149561853234288115902133875766977282474488005151*x^3*y - 149561853234288115902133875766977282474488005151*x^3 + 149561853234288115902133875766977282474488005151*x^2*y^2 - 8382979395158986031636444399848960940240673926293*x^2*y + 495316160073208048833532978964682027437678001284558*x^2 - 8532541248393274147538578275615938222715161931444*x*y^2 - 1086906200906364780836258240131068876981599950845708*x*y + 124121349301297020617227493448473624663885432125080864*x - 1078373659657971506688719661855452938758884788914264*y^2 - 1078373659657971506688719661855452938758884788914264*y + 7775309844699933448687319591069552993517550193550752304) * hq + (-149561853234288115902133875766977282474488005151*x^3 - 149561853234288115902133875766977282474488005151*x^2 + 1573689819731179555522252640820134966196562790198822*x + 62599861480477529772498568738681901136534989918018323) * hc

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ca_sum (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : ca x + ca y + ca z = -10227 := by
  have hc := cubic_root x y z h g f
  unfold cubic at hc
  have hq : x*y+y*(-x-y-1)+(-x-y-1)*x+10522 = 0 := by
    linear_combination g - (x+y)*h
  unfold ca
  linear_combination (-26*x - 26*y + 26*z - 1490) * h + (-52) * hq + (0) * hc

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ca_prod (x y z : O) (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522)
    (f : x*y*z = 418555) : ca x * ca y * ca z = 16875 := by
  have hc := cubic_root x y z h g f
  unfold cubic at hc
  have hq : x*y+y*(-x-y-1)+(-x-y-1)*x+10522 = 0 := by
    linear_combination g - (x+y)*h
  unfold ca
  linear_combination (-17576*x^3*y^2 + 989664*x^3*y + 125930012*x^3 - 17576*x^2*y^3 + 17576*x^2*y^2*z + 972088*x^2*y^2 - 989664*x^2*y*z + 126919676*x^2*y - 125930012*x^2*z + 125930012*x^2 + 989664*x*y^3 - 989664*x*y^2*z + 126919676*x*y^2 + 55725696*x*y*z - 17375167776*x*y + 7090828368*x*z - 1308633015914*x + 125930012*y^3 - 125930012*y^2*z + 125930012*y^2 + 7090828368*y*z - 1308633015914*y + 902274005594*z - 51707241089810) * h + (17576*x^4 - 17576*x^3*y + 17576*x^3 - 17576*x^2*y^2 + 972088*x^2*y - 59004660*x^2 + 989664*x*y^2 + 126919676*x*y - 14178681548*x + 125930012*y^2 + 125930012*y - 885871435244) * hq + (17576*x^3 + 17576*x^2 - 184934672*x - 6948088880) * hc

end Equations

section Gauss
open MulChar
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma sqrtD (L : Type) [Field L] [NumberField L] [Fact (Nat.Prime 31567)]
    [IsCyclotomicExtension {31567} ℚ L] : ∃ d : L, d^2 = -31567 := by
  have hζ := IsCyclotomicExtension.zeta_spec 31567 ℚ L
  have hh : ringChar (ZMod 31567) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  let χ := (quadraticChar (ZMod 31567)).ringHomComp (algebraMap ℤ L)
  have h : χ ≠ 1 := by
    obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hh
    refine ne_one_iff.mpr ⟨a, ?_⟩
    simp only [χ,ringHomComp_apply,ha,map_neg,map_one]
    norm_num
  have he := gaussSum_sq h ((quadraticChar_isQuadratic _).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root 31567 hζ)
  refine ⟨_,he.trans ?_⟩
  rw [show χ (-1) = -1 by
    unfold χ
    rw [ringHomComp_apply,quadraticChar_neg_one hh,ZMod.card,show ZMod.χ₄ ((31567:ℕ) : ZMod 4) = -1 by decide,
      map_neg,map_one],ZMod.card]
  norm_num

open NumberField.IsCMField
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma sqrtD_conj (L : Type) [Field L] [NumberField L] [IsCMField L] {d : L}
    (hd : d ^ 2 = -31567) : complexConj L d = -d := by
  have h : complexConj L d ^ 2 = d ^ 2 := by rw [← map_pow,hd,map_neg,map_ofNat]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left fun e => ?_
  let φ : L →+* ℂ := Classical.choice inferInstance
  have hm : φ (complexConj L d * d) = φ (-31567) := by rw [e,← pow_two,hd]
  rw [map_mul,complexEmbedding_complexConj,Complex.conj_mul',map_neg,map_ofNat] at hm
  rw [← Complex.ofReal_pow] at hm
  have hr : ‖φ d‖ ^ 2 = (-31567 : ℝ) := by exact_mod_cast hm
  nlinarith [sq_nonneg ‖φ d‖]
end Gauss

section Square
variable {O : Type} [CommRing O] [IsDedekindDomain O]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma squareIdeal (a b w u : O) (hu : IsUnit u) (hw : w ≠ 0)
    (he : a*b = u*w^2) (hc : IsCoprime (a+b) w) :
    ∃ J : (Ideal O)⁰, J.val ^ 2 = Ideal.span {a} := by
  let J := Ideal.span {a} ⊔ Ideal.span {w}
  have ha : a ∈ J := (show Ideal.span {a} ≤ J from le_sup_left) (Ideal.subset_span rfl)
  have hwj : w ∈ J := (show Ideal.span {w} ≤ J from le_sup_right) (Ideal.subset_span rfl)
  have hj : J ≠ 0 := fun h => hw ((Ideal.mem_bot).mp (by rwa [h,Ideal.zero_eq_bot] at hwj))
  refine ⟨⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩,?_⟩
  change J ^ 2 = _
  rw [pow_two]
  apply le_antisymm
  · unfold J
    rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
    refine sup_le ?_ (sup_le Ideal.mul_le_left ?_)
    · exact sup_le Ideal.mul_le_left Ideal.mul_le_right
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton,← pow_two]
    apply (associated_unit_mul_left (w^2) u hu).dvd_iff_dvd_right.mp
    rw [← he]; exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨r,s,h⟩ := hc
    have hab : a*b ∈ J*J := by
      rw [he,pow_two]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hwj hwj)
    have hm := (J*J).add_mem
      (Ideal.mul_mem_left _ r ((J*J).add_mem (Ideal.mul_mem_mul ha ha) hab))
      (Ideal.mul_mem_left _ s (Ideal.mul_mem_mul ha hwj))
    convert hm using 1
    linear_combination -a*h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma square_ca [CharZero O] (x y z : O)
    (h : x+y+z = -1) (g : x*y+y*z+z*x = -10522) (f : x*y*z = 418555) :
    ∃ (a : O) (J : (Ideal O)⁰), ca x = 3*a ∧ J.val^2 = Ideal.span {a} := by
  obtain ⟨t,ht⟩ : ∃ t, ct x = 3*t := by
    rcases mul_eq_zero.mp (ct_root x y z h g f) with e|e
    · exact ⟨y,sub_eq_zero.mp e⟩
    · exact ⟨z,sub_eq_zero.mp e⟩
  let a := 26*t + 32*x - 1117
  let b := -1174*t+20*x-70513
  have ha : ca x = 3*a := by unfold a ca; unfold ct at ht; linear_combination 26*ht
  have hb : cd x = 3*b := by unfold b cd; unfold ct at ht; linear_combination -1174*ht
  have hc := cubic_root x y z h g f
  have hab := identity_ad x hc
  rw [ha,hb] at hab
  have e : a*b = 1*(5:O)^2 := by
    apply mul_left_cancel₀ (show (9:O) ≠ 0 by norm_num)
    linear_combination hab
  have he := identity_sp x hc
  rw [ha,hb,← mul_add] at he
  obtain ⟨J,hJ⟩ := squareIdeal a b 5 1 isUnit_one (by norm_num) e he.of_mul_left_right
  exact ⟨a,J,ha,hJ⟩
end Square

section NSQ
variable {O : Type} [CommRing O] [IsDomain O] [CharZero O]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma no_quartic (t : ℤ)
    (he : (t^2 - 2805899145557955753)^2 = 4 * 38115409985246381628990 + 8*t) :
    False := by
  have hk : ∀ a : ZMod 23, (a^2 - 2805899145557955753)^2 ≠
      4 * 38115409985246381628990 + 8*a := by decide +kernel
  apply hk (t : ZMod 23)
  have h := congrArg (Int.cast : ℤ → ZMod 23) he
  push_cast at h
  exact h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cu_nonsq (s : O ≃+* O) (h3 : ∀ x, s (s (s x)) = x)
    (hfix : ∀ x, s x = x → ∃ n : ℤ, x = n)
    (u : O) (ha : u+s u+s (s u) = 2805899145557955753)
    (hb : u*s u+s u*s (s u)+s (s u)*u = 38115409985246381628990)
    (hc : u*s u*s (s u) = 1) (a : O) : a^2 ≠ u ∧ a^2 ≠ -u := by
  let b := s a
  let c := s b
  obtain ⟨m,hm⟩ := hfix (a*b*c) (by
    unfold c b; simp only [map_mul,h3];ring)
  constructor
  · rintro rfl
    obtain ⟨n,hn⟩ := hfix (a+b+c) (by
      unfold c b; simp only [map_add,h3];ring)
    simp only [map_pow] at ha hb hc
    change a^2+b^2+c^2 = _ at ha
    change a^2*b^2+b^2*c^2+c^2*a^2 = _ at hb
    change a^2*b^2*c^2 = _ at hc
    apply no_quartic (n*m)
    apply Int.cast_injective (α := O)
    push_cast
    rw [← hn,← hm,mul_pow,show (a*b*c)^2 = 1 by rw [mul_pow,mul_pow,hc],mul_one,← ha]
    linear_combination 4*hb
  · intro he
    have hu : u = -a^2 := by rw [he,neg_neg]
    rw [hu] at hc
    simp only [map_neg,map_pow] at hc
    have h : (m:O)^2 = -1 := by
      rw [← hm]
      unfold c b
      linear_combination -hc
    have hm' : m^2 = -1 := by exact_mod_cast h
    nlinarith [sq_nonneg m]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cu_map {S : Type} [CommRing S] (f : O →+* S) (x : O) :
    f (cu x) = cu (f x) := by simp [cu,map_ofNat]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma ca_map {S : Type} [CommRing S] (f : O →+* S) (x : O) :
    f (ca x) = ca (f x) := by simp [ca,map_ofNat]
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cubic_map {S : Type} [CommRing S] (f : O →+* S) {x : O} (hx : cubic x) :
    cubic (f x) := by simpa [cubic,map_ofNat] using congrArg f (show x^3+x^2-10522*x-418555=0 from hx)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma unit_data (x : O) (s : O ≃+* O) (h3 : ∀ a, s (s (s a)) = a)
    (hfix : ∀ a, s a = a → ∃ n : ℤ, a = n)
    (h : x + s x + s (s x) = -1)
    (g : x*s x+s x*s (s x)+s (s x)*x = -10522)
    (f : x*s x*s (s x) = 418555) :
    ∃ u v w : Oˣ, u*v*w = 1 ∧
    (∀ a ∈ ({u,v,w} : Set Oˣ), ∀ t : Oˣ, t^2 ≠ a ∧ t^2 ≠ -a) ∧
    (∀ a ∈ ({u,v,w} : Set Oˣ), ∃ y, cubic y ∧ a.val = cu y) := by
  have hu := cu_prod _ _ _ h g f
  have h1 := cu_sum _ _ _ h g f
  have h2 := cu_pairs _ _ _ h g f
  have hs (y) : s (cu y) = cu (s y) := cu_map s.toRingHom _
  have hns : ∀ a : O, a^2 ≠ cu x ∧ a^2 ≠ -cu x := by
    apply cu_nonsq s h3 hfix
    · rwa [hs,hs]
    · rwa [hs,hs]
    · rwa [hs,hs]
  have next {z : O} (h : ∀ t : O, t^2 ≠ cu z ∧ t^2 ≠ -cu z) :
      ∀ t : O, t^2 ≠ cu (s z) ∧ t^2 ≠ -cu (s z) := by
    intro t
    obtain ⟨b,rfl⟩ := s.surjective t
    rw [← hs,← map_pow,← map_neg]
    exact ⟨fun e => (h b).1 (s.injective e),fun e => (h b).2 (s.injective e)⟩
  let u : Oˣ := Units.mkOfMulEqOne (cu x) (cu (s x)*cu (s (s x))) (by rw [← mul_assoc,hu])
  let v : Oˣ := Units.mkOfMulEqOne (cu (s x)) (cu x*cu (s (s x))) (by rw [← mul_assoc,mul_comm (cu (s x)),hu])
  let w : Oˣ := Units.mkOfMulEqOne (cu (s (s x))) (cu x*cu (s x)) (by rw [mul_comm,hu])
  refine ⟨u,v,w,Units.ext hu,?_,?_⟩
  · intro a ha t
    have hh : (t.val)^2 ≠ a.val ∧ (t.val)^2 ≠ -a.val := by
      rcases ha with rfl|rfl|hh
      · exact hns _
      · exact next hns _
      · rw [Set.mem_singleton_iff] at hh
        subst a
        exact next (next hns) _
    exact ⟨fun he => hh.1 (congrArg Units.val he),fun he => hh.2 (congrArg Units.val he)⟩
  · intro a ha
    have hx := cubic_root _ _ _ h g f
    have hy : cubic (s x) := cubic_map s.toRingHom hx
    rcases ha with rfl|rfl|hh
    · exact ⟨x,hx,rfl⟩
    · exact ⟨_,hy,rfl⟩
    · rw [Set.mem_singleton_iff] at hh
      subst a
      exact ⟨_,cubic_map s.toRingHom hy,rfl⟩
end NSQ

section Value
variable {O : Type} [CommRing O] [IsDomain O] [CharZero O]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cw_ne (x : O) (hx : cubic x) : cw x ≠ 0 := by
  have h : (-1391300174230842446*x^2 + 79351951805872457068*x + 10030230897245412525299) * cw x = 50815885264468125335609 := by
    unfold cw
    unfold cubic at hx
    linear_combination (148093108651247148819703676838324*x - 17487647801546096372010431597094028) * hx
  intro he
  rw [he,mul_zero] at h
  norm_num at h

open IsCMField
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma sqrt_skew [Fact (Nat.Prime 31567)] [IsCyclotomicExtension {31567} ℚ L]
    (B C : L) (hc : complexConj L C = C) (h : 9*31567*B = C^2) :
    ∃ y : L, y^2 = -B ∧ complexConj L y = -y := by
  obtain ⟨d,hd⟩ := sqrtD L
  have hd0 : d ≠ 0 := by intro e; rw [e] at hd; norm_num at hd
  refine ⟨C / (3*d),?_,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hd0)),mul_pow,
      hd,← h]
    ring
  · rw [map_div₀,map_mul,map_ofNat,sqrtD_conj L hd,hc,mul_neg,div_neg]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma rep_cu [Fact (Nat.Prime 31567)] [IsCyclotomicExtension {31567} ℚ L]
    (x : 𝓞 (maximalRealSubfield L)) (hx : cubic x) (hu : IsUnit (cu x)) :
    Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (cu x) := by
  let B := cu x * cw x^2 - cb x^2
  have hs : 9*31567*(((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) B : 𝓞 L) : L) = (((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (ccoe x) : 𝓞 L) : L)^2 := by
    have he := congrArg ((algebraMap (𝓞 L) L).comp (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L))) (identity_norm _ hx)
    change (algebraMap (𝓞 L) L).comp (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (9*31567*B) = _ at he
    rw [map_mul,map_mul,map_ofNat,map_ofNat,map_pow] at he
    exact he
  obtain ⟨y,hy,hj⟩ := sqrt_skew _ _ (complexConj_apply_eq_self L (ccoe x).val) hs
  let t : 𝓞 L := ⟨y, IsIntegral.of_pow (by decide : 0 < 2) (hy.symm ▸ ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) B).property.neg)⟩
  have ht : t^2 = - (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) B := RingOfIntegers.ext hy
  have htj : (ringOfIntegersComplexConj L) t = -t := RingOfIntegers.ext hj
  let v := (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (cb x) + t
  have hjb : (ringOfIntegersComplexConj L) ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (cb x)) = (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (cb x) := AlgEquiv.commutes _ _
  have eq : v * (ringOfIntegersComplexConj L) v = (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (cu x) * ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (cw x)) ^ 2 := by
    unfold v
    rw [map_add,hjb,htj,← sub_eq_add_neg,← sq_sub_sq, ht]
    unfold B
    rw [map_sub,map_mul,map_pow,map_pow]
    ring
  have he : Algebra.intNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) v = cu x * cw x^2 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield L)) (𝓞 L)
    rw [cm_norm,map_mul,map_pow]
    exact eq
  have cop : IsCoprime (v + (ringOfIntegersComplexConj L) v) ((algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (cw x)) := by
    have h : v + (ringOfIntegersComplexConj L) v = (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)) (2*cb x) := by
      unfold v
      rw [map_add,hjb,htj,map_mul,map_ofNat]
      ring
    rw [h]
    exact (identity_coprime _ hx).map (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L))
  have hw := cw_ne x hx
  obtain ⟨J,hJ⟩ := squareIdeal v ((ringOfIntegersComplexConj L) v) _ _ (hu.map (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L)))
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr hw) eq cop
  exact ⟨v,cw x,J,hw,he,hJ⟩
end Value

section Represent
open IsCMField
variable (L : Type) [Field L] [NumberField L] [IsCMField L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma cm_norm_sq (w : (𝓞 (maximalRealSubfield L))) :
    Algebra.intNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) w) = w ^ 2 :=
  square_norm (ringOfIntegersComplexConj L).toRingEquiv (cm_norm L) (fun x =>
    (ringOfIntegersComplexConj L).commutes x) w

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma rep_square (t : (𝓞 (maximalRealSubfield L))) (ht : IsUnit t) : Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (t^2) := by
  refine ⟨algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) t,1,1,one_ne_zero,?_,?_⟩
  · rw [cm_norm_sq,one_pow,mul_one]
  · change (1 : Ideal (𝓞 L)) ^ 2 = _
    rw [one_pow,Ideal.one_eq_top,Ideal.span_singleton_eq_top.mpr (ht.map _)]

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Algebra F (maximalRealSubfield L)]
    [Fact (Nat.Prime 31567)] [IsCyclotomicExtension {31567} ℚ L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma represent_all (hf : Module.finrank ℚ F = 3)
    (x : 𝓞 F) (s : 𝓞 F ≃+* 𝓞 F) (h3 : ∀ a, s (s (s a)) = a)
    (hfix : ∀ a, s a = a → ∃ n : ℤ, a = n)
    (h : x + s x + s (s x) = -1)
    (g : x*s x+s x*s (s x)+s (s x)*x = -10522)
    (f : x*s x*s (s x) = 418555) (b : (𝓞 F)ˣ) :
    Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) b.val) ∨ Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (-(algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) b.val)) := by
  let m := algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L))
  obtain ⟨u,v,w,e,hn,hd⟩ := unit_data x s h3 hfix h g f
  obtain ⟨a,ha,t,ht⟩ := unit_cover F hf u v w e hn b
  have rep : Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (m a.val) := by
    rcases ha with ha|ha
    · rw [ha,Units.val_one,map_one]
      simpa using rep_square L 1 isUnit_one
    obtain ⟨y,hy,hya⟩ := hd a ha
    have hu := a.isUnit.map m
    rw [hya,cu_map] at hu ⊢
    exact rep_cu _ (cubic_map m hy) hu
  have hh : Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (m (t^2*a).val) := by
    rw [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow]
    exact rep_mul (rep_square L _ (t.isUnit.map m)) rep
  rcases ht with ht|ht
  · exact .inl (ht.symm ▸ hh)
  · rw [← ht,Units.val_neg,map_neg] at hh
    exact .inr hh
end Represent

section Signs
open IsCMField RingOfIntegers
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma Plus.add {x y : ℂ} (hx : Plus x) (hy : Plus y) : Plus (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_,add_pos ha hb,(Complex.ofReal_add _ _).symm⟩

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

def eva (φ : L →+* ℂ) : (𝓞 (maximalRealSubfield L)) →+* ℂ :=
  (φ.comp (algebraMap (𝓞 L) L)).comp (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma eva_test (φ : L →+* ℂ) : Test (𝓞 L) (eva φ) := by
  intro a ha
  have h0 : φ (a:L) ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (Subtype.coe_ne_coe.mpr ha)
  refine ⟨‖φ (a:L)‖^2,by positivity,?_⟩
  unfold eva
  rw [RingHom.comp_apply,cm_norm,mul_comm]
  change φ (complexConj L (a : L) * (a : L)) = _
  rw [map_mul,complexEmbedding_complexConj,Complex.conj_mul',Complex.ofReal_pow]

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  [Algebra F L] [Algebra F (maximalRealSubfield L)] [IsScalarTower F (maximalRealSubfield L) L]
  [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma permute_plus (g : Gal(F/ℚ)) (b : 𝓞 F)
    (hp : ∀ φ : L →+* ℂ, Plus (eva φ (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) b))) (φ : L →+* ℂ) :
    Plus (eva φ (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) (mapRingEquiv g.toRingEquiv b))) := by
  obtain ⟨t,ht⟩ := AlgEquiv.restrictNormalHom_surjective L g
  specialize hp (φ.comp t.toRingHom)
  change Plus (φ (t (algebraMap (maximalRealSubfield L) L
    (algebraMap F (maximalRealSubfield L) (b:F))))) at hp
  change Plus (φ (algebraMap (maximalRealSubfield L) L
    (algebraMap F (maximalRealSubfield L) (g (b:F)))))
  rw [← IsScalarTower.algebraMap_apply] at hp ⊢
  have h : t.restrictNormal F = g := ht
  rwa [← AlgEquiv.restrictNormal_commutes,h] at hp

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma mixed_signs (x : 𝓞 F) (s : 𝓞 F ≃+* 𝓞 F) (hs : ∃ g : Gal(F/ℚ), s = mapRingEquiv g.toRingEquiv)
    (h : x + s x + s (s x) = -1)
    (g : x*s x+s x*s (s x)+s (s x)*x = -10522) (f : x*s x*s (s x) = 418555)
    (c : (𝓞 (maximalRealSubfield L))) (hc : ca (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) x) = 3*c) :
    (∃ φ : (𝓞 (maximalRealSubfield L)) →+* ℂ, Test (𝓞 L) φ ∧ ¬ Plus (φ (-c))) ∧
    (∃ φ : (𝓞 (maximalRealSubfield L)) →+* ℂ, Test (𝓞 L) φ ∧ ¬ Plus (φ c)) := by
  let e : L →+* ℂ := Classical.choice inferInstance
  let ψ := (eva e).comp (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)))
  have hh (b : 𝓞 F) (hb : ∀ φ : L →+* ℂ, Plus (eva φ (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) b))) :
      Plus (ψ b) ∧ Plus (ψ (s b)) ∧ Plus (ψ (s (s b))) := by
    obtain ⟨a,rfl⟩ := hs
    exact ⟨hb e,permute_plus a b hb e,permute_plus a _ (permute_plus a b hb) e⟩
  have h3 (φ : (𝓞 (maximalRealSubfield L)) →+* ℂ) : Plus (φ 3) := by rw [map_ofNat]; exact ⟨3,by norm_num,by norm_num⟩
  have caS (a) : s (ca a) = ca (s a) := ca_map s.toRingHom _
  constructor
  · by_contra! ht
    have ht' : ∀ φ : L →+* ℂ, Plus (eva φ (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) (-ca x))) := by
      intro φ
      rw [map_neg,ca_map,hc,← mul_neg,map_mul]
      exact (h3 _).mul (ht _ (eva_test φ))
    obtain ⟨h1,h2,h3'⟩ := hh _ ht'
    have ht'' := (h1.mul h2).mul h3'
    rw [← map_mul,← map_mul] at ht''
    simp only [map_neg,caS,neg_mul,mul_neg,neg_neg,ca_prod _ _ _ h g f,map_ofNat] at ht''
    exact (show Plus (16875:ℂ) from ⟨16875,by norm_num,by norm_num⟩).not_neg ht''
  · by_contra! ht
    have ht' : ∀ φ : L →+* ℂ, Plus (eva φ (algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L)) (ca x))) := by
      intro φ
      rw [ca_map,hc,map_mul]
      exact (h3 _).mul (ht _ (eva_test φ))
    obtain ⟨h1,h2,h3'⟩ := hh _ ht'
    have ht'' := (h1.add h2).add h3'
    rw [← map_add,← map_add,caS,caS,ca_sum _ _ _ h g f,map_neg,map_ofNat] at ht''
    exact (show Plus (10227:ℂ) from ⟨10227,by norm_num,by norm_num⟩).not_neg ht''
end Signs

section Data
open RingOfIntegers
variable (L F : Type) [Field L] [Field F] [NumberField L] [NumberField F]
  [IsCMField L] [IsGalois ℚ F] [Algebra F L] [IsGalois F L]
  [Algebra F (maximalRealSubfield L)] [IsScalarTower F (maximalRealSubfield L) L]
  [Fact (Nat.Prime 31567)] [IsCyclotomicExtension {31567} ℚ L]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma periods_data (hl : Module.finrank ℚ L = 31566) (hf : Module.finrank ℚ F = 3)
    (he : Module.finrank F L = 10522) :
    ∃ (x : 𝓞 F) (s : 𝓞 F ≃+* 𝓞 F),
    (∃ g : Gal(F/ℚ), s = mapRingEquiv g.toRingEquiv) ∧ (∀ a, s (s (s a)) = a) ∧
    (∀ a, s a = a → ∃ n : ℤ, a = n) ∧ x + s x + s (s x) = -1 ∧
    x*s x + s x*s (s x) + s (s x)*x = -10522 ∧ x*s x*s (s x) = 418555 := by
  have hz := IsCyclotomicExtension.zeta_spec 31567 ℚ L
  let x : 𝓞 F := ⟨Algebra.trace F L (IsCyclotomicExtension.zeta 31567 ℚ L),
    by apply Algebra.isIntegral_trace; exact hz.isIntegral (by decide)⟩
  obtain ⟨ht,hs⟩ := tr_period F hz hl he
  obtain ⟨s,sg,h3,hfix,h1,h2⟩ := period_triple hf x ht hs
  exact ⟨x,s,sg,h3,hfix,h1,h2,period_product x s h3 hfix h1 h2
    (fun _ ha => period_dvd hz he x rfl ha)⟩
end Data

section Obstruct
open IsCMField RingOfIntegers
variable (L F : Type) [Field L] [Field F] [NumberField L] [NumberField F]
  [IsCMField L] [IsGalois ℚ F] [Algebra F L] [IsAbelianGalois F L]
  [Algebra F (maximalRealSubfield L)] [IsScalarTower F (maximalRealSubfield L) L]
  [IsGalois F (maximalRealSubfield L)] [IsGalois ℚ L] [IsTotallyReal F]
  [Fact (Nat.Prime 31567)] [IsCyclotomicExtension {31567} ℚ L]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma obstruct_field (hl : Module.finrank ℚ L = 31566) (hf : Module.finrank ℚ F = 3)
    (he : Module.finrank F L = 10522) (hq : Module.finrank F (maximalRealSubfield L) = 5261)
    (hd : (discr L).natAbs = 31567 ^ 31565) :
    ¬ ∃ e : (ClassGroup (𝓞 L) ⧸ (extendedHom (𝓞 (maximalRealSubfield L)) (𝓞 L)).range) ≃
        {x : ClassGroup (𝓞 L) // classGroupRelNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) x = 1},
      ∀ a b, (e (a*b)).1 = (e a).1 * (e b).1 := by
  obtain ⟨x,σ,hσ,h3,hfix,h,g,f⟩ := periods_data L F hl hf he
  let m := algebraMap (𝓞 F) (𝓞 (maximalRealSubfield L))
  obtain ⟨c,J,hc,hJ⟩ := square_ca (m x) (m (σ x)) (m (σ (σ x)))
    (by simpa only [map_add,map_neg,map_one] using congrArg m h)
    (by simpa only [map_add,map_mul,map_neg,map_ofNat] using congrArg m g)
    (by simpa only [map_mul,map_ofNat] using congrArg m f)
  obtain ⟨hpos,hneg⟩ := mixed_signs (L:=L) x σ hσ h g f c hc
  let r : Gal((maximalRealSubfield L)/F) → (𝓞 (maximalRealSubfield L)) ≃+* (𝓞 (maximalRealSubfield L)) := fun a => mapRingEquiv a.toRingEquiv
  have hr (a : Gal((maximalRealSubfield L)/F)) (b : 𝓞 F) : r a (m b) = m b :=
    RingOfIntegers.ext (a.commutes b.val)
  have hcfix (a : Gal((maximalRealSubfield L)/F)) : r a c = c := by
    apply mul_left_cancel₀ (show (3:(𝓞 (maximalRealSubfield L))) ≠ 0 by norm_num)
    have e := congrArg (r a) hc
    have hca : r a (ca (m x)) = ca (m x) := (ca_map (r a).toRingHom _).trans (congrArg ca (hr a x))
    rw [map_mul,map_ofNat,hca] at e
    exact e.symm.trans hc
  obtain ⟨s,hs,hs1,hm,hcom⟩ := field_lift L F hq
  let j := (ringOfIntegersComplexConj L).toRingEquiv
  have hn : ∀ a, algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) (Algebra.intNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) a) = a * j a := cm_norm L
  have ht : ∀ φ : (𝓞 (maximalRealSubfield L)) →+* ℂ, Test (𝓞 L) φ → ∀ a, Test (𝓞 L) (φ.comp (r a).toRingHom) := by
    intro φ hφ a b hb
    change Plus (φ (r a (Algebra.intNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) b)))
    rw [← norm_equiv j hn s r hs hcom]
    exact hφ _ ((map_ne_zero_iff _ (s a).injective).mpr hb)
  have hΓ : Nat.card Gal((maximalRealSubfield L)/F) = 5261 := by rw [IsGalois.card_aut_eq_finrank,hq]
  have hp (a : (𝓞 (maximalRealSubfield L))) : m (Algebra.intNorm (𝓞 F) (𝓞 (maximalRealSubfield L)) a) = ∏ b, r b a := int_prod F (maximalRealSubfield L) a
  have hrep (u : (𝓞 (maximalRealSubfield L))ˣ) : Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (∏ a, r a u.val) ∨ Rep (𝓞 (maximalRealSubfield L)) (𝓞 L) (-(∏ a, r a u.val)) := by
    rw [← hp]
    exact represent_all L hf x σ h3 hfix h g f (Units.map (Algebra.intNorm (𝓞 F) (𝓞 (maximalRealSubfield L))) u)
  obtain ⟨hrp,hmiss⟩ := unit_conditions r ht hΓ (cm_norm_sq L) hrep c hcfix hpos hneg
  obtain ⟨z,hz⟩ := cm_prime L (p:=31567) (by decide)
  have jj (a : (𝓞 L)) : j (j a) = a := RingOfIntegers.ext (complexConj_apply_apply L a.val)
  have fx (a : (𝓞 L)) (e : j a = a) : ∃ b : (𝓞 (maximalRealSubfield L)), algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) b = a :=
    (ringOfIntegersComplexConj_eq_self_iff L a).mp e
  have hj (a : (𝓞 (maximalRealSubfield L))) : j (algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a) = algebraMap (𝓞 (maximalRealSubfield L)) (𝓞 L) a :=
    (ringOfIntegersComplexConj L).commutes a
  exact finish (𝓞 F) hΓ (cm_two L) j jj fx z hz hn hj s r hs hs1 hm hcom hp
    (class_small F (discr_small F L hd he) hf)
    (fun u a b ha hb e => by rw [hp]; exact hrp u a b ha hb e) J c hJ hcfix hmiss
end Obstruct

section Cyclotomic
open Module
variable (L : Type) [Field L] [NumberField L] [hp : Fact (Nat.Prime 31567)]
  [IsCyclotomicExtension {31567} ℚ L]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
lemma obstruction_L :
    ¬ ∃ e : (ClassGroup (𝓞 L) ⧸ (extendedHom (𝓞 (maximalRealSubfield L)) (𝓞 L)).range) ≃
        {x : ClassGroup (𝓞 L) // classGroupRelNorm (𝓞 (maximalRealSubfield L)) (𝓞 L) x = 1},
      ∀ a b, (e (a*b)).1 = (e a).1 * (e b).1 := by
  haveI : IsCMField L :=
    IsCyclotomicExtension.Rat.isCMField L (S := {31567}) ⟨31567,by simp,by decide⟩
  haveI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {31567} ℚ L
  have hl : finrank ℚ L = 31566 := by
    rw [IsCyclotomicExtension.Rat.finrank 31567 L, Nat.totient_prime hp.out]
  have hd : (discr L).natAbs = 31567 ^ 31565 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 31567 L,Int.natAbs_mul,Int.natAbs_pow,
      Int.natAbs_pow,show (-1:ℤ).natAbs = 1 from rfl,one_pow,one_mul]
    rfl
  haveI : IsAbelianGalois ℚ (maximalRealSubfield L) := IsAbelianGalois.tower_bot ℚ (maximalRealSubfield L) L
  have hr : finrank ℚ (maximalRealSubfield L) = 15783 := by
    have h := finrank_mul_finrank ℚ (maximalRealSubfield L) L
    rw [Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield L) L,hl] at h
    omega
  have hcard : Nat.card Gal((maximalRealSubfield L)/ℚ) = 15783 := by rw [IsGalois.card_aut_eq_finrank,hr]
  haveI : Fact (Nat.Prime 5261) := ⟨by norm_num⟩
  obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime (G:=Gal((maximalRealSubfield L)/ℚ)) 5261 (n:=1)
    (by rw [hcard]; decide)
  let F := IntermediateField.fixedField H
  have hq : finrank F (maximalRealSubfield L) = 5261 :=
    (IntermediateField.finrank_fixedField_eq_card H).trans (by simpa using hH)
  have hf : finrank ℚ F = 3 := by
    have h := finrank_mul_finrank ℚ F (maximalRealSubfield L)
    rw [hq,hr] at h
    omega
  let alg : Algebra F L := ((algebraMap (maximalRealSubfield L) L).comp (algebraMap F (maximalRealSubfield L))).toAlgebra
  have hT : IsScalarTower F (maximalRealSubfield L) L := IsScalarTower.of_algebraMap_eq' rfl
  have hT' : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hbt : IsAbelianGalois ℚ F := IsAbelianGalois.tower_bot ℚ F (maximalRealSubfield L)
  have htp : IsAbelianGalois F L := @IsAbelianGalois.tower_top ℚ F L _ _ _ _ _ _ hT' _
  have he : finrank F L = 10522 := by
    rw [← finrank_mul_finrank F (maximalRealSubfield L) L,hq,Algebra.IsQuadraticExtension.finrank_eq_two]
  exact @obstruct_field L F _ _ _ _ _ hbt.toIsGalois alg htp _ hT _ _ _ _ _ hl hf he hq hd
end Cyclotomic

end
end Reduction31567

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458116.main) := by
  intro h
  let _ : Fact (Nat.Prime 31567) := ⟨by norm_num⟩
  exact @Reduction31567.obstruction_L (CyclotomicField 31567 ℚ) _ _ _
    (CyclotomicField.isCyclotomicExtension 31567 ℚ) (h 31567)
