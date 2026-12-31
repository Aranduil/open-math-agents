import OMAReductions.R_arxiv_2505_21222_R2
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.QuotientGroup.Finite

-- Reduction arxiv-2505.21222.R2.H1.R1 of step arxiv-2505.21222.R2.H1
-- Credit: @PythonProgrammer77

/-!
Prescribe one conjugator per Sylow and require the resulting single intersection
to be contained in each prescribed intersection up to conjugacy inside that Sylow.
Induction on a minimal normal subgroup reduces this stronger statement to translated
point stabilizers for coprime actions on a single elementary abelian chief factor.

The two steps ask only about point stabilizers of p-groups on a vector space,
written multiplicatively. For the low-dimensional argument and the relation to
Huang, Lisi, Rizzoli and Sabatini, Proposition 2.3 (arXiv:2609.28403), see
https://github.com/PythonProgrammer77/sylow-intersections .
-/

namespace OMA.R_arxiv_2505_21222_R2_H1_R1

open OMA.S_arxiv_2505_21222

/-- The translated stabilizer problem in dimensions at most three. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (r : ℕ), r.Prime →
    ∀ V : Subgroup G, V.Normal → V ≠ ⊥ →
      (∀ W : Subgroup G, W.Normal → W ≠ ⊥ → W ≤ V → V ≤ W) →
      (∀ u ∈ V, ∀ v ∈ V, Commute u v) → (∀ u ∈ V, u ^ r = 1) →
      Nat.card V ≤ r ^ 3 →
      ∀ (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ R : Fin n → Subgroup G, (∀ i, IsPGroup (p i) (R i)) →
      ∀ t w : Fin n → V, ∃ v : V, ∀ i, p i ≠ r → ∃ c ∈ R i, ∀ u ∈ R i,
        Commute u ((t i : G) * v) → Commute (c * u * c⁻¹) (w i : G)

/-- The translated stabilizer problem in higher dimensions. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (r : ℕ), r.Prime →
    ∀ V : Subgroup G, V.Normal → V ≠ ⊥ →
      (∀ W : Subgroup G, W.Normal → W ≠ ⊥ → W ≤ V → V ≤ W) →
      (∀ u ∈ V, ∀ v ∈ V, Commute u v) → (∀ u ∈ V, u ^ r = 1) →
      r ^ 3 < Nat.card V →
      ∀ (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ R : Fin n → Subgroup G, (∀ i, IsPGroup (p i) (R i)) →
      ∀ t w : Fin n → V, ∃ v : V, ∀ i, p i ≠ r → ∃ c ∈ R i, ∀ u ∈ R i,
        Commute u ((t i : G) * v) → Commute (c * u * c⁻¹) (w i : G)

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma in_intersection (P : Subgroup G) (x u : G) :
    u ∈ conjugateIntersection P x ↔ u ∈ P ∧ x * u * x⁻¹ ∈ P := by
  simp only [conjugateIntersection, Subgroup.mem_inf, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply, inv_inv]

lemma conjugate_into {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (V R : Subgroup G) [V.Normal] (hR : IsPGroup p R) (h : R ≤ P.toSubgroup ⊔ V) :
    ∃ t ∈ V, ∀ u ∈ R, t * u * t⁻¹ ∈ P.toSubgroup := by
  let K := P.toSubgroup ⊔ V
  have hl : P.toSubgroup ≤ K := le_sup_left
  obtain ⟨Q, hQ⟩ := (hR.of_equiv (Subgroup.subgroupOfEquivOfLe h).symm).exists_le_sylow
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Q (P.subtype hl)
  obtain ⟨a, ha, t, ht, hat⟩ := Subgroup.mem_sup_of_normal_right.mp k.property
  refine ⟨t, ht, fun u hu => ?_⟩
  let z : K := ⟨u, h hu⟩
  have hz : z ∈ Q.toSubgroup := hQ hu
  have hh : k * z * k⁻¹ ∈ (P.subtype hl).toSubgroup := by
    rw [← hk]
    exact ⟨z, hz, rfl⟩
  change (k : G) * u * (k : G)⁻¹ ∈ P.toSubgroup at hh
  rw [← hat] at hh
  have hh' := P.toSubgroup.mul_mem (P.toSubgroup.mul_mem (P.toSubgroup.inv_mem ha) hh) ha
  convert hh' using 1
  group

lemma elementary_factor [Group.IsSolvable G] [Nontrivial G] :
    ∃ (r : ℕ) (V : Subgroup G), r.Prime ∧ V.Normal ∧ V ≠ ⊥ ∧
      (∀ W : Subgroup G, W.Normal → W ≠ ⊥ → W ≤ V → V ≤ W) ∧
      (∀ u ∈ V, ∀ v ∈ V, Commute u v) ∧ (∀ u ∈ V, u ^ r = 1) := by
  let S := {V : Subgroup G | V.Normal ∧ V ≠ ⊥}
  obtain ⟨V, ⟨hV, hne⟩, hmin⟩ := Set.Finite.exists_minimalFor id S
    (Set.toFinite S) ⟨⊤, inferInstance, top_ne_bot⟩
  have hminimal (W : Subgroup G) (hW : W.Normal) (hn : W ≠ ⊥) (hle : W ≤ V) : V ≤ W :=
    hmin ⟨hW, hn⟩ hle
  have hc : ⁅V, V⁆ = ⊥ := by
    by_contra h
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hne
    exact hlt.not_ge (hminimal _ inferInstance h hlt.le)
  have hcomm : ∀ u ∈ V, ∀ v ∈ V, Commute u v := by
    intro u hu v hv
    exact Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc hv) u hu
  let := Fintype.ofFinite V
  have hcard := (V.one_lt_card_iff_ne_bot.mpr hne).ne'
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hcard
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card r hd
  let W : Subgroup G := {
    carrier := {u | u ∈ V ∧ u ^ r = 1}
    one_mem' := ⟨V.one_mem, one_pow _⟩
    mul_mem' := by
      rintro u v ⟨hu, eu⟩ ⟨hv, ev⟩
      exact ⟨V.mul_mem hu hv, by rw [(hcomm u hu v hv).mul_pow, eu, ev, one_mul]⟩
    inv_mem' := by
      rintro u ⟨hu, eu⟩
      exact ⟨V.inv_mem hu, by rw [inv_pow, eu, inv_one]⟩ }
  have hw : W.Normal := by
    constructor
    rintro u ⟨hu, eu⟩ g
    refine ⟨hV.conj_mem u hu g, ?_⟩
    change (MulAut.conj g u) ^ r = 1
    rw [← map_pow, eu, map_one]
  have hz' : z ^ r = 1 := hz ▸ pow_orderOf_eq_one z
  have hwne : W ≠ ⊥ := by
    intro he
    have h : (z : G) ∈ W := ⟨z.property, congrArg Subtype.val hz'⟩
    rw [he, Subgroup.mem_bot] at h
    have ez : z = 1 := Subtype.ext h
    rw [ez, orderOf_one] at hz
    exact hr.ne_one hz.symm
  exact ⟨r, V, hr, hV, hne, hminimal, hcomm,
    fun _ hu => (show _ ∈ W from hminimal _ hw hwne (fun _ h => h.1) hu).2⟩

omit [Finite G] in
lemma same_conjugate (a b z : G) :
    Commute z (a⁻¹ * b) ↔ a * z * a⁻¹ = b * z * b⁻¹ := by
  constructor
  · intro h
    calc
      _ = a * (z * (a⁻¹ * b)) * b⁻¹ := by group
      _ = _ := by rw [h.eq]; group
  · intro h
    change z * (a⁻¹ * b) = (a⁻¹ * b) * z
    calc
      _ = a⁻¹ * (a * z * a⁻¹) * b := by group
      _ = _ := by rw [h]; group

omit [Finite G] in
lemma injective_on_sylow {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (V : Subgroup G) [V.Normal] (he : ∀ v ∈ V, v ^ r = 1)
    (P : Sylow p G) {a b : G} (ha : a ∈ P.toSubgroup) (hb : b ∈ P.toSubgroup)
    (h : QuotientGroup.mk' V a = QuotientGroup.mk' V b) : a = b := by
  have hm : a / b ∈ V := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨k, hk⟩ := P.isPGroup' ⟨a / b, P.toSubgroup.div_mem ha hb⟩
  have hz : (a / b) ^ (p ^ k) = 1 := congrArg Subtype.val hk
  apply div_eq_one.mp
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (((Nat.coprime_primes hp hr).mpr hne).pow_left k)
    (orderOf_dvd_iff_pow_eq_one.mpr hz) (orderOf_dvd_iff_pow_eq_one.mpr (he _ hm))

/-- The inverse image inside P of a quotient intersection need not be the
intersection upstairs. The missing condition is a translated stabilizer. -/
lemma shift {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (V : Subgroup G) [V.Normal] (he : ∀ v ∈ V, v ^ r = 1)
    (P : Sylow p G) (x : G) :
    let f := QuotientGroup.mk' V
    let D := conjugateIntersection (P.toSubgroup.map f) (f x)
    ∃ t : V, ∀ v : V, ∀ z : G, z ∈ conjugateIntersection P.toSubgroup (x * v) ↔
      z ∈ P.toSubgroup ⊓ D.comap f ∧ Commute z ((t : G) * v) := by
  intro f D
  have : Fact p.Prime := ⟨hp⟩
  let R := P.toSubgroup ⊓ D.comap f
  have hR : IsPGroup p R := P.isPGroup'.to_le inf_le_left
  have hm : R.map (MulAut.conj x).toMonoidHom ≤ P.toSubgroup ⊔ V := by
    rintro _ ⟨z, hz, rfl⟩
    change x * z * x⁻¹ ∈ _
    have hfx := ((in_intersection _ _ _).mp (show f z ∈ D from hz.2)).2
    have hmem : x * z * x⁻¹ ∈ (P.toSubgroup.map f).comap f := by
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using hfx
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hmem
    exact hmem
  obtain ⟨t, ht, hinto⟩ := conjugate_into P V _ (hR.map _) hm
  have hh : x⁻¹ * t⁻¹ * x ∈ V := by
    simpa only [inv_inv] using (inferInstance : V.Normal).conj_mem _ (V.inv_mem ht) x⁻¹
  refine ⟨⟨_, hh⟩, fun v z => ?_⟩
  change z ∈ conjugateIntersection P.toSubgroup (x * v) ↔ z ∈ R ∧
    Commute z (x⁻¹ * t⁻¹ * x * (v : G))
  rw [show x⁻¹ * t⁻¹ * x * (v : G) = (t * x)⁻¹ * (x * v) by group, same_conjugate]
  have hv : f (v : G) = 1 := (QuotientGroup.eq_one_iff _).mpr v.property
  have ht' : f t = 1 := (QuotientGroup.eq_one_iff _).mpr ht
  have hbase (hz : z ∈ R) : t * x * z * (t * x)⁻¹ ∈ P.toSubgroup := by
    have h := hinto (x * z * x⁻¹) ⟨z, hz, rfl⟩
    simpa only [mul_inv_rev, mul_assoc] using h
  rw [in_intersection]
  constructor
  · rintro ⟨h1, h2⟩
    have hz : z ∈ R := by
      refine ⟨h1, (in_intersection _ _ _).mpr ⟨⟨z, h1, rfl⟩, ?_⟩⟩
      exact ⟨_, h2, by simp only [map_mul, map_inv, hv, mul_one]⟩
    refine ⟨hz, injective_on_sylow hp hr hne V he P (hbase hz) h2 ?_⟩
    change f _ = f _
    simp only [map_mul, map_inv, hv, ht', mul_one, one_mul]
  · rintro ⟨hz, h⟩
    exact ⟨hz.1, h ▸ hbase hz⟩

omit [Finite G] in
lemma same_prime {p : ℕ} (hp : p.Prime) (V : Subgroup G) [V.Normal]
    (he : ∀ v ∈ V, v ^ p = 1) (P : Sylow p G) (x : G) (v : V) (z : G) :
    let f := QuotientGroup.mk' V
    let D := conjugateIntersection (P.toSubgroup.map f) (f x)
    z ∈ conjugateIntersection P.toSubgroup (x * v) ↔ z ∈ P.toSubgroup ⊓ D.comap f := by
  intro f D
  have : Fact p.Prime := ⟨hp⟩
  have hV : IsPGroup p V := by
    intro u
    exact ⟨1, by rw [pow_one]; exact Subtype.ext (he _ u.property)⟩
  have hle : V ≤ P.toSubgroup := hV.le_sylow_of_normal P
  have hmap : (P.toSubgroup.map f).comap f = P.toSubgroup := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hle]
  have hv : f (v : G) = 1 := (QuotientGroup.eq_one_iff _).mpr v.property
  change _ ↔ z ∈ P.toSubgroup ∧ f z ∈ conjugateIntersection _ _
  have hmem (u : G) : f u ∈ P.toSubgroup.map f ↔ u ∈ P.toSubgroup :=
    SetLike.ext_iff.mp hmap u
  have hprod : f x * f z * (f x)⁻¹ = f (x * v * z * (x * v)⁻¹) := by
    simp only [map_mul, map_inv, hv, mul_one]
  rw [in_intersection, in_intersection, hprod, hmem, hmem, and_self_left]

omit [Finite G] in
lemma adjust {P : Subgroup G} {c u y : G}
    (hu : u ∈ P) (h : c * u * c⁻¹ ∈ conjugateIntersection P y) :
    u ∈ conjugateIntersection P (y * c) := by
  refine (in_intersection _ _ _).mpr ⟨hu, ?_⟩
  simpa only [mul_inv_rev, mul_assoc] using ((in_intersection _ _ _).mp h).2

/-- Lift the simultaneous prescription from the quotient through one chief factor. -/
lemma lift_prescription (small : H1) (large : H2) [Group.IsSolvable G]
    {r : ℕ} (hr : r.Prime) (V : Subgroup G) [V.Normal] (hne : V ≠ ⊥)
    (hmin : ∀ W : Subgroup G, W.Normal → W ≠ ⊥ → W ≤ V → V ≤ W)
    (hcomm : ∀ u ∈ V, ∀ v ∈ V, Commute u v) (he : ∀ u ∈ V, u ^ r = 1)
    {n : ℕ} {p : Fin n → ℕ} (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : (i : Fin n) → Sylow (p i) G) (x : G) (y : Fin n → G)
    (hxy : ∀ i, let f := QuotientGroup.mk' V
                let Q := (P i).toSubgroup.map f
                conjugateIntersection Q (f x) ≤ conjugateIntersection Q (f (y i))) :
    ∃ a : G, ∀ i, ∃ c ∈ (P i).toSubgroup,
      conjugateIntersection (P i).toSubgroup a ≤
      conjugateIntersection (P i).toSubgroup (y i * c) := by
  let f := QuotientGroup.mk' V
  let D := fun i g => conjugateIntersection ((P i).toSubgroup.map f) (f g)
  let R := fun i g => (P i).toSubgroup ⊓ (D i g).comap f
  have ht (i : Fin n) (g : G) : ∃ t : V, ∀ v : V, ∀ z : G,
      z ∈ conjugateIntersection (P i).toSubgroup (g * v) ↔
        z ∈ R i g ∧ (p i ≠ r → Commute z ((t : G) * v)) := by
    by_cases h : p i = r
    · refine ⟨1, fun v z => ?_⟩
      have he' : ∀ u ∈ V, u ^ p i = 1 := by rw [h]; exact he
      simpa only [h, ne_eq, not_true_eq_false, false_implies, and_true] using
        same_prime (hp i) V he' (P i) g v z
    · obtain ⟨t, h'⟩ := shift (hp i) hr h V he (P i) g
      refine ⟨t, fun v z => ?_⟩
      exact (h' v z).trans (and_congr_right fun _ => ⟨fun h₀ _ => h₀, fun h₀ => h₀ h⟩)
  choose t ht using ht
  have hlinear :=
    (le_or_gt (Nat.card V) (r ^ 3)).elim
      (small G r hr V inferInstance hne hmin hcomm he)
      (large G r hr V inferInstance hne hmin hcomm he)
  obtain ⟨v, hv⟩ := hlinear n p hinj hp (fun i => R i x)
    (fun i => (P i).isPGroup'.to_le inf_le_left) (fun i => t i x) (fun i => t i (y i))
  refine ⟨x * v, fun i => ?_⟩
  have hle : R i x ≤ R i (y i) := inf_le_inf_left _ (Subgroup.comap_mono (hxy i))
  have hc : ∃ c ∈ R i x, ∀ u ∈ R i x, (p i ≠ r → Commute u ((t i x : G) * v)) →
      (p i ≠ r → Commute (c * u * c⁻¹) (t i (y i) : G)) := by
    by_cases h : p i = r
    · exact ⟨1, (R i x).one_mem, fun _ _ _ h' => False.elim (h' h)⟩
    · obtain ⟨c, hc, hfix⟩ := hv i h
      exact ⟨c, hc, fun u hu hcomm _ => hfix u hu (hcomm h)⟩
  obtain ⟨c, hc, hfix⟩ := hc
  refine ⟨c, hc.1, fun u hu => ?_⟩
  obtain ⟨hz, hcomm'⟩ := (ht i x v u).mp hu
  apply adjust hz.1
  have h := ht i (y i) 1 (c * u * c⁻¹)
  simp only [Subgroup.coe_one, mul_one] at h
  exact h.mpr ⟨hle ((R i x).mul_mem ((R i x).mul_mem hc hz) ((R i x).inv_mem hc)),
    hfix u hz hcomm'⟩

/-- The strengthened statement has one arbitrary target per prime. -/
lemma prescribe (small : H1) (large : H2) [Group.IsSolvable G]
    {n : ℕ} {p : Fin n → ℕ} (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : (i : Fin n) → Sylow (p i) G) (y : Fin n → G) :
    ∃ x : G, ∀ i, ∃ a ∈ (P i).toSubgroup, conjugateIntersection (P i).toSubgroup x ≤
      conjugateIntersection (P i).toSubgroup (y i * a) := by
  induction hG : Nat.card G using Nat.strong_induction_on generalizing G with
  | h m ih =>
    cases subsingleton_or_nontrivial G with
    | inl ht =>
      exact ⟨1, fun i => ⟨1, (P i).toSubgroup.one_mem, by rw [Subsingleton.elim (y i * 1) 1]⟩⟩
    | inr ht =>
      obtain ⟨r, V, hr, hV, hne, hmin, hcomm, he⟩ := elementary_factor (G := G)
      have hlt : Nat.card (G ⧸ V) < m := by
        rw [← hG, ← V.card_mul_index, V.index_eq_card]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right
          (V.one_lt_card_iff_ne_bot.mpr hne) (Nat.card_pos (α := G ⧸ V))
      let f := QuotientGroup.mk' V
      let Q : (i : Fin n) → Sylow (p i) (G ⧸ V) := fun i => by
        have : Fact (p i).Prime := ⟨hp i⟩
        exact (P i).mapSurjective (QuotientGroup.mk'_surjective V)
      obtain ⟨xb, hxb⟩ := ih _ hlt Q (fun i => f (y i)) rfl
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective V xb
      have hpre (i : Fin n) : ∃ a ∈ (P i).toSubgroup,
          conjugateIntersection ((P i).toSubgroup.map f) (f x) ≤
          conjugateIntersection ((P i).toSubgroup.map f) (f (y i * a)) := by
        obtain ⟨b, hb, hle⟩ := hxb i
        obtain ⟨a, ha, ea⟩ := Subgroup.mem_map.mp (show b ∈ (P i).toSubgroup.map f from hb)
        refine ⟨a, ha, ?_⟩
        rw [show f x = xb from hx, map_mul, ea]
        exact hle
      choose a ha hpre using hpre
      obtain ⟨z, hz⟩ := lift_prescription small large hr V hne hmin hcomm he hinj hp P x
        (fun i => y i * a i) hpre
      refine ⟨z, fun i => ?_⟩
      obtain ⟨c, hc, hle⟩ := hz i
      exact ⟨a i * c, (P i).toSubgroup.mul_mem (ha i) hc, by rw [← mul_assoc]; exact hle⟩

lemma adjust_card (P : Subgroup G) (y : G) {a : G} (ha : a ∈ P) :
    Nat.card (conjugateIntersection P (y * a)) ≤ Nat.card (conjugateIntersection P y) := by
  let f := (MulAut.conj a).toMonoidHom
  have hle : (conjugateIntersection P (y * a)).map f ≤ conjugateIntersection P y := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hz, h⟩ := (in_intersection _ _ _).mp hu
    refine (in_intersection _ _ _).mpr ⟨P.mul_mem (P.mul_mem ha hz) (P.inv_mem ha), ?_⟩
    change y * (a * u * a⁻¹) * y⁻¹ ∈ P
    simpa only [mul_inv_rev, mul_assoc] using h
  have h := Subgroup.card_le_of_le hle
  rwa [Subgroup.card_map_of_injective (show Function.Injective f from (MulAut.conj a).injective)] at h

theorem main : H1 → H2 → OMA.R_arxiv_2505_21222_R2.H1 := by
  intro small large G _ _ hs n _ p hinj hp P
  have hmin (i : Fin n) : ∃ y : G, ∀ g : G,
      Nat.card (conjugateIntersection (P i).toSubgroup y) ≤
      Nat.card (conjugateIntersection (P i).toSubgroup g) := by
    obtain ⟨y, _, hy⟩ := Set.Finite.exists_minimalFor
      (fun g => Nat.card (conjugateIntersection (P i).toSubgroup g))
      Set.univ (Set.toFinite _) Set.univ_nonempty
    exact ⟨y, fun g => le_of_not_gt fun h => h.not_ge (hy (Set.mem_univ g) h.le)⟩
  choose y hy using hmin
  obtain ⟨x, hx⟩ := prescribe small large hinj hp P y
  refine ⟨x, fun i g h => ?_⟩
  obtain ⟨a, ha, hle⟩ := hx i
  have hcard := (Subgroup.card_le_of_le hle).trans ((adjust_card _ _ ha).trans (hy i g))
  have hlt : (conjugateIntersection (P i).toSubgroup g : Set G) ⊂
      (conjugateIntersection (P i).toSubgroup x : Set G) := h
  apply (Set.ncard_lt_ncard hlt).not_ge
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact hcard

end OMA.R_arxiv_2505_21222_R2_H1_R1
