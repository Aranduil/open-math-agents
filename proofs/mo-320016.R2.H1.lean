import OMAReductions.R_mo_320016_R2
import Mathlib

-- Credit: @Qwert-ly
-- Source: https://mathoverflow.net/questions/320016
-- Preserves upstream credit: @winsid96 (reduction)
-- Credit: @ijohanne
-- Credit: @winsid96
-- Dmytro Taranovsky, Directed diameter of certain permutation groups
-- Minimum degree reference from the reduction, Theorem 3.1 at
-- https://doi.org/10.1007/s00013-023-01905-7

namespace SparseAction

open MulAction Equiv Equiv.Perm
open scoped Classical Pointwise

private lemma cover {I X : Type} [Finite I] [Finite X] (T : Set X)
    (B : I → Set X) (h : ∀ x ∈ T, ∃ i, x ∈ B i) {d : ℕ}
    (hb : ∀ i, (B i).ncard ≤ d) : T.ncard ≤ Nat.card I * d := by
  let _ : Fintype I := Fintype.ofFinite I
  calc
    _ ≤ (⋃ i, B i).ncard := Set.ncard_le_ncard fun x hx => Set.mem_iUnion.mpr (h x hx)
    _ ≤ ∑ i, (B i).ncard := Set.ncard_iUnion_le_of_fintype B
    _ ≤ ∑ _i : I, d := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp [Nat.card_eq_fintype_card]

section Primitive

variable {G X : Type} [Group G] [MulAction G X] [Finite X]

private def moved (X : Type) [MulAction G X] (c : G) : Set X := {x | c • x ≠ x}

private def edge (G : Type) [Group G] [MulAction G X] (a b x : X) : Set X :=
  {y | ∃ g : G, g • a = x ∧ g • b = y}

private lemma edge_size [IsPretransitive G X] (a b x : X) :
    (edge G a b x).ncard ≤ (orbit (stabilizer G a) b).ncard := by
  obtain ⟨u, hu⟩ := exists_smul_eq G a x
  refine le_trans ?_ (Set.ncard_image_le (f := fun y : X => u • y)
    (s := orbit (stabilizer G a) b))
  refine Set.ncard_le_ncard ?_
  rintro _ ⟨g, ha, rfl⟩
  refine ⟨(u⁻¹ * g) • b, ⟨⟨u⁻¹ * g, mem_stabilizer_iff.mpr ?_⟩, rfl⟩, ?_⟩
  · rw [mul_smul, ha, ← hu, inv_smul_smul]
  · change u • ((u⁻¹ * g) • b) = g • b
    rw [← mul_smul, mul_inv_cancel_left]

-- Rudio applied to the reverse orbital. Every stabilizer orbit at a
-- meets the support of any element moving a.
private lemma hit [IsPreprimitive G X] (c : G) {a : X} (ha : c • a ≠ a) (z : X) :
    ∃ k : G, k • a = a ∧ k • z ∈ moved X c := by
  by_cases e : z = a
  · subst z
    exact ⟨1, one_smul _ _, by rw [one_smul]; exact ha⟩
  let A := edge G z a a
  obtain ⟨u, hu⟩ := exists_smul_eq G z a
  have hA : A ≠ Set.univ := by
    intro h
    have hm : a ∈ A := h.symm ▸ Set.mem_univ a
    obtain ⟨g, h₁, h₂⟩ := hm
    exact e (MulAction.injective g (h₁.trans h₂.symm))
  obtain ⟨g, h₁, h₂⟩ := IsPreprimitive.exists_mem_smul_and_notMem_smul
    (G := G) A.toFinite ⟨u • a, u, hu, rfl⟩ hA ha.symm
  rw [Set.mem_smul_set_iff_inv_smul_mem] at h₁ h₂
  obtain ⟨t, ht, ht'⟩ := h₁
  refine ⟨g * t, by rw [mul_smul, ht', smul_inv_smul], ?_⟩
  change c • ((g * t) • z) ≠ (g * t) • z
  rw [mul_smul, ht]
  intro he
  exact h₂ ⟨g⁻¹ * c * g * t, by simp only [mul_smul, ht, he, inv_smul_smul],
    by simp only [mul_smul, ht', smul_inv_smul]⟩

private def degreeBound (M : ℕ) := (1 + M * M) ^ M + 5

-- Grow directed balls. Each new layer is invariant under the point
-- stabilizer, so each strict enlargement uses another moved point.
private lemma large_orbit [IsPreprimitive G X] {M : ℕ} (hn : degreeBound M ≤ Nat.card X)
    (c : G) {a : X} (ha : c • a ≠ a) (hc : (moved X c).ncard ≤ M)
    {b : X} (hb : b ≠ a) : M * M < (orbit (stabilizer G a) b).ncard := by
  by_contra! hs
  let D := 1 + M * M
  let stable := fun T : Set X => ∀ k : G, k • a = a → ∀ x ∈ T, k • x ∈ T
  have grow : ∀ i : ℕ, i ≤ M → ∃ T : Set X, a ∈ T ∧ stable T ∧
      T.ncard ≤ D ^ i ∧ i < (T ∩ moved X c).ncard := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨{a}, rfl, fun k hk x hx => by
        rw [Set.mem_singleton_iff.mp hx]; exact hk, by simp,
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, rfl, ha⟩⟩
    | succ i ih =>
      intro hi
      obtain ⟨T, hT, hst, hsize, hcount⟩ := ih (Nat.le_of_succ_le hi)
      have ht : T ≠ Set.univ := by
        intro he
        rw [he, Set.ncard_univ] at hsize
        have hp := Nat.pow_le_pow_right (show 0 < D from Nat.le_add_right 1 _) (Nat.le_of_succ_le hi)
        have : D ^ M + 5 ≤ Nat.card X := hn
        exact (Nat.not_succ_le_self _) (le_trans (Nat.le_add_right _ 4)
          (show D ^ M + 1 + 4 ≤ D ^ M from this.trans (hsize.trans hp)))
      let U := {y | ∃ g : G, g • a ∈ T ∧ g • b = y}
      have hu : stable U := by
        rintro k hk _ ⟨g, hg, rfl⟩
        exact ⟨k * g, by rw [mul_smul]; exact hst k hk _ hg, mul_smul _ _ _⟩
      obtain ⟨g, hga, hgb⟩ := IsPreprimitive.exists_mem_smul_and_notMem_smul
        (G := G) T.toFinite ⟨a, hT⟩ ht hb.symm
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hga hgb
      obtain ⟨k, hk, hkc⟩ := hit c ha (g⁻¹ • b)
      have out : k • (g⁻¹ • b) ∉ T := by
        intro h
        have hin := hst k⁻¹ (inv_smul_eq_iff.mpr hk.symm) _ h
        rw [inv_smul_smul] at hin
        exact hgb hin
      refine ⟨T ∪ U, Or.inl hT, ?_, ?_, ?_⟩
      · intro l hl x hx
        exact Or.imp (hst l hl x) (hu l hl x) hx
      · have ucard : U.ncard ≤ T.ncard * (M * M) := by
          apply cover U (fun x : T => edge G a b x.val)
          · rintro y ⟨l, hl, hy⟩
            exact ⟨⟨_, hl⟩, l, rfl, hy⟩
          · exact fun x => (edge_size (G := G) a b x.val).trans hs
        apply (Set.ncard_union_le T U).trans
        rw [pow_succ, show D ^ i * D = D ^ i + D ^ i * (M * M) by
          unfold D; rw [Nat.mul_add, Nat.mul_one]]
        exact Nat.add_le_add hsize (ucard.trans (Nat.mul_le_mul_right _ hsize))
      · apply lt_of_le_of_lt (Nat.succ_le_of_lt hcount)
        refine Set.ncard_lt_ncard ?_
        refine ⟨fun _ h => ⟨Or.inl h.1, h.2⟩, fun sub => out (sub ?_).1⟩
        exact ⟨Or.inr (hu k hk _ ⟨g⁻¹, hga, rfl⟩), hkc⟩
  obtain ⟨T, _, _, _, h⟩ := grow M le_rfl
  exact h.not_ge ((Set.ncard_le_ncard Set.inter_subset_right).trans hc)

private lemma separate [Finite G] {S : Set X} {M : ℕ} (hs : S.ncard ≤ M)
    (big : ∀ x ∈ S, M * M < (orbit G x).ncard) :
    ∃ g : G, ∀ x ∈ S, g • x ∉ S := by
  by_contra! h
  let B := fun p : S × S => {g : G | g • p.1.val = p.2.val}
  have allB : ∀ g : G, ∃ p, g ∈ B p := by
    intro g
    obtain ⟨x, hx, hg⟩ := h g
    exact ⟨(⟨x, hx⟩, ⟨_, hg⟩), rfl⟩
  obtain ⟨q, _⟩ := allB 1
  obtain ⟨p, _, hp⟩ := Set.exists_max_image Set.univ (fun p => (B p).ncard)
    (Set.finite_univ) ⟨q, Set.mem_univ _⟩
  have hc : Nat.card G ≤ M * M * (B p).ncard := by
    have he := cover Set.univ B (fun g _ => allB g) (fun i => hp i (Set.mem_univ _))
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_coe_set_eq] at he
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hs))
  let O := orbit G p.1.val
  have hr : ∀ y : O, ∃ u : G, u • p.1.val = y.val := fun y => y.property
  choose u hu using hr
  let f := fun t : O × B p => t.2.val * (u t.1)⁻¹
  have hin : Function.Injective f := by
    rintro ⟨x, g⟩ ⟨y, k⟩ e
    change g.val * (u x)⁻¹ = k.val * (u y)⁻¹ at e
    have ex : x = y := by
      apply Subtype.ext
      apply MulAction.injective (g.val * (u x)⁻¹)
      calc
        _ = p.2.val := by
          change (g.val * (u x)⁻¹) • x.val = p.2.val
          rw [mul_smul, ← hu x, inv_smul_smul]
          exact g.property
        _ = _ := by
          change p.2.val = (g.val * (u x)⁻¹) • y.val
          rw [e, ← hu y, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
          exact k.property.symm
    subst y
    exact congrArg (Prod.mk x) (Subtype.ext (mul_right_cancel e))
  have le := Nat.card_le_card_of_injective f hin
  rw [Nat.card_prod] at le
  change O.ncard * (B p).ncard ≤ Nat.card G at le
  have pos : 0 < (B p).ncard := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.mul_zero] at hc
    exact (show 0 < Nat.card G from Nat.card_pos).not_ge hc
  exact (Nat.mul_lt_mul_of_pos_right (big p.1.val p.1.property) pos).not_ge (le.trans hc)

private lemma isolate [IsPreprimitive G X] [Finite G] {M : ℕ}
    (hn : degreeBound M ≤ Nat.card X) (c : G) {a : X} (ha : c • a ≠ a)
    (hc : (moved X c).ncard ≤ M) :
    ∃ d : G, d • a ≠ a ∧ ∀ x, x ≠ a → c • x ≠ x → d • x = x := by
  let S := moved X c \ {a}
  obtain ⟨g, hg⟩ := separate (G := stabilizer G a) (S := S)
    ((Set.ncard_le_ncard Set.sdiff_subset).trans hc)
    (fun _ hx => large_orbit hn c ha hc hx.2)
  have fix : g.val • a = a := mem_stabilizer_iff.mp g.property
  refine ⟨g.val⁻¹ * c * g.val, ?_, ?_⟩
  · simp only [mul_smul, inv_smul_eq_iff, fix, ne_eq, ha, not_false_eq_true]
  · intro x hx hcx
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
    by_contra h
    exact hg x ⟨hcx, hx⟩ ⟨h, fun e => hx (MulAction.injective g.val
      ((Set.mem_singleton_iff.mp e).trans fix.symm))⟩

end Primitive

section Jordan

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma single_crossing (K : Subgroup (Perm X)) (f g : Perm X)
    (hf : f ∈ K) (hg : g ∈ K) {x : X} (hx : f x ≠ x) (hy : g x ≠ x)
    (cross : ∀ y, y ≠ x → f y ≠ y → g y = y) :
    ∃ p ∈ K, IsThreeCycle p := by
  have hfx : g (f x) = f x := cross _ hx (fun e => hx (f.injective e))
  have hne : f x ≠ g x := fun e => hx (g.injective (hfx.trans e))
  let t := swap x (f x)
  have dis : Equiv.Perm.Disjoint (t * f) g := by
    intro y
    by_cases e : y = x
    · subst y
      exact Or.inl (swap_apply_right _ _)
    by_cases m : f y = y
    · left
      rw [mul_apply, m]
      exact swap_apply_of_ne_of_ne e (fun h => e (f.injective (m.trans h)))
    exact Or.inr (cross y e m)
  have ht : t * t = 1 := swap_mul_self _ _
  have eq : f * g * f⁻¹ * g⁻¹ = t * (g * t * g⁻¹) := by
    have e : t * (t * f * g) * f⁻¹ * g⁻¹ = t * (g * (t * f)) * f⁻¹ * g⁻¹ :=
      congrArg (fun p => t * p * f⁻¹ * g⁻¹) dis.commute.eq
    simpa only [← mul_assoc, ht, one_mul, mul_inv_cancel_right] using e
  refine ⟨_, K.mul_mem (K.mul_mem (K.mul_mem hf hg) (K.inv_mem hf)) (K.inv_mem hg), ?_⟩
  rw [eq, show g * t * g⁻¹ = swap (g x) (f x) by
    unfold t; rw [mul_swap_eq_swap_mul, mul_inv_cancel_right, hfx]]
  unfold t
  rw [swap_comm x (f x), swap_comm (g x) (f x)]
  exact isThreeCycle_swap_mul_swap_same hx hne hy.symm

private lemma jordan_bound (K : Subgroup (Perm X)) [IsPreprimitive K X]
    {M : ℕ} (hn : degreeBound M ≤ Nat.card X) {f : Perm X} (hf : f ∈ K)
    (hm : {x | f x ≠ x}.ncard ≤ M) {a : X} (ha : f a ≠ a) :
    alternatingGroup X ≤ K := by
  obtain ⟨d, hd, he⟩ := isolate hn (⟨f, hf⟩ : K) (a := a) ha hm
  obtain ⟨p, hp, h3⟩ := single_crossing K f d.val hf d.property ha hd he
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem inferInstance h3 hp

end Jordan

section Factors

variable {X : Type}

-- Reverse each cycle about a chosen origin. The integer coordinate
-- need not be unique, but its negative gives a unique point.
private lemma reflections (p : Perm X) :
    ∃ r : Perm X, r * r = 1 ∧ (r⁻¹ * p) * (r⁻¹ * p) = 1 := by
  let Q := SameCycle.setoid p
  let o := fun x => (Quotient.mk Q x).out
  have ho : ∀ x, SameCycle p (o x) x := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk Q x))
  have e : ∀ x, ∃ i : ℤ, (p ^ i) (o x) = x := ho
  choose i hi using e
  let f := fun x => (p ^ (-i x)) (o x)
  have spec (x : X) (j : ℤ) : f ((p ^ j) (o x)) = (p ^ (-j)) (o x) := by
    let y := (p ^ j) (o x)
    have rel : SameCycle p x y := (ho x).symm.trans ⟨j, rfl⟩
    have eq : Quotient.mk Q y = Quotient.mk Q x := Quotient.sound rel.symm
    have eo : o y = o x := congrArg Quotient.out eq
    have hy := hi y
    rw [eo] at hy
    change (p ^ (-i y)) (o y) = _
    rw [eo]
    apply (p ^ (j + i y)).injective
    rw [← mul_apply, ← mul_apply, ← zpow_add, ← zpow_add,
      show j + i y + -i y = j by abel, show j + i y + -j = i y by abel, hy]
  have ff : Function.Involutive f := by
    intro x
    change f ((p ^ (-i x)) (o x)) = x
    rw [spec, neg_neg, hi]
  let r : Perm X := ⟨f, f, ff, ff⟩
  refine ⟨r, Equiv.ext (fun x => ff x), ?_⟩
  have rev (x : X) : f (p x) = p⁻¹ (f x) := by
    calc
      _ = f ((p ^ (1 + i x)) (o x)) := by rw [zpow_add, zpow_one, mul_apply, hi]
      _ = _ := by
        rw [spec, show -(1 + i x) = -1 + -i x by abel, zpow_add, zpow_neg_one, mul_apply]
  apply Equiv.ext
  intro x
  change f (p (f (p x))) = x
  rw [rev (f (p x)), ff]
  exact p.symm_apply_apply x

variable [Fintype X] [DecidableEq X]

private lemma shared_swap {a b c : X} (h : a ≠ b) (k : a ≠ c) :
    (swap a b * swap a c) ^ 6 = 1 := by
  by_cases e : b = c
  · rw [e, swap_mul_self, one_pow]
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [(isThreeCycle_swap_mul_swap_same h k e).orderOf]
  decide

private lemma two_swaps {a b c d : X} (h : a ≠ b) (k : c ≠ d) :
    (swap a b * swap c d) ^ 6 = 1 := by
  by_cases ac : a = c
  · subst c; exact shared_swap h k
  by_cases ad : a = d
  · subst d; rw [swap_comm c a]; exact shared_swap h k.symm
  by_cases bc : b = c
  · subst c; rw [swap_comm a b]; exact shared_swap h.symm k
  by_cases bd : b = d
  · subst d; rw [swap_comm a b, swap_comm c b]; exact shared_swap h.symm k.symm
  have dis : Equiv.Perm.Disjoint (swap a b) (swap c d) :=
    disjoint_swap_swap (by simp [h, k, ac, ad, bc, bd])
  rw [show 6 = 2 * 3 by rfl, pow_mul, dis.commute.mul_pow, pow_two, pow_two,
    swap_mul_self, swap_mul_self, one_mul, one_pow]

private lemma twist {p : Perm X} (hp : p * p = 1) {a b : X} (h : a ≠ b) :
    (p * swap a b) ^ 12 = 1 := by
  have e : (p * swap a b) ^ 2 = swap (p a) (p b) * swap a b := by
    rw [pow_two, ← mul_assoc, mul_swap_eq_swap_mul p a b, mul_assoc (swap (p a) (p b)),
      hp, mul_one]
  rw [show 12 = 2 * 6 by rfl, pow_mul, e]
  exact two_swaps (p.injective.ne h) h

private lemma prescribe (hn : 5 ≤ Nat.card X) (p : Perm X) (s : ℤˣ) :
    ∃ r : Perm X, sign r = s ∧ r ^ 12 = 1 ∧ (r⁻¹ * p) ^ 12 = 1 := by
  obtain ⟨r, hr, ht⟩ := reflections p
  by_cases hs : sign r = s
  · refine ⟨r, hs, ?_, ?_⟩
    · rw [show 12 = 2 * 6 by rfl, pow_mul, pow_two, hr, one_pow]
    · rw [show 12 = 2 * 6 by rfl, pow_mul, pow_two, ht, one_pow]
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    exact lt_of_lt_of_le (by decide : 1 < 5) hn)
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨r * swap a b, ?_, twist hr hab, ?_⟩
  · rw [map_mul, sign_swap hab]
    rcases Int.units_eq_one_or (sign r) with e | e <;>
      rcases Int.units_eq_one_or s with h | h <;> rw [e, h] at hs ⊢ <;>
        first | exact (hs rfl).elim | decide
  · rw [mul_inv_rev, swap_inv, mul_assoc, swap_mul_eq_mul_swap]
    exact twist ht (((r⁻¹ * p)⁻¹).injective.ne hab)

-- A subgroup containing Alt is Alt or Sym. Apply simplicity in the
-- former case and the normal subgroup theorem for Sym in the latter.
private lemma normal_image (hn : 5 ≤ Nat.card X) (K N : Subgroup (Perm X))
    (hK : alternatingGroup X ≤ K) (hN : N ≤ K)
    (conj : ∀ x ∈ N, ∀ g ∈ K, g * x * g⁻¹ ∈ N) :
    N = ⊥ ∨ alternatingGroup X ≤ N := by
  by_cases h : K ≤ alternatingGroup X
  · let A := alternatingGroup X
    let _ : (N.subgroupOf A).Normal := ⟨fun x hx g => conj x.val hx g.val (hK g.property)⟩
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hn (N := N.subgroupOf A) with e | e
    · left
      apply le_bot_iff.mp
      intro x hx
      have hx' : (⟨x, h (hN hx)⟩ : A) ∈ N.subgroupOf A := hx
      rw [e, Subgroup.mem_bot] at hx'
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx')
    · right
      intro x hx
      change (⟨x, hx⟩ : A) ∈ N.subgroupOf A
      rw [e]; exact Subgroup.mem_top _
  · obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp
      (show ¬ (K : Set (Perm X)) ⊆ alternatingGroup X from h)
    have odd : sign u = -1 := (Int.units_eq_one_or _).resolve_left
      (fun e => hnu (mem_alternatingGroup.mpr e))
    have full (g : Perm X) : g ∈ K := by
      rcases Int.units_eq_one_or (sign g) with hg | hg
      · exact hK (mem_alternatingGroup.mpr hg)
      have hm : g * u ∈ K := hK (mem_alternatingGroup.mpr (by
        rw [map_mul, hg, odd, Int.units_mul_self]))
      simpa using K.mul_mem hm (K.inv_mem hu)
    let _ : N.Normal := ⟨fun x hx g => conj x hx g (full g)⟩
    exact or_iff_not_imp_left.mpr fun ne =>
      alternatingGroup_le_of_normal hn ((Subgroup.nontrivial_iff_ne_bot N).mpr ne)

end Factors

section Joint

variable {H X Y : Type} [Group H] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]

private lemma joint (p : H →* Perm X) (q : H →* Perm Y)
    (nx : 5 ≤ Nat.card X) (ny : 5 ≤ Nat.card Y)
    (px : alternatingGroup X ≤ p.range) (qy : alternatingGroup Y ≤ q.range) (h : H) :
    ∃ a : H, p a ^ 12 = 1 ∧ p (a⁻¹ * h) ^ 12 = 1 ∧
      q a ^ 12 = 1 ∧ q (a⁻¹ * h) ^ 12 = 1 := by
  obtain ⟨r, sr, pr, pt⟩ := prescribe nx (p h) 1
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (px (mem_alternatingGroup.mpr sr))
  rw [← hu] at pr pt
  let N := p.ker.map q
  have sub : N ≤ q.range := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have normal : ∀ x ∈ N, ∀ g ∈ q.range, g * x * g⁻¹ ∈ N := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨g, rfl⟩
    exact ⟨g * x * g⁻¹, (MonoidHom.normal_ker p).conj_mem x hx g, by rw [map_mul, map_mul, map_inv]⟩
  rcases normal_image ny q.range N qy sub normal with trivial | large
  · have lift (v : H) (hv : p v ^ 12 = 1) : q v ^ 12 = 1 := by
      have he : q (v ^ 12) ∈ N :=
        ⟨v ^ 12, MonoidHom.mem_ker.mpr (by rw [map_pow, hv]), rfl⟩
      rwa [trivial, Subgroup.mem_bot, map_pow] at he
    have ht : p (u⁻¹ * h) ^ 12 = 1 := by rw [map_mul, map_inv, pt]
    exact ⟨u, pr, ht, lift u pr, lift _ ht⟩
  · obtain ⟨s, ss, ps, pv⟩ := prescribe ny (q h) (sign (q u))
    have hm : (q u)⁻¹ * s ∈ N := large (mem_alternatingGroup.mpr (by
      rw [map_mul, map_inv, ss, inv_mul_cancel]))
    obtain ⟨v, hv, ev⟩ := Subgroup.mem_map.mp hm
    have ep : p (u * v) = p u := by rw [map_mul, MonoidHom.mem_ker.mp hv, mul_one]
    have eq : q (u * v) = s := by rw [map_mul, ev, mul_inv_cancel_left]
    exact ⟨u * v, by rw [ep, pr], by rw [map_mul, map_inv, ep, pt],
      by rw [eq, ps], by rw [map_mul, map_inv, eq, pv]⟩

end Joint

section Blocks

variable {H X : Type} [Group H] [MulAction H X] [Finite X]

private lemma small_period {T : Set X} {M : ℕ} (ht : T.ncard ≤ M)
    (g : H) (hg : ∀ x, g • x ∈ T ↔ x ∈ T) {x : X} (hx : x ∈ T) :
    (g ^ M.factorial) • x = x := by
  let p := toPermHom H X g
  have hp : ∀ z, p z ∈ T ↔ z ∈ T := hg
  have hd : Nat.card (Perm T) ∣ M.factorial := by
    rw [Nat.card_perm, Nat.card_coe_set_eq]
    exact Nat.factorial_dvd_factorial ht
  have he : p.subtypePerm (p := fun z => z ∈ T) hp ^ M.factorial = 1 := by
    obtain ⟨d, hd⟩ := hd
    rw [hd, pow_mul, pow_card_eq_one', one_pow]
  have h := congrArg (fun u : Perm T => (u ⟨x, hx⟩).val) he
  rw [subtypePerm_pow] at h
  change (p ^ M.factorial) x = x at h
  unfold p at h
  rw [← map_pow] at h
  exact h

-- Fibers of the equivariant projection Hx → Ho, defined without
-- choosing representatives for points of Hx.
private def cell {Y : Type} (H' : Type) [Group H']
    [MulAction H' X] [MulAction H' Y] (x : X) (o y : Y) : Set X :=
  {z | ∃ t : H', t • x = z ∧ t • o = y}

variable {Y : Type} [MulAction H Y]

omit [Finite X] in
private lemma unique_cell {x : X} {o : Y} (hs : stabilizer H x ≤ stabilizer H o)
    {z : X} {y y' : Y} (h : z ∈ cell H x o y) (k : z ∈ cell H x o y') :
    y = y' := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := k
  have e : t⁻¹ * g ∈ stabilizer H x := mem_stabilizer_iff.mpr (by
    rw [mul_smul, hg, ← ht, inv_smul_smul])
  have r := mem_stabilizer_iff.mp (hs e)
  rwa [mul_smul, inv_smul_eq_iff] at r

omit [Finite X] in
private lemma cell_smul {x z : X} {o y : Y} (g : H) (hz : z ∈ cell H x o y) :
    g • z ∈ cell H x o (g • y) := by
  obtain ⟨t, rfl, rfl⟩ := hz
  exact ⟨g * t, mul_smul _ _ _, mul_smul _ _ _⟩

private lemma cells [Finite Y] [IsPretransitive H Y] {x : X} {o : Y}
    (hs : stabilizer H x ≤ stabilizer H o) {M : ℕ}
    (c : H) (hc : (moved X c).ncard ≤ M) (co : c • o ≠ o) :
    (moved Y c).ncard ≤ M ∧ (orbit H x).ncard ≤ Nat.card Y * M ∧
    ∀ g : H, (∀ y : Y, g • y = y) → ∀ z ∈ orbit H x, (g ^ M.factorial) • z = z := by
  have mv {z y} (hz : z ∈ cell H x o y) (hy : c • y ≠ y) : z ∈ moved X c := by
    intro e
    have hh := cell_smul c hz
    rw [show c • z = z from e] at hh
    exact hy (unique_cell hs hh hz)
  have size (y : Y) : (cell H x o y).ncard ≤ M := by
    obtain ⟨t, ht⟩ := exists_smul_eq H y o
    refine le_trans ?_ hc
    refine Set.ncard_le_ncard_of_injOn (fun z : X => t • z) ?_ (MulAction.injective t).injOn
    intro z hz
    exact mv (cell_smul t hz) (by rw [ht]; exact co)
  refine ⟨?_, cover _ (cell H x o) ?_ size, ?_⟩
  · have rep : ∀ y : Y, ∃ z, z ∈ cell H x o y := by
      intro y
      obtain ⟨g, hg⟩ := exists_smul_eq H o y
      exact ⟨_, g, rfl, hg⟩
    choose r hr using rep
    refine le_trans ?_ hc
    refine Set.ncard_le_ncard_of_injOn r (fun y hy => mv (hr y) hy) ?_
    intro y _ y' _ e
    exact unique_cell hs (hr y) (e.symm ▸ hr y')
  · rintro _ ⟨g, rfl⟩
    exact ⟨_, g, rfl, rfl⟩
  · rintro g hg _ ⟨t, rfl⟩
    refine small_period (size (t • o)) g ?_ (show t • x ∈ cell H x o (t • o) from ⟨t, rfl, rfl⟩)
    intro z
    constructor
    · intro hz
      have hh := cell_smul g⁻¹ hz
      rwa [inv_smul_smul, inv_smul_eq_iff.mpr (hg (t • o)).symm] at hh
    · intro hz
      simpa only [hg (t • o)] using cell_smul g hz

private lemma primitive_image [IsPreprimitive H Y] [Fintype Y] [DecidableEq Y]
    {M : ℕ} (hn : degreeBound M ≤ Nat.card Y) (c : H) (hc : (moved Y c).ncard ≤ M)
    {o : Y} (ho : c • o ≠ o) :
    alternatingGroup Y ≤ (toPermHom H Y).range := by
  let p := toPermHom H Y
  let f : Y →ₑ[p.rangeRestrict] Y := { toFun := id, map_smul' := fun _ _ => rfl }
  have : IsPreprimitive p.range Y := IsPreprimitive.of_surjective (f := f) Function.surjective_id
  exact jordan_bound p.range hn (f := p c) ⟨c, rfl⟩ hc (a := o) ho

private def cutoff (M : ℕ) := 2 * (degreeBound M * M + 1) + 1

-- A coatom above the point stabilizer is a maximal system of blocks.
private lemma coordinate [Finite H] (x : X) {M : ℕ}
    (hn : cutoff M ≤ 2 * (orbit H x).ncard)
    (gen : ∀ U : Subgroup H, U ≠ ⊤ → stabilizer H x ≤ U →
      ∃ c : H, c ∉ U ∧ (moved X c).ncard ≤ M) :
    ∃ (Y : Type) (_ft : Fintype Y) (_de : DecidableEq Y) (p : H →* Perm Y),
      5 ≤ Nat.card Y ∧ alternatingGroup Y ≤ p.range ∧
      ∀ g : H, p g ^ 12 = 1 → ∀ z ∈ orbit H x, (g ^ (12 * M.factorial)) • z = z := by
  have st : stabilizer H x ≠ ⊤ := by
    intro e
    have sub : orbit H x ⊆ {x} := by
      rintro _ ⟨t, rfl⟩
      exact mem_stabilizer_iff.mp (show t ∈ stabilizer H x by rw [e]; exact Subgroup.mem_top _)
    have h := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at h
    unfold cutoff at hn
    clear * - hn h
    omega
  obtain ⟨U, hu, hs⟩ := (eq_top_or_exists_le_coatom (stabilizer H x)).resolve_left st
  obtain ⟨c, hc, hm⟩ := gen U hu.1 hs
  let Y := H ⧸ U
  let _ : Fintype Y := Fintype.ofFinite Y
  let o : Y := ((1 : H) : H ⧸ U)
  have so : stabilizer H o = U := stabilizer_quotient U
  have co : c • o ≠ o := fun e => hc (so.le (mem_stabilizer_iff.mpr e))
  have : Nontrivial Y := ⟨c • o, o, co⟩
  have : IsPreprimitive H Y := (isCoatom_stabilizer_iff_preprimitive H o).mp (by rw [so]; exact hu)
  obtain ⟨h1, h2, h3⟩ := cells (x := x) (o := o) (hs.trans so.ge) c hm co
  have large : degreeBound M ≤ Nat.card Y := by
    by_contra! h
    have hl := h2.trans (Nat.mul_le_mul_right M h.le)
    unfold cutoff at hn
    clear * - hn hl
    omega
  have five : 5 ≤ degreeBound M := Nat.le_add_left _ _
  refine ⟨Y, inferInstance, inferInstance, toPermHom H Y, five.trans large,
    primitive_image large c h1 co, ?_⟩
  intro g hg
  rw [pow_mul]
  apply h3
  intro y
  rw [← map_pow] at hg
  exact congrArg (fun p : Perm Y => p y) hg

end Blocks

section Reduction

variable {G X I : Type} [Group G] [MulAction G X] [Finite X]

private def smallGroup (G X : Type) [Group G] [MulAction G X] (M : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | (moved X g).ncard ≤ M}

private lemma small_normal (M : ℕ) : (smallGroup G X M).Normal := by
  constructor
  intro x hx g
  let D := smallGroup G X M
  have le : D ≤ D.comap (MulAut.conj g).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    intro y hy
    change g * y * g⁻¹ ∈ smallGroup G X M
    apply Subgroup.subset_closure
    change (moved X (g * y * g⁻¹)).ncard ≤ M
    refine le_trans ?_ (show (moved X y).ncard ≤ M from hy)
    refine Set.ncard_le_ncard_of_injOn (fun z : X => g⁻¹ • z) ?_ (MulAction.injective g⁻¹).injOn
    intro z hz e
    change (g * y * g⁻¹) • z ≠ z at hz
    apply hz
    rw [mul_smul, mul_smul, show y • (g⁻¹ • z) = g⁻¹ • z from e, smul_inv_smul]
  exact le hx

private lemma abelian_mod (P : I → G) (gen : Subgroup.closure (Set.range P) = ⊤)
    (D : Subgroup G) [D.Normal]
    (hD : ∀ i j, P i * P j * (P j * P i)⁻¹ ∈ D) (x y : G) :
    x * y * (y * x)⁻¹ ∈ D := by
  let q := QuotientGroup.mk' D
  have hx : x ∈ Subgroup.closure (Set.range P) := gen.symm ▸ Subgroup.mem_top _
  have hy : y ∈ Subgroup.closure (Set.range P) := gen.symm ▸ Subgroup.mem_top _
  have com : Commute (q x) (q y) := by
    refine Subgroup.closure_induction₂ (p := fun a b _ _ => Commute (q a) (q b))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      have e : q (P i * P j * (P j * P i)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (hD i j)
      rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at e
      exact e
    · intro a _; rw [map_one]; exact Commute.one_left _
    · intro a _; rw [map_one]; exact Commute.one_right _
    · intro a b c _ _ _ ha hb; rw [map_mul]; exact ha.mul_left hb
    · intro a b c _ _ _ ha hb; rw [map_mul]; exact ha.mul_right hb
    · intro a b _ _ h; rw [map_inv]; exact Commute.inv_left_iff.mpr h
    · intro a b _ _ h; rw [map_inv]; exact Commute.inv_right_iff.mpr h
  apply (QuotientGroup.eq_one_iff _).mp
  change q (x * y * (y * x)⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, com.eq]

private lemma small_comm {M : ℕ} (s t : G)
    (h : {z : X | s • (t • z) ≠ t • (s • z)}.ncard ≤ M) :
    s * t * (t * s)⁻¹ ∈ smallGroup G X M := by
  apply Subgroup.subset_closure
  change (moved X (s * t * (t * s)⁻¹)).ncard ≤ M
  refine le_trans ?_ h
  refine Set.ncard_le_ncard_of_injOn (fun z : X => (t * s)⁻¹ • z) ?_
    (MulAction.injective (t * s)⁻¹).injOn
  intro z hz e
  change (s * t * (t * s)⁻¹) • z ≠ z at hz
  apply hz
  rw [mul_smul]
  calc
    _ = (t * s) • ((t * s)⁻¹ • z) := by rw [mul_smul s, mul_smul t s]; exact e
    _ = _ := smul_inv_smul _ _

private lemma above_normal {D H : Subgroup G} (le : D ≤ H)
    (comm : ∀ x y : G, x * y * (y * x)⁻¹ ∈ D) : H.Normal := by
  constructor
  intro y hy x
  have h := H.mul_mem (le (comm x y)) hy
  rwa [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] at h

omit [Finite X] in
private lemma same_subgroup [IsPretransitive G X] (D : Subgroup G)
    (comm : ∀ a b : G, a * b * (b * a)⁻¹ ∈ D) (x y : X) :
    D ⊔ stabilizer G x ≤ D ⊔ stabilizer G y := by
  refine sup_le le_sup_left ?_
  obtain ⟨g, hg⟩ := exists_smul_eq G x y
  intro t ht
  have he : g * t * g⁻¹ ∈ stabilizer G y := by
    apply mem_stabilizer_iff.mpr
    rw [← hg, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.mp ht]
  have hn := above_normal (H := D ⊔ stabilizer G y) le_sup_left comm
  have inc : stabilizer G y ≤ D ⊔ stabilizer G y := le_sup_right
  have hm := hn.conj_mem (g * t * g⁻¹) (inc he) g⁻¹
  simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using hm

omit [Finite X] in
private lemma block_generator {M : ℕ} (H : Subgroup G) (x : X)
    (he : H = smallGroup G X M ⊔ stabilizer G x)
    (U : Subgroup H) (hu : U ≠ ⊤) (hs : stabilizer H x ≤ U) :
    ∃ c : H, c ∉ U ∧ (moved X c).ncard ≤ M := by
  by_contra! bad
  have le : H ≤ U.map H.subtype := by
    apply le_trans he.le
    apply sup_le
    · apply (Subgroup.closure_le _).mpr
      intro g hg
      have inc : smallGroup G X M ≤ H := le_sup_left.trans he.ge
      have hg' : g ∈ H := inc (Subgroup.subset_closure hg)
      let c : H := ⟨g, hg'⟩
      exact ⟨c, Classical.byContradiction fun hn => (bad c hn).not_ge hg, rfl⟩
    · intro g hg
      have inc : stabilizer G x ≤ H := le_sup_right.trans he.ge
      have hg' : g ∈ H := inc hg
      have fixH : (⟨g, hg'⟩ : H) • x = x := mem_stabilizer_iff.mp hg
      exact ⟨⟨g, hg'⟩, hs (mem_stabilizer_iff.mpr fixH), rfl⟩
  apply hu
  apply (Subgroup.eq_top_iff' U).mpr
  intro g
  obtain ⟨u, hu', e⟩ := le g.property
  exact (show u = g from Subtype.ext e) ▸ hu'

private def Translation (P : I → G) (X : Type) [MulAction G X] : Prop :=
  ∀ (A : Type) [AddCommGroup A] (f : X → A) (v : I → A),
    (∀ i x, f (P i • x) = f x + v i) →
    ∃ a : A, a + a = 0 ∧ ∀ i, v i = 0 ∨ v i = a

omit [Finite X] in
private lemma label [IsPretransitive G X] (P : I → G) (tr : Translation P X)
    (x : X) (H : Subgroup G) [H.Normal] (hs : stabilizer G x ≤ H)
    (comm : ∀ s t : G, s * t * (t * s)⁻¹ ∈ H) :
    ∃ a : G ⧸ H, a * a = 1 ∧ ∀ i, (P i : G ⧸ H) = 1 ∨ (P i : G ⧸ H) = a := by
  let q := QuotientGroup.mk' H
  have qc (s t : G) : q s * q t = q t * q s := by
    have e : q (s * t * (t * s)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (comm s t)
    rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at e
  let _ : CommGroup (G ⧸ H) :=
    { (inferInstance : Group (G ⧸ H)) with
      mul_comm := by
        intro s t
        obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
        obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
        exact qc s t }
  choose r hr using fun y : X => exists_smul_eq G x y
  let f := fun y => Additive.ofMul (q (r y))
  let v := fun i => Additive.ofMul (q (P i))
  have hf (i : I) (y : X) : f (P i • y) = f y + v i := by
    change q (r (P i • y)) = q (r y) * q (P i)
    rw [qc, ← map_mul]
    apply QuotientGroup.eq.mpr
    apply hs
    apply mem_stabilizer_iff.mpr
    rw [mul_smul, mul_smul, hr, inv_smul_eq_iff, hr]
  obtain ⟨a, ha, he⟩ := tr (Additive (G ⧸ H)) f v hf
  exact ⟨Additive.toMul a, ha, he⟩

private lemma letters (P : I → G) (gen : Subgroup.closure (Set.range P) = ⊤)
    (H : Subgroup G) [H.Normal] (a : G ⧸ H) (ha : a * a = 1)
    (hs : ∀ i, (P i : G ⧸ H) = 1 ∨ (P i : G ⧸ H) = a) :
    ∃ u : List I, u.length ≤ 1 ∧ ∀ g : G, g ∈ H ∨ (u.map P).prod⁻¹ * g ∈ H := by
  by_cases e : ∃ i, (P i : G ⧸ H) = a
  · obtain ⟨i, hi⟩ := e
    refine ⟨[i], le_rfl, ?_⟩
    intro g
    let q := QuotientGroup.mk' H
    have hg : g ∈ Subgroup.closure (Set.range P) := gen.symm ▸ Subgroup.mem_top _
    have h : q g = 1 ∨ q g = a := by
      refine Subgroup.closure_induction (p := fun v _ => q v = 1 ∨ q v = a) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨j, rfl⟩; exact hs j
      · exact Or.inl (map_one q)
      · intro x y _ _ hx hy
        rw [map_mul]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, ha]
      · intro x _ hx
        rw [map_inv]
        rcases hx with hx | hx
        · exact Or.inl (by rw [hx, inv_one])
        · exact Or.inr (by rw [hx, inv_eq_of_mul_eq_one_right ha])
    rcases h with h | h
    · exact Or.inl ((QuotientGroup.eq_one_iff _).mp h)
    · right
      rw [List.map_singleton, List.prod_singleton]
      exact QuotientGroup.eq.mp (hi.trans h.symm)
  · have le : Subgroup.closure (Set.range P) ≤ H := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mp ((hs i).resolve_right fun h => e ⟨i, h⟩)
    rw [gen] at le
    exact ⟨[], by simp, fun g => Or.inl (le (Subgroup.mem_top g))⟩

variable [IsPretransitive G X]

private lemma orbit_size (H : Subgroup G) (t : G) (splitG : ∀ g : G, g ∈ H ∨ t⁻¹ * g ∈ H)
    (x : X) : Nat.card X ≤ 2 * (orbit H x).ncard := by
  let B := orbit H x
  have sub : Set.univ ⊆ B ∪ (fun y : X => t • y) '' B := by
    intro z _
    obtain ⟨g, rfl⟩ := exists_smul_eq G x z
    rcases splitG g with hg | hg
    · exact Or.inl ⟨⟨g, hg⟩, rfl⟩
    · exact Or.inr ⟨(t⁻¹ * g) • x, ⟨⟨_, hg⟩, rfl⟩, by
        change t • ((t⁻¹ * g) • x) = g • x
        rw [← mul_smul, mul_inv_cancel_left]⟩
  have le := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  rwa [Set.ncard_univ, Set.ncard_image_of_injective B (MulAction.injective t), ← two_mul] at le

private lemma both [Finite G] (H : Subgroup G) [nh : H.Normal] (t : G)
    (splitG : ∀ g : G, g ∈ H ∨ t⁻¹ * g ∈ H) (x : X)
    {M : ℕ} (hn : cutoff M ≤ Nat.card X)
    (he : ∀ z : X, H = smallGroup G X M ⊔ stabilizer G z) (h : H) :
    ∃ a : H, ∀ z : X, (a ^ (12 * M.factorial)) • z = z ∧
      ((a⁻¹ * h) ^ (12 * M.factorial)) • z = z := by
  obtain ⟨Y, fy, dy, p, ny, py, lp⟩ := coordinate (H := H) x
    (hn.trans (orbit_size H t splitG x)) (block_generator H x (he x))
  obtain ⟨Z, fz, dz, q, nz, qz, lq⟩ := coordinate (H := H) (t • x)
    (hn.trans (orbit_size H t splitG (t • x))) (block_generator H _ (he (t • x)))
  let _ : Fintype Y := fy
  let _ : DecidableEq Y := dy
  let _ : Fintype Z := fz
  let _ : DecidableEq Z := dz
  obtain ⟨a, ap, bp, aq, bq⟩ := joint p q ny nz py qz h
  refine ⟨a, ?_⟩
  intro z
  obtain ⟨g, rfl⟩ := exists_smul_eq G x z
  rcases splitG g with hg | hg
  · have hz : g • x ∈ orbit H x := ⟨⟨g, hg⟩, rfl⟩
    exact ⟨lp _ ap _ hz, lp _ bp _ hz⟩
  · have hm := nh.conj_mem _ hg t
    rw [mul_inv_cancel_left] at hm
    have hz : g • x ∈ orbit H (t • x) :=
      ⟨⟨g * t⁻¹, hm⟩, show (g * t⁻¹) • (t • x) = g • x by rw [mul_smul, inv_smul_smul]⟩
    exact ⟨lq _ aq _ hz, lq _ bq _ hz⟩

private lemma factor [Finite G] (x : X) (P : I → G) (gen : Subgroup.closure (Set.range P) = ⊤)
    {M : ℕ} (hn : cutoff M ≤ Nat.card X)
    (dis : ∀ i j, {z : X | P i • (P j • z) ≠ P j • (P i • z)}.ncard ≤ M)
    (tr : Translation P X) (g : G) :
    ∃ u : List I, u.length ≤ 1 ∧ ∃ a b : G, (∀ z : X, (a ^ (12 * M.factorial)) • z = z) ∧
      (∀ z : X, (b ^ (12 * M.factorial)) • z = z) ∧ g = (u.map P).prod * a * b := by
  let D := smallGroup G X M
  let _ : D.Normal := small_normal M
  have comm := abelian_mod P gen D (fun i j => small_comm (P i) (P j) (dis i j))
  let H := D ⊔ stabilizer G x
  have le : D ≤ H := le_sup_left
  let _ : H.Normal := above_normal le comm
  have he : ∀ z : X, H = smallGroup G X M ⊔ stabilizer G z := fun z =>
    le_antisymm (same_subgroup D comm x z) (same_subgroup D comm z x)
  obtain ⟨v, hv, hs⟩ := label P tr x H le_sup_right (fun a b => le (comm a b))
  obtain ⟨u, hu, splitG⟩ := letters P gen H v hv hs
  have lift (w : List I) (hg : (w.map P).prod⁻¹ * g ∈ H) :
      ∃ a b : G, (∀ z : X, (a ^ (12 * M.factorial)) • z = z) ∧
        (∀ z : X, (b ^ (12 * M.factorial)) • z = z) ∧ g = (w.map P).prod * a * b := by
    let h : H := ⟨_, hg⟩
    obtain ⟨a, ha⟩ := both H _ splitG x hn he h
    refine ⟨a.val, (a⁻¹ * h).val, fun z => (ha z).1, fun z => (ha z).2, ?_⟩
    change g = (w.map P).prod * H.subtype a * H.subtype (a⁻¹ * h)
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
    exact (mul_inv_cancel_left (w.map P).prod g).symm
  rcases splitG g with hg | hg
  · exact ⟨[], by simp, lift [] (by simpa using hg)⟩
  · exact ⟨u, hu, lift u hg⟩

end Reduction

end SparseAction

section

open SparseAction
open scoped Classical

theorem OMA.solution : OMA.R_mo_320016_R2.H1 := by
  intro M
  refine ⟨12 * M.factorial, Nat.mul_pos (by decide) (Nat.factorial_pos M), cutoff M, ?_⟩
  intro n k hn P trans dis tr g hg
  let G := Subgroup.closure (Set.range P)
  let Q : Fin k → G := fun i => ⟨P i, Subgroup.subset_closure (Set.mem_range_self i)⟩
  have gen : Subgroup.closure (Set.range Q) = ⊤ := by
    have e : Set.range Q = G.subtype ⁻¹' Set.range P := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, Subtype.ext hi⟩
    rw [e]
    exact Subgroup.closure_preimage_eq_top _
  let _ : MulAction.IsPretransitive G (Fin n) := ⟨by
    intro x y
    obtain ⟨t, ht, h⟩ := trans x y
    exact ⟨⟨t, ht⟩, h⟩⟩
  have pos : 0 < n := lt_of_lt_of_le (by unfold cutoff; exact Nat.succ_pos _) hn
  have size : cutoff M ≤ Nat.card (Fin n) := by simpa using hn
  obtain ⟨u, hu, a, b, ha, hb, he⟩ :=
    factor (⟨0, pos⟩ : Fin n) Q gen size dis tr (⟨g, hg⟩ : G)
  refine ⟨u, hu, a.val, a.property, b.val, b.property, ?_, ?_, ?_⟩
  · exact Equiv.ext (fun z => ha z)
  · exact Equiv.ext (fun z => hb z)
  · have eq := congrArg G.subtype he
    rw [map_mul, map_mul, map_list_prod, List.map_map] at eq
    exact eq

end
