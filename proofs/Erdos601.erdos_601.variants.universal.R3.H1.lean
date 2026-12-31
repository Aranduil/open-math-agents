import OMAReductions.R_Erdos601_erdos_601_variants_universal_R3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Regular

/-
Proof of Erdos601.erdos_601.variants.universal.R3.H1:
Erdos-Hajnal-Milner (1970) theorem for all limit ordinals alpha < omega_1 ^ (omega + 2).

Author: Xavier Butler (with AI research assistance).
-/

namespace Erdos601R3H1

open Cardinal Ordinal

section BasicOrdinals

/-- Order type of a subset of a well-ordered type (in `Ordinal.{0}`). -/
private noncomputable def otp {V : Type} [LinearOrder V] [WellFoundedLT V] (A : Set V) :
    Ordinal.{0} :=
  typeLT A

private lemma otp_mono {V : Type} [LinearOrder V] [WellFoundedLT V] {A B : Set V}
    (h : A ⊆ B) : otp A ≤ otp B := by
  let f : ((· < ·) : A → A → Prop) ↪r ((· < ·) : B → B → Prop) :=
    ⟨⟨fun x => ⟨x.1, h x.2⟩, fun _ _ hxy => Subtype.ext (congrArg (Subtype.val : B → V) hxy)⟩, Iff.rfl⟩
  exact f.ordinal_type_le

private lemma otp_eq_of_orderIso {V W : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] {A : Set V} {B : Set W}
    (e : A ≃o B) : otp A = otp B :=
  Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩

private lemma otp_le_of_orderEmbedding {V W : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W] {A : Set V} {B : Set W}
    (e : A ↪o B) : otp A ≤ otp B := by
  let f : ((· < ·) : A → A → Prop) ↪r ((· < ·) : B → B → Prop) :=
    ⟨e.toEmbedding, e.lt_iff_lt⟩
  exact f.ordinal_type_le

private lemma otp_empty {V : Type} [LinearOrder V] [WellFoundedLT V] :
    otp (∅ : Set V) = 0 :=
  Ordinal.type_eq_zero_iff_isEmpty.mpr inferInstance

private lemma otp_pos_iff {V : Type} [LinearOrder V] [WellFoundedLT V] {A : Set V} :
    0 < otp A ↔ A.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, otp, Ordinal.type_eq_zero_iff_isEmpty, not_isEmpty_iff,
    Set.nonempty_coe_sort]

private lemma otp_singleton {V : Type} [LinearOrder V] [WellFoundedLT V] (x : V) :
    otp ({x} : Set V) = 1 := by
  have h1 : (0 : Ordinal.{0}) < Ordinal.type ((· < ·) : (1 : Ordinal.{0}).ToType → _) := by
    rw [Ordinal.type_toType]
    exact zero_lt_one
  obtain ⟨y0, hy0⟩ := Ordinal.typein_surj ((· < ·) : (1 : Ordinal.{0}).ToType → _) h1
  let e : ({x} : Set V) ≃o (1 : Ordinal.{0}).ToType :=
    { toFun := fun _ => y0
      invFun := fun _ => ⟨x, Set.mem_singleton x⟩
      left_inv := fun ⟨a, ha⟩ => Subtype.ext (Set.mem_singleton_iff.mp ha).symm
      right_inv := fun y => by
        have hlt : Ordinal.typein ((· < ·) : (1 : Ordinal.{0}).ToType → _) y < 1 := by
          have := Ordinal.typein_lt_type ((· < ·) : (1 : Ordinal.{0}).ToType → _) y
          rwa [Ordinal.type_toType] at this
        have h0 : Ordinal.typein ((· < ·) : (1 : Ordinal.{0}).ToType → _) y = 0 :=
          Order.lt_one_iff.mp hlt
        exact (Ordinal.typein ((· < ·) : (1 : Ordinal.{0}).ToType → _)).injective
          (hy0.trans h0.symm)
      map_rel_iff' := by
        intro ⟨a, ha⟩ ⟨b, hb⟩
        rw [Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        simp }
  calc otp ({x} : Set V) = typeLT (1 : Ordinal.{0}).ToType :=
        Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩
    _ = 1 := Ordinal.type_toType 1

private lemma exists_subset_otp_eq {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {α : Ordinal.{0}} (h : α ≤ otp A) :
    ∃ B ⊆ A, otp B = α := by
  have hle : typeLT α.ToType ≤ typeLT A := by
    rwa [Ordinal.type_toType]
  obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hle
  let B : Set V := Subtype.val '' Set.range seg
  refine ⟨B, ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact a.2
  · have e : α.ToType ≃o B :=
      { toFun := fun x => ⟨(seg x).1, ⟨seg x, ⟨x, rfl⟩, rfl⟩⟩
        invFun := fun y =>
          Classical.choose (show ∃ x : α.ToType, (seg x).1 = y.1 from by
            rcases y.2 with ⟨a, ⟨x, rfl⟩, hax⟩
            exact ⟨x, hax⟩)
        left_inv := fun x => by
          have hspec := Classical.choose_spec
            (show ∃ x' : α.ToType, (seg x').1 = (seg x).1 from ⟨x, rfl⟩)
          exact seg.injective (Subtype.ext hspec)
        right_inv := fun y => Subtype.ext (Classical.choose_spec
          (show ∃ x : α.ToType, (seg x).1 = y.1 from by
            rcases y.2 with ⟨a, ⟨x, rfl⟩, hax⟩
            exact ⟨x, hax⟩))
        map_rel_iff' := fun {x y} => by
          change (seg x).1 ≤ (seg y).1 ↔ x ≤ y
          constructor
          · intro hxy
            by_contra hlt
            have hyx : y < x := lt_of_not_ge hlt
            have : seg y < seg x := seg.map_rel_iff.mpr hyx
            exact not_lt_of_ge hxy this
          · intro hxy
            rcases eq_or_lt_of_le hxy with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (seg.map_rel_iff.mpr hlt) }
    rw [← Ordinal.type_toType α]
    exact (Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩).symm

/-- Disjoint union with `A < B` has order type `otp A + otp B`. -/
private lemma otp_union_of_lt {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A B : Set V} (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    otp (A ∪ B) = otp A + otp B := by
  classical
  let e : Sum.Lex ((· < ·) : A → A → Prop) ((· < ·) : B → B → Prop) ≃r
      ((· < ·) : (A ∪ B : Set V) → (A ∪ B : Set V) → Prop) :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨a.1, Or.inl a.2⟩
        | Sum.inr b => ⟨b.1, Or.inr b.2⟩
      invFun := fun x =>
        if h : x.1 ∈ A then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, x.2.resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hb : b.1 ∉ A := fun ha => lt_irrefl b.1 (hAB b.1 ha b.1 b.2)
          simp [hb]
      right_inv := fun x => by
        by_cases h : x.1 ∈ A <;> simp [h]
      map_rel_iff' := by
        intro s t
        cases s with
        | inl a =>
          cases t with
          | inl a' =>
            simp only [Sum.lex_inl_inl]
            rfl
          | inr b' =>
            constructor
            · intro _; exact Sum.Lex.sep a b'
            · intro _; exact hAB a.1 a.2 b'.1 b'.2
        | inr b =>
          cases t with
          | inl a' =>
            constructor
            · intro hlt
              exact False.elim (not_lt_of_ge (le_of_lt (hAB a'.1 a'.2 b.1 b.2)) hlt)
            · intro hlex
              cases hlex
          | inr b' =>
            simp only [Sum.lex_inr_inr]
            rfl }
  calc otp (A ∪ B)
      = Ordinal.type (Sum.Lex ((· < ·) : A → A → Prop) ((· < ·) : B → B → Prop)) :=
        (Ordinal.type_eq.mpr ⟨e⟩).symm
    _ = otp A + otp B := Ordinal.type_sum_lex _ _

/-- Splitting a well-ordered set at a cut `x` splits its order type as a sum. -/
private lemma otp_split_lt {V : Type} [LinearOrder V] [WellFoundedLT V]
    (A : Set V) (x : V) :
    otp {a ∈ A | a < x} + otp {a ∈ A | x ≤ a} = otp A := by
  have hun : {a ∈ A | a < x} ∪ {a ∈ A | x ≤ a} = A := by
    ext a
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_or_ge a x with hlt | hge
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hge⟩
  have heq := otp_union_of_lt (A := {a ∈ A | a < x}) (B := {a ∈ A | x ≤ a})
    (fun _ ha _ hb => lt_of_lt_of_le ha.2 hb.2)
  rw [hun] at heq
  exact heq.symm

private lemma otp_init_eq_typein {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} (a : A) :
    otp {x ∈ A | x < a.1} = Ordinal.typein ((· < ·) : A → A → Prop) a := by
  let e : Set.Iio a ≃o {x ∈ A | x < a.1} :=
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have h1 : typeLT (Set.Iio a) = Ordinal.typein ((· < ·) : A → A → Prop) a :=
    Ordinal.type_Iio_lt a
  rw [← h1]
  exact (Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩).symm

/-- If `β < otp A`, there is an element `x ∈ A` with `otp {a ∈ A | a < x} = β`. -/
private lemma exists_cut_of_lt_otp {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {β : Ordinal.{0}} (hβ : β < otp A) :
    ∃ x ∈ A, otp {a ∈ A | a < x} = β := by
  obtain ⟨⟨x, hx⟩, hval⟩ := Ordinal.typein_surj ((· < ·) : A → A → Prop) hβ
  exact ⟨x, hx, (otp_init_eq_typein ⟨x, hx⟩).trans hval⟩

/-- If every proper initial segment `{a ∈ A | a < x}` has order type `< β`, then `otp A ≤ β`. -/
private lemma otp_le_of_forall_init_lt {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {β : Ordinal.{0}} (h : ∀ x ∈ A, otp {a ∈ A | a < x} < β) :
    otp A ≤ β := by
  by_contra hlt
  have hβ : β < otp A := lt_of_not_ge hlt
  obtain ⟨x, hx, hEq⟩ := exists_cut_of_lt_otp hβ
  exact (ne_of_lt (h x hx)) hEq

/-- Removing a single element from a set of limit order type preserves order type. -/
private lemma otp_sdiff_singleton_of_isSuccLimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} (hlim : Order.IsSuccLimit (otp A)) (x : V) :
    otp (A \ {x}) = otp A := by
  by_cases hx : x ∈ A
  · have hsplit := otp_split_lt A x
    let L : Set V := {a ∈ A | a < x}
    let R : Set V := {a ∈ A | x < a}
    have hge : {a ∈ A | x ≤ a} = ({x} : Set V) ∪ R := by
      ext a
      constructor
      · rintro ⟨ha, hxa⟩
        rcases eq_or_lt_of_le hxa with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨ha, hlt⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨hx, le_rfl⟩
        · exact ⟨ha, le_of_lt hlt⟩
    have hge_otp : otp {a ∈ A | x ≤ a} = 1 + otp R := by
      rw [hge, otp_union_of_lt]
      · rw [otp_singleton]
      · intro a ha b hb
        rw [Set.mem_singleton_iff] at ha
        subst ha
        exact hb.2
    have hsdiff : A \ {x} = L ∪ R := by
      ext a
      constructor
      · rintro ⟨ha, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨ha, h⟩
        · exact Or.inr ⟨ha, h⟩
      · rintro (⟨ha, h⟩ | ⟨ha, h⟩)
        · exact ⟨ha, ne_of_lt h⟩
        · exact ⟨ha, ne_of_gt h⟩
    have hsdiff_otp : otp (A \ {x}) = otp L + otp R := by
      rw [hsdiff, otp_union_of_lt]
      intro a ha b hb
      exact lt_trans ha.2 hb.2
    have hR_inf : (ω : Ordinal.{0}) ≤ otp R := by
      by_contra hfin
      have hlt : otp R < ω := lt_of_not_ge hfin
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hlt
      have hsplit2 := hsplit
      rw [hge_otp, hn] at hsplit2
      have h1n : (1 : Ordinal.{0}) + (n : Ordinal.{0}) = (n : Ordinal.{0}) + 1 := by
        norm_cast
        omega
      have hsum : otp L + (1 + (n : Ordinal.{0})) = Order.succ (otp L + (n : Ordinal.{0})) := by
        rw [h1n, ← add_assoc, Order.succ_eq_add_one]
      rw [hsum] at hsplit2
      have hlt' : otp L + (n : Ordinal.{0}) < otp A := by
        rw [← hsplit2]
        exact Order.lt_succ _
      have hsucc := hlim.succ_lt hlt'
      exact lt_irrefl _ (hsplit2 ▸ hsucc)
    have h1R : 1 + otp R = otp R := by
      have hω : (1 : Ordinal.{0}) < ω := Ordinal.one_lt_omega0
      have hadd : (1 : Ordinal.{0}) + ω = ω := by
        have hp := Ordinal.isPrincipal_add_iff_add_left_eq_self.mp
          (Ordinal.isPrincipal_add_omega0_opow (1 : Ordinal.{0}))
        have h1 : (1 : Ordinal.{0}) < ω ^ (1 : Ordinal.{0}) := by
          rw [Ordinal.opow_one]; exact hω
        have := hp 1 h1
        rwa [Ordinal.opow_one] at this
      have hsub : ω + (otp R - ω) = otp R := Ordinal.add_sub_cancel_of_le hR_inf
      rw [← hsub, ← add_assoc, hadd]
    calc otp (A \ {x}) = otp L + otp R := hsdiff_otp
      _ = otp L + (1 + otp R) := by rw [h1R]
      _ = otp L + otp {a ∈ A | x ≤ a} := by rw [← hge_otp]
      _ = otp A := hsplit
  · rw [Set.sdiff_singleton_eq_self hx]

/-- Removing a finite set from a set of limit order type preserves order type. -/
private lemma otp_sdiff_finite_of_isSuccLimit {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A F : Set V} (hlim : Order.IsSuccLimit (otp A)) (hF : F.Finite) :
    otp (A \ F) = otp A := by
  refine Set.Finite.induction_on (s := F) hF (by simp) (fun {x s} _ _ ih => ?_)
  have hEq : A \ insert x s = (A \ s) \ {x} := by
    ext a; simp [and_comm, and_left_comm]
  rw [hEq]
  have hlim' : Order.IsSuccLimit (otp (A \ s)) := by rwa [ih]
  rw [otp_sdiff_singleton_of_isSuccLimit hlim' x, ih]

/-- Core union bound for additively indecomposable ordinals `ω ^ δ`. -/
private lemma otp_union_lt_omega0_opow :
    ∀ δ : Ordinal.{0}, ∀ {V : Type} [LinearOrder V] [WellFoundedLT V] (A B : Set V),
      otp A < ω ^ δ → otp B < ω ^ δ → otp (A ∪ B) < ω ^ δ := by
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero =>
    intro V _ _ A B hA hB
    rw [Ordinal.opow_zero, Order.lt_one_iff] at hA hB ⊢
    have hAe : A = ∅ := by
      by_contra hne
      exact (ne_of_gt (otp_pos_iff.mpr (Set.nonempty_iff_ne_empty.mpr hne))) hA
    have hBe : B = ∅ := by
      by_contra hne
      exact (ne_of_gt (otp_pos_iff.mpr (Set.nonempty_iff_ne_empty.mpr hne))) hB
    rw [hAe, hBe, Set.empty_union, otp_empty]
  | add_one η ih =>
    have hstep : ∀ s : ℕ, ∀ m k : ℕ, m + k = s →
        ∀ {V : Type} [LinearOrder V] [WellFoundedLT V] (A B : Set V),
          otp A < ω ^ η * m → otp B < ω ^ η * k → otp (A ∪ B) < ω ^ η * (m + k) := by
      intro s
      induction s using Nat.strong_induction_on with
      | h s ihs =>
        intro m k hmk V _ _ A B hA hB
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.cast_zero, mul_zero] at hA
          exact absurd hA (not_lt_of_ge zero_le)
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.cast_zero, mul_zero] at hB
          exact absurd hB (not_lt_of_ge zero_le)
        let S : Set V := {x ∈ A ∪ B | otp {a ∈ A | a < x} < ω ^ η ∧ otp {b ∈ B | b < x} < ω ^ η}
        let T : Set V := (A ∪ B) \ S
        have hS_le : otp S ≤ ω ^ η := by
          apply otp_le_of_forall_init_lt
          intro x hx
          have hsub : {c ∈ S | c < x} ⊆ {a ∈ A | a < x} ∪ {b ∈ B | b < x} := by
            intro c hc
            rcases hc.1.1 with hcA | hcB
            · exact Or.inl ⟨hcA, hc.2⟩
            · exact Or.inr ⟨hcB, hc.2⟩
          exact lt_of_le_of_lt (otp_mono hsub) (ih _ _ hx.2.1 hx.2.2)
        by_cases hTe : T = ∅
        · have hEq : A ∪ B = S := by
            ext x
            constructor
            · intro hx
              by_contra hxS
              have hxT : x ∈ T := ⟨hx, hxS⟩
              rw [hTe] at hxT
              exact hxT
            · intro hx; exact hx.1
          rw [hEq]
          have hpos : (0 : Ordinal.{0}) < ω ^ η := Ordinal.opow_pos η Ordinal.omega0_pos
          have h2le : (2 : Ordinal.{0}) ≤ ((m : Ordinal.{0}) + (k : Ordinal.{0})) := by
            norm_cast; omega
          have h12 : (1 : Ordinal.{0}) < 2 := by exact_mod_cast (show (1 : ℕ) < 2 by omega)
          have hlt2 : ω ^ η < ω ^ η * 2 := by
            simpa [mul_one] using (Ordinal.isNormal_mul_right hpos).strictMono h12
          exact lt_of_le_of_lt hS_le
            (lt_of_lt_of_le hlt2 ((Ordinal.isNormal_mul_right hpos).monotone h2le))
        · have hTne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hTe
          let x0 : V := WellFounded.min wellFounded_lt T hTne
          have hx0_mem : x0 ∈ T := WellFounded.min_mem wellFounded_lt T hTne
          have hx0_min : ∀ y ∈ T, x0 ≤ y := fun y hy =>
            le_of_not_gt (wellFounded_lt.not_lt_min T hy)
          have hST_lt : ∀ a ∈ S, ∀ b ∈ T, a < b := by
            intro a ha b hb
            by_contra hba
            have hle : b ≤ a := le_of_not_gt hba
            have hA' : otp {c ∈ A | c < b} < ω ^ η :=
              lt_of_le_of_lt (otp_mono (A := {c ∈ A | c < b}) (B := {c ∈ A | c < a})
                (fun c hc => ⟨hc.1, lt_of_lt_of_le hc.2 hle⟩)) ha.2.1
            have hB' : otp {c ∈ B | c < b} < ω ^ η :=
              lt_of_le_of_lt (otp_mono (A := {c ∈ B | c < b}) (B := {c ∈ B | c < a})
                (fun c hc => ⟨hc.1, lt_of_lt_of_le hc.2 hle⟩)) ha.2.2
            exact hb.2 ⟨hb.1, hA', hB'⟩
          have hun_eq : A ∪ B = S ∪ T := by
            ext x
            constructor
            · intro hx
              by_cases hxS : x ∈ S
              · exact Or.inl hxS
              · exact Or.inr ⟨hx, hxS⟩
            · rintro (hxS | ⟨hx, _⟩)
              · exact hxS.1
              · exact hx
          have hT_sub : T ⊆ {a ∈ A | x0 ≤ a} ∪ {b ∈ B | x0 ≤ b} := by
            intro y hy
            have hy_ge : x0 ≤ y := hx0_min y hy
            rcases hy.1 with hyA | hyB
            · exact Or.inl ⟨hyA, hy_ge⟩
            · exact Or.inr ⟨hyB, hy_ge⟩
          have hx0_fail : ω ^ η ≤ otp {a ∈ A | a < x0} ∨ ω ^ η ≤ otp {b ∈ B | b < x0} := by
            by_contra hboth
            have h1 : otp {a ∈ A | a < x0} < ω ^ η :=
              lt_of_not_ge (fun h => hboth (Or.inl h))
            have h2 : otp {b ∈ B | b < x0} < ω ^ η :=
              lt_of_not_ge (fun h => hboth (Or.inr h))
            exact hx0_mem.2 ⟨hx0_mem.1, h1, h2⟩
          have hT_lt : otp T < ω ^ η * ((m + k - 1 : ℕ) : Ordinal.{0}) := by
            rcases hx0_fail with hA0 | hB0
            · have hAtail : otp {a ∈ A | x0 ≤ a} < ω ^ η * ((m - 1 : ℕ) : Ordinal.{0}) := by
                have hsp := otp_split_lt A x0
                have hm1 : (m : Ordinal.{0}) = 1 + ((m - 1 : ℕ) : Ordinal.{0}) := by
                  norm_cast; omega
                rw [hm1, mul_add, mul_one] at hA
                have hle : ω ^ η + otp {a ∈ A | x0 ≤ a} ≤ otp A := by
                  rw [← hsp]
                  exact add_le_add_left hA0 _
                exact (Ordinal.isNormal_add_right (ω ^ η)).strictMono.lt_iff_lt.mp
                  (lt_of_le_of_lt hle hA)
              have hlt' : otp ({a ∈ A | x0 ≤ a} ∪ {b ∈ B | x0 ≤ b}) <
                  ω ^ η * (((m - 1 : ℕ) : Ordinal.{0}) + (k : Ordinal.{0})) :=
                ihs ((m - 1) + k) (by omega) (m - 1) k rfl _ _
                  hAtail (lt_of_le_of_lt (otp_mono (fun b hb => hb.1)) hB)
              have hcast : (((m - 1 : ℕ) : Ordinal.{0}) + (k : Ordinal.{0})) =
                  ((m + k - 1 : ℕ) : Ordinal.{0}) := by
                norm_cast; omega
              rw [hcast] at hlt'
              exact lt_of_le_of_lt (otp_mono hT_sub) hlt'
            · have hBtail : otp {b ∈ B | x0 ≤ b} < ω ^ η * ((k - 1 : ℕ) : Ordinal.{0}) := by
                have hsp := otp_split_lt B x0
                have hk1 : (k : Ordinal.{0}) = 1 + ((k - 1 : ℕ) : Ordinal.{0}) := by
                  norm_cast; omega
                rw [hk1, mul_add, mul_one] at hB
                have hle : ω ^ η + otp {b ∈ B | x0 ≤ b} ≤ otp B := by
                  rw [← hsp]
                  exact add_le_add_left hB0 _
                exact (Ordinal.isNormal_add_right (ω ^ η)).strictMono.lt_iff_lt.mp
                  (lt_of_le_of_lt hle hB)
              have hlt' : otp ({a ∈ A | x0 ≤ a} ∪ {b ∈ B | x0 ≤ b}) <
                  ω ^ η * ((m : Ordinal.{0}) + ((k - 1 : ℕ) : Ordinal.{0})) :=
                ihs (m + (k - 1)) (by omega) m (k - 1) rfl _ _
                  (lt_of_le_of_lt (otp_mono (fun a ha => ha.1)) hA) hBtail
              have hcast : ((m : Ordinal.{0}) + ((k - 1 : ℕ) : Ordinal.{0})) =
                  ((m + k - 1 : ℕ) : Ordinal.{0}) := by
                norm_cast; omega
              rw [hcast] at hlt'
              exact lt_of_le_of_lt (otp_mono hT_sub) hlt'
          rw [hun_eq, otp_union_of_lt hST_lt]
          have hsum_cast : (1 : Ordinal.{0}) + ((m + k - 1 : ℕ) : Ordinal.{0}) =
              (m : Ordinal.{0}) + (k : Ordinal.{0}) := by
            norm_cast; omega
          calc otp S + otp T
              ≤ ω ^ η + otp T := add_le_add_left hS_le _
            _ < ω ^ η + ω ^ η * ((m + k - 1 : ℕ) : Ordinal.{0}) :=
                (Ordinal.isNormal_add_right (ω ^ η)).strictMono hT_lt
            _ = ω ^ η * (1 + ((m + k - 1 : ℕ) : Ordinal.{0})) := by rw [mul_add, mul_one]
            _ = ω ^ η * ((m : Ordinal.{0}) + (k : Ordinal.{0})) := by rw [hsum_cast]
    intro V _ _ A B hA hB
    rw [Ordinal.opow_add, Ordinal.opow_one] at hA hB ⊢
    have hpos : (0 : Ordinal.{0}) < ω ^ η := Ordinal.opow_pos η Ordinal.omega0_pos
    have hA' : ∃ m : ℕ, otp A < ω ^ η * (m : Ordinal.{0}) := by
      have hdiv : otp A / ω ^ η < ω := (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mp hA
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hdiv
      refine ⟨m + 1, ?_⟩
      have hlt_m : otp A / ω ^ η < ((m + 1 : ℕ) : Ordinal.{0}) := by
        rw [hm]; norm_cast; omega
      exact (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mpr hlt_m
    have hB' : ∃ k : ℕ, otp B < ω ^ η * (k : Ordinal.{0}) := by
      have hdiv : otp B / ω ^ η < ω := (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mp hB
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hdiv
      refine ⟨k + 1, ?_⟩
      have hlt_k : otp B / ω ^ η < ((k + 1 : ℕ) : Ordinal.{0}) := by
        rw [hk]; norm_cast; omega
      exact (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mpr hlt_k
    obtain ⟨m, hm⟩ := hA'
    obtain ⟨k, hk⟩ := hB'
    have hlt := hstep (m + k) m k rfl A B hm hk
    have hmk_lt : ((m : Ordinal.{0}) + (k : Ordinal.{0})) < ω := by
      have : ((m : Ordinal.{0}) + (k : Ordinal.{0})) = ((m + k : ℕ) : Ordinal.{0}) := by norm_cast
      rw [this]
      exact Ordinal.natCast_lt_omega0 (m + k)
    exact lt_trans hlt ((Ordinal.isNormal_mul_right hpos).strictMono hmk_lt)
  | limit γ hlim ih =>
    intro V _ _ A B hA hB
    have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
    rw [hnorm.apply_of_isSuccLimit hlim] at hA hB ⊢
    obtain ⟨η1, hA1⟩ := (Ordinal.lt_iSup_iff).mp hA
    obtain ⟨η2, hB2⟩ := (Ordinal.lt_iSup_iff).mp hB
    let η : Ordinal.{0} := max η1.1 η2.1
    have hη_lt : η < γ := max_lt η1.2 η2.2
    have hA' : otp A < ω ^ η :=
      lt_of_lt_of_le hA1 (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_left _ _))
    have hB' : otp B < ω ^ η :=
      lt_of_lt_of_le hB2 (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_right _ _))
    have hAB := ih η hη_lt A B hA' hB'
    exact lt_of_lt_of_le hAB (Ordinal.le_iSup (fun x : Set.Iio γ => ω ^ x.1) ⟨η, hη_lt⟩)

/-- If `α = ω ^ δ` and `otp A = α`, removing any set `F` with `otp F < α` leaves `otp = α`. -/
private lemma otp_sdiff_eq_of_lt_opow {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A F : Set V} {δ : Ordinal.{0}} (hA : otp A = ω ^ δ) (hF : otp F < ω ^ δ) :
    otp (A \ F) = ω ^ δ := by
  classical
  apply le_antisymm
  · exact (otp_mono Set.sdiff_subset).trans_eq hA
  · by_contra hlt
    have h1 : otp (A \ F) < ω ^ δ := lt_of_not_ge hlt
    have hun : otp ((A \ F) ∪ F) < ω ^ δ := otp_union_lt_omega0_opow δ _ _ h1 hF
    have hsub : A ⊆ (A \ F) ∪ F := fun x hx =>
      if hxF : x ∈ F then Or.inr hxF else Or.inl ⟨hx, hxF⟩
    have hle := otp_mono hsub
    rw [hA] at hle
    exact not_lt_of_ge hle hun

/-- If `α = ω ^ δ` and `α ≤ otp (A ∪ B)`, then `α ≤ otp A` or `α ≤ otp B`. -/
private lemma opow_le_otp_union_cases {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A B : Set V} {δ : Ordinal.{0}} (h : ω ^ δ ≤ otp (A ∪ B)) :
    ω ^ δ ≤ otp A ∨ ω ^ δ ≤ otp B := by
  by_contra hboth
  have hA : otp A < ω ^ δ := lt_of_not_ge (fun ha => hboth (Or.inl ha))
  have hB : otp B < ω ^ δ := lt_of_not_ge (fun hb => hboth (Or.inr hb))
  exact not_lt_of_ge h (otp_union_lt_omega0_opow δ A B hA hB)

/-- Finite union of sets of order type `< ω ^ δ` has order type `< ω ^ δ`. -/
private lemma otp_biUnion_lt_opow_of_finite {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {J : Set I} (hJ : J.Finite) {C : I → Set V} {δ : Ordinal.{0}}
    (hC : ∀ i ∈ J, otp (C i) < ω ^ δ) :
    otp (⋃ i ∈ J, C i) < ω ^ δ := by
  revert hC
  refine Set.Finite.induction_on (s := J) hJ ?_ (fun {a s} _ _ ih => ?_)
  · intro _
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty, otp_empty]
    exact Ordinal.opow_pos δ Ordinal.omega0_pos
  · intro hC
    rw [Set.biUnion_insert]
    exact otp_union_lt_omega0_opow δ (C a) (⋃ i ∈ s, C i)
      (hC a (Set.mem_insert a s))
      (ih (fun i hi => hC i (Set.mem_insert_of_mem a hi)))

/-- An ordinal `< ω_ 1` has countable cardinality (`≤ ℵ₀`). -/
private lemma card_le_aleph0_of_lt_omega1 {γ : Ordinal.{0}} (hγ : γ < ω_ 1) :
    γ.card ≤ ℵ₀ := by
  have hord : γ < (ℵ_ 1).ord := by simpa [Ordinal.omega] using hγ
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hord)

private lemma omega0_lt_omega1 : (ω : Ordinal.{0}) < ω_ 1 := by
  have hord : (ω : Ordinal.{0}) < (ℵ_ 1).ord := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  rwa [Cardinal.ord_aleph] at hord

private lemma isSuccLimit_omega0_opow {δ : Ordinal.{0}} (hδ : 1 ≤ δ) :
    Order.IsSuccLimit (ω ^ δ) := by
  have hEq : (1 : Ordinal.{0}) + (δ - 1) = δ := Ordinal.add_sub_cancel_of_le hδ
  rw [← hEq, Ordinal.opow_add, Ordinal.opow_one]
  have hpos : (0 : Ordinal.{0}) < ω ^ (δ - 1) := Ordinal.opow_pos (δ - 1) Ordinal.omega0_pos
  exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hpos

end BasicOrdinals

section SchmidtRank

/-- A graph is rayless if it has no injective infinite path. -/
private def IsRayless {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

/-- Schmidt's inductive rayless rank predicate on vertex subsets. -/
private inductive Ranked {V : Type} (G : SimpleGraph V) : Set V → Prop
  | finite {A : Set V} : A.Finite → Ranked G A
  | split {A F : Set V} : F.Finite →
      (∀ C : (G.induce (A \ F)).ConnectedComponent, Ranked G (Subtype.val '' C.supp)) →
      Ranked G A

/-- `Ranked` is downward closed under subsets. -/
private lemma Ranked.mono {V : Type} {G : SimpleGraph V} {A B : Set V}
    (hBA : B ⊆ A) (hA : Ranked G A) : Ranked G B := by
  induction hA generalizing B with
  | finite hfin => exact Ranked.finite (hfin.subset hBA)
  | @split A F hF hC ih =>
    refine Ranked.split hF (fun D => ?_)
    obtain ⟨⟨x, hxB, hxF⟩, hxD⟩ := D.nonempty_supp
    let C : (G.induce (A \ F)).ConnectedComponent :=
      (G.induce (A \ F)).connectedComponentMk ⟨x, hBA hxB, hxF⟩
    refine ih C ?_
    rintro v ⟨⟨y, hyB, hyF⟩, hyD, rfl⟩
    have hreachB : (G.induce (B \ F)).Reachable ⟨x, hxB, hxF⟩ ⟨y, hyB, hyF⟩ :=
      SimpleGraph.ConnectedComponent.exact (hxD.trans hyD.symm)
    obtain ⟨p⟩ := hreachB
    let inc : G.induce (B \ F) →g G.induce (A \ F) :=
      ⟨fun z => ⟨z.1, hBA z.2.1, z.2.2⟩, fun h => h⟩
    have hreachA : (G.induce (A \ F)).Reachable ⟨x, hBA hxB, hxF⟩ ⟨y, hBA hyB, hyF⟩ :=
      ⟨p.map inc⟩
    refine ⟨⟨y, hBA hyB, hyF⟩, ?_, rfl⟩
    exact SimpleGraph.ConnectedComponent.sound hreachA.symm

/-- Distinct connected components of `G.induce U` have no edges between them. -/
private lemma not_adj_of_ne_component {V : Type} {G : SimpleGraph V} {U : Set V}
    {C1 C2 : (G.induce U).ConnectedComponent} (hne : C1 ≠ C2)
    {x y : V} (hx : x ∈ Subtype.val '' C1.supp) (hy : y ∈ Subtype.val '' C2.supp) :
    ¬ G.Adj x y := by
  rintro hadj
  rcases hx with ⟨⟨x', hx'U⟩, hx'C, rfl⟩
  rcases hy with ⟨⟨y', hy'U⟩, hy'C, rfl⟩
  have hreach : (G.induce U).Reachable ⟨x', hx'U⟩ ⟨y', hy'U⟩ :=
    SimpleGraph.Adj.reachable hadj
  have heq : (G.induce U).connectedComponentMk ⟨x', hx'U⟩ =
      (G.induce U).connectedComponentMk ⟨y', hy'U⟩ :=
    SimpleGraph.ConnectedComponent.sound hreach
  exact hne (hx'C.symm.trans (heq.trans hy'C))

/-- A walk in `G.induce U` whose support avoids `v` yields a walk in `G.induce (U \ {v})`. -/
private lemma reachable_sdiff_of_walk_not_mem {V : Type} {G : SimpleGraph V}
    {U : Set V} {v : V} {a b : U} (q : (G.induce U).Walk a b)
    (havoid : ∀ x ∈ q.support, x.1 ≠ v) :
    (G.induce (U \ {v})).Reachable
      ⟨a.1, a.2, havoid a q.start_mem_support⟩
      ⟨b.1, b.2, havoid b q.end_mem_support⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy q ih =>
    have hx : x.1 ≠ v := havoid x (by simp)
    have hq : ∀ w ∈ q.support, w.1 ≠ v := fun w hw => havoid w (by simp [hw])
    have hy : y.1 ≠ v := hq y q.start_mem_support
    have hstep : (G.induce (U \ {v})).Adj ⟨x.1, x.2, hx⟩ ⟨y.1, y.2, hy⟩ := hxy
    exact hstep.reachable.trans (ih hq)

/-- In a connected induced subgraph `U`, if `v ∈ U` and `D` is a connected component of `U \ {v}`,
then `v` has a neighbor in `D`. -/
private lemma exists_adj_in_component_of_connected {V : Type} {G : SimpleGraph V}
    {U : Set V} (hconn : (G.induce U).Connected) {v : V} (hv : v ∈ U)
    (D : (G.induce (U \ {v})).ConnectedComponent) :
    ∃ w ∈ Subtype.val '' D.supp, G.Adj v w := by
  classical
  obtain ⟨⟨z, hzU, hzv⟩, hzD⟩ := D.nonempty_supp
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨z, hzU⟩
  have aux : ∀ n : ℕ, ∀ (q : (G.induce U).Walk ⟨v, hv⟩ ⟨z, hzU⟩), q.length = n →
      ∃ w ∈ Subtype.val '' D.supp, G.Adj v w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hlen
      cases q with
      | nil =>
        exfalso
        exact hzv rfl
      | @cons _ b _ hvb q' =>
        by_cases hmem : (⟨v, hv⟩ : U) ∈ q'.support
        · let q'' := q'.dropUntil ⟨v, hv⟩ hmem
          have hlt : q''.length < n := by
            have h1 : q''.length ≤ q'.length :=
              SimpleGraph.Walk.length_dropUntil_le_length q' hmem
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          exact ih q''.length hlt q'' rfl
        · have havoid : ∀ x ∈ q'.support, x.1 ≠ v := by
            intro x hx hxv
            apply hmem
            have hxeq : x = ⟨v, hv⟩ := Subtype.ext hxv
            rwa [← hxeq]
          have hbne : b.1 ≠ v := havoid b q'.start_mem_support
          have hreach := reachable_sdiff_of_walk_not_mem q' havoid
          have hbD : (⟨b.1, b.2, hbne⟩ : ↑(U \ {v})) ∈ D.supp := by
            change (G.induce (U \ {v})).connectedComponentMk ⟨b.1, b.2, hbne⟩ = D
            exact (SimpleGraph.ConnectedComponent.sound hreach).trans hzD
          exact ⟨b.1, ⟨⟨b.1, b.2, hbne⟩, hbD, rfl⟩, hvb⟩
  exact aux p.length p rfl

/-- Schmidt (1983): Every rayless graph has a Schmidt rank on `Set.univ`. -/
private lemma ranked_of_rayless {V : Type} {G : SimpleGraph V} (hray : IsRayless G) :
    Ranked G Set.univ := by
  classical
  by_contra hunr
  have hstep_unr : ∀ (U : Set V) (F : Set V), ¬ Ranked G U → F.Finite →
      ∃ C : (G.induce (U \ F)).ConnectedComponent, ¬ Ranked G (Subtype.val '' C.supp) := by
    intro U F hU hF
    by_contra hall
    apply hU
    refine Ranked.split hF (fun C => ?_)
    by_contra hC
    exact hall ⟨C, hC⟩
  have hinf : ∀ U : Set V, ¬ Ranked G U → U.Nonempty := by
    intro U hU
    by_contra hempty
    have hEq : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    exact hU (hEq ▸ Ranked.finite Set.finite_empty)
  have hcomp_conn : ∀ (U : Set V) (C : (G.induce U).ConnectedComponent),
      (G.induce (Subtype.val '' C.supp)).Connected := by
    intro U C
    obtain ⟨⟨x0, hx0U⟩, hx0C⟩ := C.nonempty_supp
    refine { preconnected := fun a b => ?_,
             nonempty := ⟨⟨x0, ⟨⟨x0, hx0U⟩, hx0C, rfl⟩⟩⟩ }
    rcases a.2 with ⟨a', ha'C, ha'eq⟩
    rcases b.2 with ⟨b', hb'C, hb'eq⟩
    have hreach : (G.induce U).Reachable a' b' :=
      SimpleGraph.ConnectedComponent.exact (ha'C.trans hb'C.symm)
    obtain ⟨p⟩ := hreach
    have hlift : ∀ {u w : U} (q : (G.induce U).Walk u w) (huC : u ∈ C.supp),
        (G.induce (Subtype.val '' C.supp)).Reachable
          ⟨u.1, ⟨u, huC, rfl⟩⟩
          ⟨w.1, ⟨w, (SimpleGraph.ConnectedComponent.sound ⟨q.reverse⟩).trans huC, rfl⟩⟩ := by
      intro u w q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q' ih =>
        intro hxC
        have hyC : y ∈ C.supp :=
          (SimpleGraph.ConnectedComponent.sound hxy.symm.reachable).trans hxC
        have hstep : (G.induce (Subtype.val '' C.supp)).Adj
            ⟨x.1, ⟨x, hxC, rfl⟩⟩ ⟨y.1, ⟨y, hyC, rfl⟩⟩ := hxy
        exact hstep.reachable.trans (ih hyC)
    have hr := hlift p ha'C
    have ha_eq : (⟨a'.1, ⟨a', ha'C, rfl⟩⟩ : ↑(Subtype.val '' C.supp)) = a := Subtype.ext ha'eq
    have hb_eq : (⟨b'.1, ⟨b', by
      change (G.induce U).connectedComponentMk b' = C
      exact (SimpleGraph.ConnectedComponent.sound ⟨p.reverse⟩).trans ha'C, rfl⟩⟩ :
        ↑(Subtype.val '' C.supp)) = b := Subtype.ext hb'eq
    rwa [ha_eq, hb_eq] at hr
  let State := { p : V × Set V // p.1 ∈ p.2 ∧ (G.induce p.2).Connected ∧ ¬ Ranked G p.2 }
  have h0_exists : ∃ s : State, True := by
    obtain ⟨C0, hC0⟩ := hstep_unr Set.univ ∅ hunr Set.finite_empty
    have hne : (Subtype.val '' C0.supp).Nonempty := hinf _ hC0
    obtain ⟨v0, hv0⟩ := hne
    exact ⟨⟨(v0, Subtype.val '' C0.supp), hv0, hcomp_conn _ C0, hC0⟩, trivial⟩
  let s0 : State := Classical.choose h0_exists
  have hnext : ∀ s : State, ∃ s' : State,
      s'.1.2 ⊆ s.1.2 \ {s.1.1} ∧ G.Adj s.1.1 s'.1.1 := by
    intro s
    obtain ⟨D, hD⟩ := hstep_unr s.1.2 {s.1.1} s.2.2.2 (Set.finite_singleton s.1.1)
    obtain ⟨w, hwD, hadj⟩ := exists_adj_in_component_of_connected s.2.2.1 s.2.1 D
    have hsub : Subtype.val '' D.supp ⊆ s.1.2 \ {s.1.1} := by
      rintro x ⟨⟨x', hx'⟩, _, rfl⟩
      exact hx'
    exact ⟨⟨(w, Subtype.val '' D.supp), hwD, hcomp_conn _ D, hD⟩, hsub, hadj⟩
  let seq : ℕ → State := Nat.rec s0 (fun _ s => Classical.choose (hnext s))
  have hseq_sub : ∀ n, (seq (n + 1)).1.2 ⊆ (seq n).1.2 \ {(seq n).1.1} :=
    fun n => (Classical.choose_spec (hnext (seq n))).1
  have hseq_adj : ∀ n, G.Adj (seq n).1.1 (seq (n + 1)).1.1 :=
    fun n => (Classical.choose_spec (hnext (seq n))).2
  have hseq_mono : ∀ m n, m ≤ n → (seq n).1.2 ⊆ (seq m).1.2 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih =>
      exact Set.Subset.trans (Set.Subset.trans (hseq_sub k) Set.sdiff_subset) ih
  apply hray
  refine ⟨fun n => (seq n).1.1, ?_, hseq_adj⟩
  intro m n hmn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (seq n).1.1 ∈ (seq m).1.2 \ {(seq m).1.1} :=
      hseq_sub m (hseq_mono (m + 1) n hlt (seq n).2.1)
    exact hmem.2 hmn.symm
  · have hmem : (seq m).1.1 ∈ (seq n).1.2 \ {(seq n).1.1} :=
      hseq_sub n (hseq_mono (n + 1) m hgt (seq m).2.1)
    exact hmem.2 hmn

end SchmidtRank

section BaireZeroOne

/-- Cylinder set determined by a finite prefix `p : List Bool`. -/
private def Cyl (p : List Bool) : Set (ℕ → Bool) :=
  {X | ∀ i : Fin p.length, X i.1 = p[i.1]}

private lemma cyl_mono_prefix {p q : List Bool} (hpq : p <+: q) : Cyl q ⊆ Cyl p := by
  intro X hX i
  have hi : i.1 < q.length := lt_of_lt_of_le i.2 hpq.length_le
  have hget : p[i.1] = q[i.1] := List.IsPrefix.getElem hpq i.2
  rw [hget]
  exact hX ⟨i.1, hi⟩

/-- Open set in the Cantor cylinder topology on `ℕ → Bool`. -/
private def IsOpenC (V : Set (ℕ → Bool)) : Prop :=
  ∀ X ∈ V, ∃ p : List Bool, X ∈ Cyl p ∧ Cyl p ⊆ V

/-- Nowhere-dense set in the Cantor cylinder topology. -/
private def NowhereDenseC (S : Set (ℕ → Bool)) : Prop :=
  ∀ p : List Bool, ∃ q : List Bool, p <+: q ∧ Disjoint (Cyl q) S

/-- Meager set in the Cantor cylinder topology. -/
private def IsMeagerC (S : Set (ℕ → Bool)) : Prop :=
  ∃ f : ℕ → Set (ℕ → Bool), (∀ n, NowhereDenseC (f n)) ∧ S ⊆ ⋃ n, f n

/-- Property of Baire in the Cantor cylinder topology. -/
private def HasBaireC (E : Set (ℕ → Bool)) : Prop :=
  ∃ V : Set (ℕ → Bool), IsOpenC V ∧ IsMeagerC (symmDiff E V)

private lemma isMeagerC_empty : IsMeagerC ∅ :=
  ⟨fun _ => ∅, fun _ p => ⟨p, List.prefix_rfl, Set.disjoint_empty _⟩, by simp⟩

private lemma isMeagerC_subset {S T : Set (ℕ → Bool)} (hST : S ⊆ T) (hT : IsMeagerC T) :
    IsMeagerC S := by
  obtain ⟨f, hnd, hsub⟩ := hT
  exact ⟨f, hnd, Set.Subset.trans hST hsub⟩

private lemma isMeagerC_iUnion {f : ℕ → Set (ℕ → Bool)} (hf : ∀ n, IsMeagerC (f n)) :
    IsMeagerC (⋃ n, f n) := by
  choose g hnd hsub using hf
  refine ⟨fun k => g (Nat.unpair k).1 (Nat.unpair k).2, fun k => hnd _ _, ?_⟩
  intro X hX
  rcases Set.mem_iUnion.mp hX with ⟨n, hn⟩
  rcases Set.mem_iUnion.mp (hsub n hn) with ⟨m, hm⟩
  refine Set.mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
  simpa [Nat.unpair_pair] using hm

private lemma isMeagerC_union {S T : Set (ℕ → Bool)} (hS : IsMeagerC S) (hT : IsMeagerC T) :
    IsMeagerC (S ∪ T) := by
  have hEq : S ∪ T = ⋃ n : ℕ, (if n = 0 then S else T) := by
    ext X; simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, by simpa using h⟩
      · exact ⟨1, by simpa using h⟩
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · left; simpa [h0] using hn
      · right; simpa [h0] using hn
  rw [hEq]
  refine isMeagerC_iUnion (fun n => ?_)
  by_cases h0 : n = 0 <;> simp [h0, hS, hT]

/-- Baire Category Theorem for Cantor cylinders: `Set.univ` is not meager. -/
private lemma not_isMeagerC_univ : ¬ IsMeagerC Set.univ := by
  rintro ⟨f, hnd, huniv⟩
  have hstep : ∀ n (p : List Bool), ∃ q : List Bool,
      p <+: q ∧ p.length < q.length ∧ Disjoint (Cyl q) (f n) := by
    intro n p
    obtain ⟨q0, hpq0, hdisj⟩ := hnd n p
    let q := q0 ++ [false]
    refine ⟨q, hpq0.trans (List.prefix_append q0 [false]), ?_, ?_⟩
    · have h1 := hpq0.length_le
      simp only [q, List.length_append, List.length_singleton]
      omega
    · exact Disjoint.mono_left (cyl_mono_prefix (List.prefix_append q0 [false])) hdisj
  let p : ℕ → List Bool := Nat.rec [] (fun n cur => Classical.choose (hstep n cur))
  have hp_pref : ∀ n, p n <+: p (n + 1) := fun n => (Classical.choose_spec (hstep n (p n))).1
  have hp_lt : ∀ n, (p n).length < (p (n + 1)).length :=
    fun n => (Classical.choose_spec (hstep n (p n))).2.1
  have hp_disj : ∀ n, Disjoint (Cyl (p (n + 1))) (f n) :=
    fun n => (Classical.choose_spec (hstep n (p n))).2.2
  have hp_len : ∀ n, n ≤ (p n).length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => have := hp_lt k; omega
  have hp_pref_le : ∀ m n, m ≤ n → p m <+: p n := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_rfl
    | @step k _ ih => exact ih.trans (hp_pref k)
  let X : ℕ → Bool := fun i => (p (i + 1))[i]'(by have := hp_len (i + 1); omega)
  have hX_cyl : ∀ n, X ∈ Cyl (p n) := by
    intro n i
    change (p (i.1 + 1))[i.1]'(by have := hp_len (i.1 + 1); omega) = (p n)[i.1]
    rcases le_total (i.1 + 1) n with hle | hge
    · exact List.IsPrefix.getElem (hp_pref_le (i.1 + 1) n hle) (by have := hp_len (i.1 + 1); omega)
    · exact (List.IsPrefix.getElem (hp_pref_le n (i.1 + 1) hge) i.2).symm
  have hmem : X ∈ ⋃ n, f n := huniv (Set.mem_univ X)
  rcases Set.mem_iUnion.mp hmem with ⟨n, hn⟩
  exact Set.disjoint_left.mp (hp_disj n) (hX_cyl (n + 1)) hn

private lemma hasBaireC_of_isOpenC {V : Set (ℕ → Bool)} (hV : IsOpenC V) : HasBaireC V := by
  refine ⟨V, hV, ?_⟩
  rw [symmDiff_self]
  exact isMeagerC_empty

private lemma isOpenC_iUnion {f : ℕ → Set (ℕ → Bool)} (hf : ∀ n, IsOpenC (f n)) :
    IsOpenC (⋃ n, f n) := by
  intro X hX
  rcases Set.mem_iUnion.mp hX with ⟨n, hn⟩
  obtain ⟨p, hXp, hp⟩ := hf n X hn
  exact ⟨p, hXp, Set.Subset.trans hp (Set.subset_iUnion f n)⟩

private lemma hasBaireC_compl {E : Set (ℕ → Bool)} (hE : HasBaireC E) : HasBaireC Eᶜ := by
  obtain ⟨V, hV, hM⟩ := hE
  let W : Set (ℕ → Bool) := {X | ∃ p : List Bool, X ∈ Cyl p ∧ Disjoint (Cyl p) V}
  have hW_open : IsOpenC W := by
    rintro X ⟨p, hXp, hdisj⟩
    exact ⟨p, hXp, fun Y hYp => ⟨p, hYp, hdisj⟩⟩
  have hbd_nd : NowhereDenseC (Vᶜ \ W) := by
    intro p
    by_cases hhit : (Cyl p ∩ V).Nonempty
    · obtain ⟨X, hXp, hXV⟩ := hhit
      obtain ⟨r, hXr, hrV⟩ := hV X hXV
      let m := max p.length r.length
      let q : List Bool := List.ofFn (fun i : Fin m => X i.1)
      have hpq : p <+: q := by
        rw [List.prefix_iff_getElem]
        refine ⟨by simp [q, m], fun i hi => ?_⟩
        simp only [q, List.getElem_ofFn]
        exact (hXp ⟨i, hi⟩).symm
      have hrq : r <+: q := by
        rw [List.prefix_iff_getElem]
        refine ⟨by simp [q, m], fun i hi => ?_⟩
        simp only [q, List.getElem_ofFn]
        exact (hXr ⟨i, hi⟩).symm
      refine ⟨q, hpq, Set.disjoint_left.mpr (fun Y hYq hY => ?_)⟩
      exact hY.1 (hrV (cyl_mono_prefix hrq hYq))
    · have hdisj : Disjoint (Cyl p) V := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hhit)
      refine ⟨p, List.prefix_rfl, Set.disjoint_left.mpr (fun Y hYp hY => ?_)⟩
      exact hY.2 ⟨p, hYp, hdisj⟩
  have hbd_meager : IsMeagerC (Vᶜ \ W) :=
    ⟨fun _ => Vᶜ \ W, fun _ => hbd_nd, fun _ hx => Set.mem_iUnion.mpr ⟨0, hx⟩⟩
  refine ⟨W, hW_open, ?_⟩
  have hsub : symmDiff Eᶜ W ⊆ symmDiff E V ∪ (Vᶜ \ W) := by
    intro X hX
    have hVW_disj : Disjoint W V := by
      rw [Set.disjoint_left]
      rintro Y ⟨p, hYp, hdisj⟩ hYV
      exact Set.disjoint_left.mp hdisj hYp hYV
    rcases hX with ⟨hEc, hWn⟩ | ⟨hW, hEnc⟩
    · by_cases hXV : X ∈ V
      · exact Or.inl (Or.inr ⟨hXV, hEc⟩)
      · exact Or.inr ⟨hXV, hWn⟩
    · have hXE : X ∈ E := Classical.byContradiction hEnc
      have hXVn : X ∉ V := fun hXV => Set.disjoint_left.mp hVW_disj hW hXV
      exact Or.inl (Or.inl ⟨hXE, hXVn⟩)
  exact isMeagerC_subset hsub (isMeagerC_union hM hbd_meager)

private lemma hasBaireC_iUnion {f : ℕ → Set (ℕ → Bool)} (hf : ∀ n, HasBaireC (f n)) :
    HasBaireC (⋃ n, f n) := by
  choose V hVopen hM using hf
  refine ⟨⋃ n, V n, isOpenC_iUnion hVopen, ?_⟩
  have hsub : symmDiff (⋃ n, f n) (⋃ n, V n) ⊆ ⋃ n, symmDiff (f n) (V n) := by
    intro X hX
    rcases hX with ⟨hfX, hVn⟩ | ⟨hVX, hfn⟩
    · rcases Set.mem_iUnion.mp hfX with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, Or.inl ⟨hn, ?_⟩⟩
      intro hVnX
      exact hVn (Set.mem_iUnion.mpr ⟨n, hVnX⟩)
    · rcases Set.mem_iUnion.mp hVX with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hn, ?_⟩⟩
      intro hfnX
      exact hfn (Set.mem_iUnion.mpr ⟨n, hfnX⟩)
  exact isMeagerC_subset hsub (isMeagerC_iUnion hM)

private lemma hasBaireC_iInter {f : ℕ → Set (ℕ → Bool)} (hf : ∀ n, HasBaireC (f n)) :
    HasBaireC (⋂ n, f n) := by
  have hEq : (⋂ n, f n) = (⋃ n, (f n)ᶜ)ᶜ := by ext X; simp
  rw [hEq]
  exact hasBaireC_compl (hasBaireC_iUnion (fun n => hasBaireC_compl (hf n)))

private lemma hasBaireC_inter {A B : Set (ℕ → Bool)} (hA : HasBaireC A) (hB : HasBaireC B) :
    HasBaireC (A ∩ B) := by
  have hEq : A ∩ B = (Aᶜ ∪ Bᶜ)ᶜ := by ext X; simp
  have hun : HasBaireC (Aᶜ ∪ Bᶜ) := by
    have hEq2 : Aᶜ ∪ Bᶜ = ⋃ n : ℕ, (if n = 0 then Aᶜ else Bᶜ) := by
      ext X; simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (h | h)
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using h⟩
      · rintro ⟨n, hn⟩
        by_cases h0 : n = 0
        · left; simpa [h0] using hn
        · right; simpa [h0] using hn
    rw [hEq2]
    refine hasBaireC_iUnion (fun n => ?_)
    by_cases h0 : n = 0 <;> simp [h0, hasBaireC_compl hA, hasBaireC_compl hB]
  rw [hEq]
  exact hasBaireC_compl hun

private lemma hasBaireC_biUnion_countable {ι : Type} {S : Set ι} (hS : S.Countable)
    {f : ι → Set (ℕ → Bool)} (hf : ∀ i ∈ S, HasBaireC (f i)) :
    HasBaireC (⋃ i ∈ S, f i) := by
  by_cases hSe : S = ∅
  · subst hSe
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty]
    exact hasBaireC_of_isOpenC (fun _ h => False.elim h)
  · have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hSe
    obtain ⟨g, hg⟩ := hS.exists_eq_range hSne
    have hEq : (⋃ i ∈ S, f i) = ⋃ n : ℕ, f (g n) := by
      ext X
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨i, hi, hX⟩
        rw [hg] at hi
        rcases hi with ⟨n, rfl⟩
        exact ⟨n, hX⟩
      · rintro ⟨n, hX⟩
        exact ⟨g n, hg ▸ ⟨n, rfl⟩, hX⟩
    rw [hEq]
    exact hasBaireC_iUnion (fun n => hf (g n) (hg ▸ ⟨n, rfl⟩))

private lemma hasBaireC_coord (k : ℕ) : HasBaireC {X : ℕ → Bool | X k = true} := by
  refine hasBaireC_of_isOpenC ?_
  intro X hX
  let p : List Bool := List.ofFn (fun i : Fin (k + 1) => X i.1)
  refine ⟨p, ?_, ?_⟩
  · intro i
    exact (List.getElem_ofFn (f := fun j : Fin (k + 1) => X j.1) (h := by simpa [p] using i.2)).symm
  · intro Y hYp
    have hk : k < p.length := by simp [p]
    have hYk := hYp ⟨k, hk⟩
    have hget : p[k]'hk = X k :=
      List.getElem_ofFn (f := fun j : Fin (k + 1) => X j.1) (h := by simp)
    rw [hget] at hYk
    exact hYk.trans hX

private def patchPrefix (r : List Bool) (X : ℕ → Bool) : ℕ → Bool :=
  fun i => if h : i < r.length then r[i] else X i

private lemma nowhereDenseC_preimage_patch {p q : List Bool} (hlen : p.length = q.length)
    {S : Set (ℕ → Bool)} (hS : NowhereDenseC S) :
    NowhereDenseC {X | X ∈ Cyl q ∧ patchPrefix p X ∈ S} := by
  intro r
  by_cases hhit : (Cyl r ∩ Cyl q).Nonempty
  · obtain ⟨X0, hX0r, hX0q⟩ := hhit
    let m := max r.length q.length
    let p' : List Bool := List.ofFn (fun i : Fin m => patchPrefix p X0 i.1)
    obtain ⟨u, hp'u, hdisj⟩ := hS p'
    let v : List Bool := List.ofFn (fun i : Fin u.length =>
      if h : i.1 < q.length then q[i.1] else u[i.1])
    have hmu : m ≤ u.length := by
      have := hp'u.length_le
      simpa [p'] using this
    have hrv : r <+: v := by
      rw [List.prefix_iff_getElem]
      have hrm : r.length ≤ u.length := le_trans (le_max_left _ _) hmu
      refine ⟨by simp [v, hrm], fun i hi => ?_⟩
      simp only [v, List.getElem_ofFn]
      by_cases hiq : i < q.length
      · rw [dif_pos hiq]
        exact (hX0r ⟨i, hi⟩).symm.trans (hX0q ⟨i, hiq⟩)
      · rw [dif_neg hiq]
        have him : i < p'.length := by simp [p', m]; omega
        have hget := List.IsPrefix.getElem hp'u him
        rw [← hget]
        simp only [p', List.getElem_ofFn, patchPrefix, hlen, dif_neg hiq]
        exact (hX0r ⟨i, hi⟩).symm
    refine ⟨v, hrv, Set.disjoint_left.mpr (fun Y hYv hY => ?_)⟩
    have hpatch_u : patchPrefix p Y ∈ Cyl u := by
      intro i
      have hYv_i := hYv ⟨i.1, by simp [v]⟩
      simp only [v, List.getElem_ofFn] at hYv_i
      by_cases hip : i.1 < p.length
      · have hiq : i.1 < q.length := hlen ▸ hip
        have him : i.1 < p'.length := by simp [p', m]; omega
        have hget := List.IsPrefix.getElem hp'u him
        rw [← hget]
        simp only [p', List.getElem_ofFn, patchPrefix, dif_pos hip]
      · have hiq : ¬ i.1 < q.length := hlen ▸ hip
        rw [dif_neg hiq] at hYv_i
        simpa [patchPrefix, hip] using hYv_i
    exact Set.disjoint_left.mp hdisj hpatch_u hY.2
  · refine ⟨r, List.prefix_rfl, Set.disjoint_left.mpr (fun Y hYr hY => ?_)⟩
    exact hhit ⟨Y, hYr, hY.1⟩

private lemma isMeagerC_preimage_patch {p q : List Bool} (hlen : p.length = q.length)
    {S : Set (ℕ → Bool)} (hS : IsMeagerC S) :
    IsMeagerC {X | X ∈ Cyl q ∧ patchPrefix p X ∈ S} := by
  obtain ⟨f, hnd, hsub⟩ := hS
  refine ⟨fun n => {X | X ∈ Cyl q ∧ patchPrefix p X ∈ f n},
    fun n => nowhereDenseC_preimage_patch hlen (hnd n), ?_⟩
  intro X hX
  rcases Set.mem_iUnion.mp (hsub hX.2) with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n, hX.1, hn⟩

private lemma isMeagerC_preimage_flip {S : Set (ℕ → Bool)} (hS : IsMeagerC S) :
    IsMeagerC {X | (fun i => !X i) ∈ S} := by
  obtain ⟨f, hnd, hsub⟩ := hS
  refine ⟨fun n => {X | (fun i => !X i) ∈ f n}, fun n p => ?_, ?_⟩
  · obtain ⟨q, hpq, hdisj⟩ := hnd n (p.map Bool.not)
    refine ⟨q.map Bool.not, ?_, ?_⟩
    · rw [List.prefix_iff_getElem]
      refine ⟨by simpa using hpq.length_le, fun i hi => ?_⟩
      have hi' : i < (p.map Bool.not).length := by simpa using hi
      have hget := List.IsPrefix.getElem hpq hi'
      simp only [List.getElem_map] at hget ⊢
      rw [← hget, Bool.not_not]
    · refine Set.disjoint_left.mpr (fun X hXq hXf => ?_)
      have hflip : (fun i => !X i) ∈ Cyl q := by
        intro i
        have hi := hXq ⟨i.1, by simp⟩
        simp only [List.getElem_map] at hi
        change (!X i.1) = q[i.1]
        rw [hi, Bool.not_not]
      exact Set.disjoint_left.mp hdisj hflip hXf
  · intro X hX
    rcases Set.mem_iUnion.mp (hsub hX) with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩

private lemma isMeagerC_biUnion_finite {ι : Type} {Q : Set ι} (hQ : Q.Finite)
    {f : ι → Set (ℕ → Bool)} (hf : ∀ q ∈ Q, IsMeagerC (f q)) :
    IsMeagerC (⋃ q ∈ Q, f q) := by
  revert hf
  refine Set.Finite.induction_on (s := Q) hQ ?_ (fun {a s} _ _ ih => ?_)
  · intro _
    simp only [Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty]
    exact isMeagerC_empty
  · intro hf
    rw [Set.biUnion_insert]
    exact isMeagerC_union (hf a (Set.mem_insert a s))
      (ih (fun q hq => hf q (Set.mem_insert_of_mem a hq)))

/-- Baire Category 0-1 Law for tail sets in `ℕ → Bool`. -/
private lemma baire_tail_zero_or_one {E : Set (ℕ → Bool)} (hB : HasBaireC E)
    (htail : ∀ X Y : ℕ → Bool, (∃ N : ℕ, ∀ i ≥ N, X i = Y i) → (X ∈ E ↔ Y ∈ E)) :
    IsMeagerC E ∨ IsMeagerC Eᶜ := by
  obtain ⟨V, hVopen, hM⟩ := hB
  by_cases hVe : V = ∅
  · left
    subst hVe
    have hsub : E ⊆ symmDiff E ∅ := fun X hX => Or.inl ⟨hX, False.elim⟩
    exact isMeagerC_subset hsub hM
  · right
    obtain ⟨X0, hX0V⟩ := Set.nonempty_iff_ne_empty.mpr hVe
    obtain ⟨p, _, hpV⟩ := hVopen X0 hX0V
    have hp_meager : IsMeagerC (Cyl p \ E) := by
      refine isMeagerC_subset ?_ hM
      intro X hX
      exact Or.inr ⟨hpV hX.1, hX.2⟩
    have hall_q : ∀ q : List Bool, q.length = p.length → IsMeagerC (Cyl q \ E) := by
      intro q hqlen
      have hsub : Cyl q \ E ⊆ {X | X ∈ Cyl q ∧ patchPrefix p X ∈ Cyl p \ E} := by
        intro X hX
        refine ⟨hX.1, ?_, ?_⟩
        · intro i
          simp [patchPrefix, i.2]
        · intro hmem
          apply hX.2
          exact (htail X (patchPrefix p X) ⟨p.length, fun i hi => by
            simp [patchPrefix, not_lt_of_ge hi]⟩).mpr hmem
      exact isMeagerC_subset hsub (isMeagerC_preimage_patch hqlen.symm hp_meager)
    let Q := {q : List Bool | q.length = p.length}
    have hQfin : Q.Finite := by
      let f : (Fin p.length → Bool) → List Bool := fun g => List.ofFn g
      have hsub : Q ⊆ Set.range f := by
        intro q hq
        have hqlen : q.length = p.length := hq
        refine ⟨fun i => q[i.1]'(hqlen.symm ▸ i.2), ?_⟩
        apply List.ext_getElem
        · simp [f, hqlen]
        · intro i hi1 hi2
          simp [f]
      exact (Set.finite_range f).subset hsub
    have hcov : Eᶜ ⊆ ⋃ q ∈ Q, (Cyl q \ E) := by
      intro X hXc
      let q : List Bool := List.ofFn (fun i : Fin p.length => X i.1)
      refine Set.mem_iUnion₂.mpr ⟨q, by simp [Q, q], ?_, hXc⟩
      intro i
      exact (List.getElem_ofFn (f := fun j : Fin p.length => X j.1)
        (h := by simpa [q] using i.2)).symm
    exact isMeagerC_subset hcov (isMeagerC_biUnion_finite hQfin (fun q hq => hall_q q hq))

/-- Any subset of a countable well-ordered set whose selected elements have order type `≥ β`
(for `β < ω_ 1`) has the property of Baire in `ℕ → Bool`. -/
private lemma hasBaireC_otp_ge {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} (hA : A.Countable) (idx : V → ℕ) :
    ∀ β : Ordinal.{0}, β < ω_ 1 → ∀ B : Set V, B ⊆ A →
      HasBaireC {X : ℕ → Bool | β ≤ otp {v ∈ B | X (idx v) = true}} := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro _ B _
    have hEq : {X : ℕ → Bool | (0 : Ordinal.{0}) ≤ otp {v ∈ B | X (idx v) = true}} = Set.univ := by
      ext X; simp [zero_le]
    rw [hEq]
    exact hasBaireC_of_isOpenC (fun X _ => ⟨[], by simp [Cyl], by simp⟩)
  | add_one γ ih =>
    intro hlt B hBA
    have hγ : γ < ω_ 1 := lt_trans (Order.lt_succ γ) hlt
    have hEq : {X : ℕ → Bool | γ + 1 ≤ otp {v ∈ B | X (idx v) = true}} =
        ⋃ a ∈ B, ({X : ℕ → Bool | X (idx a) = true} ∩
          {X : ℕ → Bool | γ ≤ otp {v ∈ {u ∈ B | u < a} | X (idx v) = true}}) := by
      ext X
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro hge
        have hlt_otp : γ < otp {v ∈ B | X (idx v) = true} :=
          lt_of_lt_of_le (Order.lt_succ γ) (by simpa [Order.succ_eq_add_one] using hge)
        obtain ⟨a, ⟨haB, haX⟩, hcut⟩ := exists_cut_of_lt_otp hlt_otp
        refine ⟨a, haB, haX, ?_⟩
        have hset : {v ∈ {u ∈ B | u < a} | X (idx v) = true} =
            {v ∈ {v ∈ B | X (idx v) = true} | v < a} := by
          ext v; simp [and_comm, and_left_comm]
        change γ ≤ otp {v ∈ {u ∈ B | u < a} | X (idx v) = true}
        rw [hset, hcut]
      · rintro ⟨a, haB, haX, hge⟩
        have hset : {v ∈ {u ∈ B | u < a} | X (idx v) = true} =
            {v ∈ {v ∈ B | X (idx v) = true} | v < a} := by
          ext v; simp [and_comm, and_left_comm]
        change γ ≤ otp {v ∈ {u ∈ B | u < a} | X (idx v) = true} at hge
        rw [hset] at hge
        have hlt_otp : otp {v ∈ {v ∈ B | X (idx v) = true} | v < a} <
            otp {v ∈ B | X (idx v) = true} := by
          rw [otp_init_eq_typein (⟨a, haB, haX⟩ : {v ∈ B | X (idx v) = true})]
          exact Ordinal.typein_lt_type _ _
        change γ + 1 ≤ otp {v ∈ B | X (idx v) = true}
        rw [← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt (lt_of_le_of_lt hge hlt_otp)
    rw [hEq]
    refine hasBaireC_biUnion_countable (hA.mono hBA) (fun a _ => ?_)
    exact hasBaireC_inter (hasBaireC_coord (idx a))
      (ih hγ {u ∈ B | u < a} (fun u hu => hBA hu.1))
  | limit γ hlim ih =>
    intro hlt B hBA
    have hcard : γ.card ≤ ℵ₀ := card_le_aleph0_of_lt_omega1 hlt
    have hToType_cnt : Countable γ.ToType := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
      exact hcard
    let emb : γ.ToType → Ordinal.{0} := fun x =>
      Ordinal.typein ((· < ·) : γ.ToType → γ.ToType → Prop) x
    have hrange : Set.range emb = Set.Iio γ := by
      ext o
      constructor
      · rintro ⟨x, rfl⟩
        have := Ordinal.typein_lt_type ((· < ·) : γ.ToType → γ.ToType → Prop) x
        rwa [Ordinal.type_toType] at this
      · intro ho
        have ho' : o < Ordinal.type ((· < ·) : γ.ToType → γ.ToType → Prop) := by
          rwa [Ordinal.type_toType]
        exact Ordinal.typein_surj ((· < ·) : γ.ToType → γ.ToType → Prop) ho'
    have hIio_cnt : (Set.Iio γ).Countable := by
      rw [← hrange]
      exact @Set.countable_range _ _ hToType_cnt emb
    have hIio_ne : (Set.Iio γ).Nonempty := ⟨0, hlim.pos⟩
    obtain ⟨seq, hseq⟩ := hIio_cnt.exists_eq_range hIio_ne
    have hEq : {X : ℕ → Bool | γ ≤ otp {v ∈ B | X (idx v) = true}} =
        ⋂ n : ℕ, {X : ℕ → Bool | seq n ≤ otp {v ∈ B | X (idx v) = true}} := by
      ext X
      simp only [Set.mem_iInter]
      constructor
      · intro hge n
        have hn_lt : seq n < γ := by
          have : seq n ∈ Set.Iio γ := hseq ▸ ⟨n, rfl⟩
          exact this
        exact le_trans (le_of_lt hn_lt) hge
      · intro hall
        by_contra hnot
        have hlt_γ : otp {v ∈ B | X (idx v) = true} < γ := lt_of_not_ge hnot
        have hsucc_lt : Order.succ (otp {v ∈ B | X (idx v) = true}) < γ := hlim.succ_lt hlt_γ
        have hmem : Order.succ (otp {v ∈ B | X (idx v) = true}) ∈ Set.range seq := by
          rw [← hseq]; exact hsucc_lt
        obtain ⟨n, hn⟩ := hmem
        have hle : seq n ≤ otp {v ∈ B | X (idx v) = true} := hall n
        rw [hn] at hle
        exact not_lt_of_ge hle (Order.lt_succ _)
    rw [hEq]
    refine hasBaireC_iInter (fun n => ?_)
    have hn_lt : seq n < γ := by
      have : seq n ∈ Set.Iio γ := hseq ▸ ⟨n, rfl⟩
      exact this
    exact ih (seq n) hn_lt (lt_trans hn_lt hlt) B hBA

/-- Countable Halving Theorem: every partition of a countable additively indecomposable ordinal
`α = ω ^ δ < ω_ 1` into pieces of strictly smaller order type admits a 2-way index split where
both halves achieve order type `α`. -/
private lemma countable_halving {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {δ : Ordinal.{0}} (hαlt : ω ^ δ < ω_ 1)
    (hA : otp A = ω ^ δ) {C : I → Set V}
    (hcov : A ⊆ ⋃ i, C i) (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hsmall : ∀ i, otp (A ∩ C i) < ω ^ δ) :
    ∃ I₀ : Set I, ω ^ δ ≤ otp (A ∩ ⋃ i ∈ I₀, C i) ∧ ω ^ δ ≤ otp (A ∩ ⋃ i ∈ I₀ᶜ, C i) := by
  classical
  have hAcnt : A.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    have hcard : #A = (ω ^ δ).card := by
      rw [← hA, otp, Ordinal.card_type]
    rw [hcard]
    exact card_le_aleph0_of_lt_omega1 hαlt
  have hAcnt_inst : Countable A := hAcnt.to_subtype
  let active : Set I := {i | (A ∩ C i).Nonempty}
  have hact_cnt : active.Countable := by
    let f : A → I := fun a => Classical.choose (Set.mem_iUnion.mp (hcov a.2))
    have hsub : active ⊆ Set.range f := by
      rintro i ⟨v, hvA, hvCi⟩
      refine ⟨⟨v, hvA⟩, ?_⟩
      have hv_ch : v ∈ C (f ⟨v, hvA⟩) := Classical.choose_spec (Set.mem_iUnion.mp (hcov hvA))
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hv_ch hvCi
    exact (@Set.countable_range _ _ hAcnt_inst f).mono hsub
  have hact_ne : active.Nonempty := by
    have hAne : A.Nonempty := otp_pos_iff.mp (by rw [hA]; exact Ordinal.opow_pos δ Ordinal.omega0_pos)
    obtain ⟨v, hvA⟩ := hAne
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov hvA)
    exact ⟨i, v, hvA, hvi⟩
  obtain ⟨enum_surj, henum_eq⟩ := hact_cnt.exists_eq_range hact_ne
  have hex_n : ∀ v ∈ A, ∃ n : ℕ, v ∈ C (enum_surj n) := by
    intro v hvA
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov hvA)
    have hi : i ∈ active := ⟨v, hvA, hvi⟩
    rw [henum_eq] at hi
    obtain ⟨n, rfl⟩ := hi
    exact ⟨n, hvi⟩
  let idx : V → ℕ := fun v =>
    if hv : v ∈ A then Nat.find (hex_n v hv) else 0
  have hidx_mem : ∀ v ∈ A, v ∈ C (enum_surj (idx v)) := by
    intro v hvA
    simp only [idx, dif_pos hvA]
    exact Nat.find_spec (hex_n v hvA)
  have hidx_eq : ∀ u ∈ A, ∀ v ∈ A, ∀ i, u ∈ C i → v ∈ C i → idx u = idx v := by
    intro u hu v hv i hui hvi
    have hsame : ∀ w ∈ A, w ∈ C i → ∀ n, (w ∈ C (enum_surj n) ↔ enum_surj n = i) := by
      intro w _ hwi n
      constructor
      · intro hwn
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hwn hwi
      · intro heq; rwa [heq]
    simp only [idx, dif_pos hu, dif_pos hv]
    congr 1
    funext n
    exact propext ((hsame u hu hui n).trans (hsame v hv hvi n).symm)
  let E : Set (ℕ → Bool) := {X | ω ^ δ ≤ otp {v ∈ A | X (idx v) = true}}
  have hB : HasBaireC E := hasBaireC_otp_ge hAcnt idx (ω ^ δ) hαlt A Set.Subset.rfl
  have htail : ∀ X Y : ℕ → Bool, (∃ N : ℕ, ∀ k ≥ N, X k = Y k) → (X ∈ E ↔ Y ∈ E) := by
    intro X Y ⟨N, hN⟩
    have hdiff_lt : ∀ Z W : ℕ → Bool, (∀ k ≥ N, Z k = W k) →
        otp ({v ∈ A | Z (idx v) = true} \ {v ∈ A | W (idx v) = true}) < ω ^ δ := by
      intro Z W hZW
      have hsub : {v ∈ A | Z (idx v) = true} \ {v ∈ A | W (idx v) = true} ⊆
          ⋃ n ∈ ({k : ℕ | k < N} : Set ℕ), (A ∩ C (enum_surj n)) := by
        intro v hv
        have hvA : v ∈ A := hv.1.1
        have hltN : idx v < N := by
          by_contra hge
          have heq := hZW (idx v) (le_of_not_gt hge)
          exact hv.2 ⟨hvA, heq ▸ hv.1.2⟩
        exact Set.mem_iUnion₂.mpr ⟨idx v, hltN, hvA, hidx_mem v hvA⟩
      refine lt_of_le_of_lt (otp_mono hsub) ?_
      exact otp_biUnion_lt_opow_of_finite (Set.finite_lt_nat N) (fun n _ => hsmall (enum_surj n))
    constructor
    · intro hXE
      by_contra hYE
      have hYlt : otp {v ∈ A | Y (idx v) = true} < ω ^ δ := lt_of_not_ge hYE
      have hsub : {v ∈ A | X (idx v) = true} ⊆
          ({v ∈ A | X (idx v) = true} \ {v ∈ A | Y (idx v) = true}) ∪
          {v ∈ A | Y (idx v) = true} := fun v hv =>
        if h : v ∈ {v ∈ A | Y (idx v) = true} then Or.inr h else Or.inl ⟨hv, h⟩
      have hun := otp_union_lt_omega0_opow δ _ _ (hdiff_lt X Y hN) hYlt
      exact not_lt_of_ge hXE (lt_of_le_of_lt (otp_mono hsub) hun)
    · intro hYE
      by_contra hXE
      have hXlt : otp {v ∈ A | X (idx v) = true} < ω ^ δ := lt_of_not_ge hXE
      have hsub : {v ∈ A | Y (idx v) = true} ⊆
          ({v ∈ A | Y (idx v) = true} \ {v ∈ A | X (idx v) = true}) ∪
          {v ∈ A | X (idx v) = true} := fun v hv =>
        if h : v ∈ {v ∈ A | X (idx v) = true} then Or.inr h else Or.inl ⟨hv, h⟩
      have hun := otp_union_lt_omega0_opow δ _ _ (hdiff_lt Y X (fun k hk => (hN k hk).symm)) hXlt
      exact not_lt_of_ge hYE (lt_of_le_of_lt (otp_mono hsub) hun)
  have hcover_flip : ∀ X : ℕ → Bool, X ∈ E ∨ (fun k => !X k) ∈ E := by
    intro X
    have hun : {v ∈ A | X (idx v) = true} ∪ {v ∈ A | (!X (idx v)) = true} = A := by
      ext v
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        cases h : X (idx v)
        · exact Or.inr ⟨hv, by simp [h]⟩
        · exact Or.inl ⟨hv, h⟩
    have hge : ω ^ δ ≤ otp ({v ∈ A | X (idx v) = true} ∪ {v ∈ A | (!X (idx v)) = true}) := by
      rw [hun, hA]
    exact opow_le_otp_union_cases hge
  have hEc_meager : IsMeagerC Eᶜ := by
    rcases baire_tail_zero_or_one hB htail with hEm | hEcm
    · exfalso
      apply not_isMeagerC_univ
      have hsub : (Set.univ : Set (ℕ → Bool)) ⊆ E ∪ {X | (fun k => !X k) ∈ E} := fun X _ =>
        hcover_flip X
      exact isMeagerC_subset hsub (isMeagerC_union hEm (isMeagerC_preimage_flip hEm))
    · exact hEcm
  have hboth_ne : (E ∩ {X | (fun k => !X k) ∈ E}).Nonempty := by
    by_contra hempty
    apply not_isMeagerC_univ
    have hsub : (Set.univ : Set (ℕ → Bool)) ⊆ Eᶜ ∪ {X | (fun k => !X k) ∈ Eᶜ} := by
      intro X _
      by_cases h1 : X ∈ E
      · right
        intro h2
        exact hempty ⟨X, h1, h2⟩
      · exact Or.inl h1
    exact isMeagerC_subset hsub (isMeagerC_union hEc_meager (isMeagerC_preimage_flip hEc_meager))
  obtain ⟨X, hXE, hXflip⟩ := hboth_ne
  let I₀ : Set I := {i | ∃ v ∈ A, v ∈ C i ∧ X (idx v) = true}
  refine ⟨I₀, ?_, ?_⟩
  · refine le_trans hXE (otp_mono ?_)
    intro v ⟨hvA, hvX⟩
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov hvA)
    exact ⟨hvA, Set.mem_iUnion₂.mpr ⟨i, ⟨v, hvA, hvi, hvX⟩, hvi⟩⟩
  · refine le_trans hXflip (otp_mono ?_)
    intro v ⟨hvA, hvX⟩
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov hvA)
    refine ⟨hvA, Set.mem_iUnion₂.mpr ⟨i, ?_, hvi⟩⟩
    rintro ⟨u, huA, hui, huX⟩
    have hEq := hidx_eq u huA v hvA i hui hvi
    change (!X (idx v)) = true at hvX
    rw [← hEq, huX] at hvX
    simp at hvX

end BaireZeroOne

section StructuralCombinators

/-- Every rayless graph on a set of order type `α` contains an independent set of order type `≥ α`. -/
private def HasIndep (α : Ordinal.{0}) : Prop :=
  ∀ (V : Type) [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V) (A : Set V),
    IsRayless G → otp A = α → ∃ S ⊆ A, G.IsIndepSet S ∧ α ≤ otp S

/-- Every partition of a set of order type `α` into pieces of strictly smaller order type admits
a 2-way index split where both halves have order type `≥ α`. -/
private def HasHalving (α : Ordinal.{0}) : Prop :=
  ∀ (V I : Type) [LinearOrder V] [WellFoundedLT V] (A : Set V) (C : I → Set V),
    otp A = α → A ⊆ ⋃ i, C i → Pairwise (fun i j => Disjoint (C i) (C j)) →
    (∀ i, otp (A ∩ C i) < α) →
    ∃ I₀ : Set I, α ≤ otp (A ∩ ⋃ i ∈ I₀, C i) ∧ α ≤ otp (A ∩ ⋃ i ∈ I₀ᶜ, C i)

private lemma hasIndep_of_le {V : Type} [LinearOrder V] [WellFoundedLT V]
    {G : SimpleGraph V} {A : Set V} {α : Ordinal.{0}}
    (hI : HasIndep α) (hray : IsRayless G) (hle : α ≤ otp A) :
    ∃ S ⊆ A, G.IsIndepSet S ∧ α ≤ otp S := by
  obtain ⟨B, hBA, hB⟩ := exists_subset_otp_eq hle
  obtain ⟨S, hSB, hind, hS⟩ := hI V G B hray hB
  exact ⟨S, Set.Subset.trans hSB hBA, hind, hS⟩

private lemma hasHalving_of_le {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {δ : Ordinal.{0}} (hH : HasHalving (ω ^ δ))
    {C : I → Set V} (hle : ω ^ δ ≤ otp A) (hcov : A ⊆ ⋃ i, C i)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hsmall : ∀ i, otp (A ∩ C i) < ω ^ δ) :
    ∃ I₀ : Set I, ω ^ δ ≤ otp (A ∩ ⋃ i ∈ I₀, C i) ∧ ω ^ δ ≤ otp (A ∩ ⋃ i ∈ I₀ᶜ, C i) := by
  obtain ⟨B, hBA, hB⟩ := exists_subset_otp_eq hle
  have hBcov : B ⊆ ⋃ i, C i := Set.Subset.trans hBA hcov
  have hBsmall : ∀ i, otp (B ∩ C i) < ω ^ δ := fun i =>
    lt_of_le_of_lt (otp_mono (Set.inter_subset_inter_left (C i) hBA)) (hsmall i)
  obtain ⟨I₀, h1, h2⟩ := hH V I B C hB hBcov hdisj hBsmall
  exact ⟨I₀,
    le_trans h1 (otp_mono (Set.inter_subset_inter_left _ hBA)),
    le_trans h2 (otp_mono (Set.inter_subset_inter_left _ hBA))⟩

/-- Utility: given a subset `K ⊆ I`, restrict halving to `K`. -/
private lemma hasHalving_on_subset {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {δ : Ordinal.{0}} (hH : HasHalving (ω ^ δ))
    {C : I → Set V} (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hsmall : ∀ i, otp (A ∩ C i) < ω ^ δ) {K : Set I}
    (hK : ω ^ δ ≤ otp (A ∩ ⋃ i ∈ K, C i)) :
    ∃ K₀ ⊆ K, ω ^ δ ≤ otp (A ∩ ⋃ i ∈ K₀, C i) ∧ ω ^ δ ≤ otp (A ∩ ⋃ i ∈ K \ K₀, C i) := by
  let A' : Set V := A ∩ ⋃ i ∈ K, C i
  let C' : K → Set V := fun k => C k.1
  have hcov : A' ⊆ ⋃ k : K, C' k := by
    intro v ⟨_, hv⟩
    rcases Set.mem_iUnion₂.mp hv with ⟨i, hiK, hvi⟩
    exact Set.mem_iUnion.mpr ⟨⟨i, hiK⟩, hvi⟩
  have hdisj' : Pairwise (fun a b : K => Disjoint (C' a) (C' b)) := fun a b hab =>
    hdisj (fun heq => hab (Subtype.ext heq))
  have hsmall' : ∀ k : K, otp (A' ∩ C' k) < ω ^ δ := fun k =>
    lt_of_le_of_lt (otp_mono (A := A' ∩ C' k) (B := A ∩ C k.1) (fun _ hv => ⟨hv.1.1, hv.2⟩))
      (hsmall k.1)
  obtain ⟨S0, h1, h2⟩ := hasHalving_of_le hH hK hcov hdisj' hsmall'
  let K₀ : Set I := Subtype.val '' S0
  refine ⟨K₀, ?_, ?_, ?_⟩
  · rintro _ ⟨k, _, rfl⟩; exact k.2
  · refine le_trans h1 (otp_mono ?_)
    rintro v ⟨⟨hvA, _⟩, hvU⟩
    rcases Set.mem_iUnion₂.mp hvU with ⟨k, hkS, hvk⟩
    exact ⟨hvA, Set.mem_iUnion₂.mpr ⟨k.1, ⟨k, hkS, rfl⟩, hvk⟩⟩
  · refine le_trans h2 (otp_mono ?_)
    rintro v ⟨⟨hvA, _⟩, hvU⟩
    rcases Set.mem_iUnion₂.mp hvU with ⟨k, hkSc, hvk⟩
    refine ⟨hvA, Set.mem_iUnion₂.mpr ⟨k.1, ⟨k.2, ?_⟩, hvk⟩⟩
    rintro ⟨k', hk'S, hk'eq⟩
    exact hkSc ((Subtype.ext hk'eq) ▸ hk'S)

/-- `k`-Way Disjoint Hitting Lemma: given `k` sets `A j` of additively indecomposable order type
`ω ^ (δ j)` with `HasHalving`, and disjoint `C i` covering `⋃ j, A j` with every piece smaller
than `ω ^ (δ j)`, there exist pairwise disjoint index sets `J : Fin k → Set I` hitting every
`A j` with full order type `ω ^ (δ j)`. -/
private lemma k_way_disjoint_hitting :
    ∀ k : ℕ, ∀ {V I : Type} [LinearOrder V] [WellFoundedLT V]
      (δ : Fin k → Ordinal.{0}) (A : Fin k → Set V) (C : I → Set V),
      (∀ j, HasHalving (ω ^ δ j)) →
      (∀ j, ω ^ δ j ≤ otp (A j)) →
      (∀ j, A j ⊆ ⋃ i, C i) →
      Pairwise (fun i1 i2 => Disjoint (C i1) (C i2)) →
      (∀ j i, otp (A j ∩ C i) < ω ^ δ j) →
      ∃ J : Fin k → Set I,
        Pairwise (fun j1 j2 => Disjoint (J j1) (J j2)) ∧
        ∀ j, ω ^ δ j ≤ otp (A j ∩ ⋃ i ∈ J j, C i) := by
  intro k
  induction k with
  | zero =>
    intro V I _ _ δ A C _ _ _ _ _
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro V I _ _ δ A C hH hA hcov hdisj hsmall
    obtain ⟨J0, hJ0_disj, hJ0_hit⟩ := ih (fun j : Fin k => δ j.castSucc)
      (fun j : Fin k => A j.castSucc) C
      (fun j => hH j.castSucc) (fun j => hA j.castSucc) (fun j => hcov j.castSucc)
      hdisj (fun j i => hsmall j.castSucc i)
    let rest : Set I := (⋃ j : Fin k, J0 j)ᶜ
    -- Partition `A (Fin.last k)` according to `rest` and `J0 0, ..., J0 (k-1)`.
    have hcover_last : A (Fin.last k) ⊆
        (A (Fin.last k) ∩ ⋃ i ∈ rest, C i) ∪
        ⋃ j : Fin k, (A (Fin.last k) ∩ ⋃ i ∈ J0 j, C i) := by
      intro v hv
      obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov (Fin.last k) hv)
      by_cases hi : i ∈ ⋃ j : Fin k, J0 j
      · right
        rcases Set.mem_iUnion.mp hi with ⟨j, hij⟩
        exact Set.mem_iUnion.mpr ⟨j, hv, Set.mem_iUnion₂.mpr ⟨i, hij, hvi⟩⟩
      · left
        exact ⟨hv, Set.mem_iUnion₂.mpr ⟨i, hi, hvi⟩⟩
    have hlast_le : ω ^ δ (Fin.last k) ≤
        otp ((A (Fin.last k) ∩ ⋃ i ∈ rest, C i) ∪
          ⋃ j : Fin k, (A (Fin.last k) ∩ ⋃ i ∈ J0 j, C i)) :=
      le_trans (hA (Fin.last k)) (otp_mono hcover_last)
    rcases opow_le_otp_union_cases hlast_le with hrest_hit | hsome_hit
    · refine ⟨Fin.snoc J0 rest, ?_, ?_⟩
      · intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · exact absurd rfl hab
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact Set.disjoint_left.mpr (fun i hir hib => hir (Set.mem_iUnion.mpr ⟨b', hib⟩))
        · simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact Set.disjoint_left.mpr (fun i hia hir => hir (Set.mem_iUnion.mpr ⟨a', hia⟩))
        · simp only [Fin.snoc_castSucc]
          exact hJ0_disj (fun h => hab (congrArg Fin.castSucc h))
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa [Fin.snoc_last] using hrest_hit
        · simpa [Fin.snoc_castSucc] using hJ0_hit j'
    · -- Some `r : Fin k` has `J0 r` hitting `A (Fin.last k)` with full order type!
      have hex_r : ∃ r : Fin k, ω ^ δ (Fin.last k) ≤
          otp (A (Fin.last k) ∩ ⋃ i ∈ J0 r, C i) := by
        by_contra hnone
        have hall_lt : ∀ r : Fin k, otp (A (Fin.last k) ∩ ⋃ i ∈ J0 r, C i) <
            ω ^ δ (Fin.last k) := fun r =>
          lt_of_not_ge (fun h => hnone ⟨r, h⟩)
        have hfin : (Set.univ : Set (Fin k)).Finite := Set.finite_univ
        have hlt := otp_biUnion_lt_opow_of_finite hfin (C := fun r : Fin k =>
          A (Fin.last k) ∩ ⋃ i ∈ J0 r, C i) (fun r _ => hall_lt r)
        have heq : (⋃ r ∈ (Set.univ : Set (Fin k)), (A (Fin.last k) ∩ ⋃ i ∈ J0 r, C i)) =
            ⋃ r : Fin k, (A (Fin.last k) ∩ ⋃ i ∈ J0 r, C i) := by
          ext x; simp
        rw [heq] at hlt
        exact not_lt_of_ge hsome_hit hlt
      obtain ⟨r, hr_hit⟩ := hex_r
      -- Split `J0 r` in half on `A r.castSucc`!
      obtain ⟨K0, hK0_sub, hK0_hit, hK1_hit⟩ := hasHalving_on_subset (hH r.castSucc)
        hdisj (hsmall r.castSucc) (hJ0_hit r)
      have hcov_r : A (Fin.last k) ∩ ⋃ i ∈ J0 r, C i ⊆
          (A (Fin.last k) ∩ ⋃ i ∈ K0, C i) ∪ (A (Fin.last k) ∩ ⋃ i ∈ J0 r \ K0, C i) := by
        intro v ⟨hvA, hvU⟩
        rcases Set.mem_iUnion₂.mp hvU with ⟨i, hiJ, hvi⟩
        by_cases hiK : i ∈ K0
        · exact Or.inl ⟨hvA, Set.mem_iUnion₂.mpr ⟨i, hiK, hvi⟩⟩
        · exact Or.inr ⟨hvA, Set.mem_iUnion₂.mpr ⟨i, ⟨hiJ, hiK⟩, hvi⟩⟩
      have hcases := opow_le_otp_union_cases (le_trans hr_hit (otp_mono hcov_r))
      -- Choose `L_r` (for `r`) and `L_last` (for `last k`) as the two halves of `J0 r`.
      let chooseHalves : {p : Set I × Set I // p.1 ⊆ J0 r ∧ p.2 ⊆ J0 r ∧ Disjoint p.1 p.2 ∧
          ω ^ δ r.castSucc ≤ otp (A r.castSucc ∩ ⋃ i ∈ p.1, C i) ∧
          ω ^ δ (Fin.last k) ≤ otp (A (Fin.last k) ∩ ⋃ i ∈ p.2, C i)} :=
        if h : ω ^ δ (Fin.last k) ≤ otp (A (Fin.last k) ∩ ⋃ i ∈ K0, C i) then
          ⟨(J0 r \ K0, K0), Set.sdiff_subset, hK0_sub,
            Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb), hK1_hit, h⟩
        else
          ⟨(K0, J0 r \ K0), hK0_sub, Set.sdiff_subset,
            Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha), hK0_hit, hcases.resolve_left h⟩
      let Lr := chooseHalves.1.1
      let Llast := chooseHalves.1.2
      have hLr_sub : Lr ⊆ J0 r := chooseHalves.2.1
      have hLlast_sub : Llast ⊆ J0 r := chooseHalves.2.2.1
      have hL_disj : Disjoint Lr Llast := chooseHalves.2.2.2.1
      have hLr_hit : ω ^ δ r.castSucc ≤ otp (A r.castSucc ∩ ⋃ i ∈ Lr, C i) :=
        chooseHalves.2.2.2.2.1
      have hLlast_hit : ω ^ δ (Fin.last k) ≤ otp (A (Fin.last k) ∩ ⋃ i ∈ Llast, C i) :=
        chooseHalves.2.2.2.2.2
      let J' : Fin k → Set I := fun j => if j = r then Lr else J0 j
      refine ⟨Fin.snoc J' Llast, ?_, ?_⟩
      · intro a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
        · exact absurd rfl hab
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, J']
          by_cases hbr : b' = r
          · subst hbr; simp [hL_disj.symm]
          · simp only [if_neg hbr]
            exact Disjoint.mono_left hLlast_sub (hJ0_disj (Ne.symm hbr))
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, J']
          by_cases har : a' = r
          · subst har; simp [hL_disj]
          · simp only [if_neg har]
            exact Disjoint.mono_right hLlast_sub (hJ0_disj har)
        · simp only [Fin.snoc_castSucc, J']
          have hne' : a' ≠ b' := fun h => hab (congrArg Fin.castSucc h)
          have hsub_a : (if a' = r then Lr else J0 a') ⊆ J0 a' := by
            by_cases h : a' = r <;> simp [h, hLr_sub]
          have hsub_b : (if b' = r then Lr else J0 b') ⊆ J0 b' := by
            by_cases h : b' = r <;> simp [h, hLr_sub]
          exact Disjoint.mono hsub_a hsub_b (hJ0_disj hne')
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa [Fin.snoc_last] using hLlast_hit
        · simp only [Fin.snoc_castSucc, J']
          by_cases hjr : j' = r
          · subst hjr; simpa using hLr_hit
          · simpa [hjr] using hJ0_hit j'

/-- Finite-sum closure: if `A : Fin k → Set V` are ordered blocks (`A 0 < A 1 < ...`) of
additively indecomposable limit order types `ω ^ (δ j)` (`δ j ≥ 1`), and each `ω ^ (δ j)` satisfies
both `HasIndep` and `HasHalving`, then every rayless graph on `⋃ j, A j` admits an independent set
hitting every block `A j` with full order type `ω ^ (δ j)`. -/
private lemma hasIndep_blocks_of_indecomp :
    ∀ k : ℕ, ∀ {V : Type} [LinearOrder V] [WellFoundedLT V] {G : SimpleGraph V},
      IsRayless G → ∀ (U : Set V), Ranked G U →
      ∀ (δ : Fin k → Ordinal.{0}) (A : Fin k → Set V),
      (∀ j, 1 ≤ δ j) →
      (∀ j, HasIndep (ω ^ δ j)) →
      (∀ j, HasHalving (ω ^ δ j)) →
      (∀ j, A j ⊆ U) →
      (∀ j, ω ^ δ j ≤ otp (A j)) →
      ∃ S ⊆ ⋃ j, A j, G.IsIndepSet S ∧ ∀ j, ω ^ δ j ≤ otp (S ∩ A j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro V _ _ G hray U hR
    induction hR with
    | @finite U hUfin =>
      intro δ A hδ1 _ _ hAU hA
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨∅, Set.empty_subset _, by simp, fun j => Fin.elim0 j⟩
      · exfalso
        let j0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
        have hAfin : (A j0).Finite := hUfin.subset (hAU j0)
        have hlt : otp (A j0) < ω := by
          have hcard : #(A j0) < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hAfin
          have hord : otp (A j0) < (ℵ₀ : Cardinal.{0}).ord := by
            rw [Cardinal.lt_ord, otp, Ordinal.card_type]
            exact hcard
          simpa using hord
        have hle : ω ≤ ω ^ δ j0 := by
          simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos (hδ1 j0)
        exact not_lt_of_ge (le_trans hle (hA j0)) hlt
    | @split U F hF hC ihR =>
      intro δ A hδ1 hI hH hAU hA
      classical
      have hlim_opow : ∀ j, Order.IsSuccLimit (ω ^ δ j) := fun j =>
        isSuccLimit_omega0_opow (hδ1 j)
      -- Shrink each `A j` to exact order type `ω ^ δ j`, then delete `F` (preserving order type!).
      have hAf : ∀ j, ω ^ δ j ≤ otp (A j \ F) := by
        intro j
        obtain ⟨B, hBA, hB⟩ := exists_subset_otp_eq (hA j)
        have hlimB : Order.IsSuccLimit (otp B) := hB.symm ▸ hlim_opow j
        have hBsdiff := otp_sdiff_finite_of_isSuccLimit hlimB hF
        rw [hB] at hBsdiff
        exact hBsdiff.symm.le.trans (otp_mono (Set.sdiff_subset_sdiff hBA Set.Subset.rfl))
      let A' : Fin k → Set V := fun j => A j \ F
      let Comp := (G.induce (U \ F)).ConnectedComponent
      let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
      have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
        intro c1 c2 hne
        rw [Set.disjoint_left]
        rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq⟩
        have haeq : a1 = a2 := Subtype.ext hEq.symm
        subst haeq
        exact hne (ha1.symm.trans ha2)
      have hcov : ∀ j, A' j ⊆ ⋃ c : Comp, Cset c := by
        intro j v ⟨hvA, hvF⟩
        let c : Comp := (G.induce (U \ F)).connectedComponentMk ⟨v, hAU j hvA, hvF⟩
        exact Set.mem_iUnion.mpr ⟨c, ⟨⟨v, hAU j hvA, hvF⟩, rfl, rfl⟩⟩
      by_cases hbig : ∃ (c : Comp) (j : Fin k), ω ^ δ j ≤ otp (A' j ∩ Cset c)
      · obtain ⟨c, j0, hj0⟩ := hbig
        -- Partition `Fin k` into blocks hit by `c` vs blocks not hit by `c`.
        let M : Finset (Fin k) := Finset.univ.filter (fun j => ω ^ δ j ≤ otp (A' j ∩ Cset c))
        let N : Finset (Fin k) := Finset.univ.filter (fun j => ¬ ω ^ δ j ≤ otp (A' j ∩ Cset c))
        by_cases hMall : M = Finset.univ
        · -- `c` hits ALL `k` blocks: apply `ihR c` (strictly smaller Schmidt rank!).
          have hall : ∀ j, ω ^ δ j ≤ otp (A' j ∩ Cset c) := by
            intro j
            have hjM : j ∈ M := hMall ▸ Finset.mem_univ j
            exact (Finset.mem_filter.mp hjM).2
          obtain ⟨S, hSsub, hSind, hShit⟩ := ihR c δ (fun j => A' j ∩ Cset c) hδ1 hI hH
            (fun j => Set.inter_subset_right) hall
          refine ⟨S, Set.Subset.trans hSsub (Set.iUnion_mono (fun j =>
            Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)), hSind, fun j => ?_⟩
          exact le_trans (hShit j) (otp_mono (Set.inter_subset_inter_right S
            (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
        · -- Split into `M` (strictly fewer blocks, inside `Cset c`) and `N` (strictly fewer blocks, outside `Cset c`)!
          have hMcard_pos : 0 < M.card := Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
          have hdisjMN : Disjoint M N := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
          have hunMN : M ∪ N = Finset.univ := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, M, N,
              iff_true]; exact em _
          have hsum : M.card + N.card = k := by
            rw [← Finset.card_union_of_disjoint hdisjMN, hunMN, Finset.card_univ, Fintype.card_fin]
          have hNcard_lt : N.card < k := by omega
          have hNcard_pos : 0 < N.card := by
            by_contra hN0
            have hNe : N = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hNe, Finset.union_empty] at hunMN
            exact hMall hunMN
          have hMcard_lt : M.card < k := by omega
          let eM : Fin M.card ≃ M := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
          let eN : Fin N.card ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
          obtain ⟨SM, hSM_sub, hSM_ind, hSM_hit⟩ := ihk M.card hMcard_lt hray (Cset c) (hC c)
            (fun a => δ (eM a).1) (fun a => A' (eM a).1 ∩ Cset c)
            (fun a => hδ1 (eM a).1) (fun a => hI (eM a).1) (fun a => hH (eM a).1)
            (fun _ => Set.inter_subset_right)
            (fun a => (Finset.mem_filter.mp (eM a).2).2)
          have hN_hit : ∀ b : Fin N.card, ω ^ δ (eN b).1 ≤ otp (A' (eN b).1 \ Cset c) := by
            intro b
            let j := (eN b).1
            have hlt : otp (A' j ∩ Cset c) < ω ^ δ j :=
              lt_of_not_ge (Finset.mem_filter.mp (eN b).2).2
            obtain ⟨B, hBA', hB⟩ := exists_subset_otp_eq (hAf j)
            have hBint : otp (B ∩ Cset c) < ω ^ δ j :=
              lt_of_le_of_lt (otp_mono (Set.inter_subset_inter_left _ hBA')) hlt
            have hBsdiff := otp_sdiff_eq_of_lt_opow hB hBint
            have hsub : B \ (B ∩ Cset c) ⊆ A' j \ Cset c := fun v ⟨hvB, hvn⟩ =>
              ⟨hBA' hvB, fun hvc => hvn ⟨hvB, hvc⟩⟩
            exact hBsdiff.symm.le.trans (otp_mono hsub)
          obtain ⟨SN, hSN_sub, hSN_ind, hSN_hit⟩ := ihk N.card hNcard_lt hray ((U \ F) \ Cset c)
            (Ranked.mono (Set.Subset.trans Set.sdiff_subset Set.sdiff_subset) (Ranked.split hF hC))
            (fun b => δ (eN b).1) (fun b => A' (eN b).1 \ Cset c)
            (fun b => hδ1 (eN b).1) (fun b => hI (eN b).1) (fun b => hH (eN b).1)
            (fun b => Set.sdiff_subset_sdiff (Set.sdiff_subset_sdiff (hAU _) Set.Subset.rfl) Set.Subset.rfl)
            hN_hit
          -- Combine `SM ∪ SN`: zero edges between `Cset c` and `(U \ F) \ Cset c`!
          refine ⟨SM ∪ SN, ?_, ?_, ?_⟩
          · refine Set.union_subset ?_ ?_
            · exact Set.Subset.trans hSM_sub (Set.iUnion_subset (fun a =>
                Set.Subset.trans (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)
                  (Set.subset_iUnion A (eM a).1)))
            · exact Set.Subset.trans hSN_sub (Set.iUnion_subset (fun b =>
                Set.Subset.trans (Set.Subset.trans Set.sdiff_subset Set.sdiff_subset)
                  (Set.subset_iUnion A (eN b).1)))
          · have hSM_in_c : SM ⊆ Cset c := Set.Subset.trans hSM_sub
              (Set.iUnion_subset (fun _ => Set.inter_subset_right))
            have hSN_out_c : SN ⊆ (U \ F) \ Cset c := Set.Subset.trans hSN_sub
              (Set.iUnion_subset (fun b => Set.sdiff_subset_sdiff
                (Set.sdiff_subset_sdiff (hAU _) Set.Subset.rfl) Set.Subset.rfl))
            have hno_cross : ∀ x ∈ SM, ∀ y ∈ SN, ¬ G.Adj x y := by
              intro x hx y hy
              have hxc : x ∈ Cset c := hSM_in_c hx
              have hyUF : y ∈ U \ F := (hSN_out_c hy).1
              have hync : y ∉ Cset c := (hSN_out_c hy).2
              let cy : Comp := (G.induce (U \ F)).connectedComponentMk ⟨y, hyUF⟩
              have hne : c ≠ cy := by
                intro heq
                exact hync ⟨⟨y, hyUF⟩, heq.symm ▸ rfl, rfl⟩
              exact not_adj_of_ne_component hne hxc ⟨⟨y, hyUF⟩, rfl, rfl⟩
            intro x hx y hy hxy
            rcases hx with hxM | hxN <;> rcases hy with hyM | hyN
            · exact hSM_ind hxM hyM hxy
            · exact hno_cross x hxM y hyN
            · exact fun hadj => hno_cross y hyM x hxN hadj.symm
            · exact hSN_ind hxN hyN hxy
          · intro j
            by_cases hjM : j ∈ M
            · let a := eM.symm ⟨j, hjM⟩
              have ha_eq : (eM a).1 = j := by simp [a]
              have hsub : SM ∩ (A' j ∩ Cset c) ⊆ (SM ∪ SN) ∩ A j := fun v ⟨hv1, hv2⟩ =>
                ⟨Or.inl hv1, hv2.1.1⟩
              have hhit : ω ^ δ j ≤ otp (SM ∩ (A' j ∩ Cset c)) := by
                have := hSM_hit a
                rwa [ha_eq] at this
              exact le_trans hhit (otp_mono hsub)
            · have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h =>
                hjM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
              let b := eN.symm ⟨j, hjN⟩
              have hb_eq : (eN b).1 = j := by simp [b]
              have hsub : SN ∩ (A' j \ Cset c) ⊆ (SM ∪ SN) ∩ A j := fun v ⟨hv1, hv2⟩ =>
                ⟨Or.inr hv1, hv2.1.1⟩
              have hhit : ω ^ δ j ≤ otp (SN ∩ (A' j \ Cset c)) := by
                have := hSN_hit b
                rwa [hb_eq] at this
              exact le_trans hhit (otp_mono hsub)
      · -- Every component has strictly smaller order type in every block: apply `k_way_disjoint_hitting`!
        have hsmall : ∀ j c, otp (A' j ∩ Cset c) < ω ^ δ j := fun j c =>
          lt_of_not_ge (fun h => hbig ⟨c, j, h⟩)
        obtain ⟨J, hJ_disj, hJ_hit⟩ := k_way_disjoint_hitting k δ A' Cset hH hAf hcov hdisj hsmall
        have hpick : ∀ j : Fin k, ∃ S ⊆ A' j ∩ ⋃ c ∈ J j, Cset c,
            G.IsIndepSet S ∧ ω ^ δ j ≤ otp S := fun j =>
          hasIndep_of_le (hI j) hray (hJ_hit j)
        choose S hS_sub hS_ind hS_otp using hpick
        refine ⟨⋃ j, S j, ?_, ?_, ?_⟩
        · exact Set.iUnion_mono (fun j => Set.Subset.trans (hS_sub j)
            (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset))
        · intro x hx y hy hxy
          rcases Set.mem_iUnion.mp hx with ⟨j1, hx1⟩
          rcases Set.mem_iUnion.mp hy with ⟨j2, hy2⟩
          by_cases hjeq : j1 = j2
          · subst hjeq
            exact hS_ind j1 hx1 hy2 hxy
          · rcases Set.mem_iUnion₂.mp (hS_sub j1 hx1).2 with ⟨c1, hc1J, hxc1⟩
            rcases Set.mem_iUnion₂.mp (hS_sub j2 hy2).2 with ⟨c2, hc2J, hyc2⟩
            have hcne : c1 ≠ c2 := fun heq =>
              Set.disjoint_left.mp (hJ_disj hjeq) hc1J (heq ▸ hc2J)
            exact not_adj_of_ne_component hcne hxc1 hyc2
        · intro j
          have hsub : S j ⊆ (⋃ r, S r) ∩ A j := fun v hv =>
            ⟨Set.mem_iUnion.mpr ⟨j, hv⟩, (hS_sub j hv).1.1⟩
          exact le_trans (hS_otp j) (otp_mono hsub)

/-- Elementary diagonalization: any countable family of infinite sets contains pairwise disjoint
infinite subsets. -/
private lemma disjoint_infinite_subsets {T I : Type} [Countable T]
    {U : T → Set I} (hU : ∀ t, (U t).Infinite) :
    ∃ J : T → Set I, Pairwise (fun t1 t2 => Disjoint (J t1) (J t2)) ∧
      ∀ t, J t ⊆ U t ∧ (J t).Infinite := by
  classical
  by_cases hTe : IsEmpty T
  · exact ⟨fun t => isEmptyElim t, fun t => isEmptyElim t, fun t => isEmptyElim t⟩
  have hTne : Nonempty T := not_isEmpty_iff.mp hTe
  have hmk : #(T × ℕ) = #ℕ := by
    apply le_antisymm
    · rw [Cardinal.mk_nat]
      exact Cardinal.mk_le_aleph0
    · exact Cardinal.mk_le_of_injective (f := fun n : ℕ => (Classical.arbitrary T, n))
        (fun _ _ h => congrArg Prod.snd h)
  obtain ⟨enc0⟩ := Cardinal.eq.mp hmk.symm
  let enc : ℕ ≃ T × ℕ := enc0
  have hpick : ∀ (n : ℕ) (prev : Fin n → I), ∃ x ∈ U (enc n).1, ∀ m : Fin n, x ≠ prev m := by
    intro n prev
    have hfin : (Set.range prev).Finite := Set.finite_range prev
    have hne : (U (enc n).1 \ Set.range prev).Nonempty := ((hU (enc n).1).sdiff hfin).nonempty
    obtain ⟨x, hxU, hxn⟩ := hne
    exact ⟨x, hxU, fun m heq => hxn ⟨m, heq.symm⟩⟩
  let f : ℕ → I := WellFounded.fix Nat.lt_wfRel.wf (fun n ih =>
    Classical.choose (hpick n (fun m : Fin n => ih m.1 m.2)))
  have hf_spec : ∀ n, f n ∈ U (enc n).1 ∧ ∀ m < n, f n ≠ f m := by
    intro n
    have hEq : f n = Classical.choose (hpick n (fun m : Fin n => f m.1)) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf _ n
    rw [hEq]
    have hs := Classical.choose_spec (hpick n (fun m : Fin n => f m.1))
    exact ⟨hs.1, fun m hm => hs.2 ⟨m, hm⟩⟩
  have hf_inj : Function.Injective f := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hf_spec n).2 m hlt hmn.symm
    · exact (hf_spec m).2 n hgt hmn
  let J : T → Set I := fun t => {x | ∃ k : ℕ, f (enc.symm (t, k)) = x}
  refine ⟨J, ?_, ?_⟩
  · intro t1 t2 hne
    rw [Set.disjoint_left]
    rintro x ⟨k1, rfl⟩ ⟨k2, hEq⟩
    have h1 := enc.symm.injective (hf_inj hEq)
    exact hne (congrArg Prod.fst h1).symm
  · intro t
    refine ⟨?_, ?_⟩
    · rintro x ⟨k, rfl⟩
      have hmem := (hf_spec (enc.symm (t, k))).1
      simpa using hmem
    · let g : ℕ → I := fun k => f (enc.symm (t, k))
      have hg_inj : Function.Injective g := fun k1 k2 hk =>
        congrArg Prod.snd (enc.symm.injective (hf_inj hk))
      have hrg : Set.range g = J t := by
        ext x; simp [g, J]
      rw [← hrg]
      exact Set.infinite_range_of_injective hg_inj

end StructuralCombinators

section Omega1Thinning

/-- The canonical well-ordered type of order type `ω_ 1`. -/
private abbrev W1 := (ω_ 1 : Ordinal.{0}).ToType

private lemma w1_card : #W1 = ℵ_ 1 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

private instance w1Nonempty : Nonempty W1 := by
  by_contra hempty
  have h0 : #W1 = 0 := Cardinal.mk_eq_zero_iff.mpr (not_nonempty_iff.mp hempty)
  rw [w1_card] at h0
  exact (ne_of_gt (lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_aleph_one)) h0

private lemma w1_iic_countable (ξ : W1) : (Set.Iic ξ).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable]
  have hlt : Ordinal.typein ((· < ·) : W1 → W1 → Prop) ξ < ω_ 1 := by
    have := Ordinal.typein_lt_type ((· < ·) : W1 → W1 → Prop) ξ
    rwa [Ordinal.type_toType] at this
  have hIio : (Set.Iio ξ).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable]
    have hcard : #(Set.Iio ξ) = (Ordinal.typein ((· < ·) : W1 → W1 → Prop) ξ).card := by
      have h1 := Ordinal.type_Iio_lt ξ
      rw [← h1, Ordinal.card_type]
    rw [hcard]
    exact card_le_aleph0_of_lt_omega1 hlt
  have hEq : Set.Iic ξ = insert ξ (Set.Iio ξ) := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  rw [Cardinal.le_aleph0_iff_set_countable, hEq]
  exact hIio.insert ξ

private lemma w1_exists_gt_countable {S : Set W1} (hS : S.Countable) :
    ∃ γ : W1, ∀ x ∈ S, x < γ := by
  by_contra hnone
  have hcov : (Set.univ : Set W1) ⊆ ⋃ x ∈ S, Set.Iic x := by
    intro y _
    by_contra hnot
    apply hnone
    refine ⟨y, fun x hx => ?_⟩
    by_contra hge
    exact hnot (Set.mem_iUnion₂.mpr ⟨x, hx, le_of_not_gt hge⟩)
  have huniv_cnt : (Set.univ : Set W1).Countable :=
    (hS.biUnion (fun x _ => w1_iic_countable x)).mono hcov
  have hle : #W1 ≤ ℵ₀ := by
    rw [← Cardinal.mk_univ]
    exact Cardinal.le_aleph0_iff_set_countable.mpr huniv_cnt
  rw [w1_card] at hle
  exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph_one)

/-- 1D `ω_1`-Thinning Lemma with countable forbidden set: given `#P ≤ ℵ_ 1`, a countable set
`Avoid : Set I`, and injections `F p : W1 → I`, there exist strictly increasing `h p : W1 → W1`
such that `(p, γ) ↦ F p (h p γ)` is globally injective and avoids `Avoid`. -/
private lemma omega1_thin_1d_avoid {P I : Type} (hP : #P ≤ ℵ_ 1)
    (Avoid : Set I) (hAvoid : Avoid.Countable)
    (F : P → W1 → I) (hF : ∀ p, Function.Injective (F p)) :
    ∃ h : P → W1 → W1, (∀ p, StrictMono (h p)) ∧
      (∀ p γ, F p (h p γ) ∉ Avoid) ∧
      Function.Injective (fun q : P × W1 => F q.1 (h q.1 q.2)) := by
  classical
  have hP_emb : Nonempty (P ↪ W1) := by
    rw [← Cardinal.le_def, w1_card]
    exact hP
  obtain ⟨e⟩ := hP_emb
  let key : P × W1 → W1 ×ₗ (W1 ×ₗ W1) := fun q => toLex (max (e q.1) q.2, toLex (e q.1, q.2))
  have hkey_inj : Function.Injective key := by
    rintro ⟨p1, γ1⟩ ⟨p2, γ2⟩ hEq
    have h1 : (max (e p1) γ1, toLex (e p1, γ1)) = (max (e p2) γ2, toLex (e p2, γ2)) :=
      congrArg ofLex hEq
    have h2 : (e p1, γ1) = (e p2, γ2) := congrArg (fun z => ofLex z.2) h1
    exact Prod.ext (e.injective (congrArg (Prod.fst : W1 × W1 → W1) h2))
      (congrArg (Prod.snd : W1 × W1 → W1) h2)
  let R : P × W1 → P × W1 → Prop := InvImage (· < ·) key
  have hwf : WellFounded R := InvImage.wf key wellFounded_lt
  have hinit_cnt : ∀ q : P × W1, {q' : P × W1 | R q' q}.Countable := by
    intro q
    let ξ : W1 := max (e q.1) q.2
    have hsub : {q' : P × W1 | R q' q} ⊆ key ⁻¹' (Set.Iic ξ ×ˢ (Set.Iic ξ ×ˢ Set.Iic ξ)) := by
      intro q' hq'
      have hmax_le : max (e q'.1) q'.2 ≤ ξ := by
        have hlex := (Prod.lex_def (r := (· < ·)) (s := (· < ·))).mp hq'
        rcases hlex with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact ⟨hmax_le, le_trans (le_max_left _ _) hmax_le, le_trans (le_max_right _ _) hmax_le⟩
    have hprod_cnt : (Set.Iic ξ ×ˢ (Set.Iic ξ ×ˢ Set.Iic ξ)).Countable :=
      (w1_iic_countable ξ).prod ((w1_iic_countable ξ).prod (w1_iic_countable ξ))
    exact (hprod_cnt.preimage hkey_inj).mono hsub
  have hstep : ∀ (q : P × W1) (prev : ∀ q', R q' q → W1),
      ∃ δ : W1, F q.1 δ ∉ Avoid ∧
        (∀ q' (hq' : R q' q), F q.1 δ ≠ F q'.1 (prev q' hq')) ∧
        (∀ γ' < q.2, ∀ (hq' : R (q.1, γ') q), prev (q.1, γ') hq' < δ) := by
    intro q prev
    let Pred := {q' : P × W1 | R q' q}
    have hPred_cnt : Countable Pred := (hinit_cnt q).to_subtype
    let Used : Set I := Avoid ∪ Set.range (fun q' : Pred => F q'.1.1 (prev q'.1 q'.2))
    have hUsed_cnt : Used.Countable := hAvoid.union (@Set.countable_range _ _ hPred_cnt _)
    let Bad1 : Set W1 := (F q.1) ⁻¹' Used
    have hBad1_cnt : Bad1.Countable := hUsed_cnt.preimage (hF q.1)
    let Bad2 : Set W1 := Set.range (fun q' : Pred => prev q'.1 q'.2)
    have hBad2_cnt : Bad2.Countable := @Set.countable_range _ _ hPred_cnt _
    obtain ⟨δ, hδ⟩ := w1_exists_gt_countable (hBad1_cnt.union hBad2_cnt)
    refine ⟨δ, ?_, ?_, ?_⟩
    · intro hmem
      exact lt_irrefl δ (hδ δ (Or.inl (Or.inl hmem)))
    · intro q' hq' heq
      have hmem : δ ∈ Bad1 := Or.inr ⟨⟨q', hq'⟩, heq.symm⟩
      exact lt_irrefl δ (hδ δ (Or.inl hmem))
    · intro γ' _ hq'
      exact hδ (prev (q.1, γ') hq') (Or.inr ⟨⟨(q.1, γ'), hq'⟩, rfl⟩)
  let hpair : P × W1 → W1 := WellFounded.fix hwf (fun q ih => Classical.choose (hstep q ih))
  have hh_spec : ∀ q : P × W1,
      F q.1 (hpair q) ∉ Avoid ∧
      (∀ q', R q' q → F q.1 (hpair q) ≠ F q'.1 (hpair q')) ∧
      (∀ γ' < q.2, R (q.1, γ') q → hpair (q.1, γ') < hpair q) := by
    intro q
    have hEq : hpair q = Classical.choose (hstep q (fun q' _ => hpair q')) :=
      WellFounded.fix_eq hwf _ q
    rw [hEq]
    have hs := Classical.choose_spec (hstep q (fun q' _ => hpair q'))
    exact ⟨hs.1, fun q' hq' => hs.2.1 q' hq', fun γ' hγ' hq' => hs.2.2 γ' hγ' hq'⟩
  refine ⟨fun p γ => hpair (p, γ), ?_, fun p γ => (hh_spec (p, γ)).1, ?_⟩
  · intro p γ1 γ2 hlt
    have hR : R (p, γ1) (p, γ2) := by
      change Prod.Lex (· < ·) (· < ·)
        (max (e p) γ1, toLex (e p, γ1)) (max (e p) γ2, toLex (e p, γ2))
      rw [Prod.lex_def]
      rcases eq_or_lt_of_le (max_le_max_left (e p) (le_of_lt hlt)) with heq | hmlt
      · right
        refine ⟨heq, ?_⟩
        change Prod.Lex (· < ·) (· < ·) (e p, γ1) (e p, γ2)
        rw [Prod.lex_def]
        exact Or.inr ⟨rfl, hlt⟩
      · exact Or.inl hmlt
    exact (hh_spec (p, γ2)).2.2 γ1 hlt hR
  · intro q1 q2 hEq
    by_contra hne
    have hkne : key q1 ≠ key q2 := fun hk => hne (hkey_inj hk)
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · exact (hh_spec q2).2.1 q1 hlt hEq.symm
    · exact (hh_spec q1).2.1 q2 hgt hEq

/-- 1D `ω_1`-Thinning Lemma (empty forbidden set). -/
private lemma omega1_thin_1d {P I : Type} (hP : #P ≤ ℵ_ 1)
    (F : P → W1 → I) (hF : ∀ p, Function.Injective (F p)) :
    ∃ h : P → W1 → W1, (∀ p, StrictMono (h p)) ∧
      Function.Injective (fun q : P × W1 => F q.1 (h q.1 q.2)) := by
  obtain ⟨h, h1, _, h2⟩ := omega1_thin_1d_avoid hP ∅ Set.countable_empty F hF
  exact ⟨h, h1, h2⟩

end Omega1Thinning

section Class1AndClass2a

/-- Dynamic `ω`-way disjoint carving from `HasHalving (ω ^ δ)`: given any sequence `β : ℕ → Ordinal`
with `∀ n, β n < δ`, we carve pairwise disjoint index sets `J : ℕ → Set I` and strictly ordered
blocks `B : ℕ → Set V` (`B m < B n` for `m < n`) such that `B n ⊆ A ∩ ⋃ i ∈ J n, C i` and
`ω ^ β n ≤ otp (B n)`. -/
private lemma dynamic_omega_carving {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {δ : Ordinal.{0}} (hH : HasHalving (ω ^ δ))
    (β : ℕ → Ordinal.{0}) (hβ_lt : ∀ n, β n < δ)
    (hA_otp : ω ^ δ ≤ otp A)
    {C : I → Set V} (hcov : A ⊆ ⋃ i, C i)
    (hdisj : Pairwise (fun i1 i2 => Disjoint (C i1) (C i2)))
    (hsmall : ∀ i, otp (A ∩ C i) < ω ^ δ) :
    ∃ (J : ℕ → Set I) (B : ℕ → Set V),
      Pairwise (fun m n => Disjoint (J m) (J n)) ∧
      (∀ m n, m < n → ∀ x ∈ B m, ∀ y ∈ B n, x < y) ∧
      (∀ n, B n ⊆ A ∩ ⋃ i ∈ J n, C i) ∧
      (∀ n, ω ^ β n ≤ otp (B n)) := by
  classical
  let above : Option V → Set V := fun o =>
    match o with
    | none => A
    | some u => {v ∈ A | u < v}
  -- State at step `n`: `(R, bound)` with `ω ^ δ ≤ otp (above bound ∩ ⋃ i ∈ R, C i)`.
  let St := {p : Set I × Option V // ω ^ δ ≤ otp (above p.2 ∩ ⋃ i ∈ p.1, C i)}
  have hst0 : ω ^ δ ≤ otp (above none ∩ ⋃ i ∈ (Set.univ : Set I), C i) := by
    have hEq : above none ∩ ⋃ i ∈ (Set.univ : Set I), C i = A := by
      ext v
      simp only [above, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_univ, exists_true_left,
        and_iff_left_iff_imp]
      intro hv; exact Set.mem_iUnion.mp (hcov hv)
    rwa [hEq]
  let s0 : St := ⟨(Set.univ, none), hst0⟩
  have hstep : ∀ (n : ℕ) (s : St),
      ∃ (J : Set I) (B : Set V) (y : V) (s' : St),
        J ⊆ s.1.1 ∧ s'.1.1 ⊆ s.1.1 ∧ Disjoint J s'.1.1 ∧
        s'.1.2 = some y ∧
        B ⊆ above s.1.2 ∩ ⋃ i ∈ J, C i ∧
        (∀ x ∈ B, x < y) ∧
        ω ^ β n ≤ otp B := by
    intro n s
    let T : Set V := above s.1.2 ∩ ⋃ i ∈ s.1.1, C i
    have hT_ge : ω ^ δ ≤ otp T := s.2
    have hlt_opow : ω ^ β n < ω ^ δ :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (hβ_lt n)
    obtain ⟨y, hyT, hcut⟩ := exists_cut_of_lt_otp (lt_of_lt_of_le hlt_opow hT_ge)
    let L : Set V := {v ∈ T | v < y}
    let T' : Set V := {v ∈ T | y < v}
    have hL_otp : otp L = ω ^ β n := hcut
    have hT'_ge : ω ^ δ ≤ otp T' := by
      obtain ⟨U, hUT, hU⟩ := exists_subset_otp_eq hT_ge
      let Ule : Set V := {v ∈ U | v ≤ y}
      have hUle_lt : otp Ule < ω ^ δ := by
        have hsub : Ule ⊆ L ∪ {y} := fun v hv => by
          rcases eq_or_lt_of_le hv.2 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hUT hv.1, hlt⟩
        have h1lt : (1 : Ordinal.{0}) < ω ^ δ := by
          have h0lt : (0 : Ordinal.{0}) < δ := lt_of_le_of_lt zero_le (hβ_lt n)
          simpa [Ordinal.opow_zero] using
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h0lt
        have hun := otp_union_lt_omega0_opow δ L {y} (hL_otp.symm ▸ hlt_opow)
          ((otp_singleton y).symm ▸ h1lt)
        exact lt_of_le_of_lt (otp_mono hsub) hun
      have hUsdiff := otp_sdiff_eq_of_lt_opow hU hUle_lt
      have hsub : U \ Ule ⊆ T' := fun v ⟨hvU, hvn⟩ =>
        ⟨hUT hvU, lt_of_not_ge (fun hle => hvn ⟨hvU, hle⟩)⟩
      exact hUsdiff.symm.le.trans (otp_mono hsub)
    -- Notice `T' ⊆ {v ∈ A | y < v} ∩ ⋃ i ∈ s.1.1, C i`.
    have hT'_sub : T' ⊆ above (some y) ∩ ⋃ i ∈ s.1.1, C i := by
      intro v ⟨hvT, hvy⟩
      have hvAb : v ∈ above s.1.2 := hvT.1
      have hvA : v ∈ A := by
        cases hb : s.1.2 with
        | none => rw [hb] at hvAb; exact hvAb
        | some u => rw [hb] at hvAb; exact hvAb.1
      exact ⟨⟨hvA, hvy⟩, hvT.2⟩
    have hAb_ge : ω ^ δ ≤ otp (above (some y) ∩ ⋃ i ∈ s.1.1, C i) :=
      le_trans hT'_ge (otp_mono hT'_sub)
    have hsmall_y : ∀ i, otp (above (some y) ∩ C i) < ω ^ δ := fun i =>
      lt_of_le_of_lt (otp_mono (A := above (some y) ∩ C i) (B := A ∩ C i)
        (fun _ hv => ⟨hv.1.1, hv.2⟩)) (hsmall i)
    obtain ⟨K0, hK0_sub, hK0_ge, hK1_ge⟩ := hasHalving_on_subset hH hdisj hsmall_y hAb_ge
    -- One of `K0` or `s.1.1 \ K0` hits `L` with order type `ω ^ β n`!
    have hL_cov : L ⊆ (L ∩ ⋃ i ∈ K0, C i) ∪ (L ∩ ⋃ i ∈ s.1.1 \ K0, C i) := by
      intro v hvL
      rcases Set.mem_iUnion₂.mp hvL.1.2 with ⟨i, hiR, hvi⟩
      by_cases hiK : i ∈ K0
      · exact Or.inl ⟨hvL, Set.mem_iUnion₂.mpr ⟨i, hiK, hvi⟩⟩
      · exact Or.inr ⟨hvL, Set.mem_iUnion₂.mpr ⟨i, ⟨hiR, hiK⟩, hvi⟩⟩
    have hL_cases := opow_le_otp_union_cases (hL_otp.symm.le.trans (otp_mono hL_cov))
    rcases hL_cases with hK0L | hK1L
    · exact ⟨K0, L ∩ ⋃ i ∈ K0, C i, y, ⟨(s.1.1 \ K0, some y), hK1_ge⟩,
        hK0_sub, Set.sdiff_subset, Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha), rfl,
        fun v ⟨hvL, hvU⟩ => ⟨hvL.1.1, hvU⟩, fun _ hv => hv.1.2, hK0L⟩
    · exact ⟨s.1.1 \ K0, L ∩ ⋃ i ∈ s.1.1 \ K0, C i, y, ⟨(K0, some y), hK0_ge⟩,
        Set.sdiff_subset, hK0_sub, Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb), rfl,
        fun v ⟨hvL, hvU⟩ => ⟨hvL.1.1, hvU⟩, fun _ hv => hv.1.2, hK1L⟩
  let nextSt : ℕ → St → St := fun n s =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n s))))
  let seq : ℕ → St := Nat.rec s0 nextSt
  let J : ℕ → Set I := fun n => Classical.choose (hstep n (seq n))
  let B : ℕ → Set V := fun n => Classical.choose (Classical.choose_spec (hstep n (seq n)))
  let y : ℕ → V := fun n =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep n (seq n))))
  have hspec : ∀ n, J n ⊆ (seq n).1.1 ∧ (seq (n + 1)).1.1 ⊆ (seq n).1.1 ∧
      Disjoint (J n) (seq (n + 1)).1.1 ∧
      (seq (n + 1)).1.2 = some (y n) ∧
      B n ⊆ above (seq n).1.2 ∩ ⋃ i ∈ J n, C i ∧
      (∀ x ∈ B n, x < y n) ∧
      ω ^ β n ≤ otp (B n) := fun n =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep n (seq n)))))
  have hR_mono : ∀ m n, m ≤ n → (seq n).1.1 ⊆ (seq m).1.1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact Set.Subset.trans (hspec k).2.1 ih
  have habove_sub : ∀ o, above o ⊆ A := by
    intro o
    cases o with
    | none => exact Set.Subset.rfl
    | some u => exact fun _ hv => hv.1
  have hy_lt : ∀ m n, m < n → ∀ z ∈ B n, y m < z := by
    intro m n hmn
    have hstep_y : ∀ k, m + 1 ≤ k → ∀ v ∈ above (seq k).1.2, y m < v := by
      intro k hk
      induction hk with
      | refl =>
        intro v hv
        rw [(hspec m).2.2.2.1] at hv
        exact hv.2
      | @step r hmr ih =>
        intro v hv
        rw [(hspec r).2.2.2.1] at hv
        -- `y r` is strictly larger than all elements of `B r`, which is nonempty inside `above (seq r).1.2`!
        have hBne : (B r).Nonempty := otp_pos_iff.mp
          (lt_of_lt_of_le (Ordinal.opow_pos (β r) Ordinal.omega0_pos) (hspec r).2.2.2.2.2.2)
        obtain ⟨w, hw⟩ := hBne
        exact lt_trans (lt_trans (ih w ((hspec r).2.2.2.2.1 hw).1) ((hspec r).2.2.2.2.2.1 w hw)) hv.2
    intro z hz
    exact hstep_y n hmn z ((hspec n).2.2.2.2.1 hz).1
  refine ⟨J, B, ?_, ?_, ?_, fun n => (hspec n).2.2.2.2.2.2⟩
  · intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Disjoint.mono_right
        (Set.Subset.trans (hspec n).1 (hR_mono (m + 1) n hlt)) (hspec m).2.2.1
    · exact (Disjoint.mono_right
        (Set.Subset.trans (hspec m).1 (hR_mono (n + 1) m hgt)) (hspec n).2.2.1).symm
  · intro m n hmn x hx z hz
    exact lt_trans ((hspec m).2.2.2.2.2.1 x hx) (hy_lt m n hmn z hz)
  · intro n v hv
    exact ⟨habove_sub _ ((hspec n).2.2.2.2.1 hv).1, ((hspec n).2.2.2.2.1 hv).2⟩

private lemma otp_iUnion_fin_blocks {V : Type} [LinearOrder V] [WellFoundedLT V]
    {S : ℕ → Set V} (hS_lt : ∀ m n, m < n → ∀ x ∈ S m, ∀ y ∈ S n, x < y)
    {γ : Ordinal.{0}} (hS : ∀ n, γ ≤ otp (S n)) :
    ∀ N : ℕ, γ * (N : Ordinal.{0}) ≤ otp (⋃ n < N, S n) := by
  intro N
  induction N with
  | zero => simp [zero_le]
  | succ k ih =>
    have hEq : (⋃ n < k + 1, S n) = (⋃ n < k, S n) ∪ S k := by
      ext v
      simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨n, hn, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
        · exact Or.inl ⟨n, hlt, hv⟩
        · exact Or.inr hv
      · rintro (⟨n, hlt, hv⟩ | hv)
        · exact ⟨n, Nat.lt_succ_of_lt hlt, hv⟩
        · exact ⟨k, Nat.lt_succ_self k, hv⟩
    rw [hEq, otp_union_of_lt]
    · have hcast : ((k + 1 : ℕ) : Ordinal.{0}) = (k : Ordinal.{0}) + 1 := by norm_cast
      rw [hcast, mul_add, mul_one]
      exact add_le_add ih (hS k)
    · intro x hx y hy
      rcases Set.mem_iUnion₂.mp hx with ⟨n, hnk, hxn⟩
      exact hS_lt n k hnk x hxn y hy

/-- Class 1: Every countable additively indecomposable limit ordinal `ω ^ δ` (`1 ≤ δ < ω_ 1`)
satisfies `HasIndep`. -/
private lemma hasIndep_countable_opow :
    ∀ δ : Ordinal.{0}, 1 ≤ δ → δ < ω_ 1 → HasIndep (ω ^ δ) := by
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero => intro h1; exact absurd h1 (not_le_of_gt zero_lt_one)
  | add_one η ih =>
    intro _ hlt V _ _ G A hray hA
    have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
    have hη1_ge : 1 ≤ η + 1 := Order.one_le_iff_pos.mpr (add_pos_of_right zero_lt_one η)
    have hlim : Order.IsSuccLimit (ω ^ (η + 1)) := isSuccLimit_omega0_opow hη1_ge
    have hαlt : ω ^ (η + 1) < ω_ 1 :=
      Ordinal.isPrincipal_opow_omega 1 omega0_lt_omega1 hlt
    -- Induct on `Ranked G A`!
    revert hA
    induction hR with
    | @finite U hUfin =>
      intro hU
      exfalso
      have hcard : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
      have hord : otp U < ω := by
        have : otp U < (ℵ₀ : Cardinal.{0}).ord := by
          rw [Cardinal.lt_ord, otp, Ordinal.card_type]
          exact hcard
        simpa using this
      have hge : ω ≤ ω ^ (η + 1) := by
        simpa [Ordinal.opow_one] using
          Ordinal.opow_le_opow_right Ordinal.omega0_pos hη1_ge
      exact not_lt_of_ge (hU ▸ hge) hord
    | @split U F hF hC ihR =>
      intro hU
      classical
      have hUf : otp (U \ F) = ω ^ (η + 1) :=
        (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim) hF).trans hU
      let Comp := (G.induce (U \ F)).ConnectedComponent
      let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
      have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
        intro c1 c2 hne
        rw [Set.disjoint_left]
        rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq⟩
        exact hne (ha1.symm.trans ((Subtype.ext hEq.symm) ▸ ha2))
      have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
        Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
      by_cases hbig : ∃ c : Comp, ω ^ (η + 1) ≤ otp ((U \ F) ∩ Cset c)
      · obtain ⟨c, hc⟩ := hbig
        have hEq_c : otp (Cset c) = ω ^ (η + 1) := by
          apply le_antisymm
          · exact (otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU
          · exact le_trans hc (otp_mono Set.inter_subset_right)
        obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
        exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
      · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω ^ (η + 1) := fun c =>
          lt_of_not_ge (fun h => hbig ⟨c, h⟩)
        by_cases hη0 : η = 0
        · -- Base case `ω ^ 1 = ω`: pick one vertex from each nonempty component!
          subst hη0
          rw [zero_add, Ordinal.opow_one] at hUf hsmall ⊢
          have hpick : ∀ c : Comp, ∃ v ∈ (U \ F) ∩ Cset c, True := by
            intro c
            obtain ⟨⟨v, hvUF⟩, hvc⟩ := c.nonempty_supp
            exact ⟨v, ⟨hvUF, ⟨⟨v, hvUF⟩, hvc, rfl⟩⟩, trivial⟩
          let pt : Comp → V := fun c => Classical.choose (hpick c)
          have hpt_mem : ∀ c, pt c ∈ (U \ F) ∩ Cset c := fun c =>
            (Classical.choose_spec (hpick c)).1
          let S : Set V := Set.range pt
          have hS_sub : S ⊆ U := by
            rintro _ ⟨c, rfl⟩; exact (hpt_mem c).1.1
          have hS_ind : G.IsIndepSet S := by
            rintro _ ⟨c1, rfl⟩ _ ⟨c2, rfl⟩ hne
            have hcne : c1 ≠ c2 := fun h => hne (congrArg pt h)
            exact not_adj_of_ne_component hcne (hpt_mem c1).2 (hpt_mem c2).2
          have hS_inf : S.Infinite := by
            intro hSfin
            have hpt_inj : Function.Injective pt := by
              intro c1 c2 hEq
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) (hpt_mem c1).2 (hEq ▸ (hpt_mem c2).2)
            have hComp_fin : (Set.univ : Set Comp).Finite :=
              Set.Finite.of_finite_image (by simpa [Set.image_univ] using hSfin) (fun _ _ _ _ h => hpt_inj h)
            have hUF_lt : otp (U \ F) < ω ^ (1 : Ordinal.{0}) := by
              have hsub : U \ F ⊆ ⋃ c ∈ (Set.univ : Set Comp), ((U \ F) ∩ Cset c) := by
                intro v hv
                obtain ⟨c, hvc⟩ := Set.mem_iUnion.mp (hcov hv)
                exact Set.mem_iUnion₂.mpr ⟨c, Set.mem_univ c, hv, hvc⟩
              exact lt_of_le_of_lt (otp_mono hsub)
                (otp_biUnion_lt_opow_of_finite hComp_fin (fun c _ => by simpa [Ordinal.opow_one] using hsmall c))
            rw [Ordinal.opow_one, hUf] at hUF_lt
            exact lt_irrefl _ hUF_lt
          have hS_otp : ω ≤ otp S := by
            by_contra hlt_ω
            have hcard : #S < ℵ₀ := by
              have hord : otp S < (ℵ₀ : Cardinal.{0}).ord := by simpa using lt_of_not_ge hlt_ω
              rwa [Cardinal.lt_ord, otp, Ordinal.card_type] at hord
            exact hS_inf (Cardinal.lt_aleph0_iff_set_finite.mp hcard)
          exact ⟨S, hS_sub, hS_ind, hS_otp⟩
        · -- Inductive case `η ≥ 1`: apply `dynamic_omega_carving` with `β n = η` and `ih`!
          have hη1 : 1 ≤ η := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hη0)
          have hηlt : η < ω_ 1 := lt_trans (Order.lt_succ η) hlt
          have hIH : HasIndep (ω ^ η) := ih hη1 hηlt
          have hH : HasHalving (ω ^ (η + 1)) := fun V' I' _ _ A' C' hA' hcov' hdisj' hsm' =>
            countable_halving hαlt hA' hcov' hdisj' hsm'
          obtain ⟨J, B, hJ_disj, hB_lt, hB_sub, hB_otp⟩ := dynamic_omega_carving hH
            (fun _ => η) (fun _ => Order.lt_succ η) hUf.ge hcov hdisj hsmall
          have hpick : ∀ n : ℕ, ∃ S ⊆ B n, G.IsIndepSet S ∧ ω ^ η ≤ otp S := fun n =>
            hasIndep_of_le hIH hray (hB_otp n)
          choose S hS_sub hS_ind hS_otp using hpick
          refine ⟨⋃ n, S n, ?_, ?_, ?_⟩
          · exact Set.iUnion_subset (fun n => Set.Subset.trans (hS_sub n)
              (Set.Subset.trans (hB_sub n) (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
          · intro x hx y hy hxy
            rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
            rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
            by_cases hmn : m = n
            · subst hmn; exact hS_ind m hxm hyn hxy
            · rcases Set.mem_iUnion₂.mp (hB_sub m (hS_sub m hxm)).2 with ⟨c1, hc1, hxc1⟩
              rcases Set.mem_iUnion₂.mp (hB_sub n (hS_sub n hyn)).2 with ⟨c2, hc2, hyc2⟩
              have hcne : c1 ≠ c2 := fun heq =>
                Set.disjoint_left.mp (hJ_disj hmn) hc1 (heq ▸ hc2)
              exact not_adj_of_ne_component hcne hxc1 hyc2
          · rw [Ordinal.opow_add, Ordinal.opow_one]
            by_contra hlt_prod
            have hpos : (0 : Ordinal.{0}) < ω ^ η := Ordinal.opow_pos η Ordinal.omega0_pos
            have hdiv : otp (⋃ n, S n) / ω ^ η < ω :=
              (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mp (lt_of_not_ge hlt_prod)
            obtain ⟨N, hN⟩ := Ordinal.lt_omega0.mp hdiv
            have hlt_N1 : otp (⋃ n, S n) < ω ^ η * ((N + 1 : ℕ) : Ordinal.{0}) := by
              apply (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mpr
              rw [hN]; norm_cast; omega
            have hge_N1 : ω ^ η * ((N + 1 : ℕ) : Ordinal.{0}) ≤ otp (⋃ n, S n) :=
              le_trans (otp_iUnion_fin_blocks (fun m n hmn x hx y hy =>
                hB_lt m n hmn x (hS_sub m hx) y (hS_sub n hy)) hS_otp (N + 1))
                (otp_mono (Set.iUnion₂_subset (fun n _ => Set.subset_iUnion S n)))
            exact not_lt_of_ge hge_N1 hlt_N1
  | limit γ hlim ih =>
    intro _ hlt V _ _ G A hray hA
    have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
    have hγ_pos : (0 : Ordinal.{0}) < γ := hlim.pos
    have hlim_opow : Order.IsSuccLimit (ω ^ γ) :=
      isSuccLimit_omega0_opow (Order.one_le_iff_pos.mpr hγ_pos)
    have hαlt : ω ^ γ < ω_ 1 :=
      Ordinal.isPrincipal_opow_omega 1 omega0_lt_omega1 hlt
    have hcard : γ.card ≤ ℵ₀ := card_le_aleph0_of_lt_omega1 hlt
    have hToType_cnt : Countable γ.ToType := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
      exact hcard
    let emb : γ.ToType → Ordinal.{0} := fun x =>
      Ordinal.typein ((· < ·) : γ.ToType → γ.ToType → Prop) x
    have hrange : Set.range emb = Set.Iio γ := by
      ext o
      constructor
      · rintro ⟨x, rfl⟩
        have := Ordinal.typein_lt_type ((· < ·) : γ.ToType → γ.ToType → Prop) x
        rwa [Ordinal.type_toType] at this
      · intro ho
        exact Ordinal.typein_surj ((· < ·) : γ.ToType → γ.ToType → Prop)
          (by rwa [Ordinal.type_toType])
    have hIio_cnt : (Set.Iio γ).Countable := hrange ▸ @Set.countable_range _ _ hToType_cnt emb
    have hIio_ne : (Set.Iio γ).Nonempty := ⟨0, hγ_pos⟩
    obtain ⟨seq0, hseq0⟩ := hIio_cnt.exists_eq_range hIio_ne
    let β : ℕ → Ordinal.{0} := fun n => seq0 n + 1
    have hβ_lt : ∀ n, β n < γ := fun n => by
      have hn : seq0 n ∈ Set.Iio γ := hseq0 ▸ ⟨n, rfl⟩
      exact hlim.succ_lt hn
    have hβ_ge1 : ∀ n, 1 ≤ β n := fun n =>
      Order.one_le_iff_pos.mpr (add_pos_of_right zero_lt_one (seq0 n))
    revert hA
    induction hR with
    | @finite U hUfin =>
      intro hU
      exfalso
      have hcardU : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
      have hord : otp U < ω := by
        have : otp U < (ℵ₀ : Cardinal.{0}).ord := by
          rw [Cardinal.lt_ord, otp, Ordinal.card_type]
          exact hcardU
        simpa using this
      have hge : ω ≤ ω ^ γ := by
        simpa [Ordinal.opow_one] using
          Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.one_le_iff_pos.mpr hγ_pos)
      exact not_lt_of_ge (hU ▸ hge) hord
    | @split U F hF hC ihR =>
      intro hU
      classical
      have hUf : otp (U \ F) = ω ^ γ :=
        (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim_opow) hF).trans hU
      let Comp := (G.induce (U \ F)).ConnectedComponent
      let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
      have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
        intro c1 c2 hne
        rw [Set.disjoint_left]
        rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq⟩
        exact hne (ha1.symm.trans ((Subtype.ext hEq.symm) ▸ ha2))
      have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
        Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
      by_cases hbig : ∃ c : Comp, ω ^ γ ≤ otp ((U \ F) ∩ Cset c)
      · obtain ⟨c, hc⟩ := hbig
        have hEq_c : otp (Cset c) = ω ^ γ := le_antisymm
          ((otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU)
          (le_trans hc (otp_mono Set.inter_subset_right))
        obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
        exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
      · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω ^ γ := fun c =>
          lt_of_not_ge (fun h => hbig ⟨c, h⟩)
        have hH : HasHalving (ω ^ γ) := fun V' I' _ _ A' C' hA' hcov' hdisj' hsm' =>
          countable_halving hαlt hA' hcov' hdisj' hsm'
        obtain ⟨J, B, hJ_disj, _, hB_sub, hB_otp⟩ := dynamic_omega_carving hH
          β hβ_lt hUf.ge hcov hdisj hsmall
        have hpick : ∀ n : ℕ, ∃ S ⊆ B n, G.IsIndepSet S ∧ ω ^ β n ≤ otp S := fun n =>
          hasIndep_of_le (ih (β n) (hβ_lt n) (hβ_ge1 n) (lt_trans (hβ_lt n) hlt)) hray (hB_otp n)
        choose S hS_sub hS_ind hS_otp using hpick
        refine ⟨⋃ n, S n, ?_, ?_, ?_⟩
        · exact Set.iUnion_subset (fun n => Set.Subset.trans (hS_sub n)
            (Set.Subset.trans (hB_sub n) (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
        · intro x hx y hy hxy
          rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
          rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
          by_cases hmn : m = n
          · subst hmn; exact hS_ind m hxm hyn hxy
          · rcases Set.mem_iUnion₂.mp (hB_sub m (hS_sub m hxm)).2 with ⟨c1, hc1, hxc1⟩
            rcases Set.mem_iUnion₂.mp (hB_sub n (hS_sub n hyn)).2 with ⟨c2, hc2, hyc2⟩
            have hcne : c1 ≠ c2 := fun heq =>
              Set.disjoint_left.mp (hJ_disj hmn) hc1 (heq ▸ hc2)
            exact not_adj_of_ne_component hcne hxc1 hyc2
        · have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
          rw [hnorm.apply_of_isSuccLimit hlim]
          refine Ordinal.iSup_le (fun ⟨η, hη⟩ => ?_)
          have hmem : η ∈ Set.range seq0 := by rw [← hseq0]; exact hη
          obtain ⟨n, hn⟩ := hmem
          have hle_β : η ≤ β n := by
            rw [← hn]; exact le_of_lt (Order.lt_succ (seq0 n))
          exact le_trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle_β)
            (le_trans (hS_otp n) (otp_mono (Set.subset_iUnion S n)))

end Class1AndClass2a

section Omega1BlocksAndClasses23

private lemma omega1_isSuccLimit : Order.IsSuccLimit (ω_ 1 : Ordinal.{0}) := by
  have hord : Order.IsSuccLimit (ℵ_ 1 : Cardinal.{0}).ord :=
    Cardinal.isSuccLimit_ord (le_of_lt Cardinal.aleph0_lt_aleph_one)
  rwa [Cardinal.ord_aleph] at hord

private lemma omega0_opow_omega1 : (ω : Ordinal.{0}) ^ (ω_ 1 : Ordinal.{0}) = ω_ 1 := by
  apply le_antisymm
  · have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
    rw [hnorm.apply_of_isSuccLimit omega1_isSuccLimit]
    refine Ordinal.iSup_le (fun ⟨β, hβ⟩ => le_of_lt ?_)
    exact Ordinal.isPrincipal_opow_omega 1 omega0_lt_omega1 hβ
  · exact Ordinal.right_le_opow (ω_ 1) Ordinal.one_lt_omega0

private lemma omega1_opow_eq_omega0_opow (q : Ordinal.{0}) :
    (ω_ 1 : Ordinal.{0}) ^ q = ω ^ (ω_ 1 * q) := by
  conv_lhs => rw [← omega0_opow_omega1]
  rw [← Ordinal.opow_mul]

private lemma omega1_opow_mul_omega0_opow (q δ : Ordinal.{0}) :
    (ω_ 1 : Ordinal.{0}) ^ q * ω ^ δ = ω ^ (ω_ 1 * q + δ) := by
  rw [Ordinal.opow_add, omega1_opow_eq_omega0_opow]

private lemma omega1_pos : (0 : Ordinal.{0}) < ω_ 1 :=
  lt_trans Ordinal.omega0_pos omega0_lt_omega1

private lemma one_lt_omega1 : (1 : Ordinal.{0}) < ω_ 1 :=
  lt_trans Ordinal.one_lt_omega0 omega0_lt_omega1

private lemma one_le_omega1_mul_of_pos {q : Ordinal.{0}} (hq : 0 < q) :
    (1 : Ordinal.{0}) ≤ ω_ 1 * q := by
  have h1q : (1 : Ordinal.{0}) ≤ q := Order.one_le_iff_pos.mpr hq
  calc (1 : Ordinal.{0}) ≤ ω_ 1 := le_of_lt one_lt_omega1
    _ = ω_ 1 * 1 := (mul_one _).symm
    _ ≤ ω_ 1 * q := (Ordinal.isNormal_mul_right omega1_pos).monotone h1q

/-- Split a set of order type `≥ α * β` into `β`-many strictly ordered blocks of order type `α`. -/
private lemma split_into_blocks {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {α β : Ordinal.{0}} (h : α * β ≤ otp A) :
    ∃ B : β.ToType → Set V,
      (∀ t, B t ⊆ A) ∧
      (∀ t1 t2, t1 < t2 → ∀ x ∈ B t1, ∀ y ∈ B t2, x < y) ∧
      (∀ t, otp (B t) = α) := by
  obtain ⟨U, hUA, hU⟩ := exists_subset_otp_eq h
  have hprod : typeLT (β.ToType ×ₗ α.ToType) = otp U := by
    rw [hU]
    change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = α * β
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, Ordinal.type_toType]
  obtain ⟨iso⟩ := Ordinal.type_eq.mp hprod
  let B : β.ToType → Set V := fun t => {v | ∃ a : α.ToType, (iso (toLex (t, a))).1 = v}
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro t _ ⟨a, rfl⟩
    exact hUA (iso (toLex (t, a))).2
  · rintro t1 t2 ht _ ⟨a1, rfl⟩ _ ⟨a2, rfl⟩
    have hlex : toLex (t1, a1) < toLex (t2, a2) := by
      change Prod.Lex (· < ·) (· < ·) (t1, a1) (t2, a2)
      exact Prod.Lex.left _ _ ht
    exact iso.map_rel_iff.mpr hlex
  · intro t
    classical
    let e : α.ToType ≃o B t :=
      { toFun := fun a => ⟨(iso (toLex (t, a))).1, a, rfl⟩
        invFun := fun v => Classical.choose v.2
        left_inv := fun a => by
          have hspec := Classical.choose_spec (show ∃ a' : α.ToType,
            (iso (toLex (t, a'))).1 = (iso (toLex (t, a))).1 from ⟨a, rfl⟩)
          have h1 := iso.injective (Subtype.ext hspec)
          exact congrArg (fun z => (ofLex z).2) h1
        right_inv := fun v => Subtype.ext (Classical.choose_spec v.2)
        map_rel_iff' := fun {a1 a2} => by
          change (iso (toLex (t, a1))).1 ≤ (iso (toLex (t, a2))).1 ↔ a1 ≤ a2
          constructor
          · intro hle
            by_contra hlt
            have h21 : a2 < a1 := lt_of_not_ge hlt
            have hlex : toLex (t, a2) < toLex (t, a1) := Prod.Lex.right _ h21
            exact not_lt_of_ge hle (iso.map_rel_iff.mpr hlex)
          · intro hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (iso.map_rel_iff.mpr (Prod.Lex.right _ hlt)) }
    rw [← Ordinal.type_toType α]
    exact (Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩).symm

/-- Converse: a `T`-indexed strictly ordered family of blocks of order type `≥ α` has union of
order type `≥ α * typeLT T`. -/
private lemma otp_iUnion_blocks_ge {V T : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder T] [WellFoundedLT T] {S : T → Set V}
    (hS_lt : ∀ t1 t2, t1 < t2 → ∀ x ∈ S t1, ∀ y ∈ S t2, x < y)
    {α : Ordinal.{0}} (hS : ∀ t, α ≤ otp (S t)) :
    α * typeLT T ≤ otp (⋃ t, S t) := by
  have hemb : ∀ t : T, ∃ e : ((· < ·) : α.ToType → _) ↪r ((· < ·) : S t → _), True := by
    intro t
    have hle : typeLT α.ToType ≤ typeLT (S t) := by
      rw [Ordinal.type_toType]
      exact hS t
    obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hle
    exact ⟨seg.toRelEmbedding, trivial⟩
  let f : (t : T) → ((· < ·) : α.ToType → _) ↪r ((· < ·) : S t → _) :=
    fun t => Classical.choose (hemb t)
  let g : (T ×ₗ α.ToType) → (⋃ t, S t : Set V) := fun p =>
    ⟨(f (ofLex p).1 (ofLex p).2).1, Set.mem_iUnion.mpr ⟨(ofLex p).1, (f (ofLex p).1 (ofLex p).2).2⟩⟩
  have hg_lt : ∀ p q : T ×ₗ α.ToType, p < q → g p < g q := by
    rintro ⟨t1, a1⟩ ⟨t2, a2⟩ hpq
    have hlex := (Prod.lex_def (r := (· < ·)) (s := (· < ·))).mp hpq
    rcases hlex with ht | ⟨rfl, ha⟩
    · exact hS_lt t1 t2 ht _ (f t1 a1).2 _ (f t2 a2).2
    · exact (f t1).map_rel_iff.mpr ha
  have hg_inj : Function.Injective g := by
    intro p q hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (hEq ▸ hg_lt p q hlt)
    · exact lt_irrefl _ (hEq ▸ hg_lt q p hgt)
  let emb : ((· < ·) : (T ×ₗ α.ToType) → _) ↪r ((· < ·) : (⋃ t, S t : Set V) → _) :=
    ⟨⟨g, hg_inj⟩, by
      intro p q
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hg_lt q p hgt)
      · exact hg_lt p q⟩
  have htype : typeLT (T ×ₗ α.ToType) = α * typeLT T := by
    change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = α * typeLT T
    rw [Ordinal.type_prod_lex, Ordinal.type_toType]
  rw [← htype]
  exact emb.ordinal_type_le

/-- Recursive `m`-fold lexicographic power of `W1`, with the least-significant `W1` on the right! -/
private abbrev W1Pow : ℕ → Type
  | 0 => Unit
  | m + 1 => W1Pow m ×ₗ W1

private noncomputable instance w1PowLinearOrder : ∀ m, LinearOrder (W1Pow m)
  | 0 => inferInstanceAs (LinearOrder Unit)
  | m + 1 => @Prod.Lex.instLinearOrder (W1Pow m) W1 (w1PowLinearOrder m) inferInstance

private instance w1PowWellFoundedLT_aux : ∀ m, WellFoundedLT (W1Pow m)
  | 0 => inferInstanceAs (WellFoundedLT Unit)
  | m + 1 =>
    @Prod.Lex.instWellFoundedLTLex (W1Pow m) W1 _ _ (w1PowWellFoundedLT_aux m) inferInstance

private noncomputable def w1PowCast {a b : ℕ} (h : a = b) : W1Pow a ≃o W1Pow b :=
  h ▸ OrderIso.refl (W1Pow a)

private lemma w1Pow_type (m : ℕ) : typeLT (W1Pow m) = ω_ 1 ^ (m : Ordinal.{0}) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, Ordinal.opow_zero]
    have h1 : otp (Set.univ : Set Unit) = 1 := by
      have hEq : (Set.univ : Set Unit) = {()} := by ext u; simp
      rw [hEq, otp_singleton]
    let e : W1Pow 0 ≃o (Set.univ : Set Unit) :=
      { toFun := fun u => ⟨u, Set.mem_univ u⟩
        invFun := fun u => u.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    calc typeLT (W1Pow 0) = otp (Set.univ : Set Unit) := Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩
      _ = 1 := h1
  | succ m ih =>
    change Ordinal.type (Prod.Lex ((· < ·) : W1Pow m → _) ((· < ·) : W1 → _)) =
      ω_ 1 ^ ((m + 1 : ℕ) : Ordinal.{0})
    rw [Ordinal.type_prod_lex, Ordinal.type_toType, ih]
    have h1m : (1 : Ordinal.{0}) + (m : Ordinal.{0}) = ((m + 1 : ℕ) : Ordinal.{0}) := by
      norm_cast; omega
    rw [← h1m, Ordinal.opow_add, Ordinal.opow_one]

private lemma w1Pow_card_le (m : ℕ) : #(W1Pow m) ≤ ℵ_ 1 := by
  induction m with
  | zero =>
    have h1 : #(W1Pow 0) = 1 := by simp [W1Pow]
    rw [h1]
    exact le_of_lt (lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_aleph_one)
  | succ m ih =>
    change #(W1Pow m × W1) ≤ ℵ_ 1
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, w1_card]
    have hmul : #(W1Pow m) * ℵ_ 1 ≤ ℵ_ 1 * ℵ_ 1 := mul_le_mul' ih le_rfl
    have hidem : (ℵ_ 1 : Cardinal.{0}) * ℵ_ 1 = ℵ_ 1 :=
      Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one)
    exact hmul.trans_eq hidem

/-- Prepending an outer `W1` coordinate to `W1Pow m` gives an order isomorphism to `W1Pow (m + 1)`. -/
private noncomputable def w1PowCons : ∀ m : ℕ, (W1 ×ₗ W1Pow m) ≃o W1Pow (m + 1)
  | 0 =>
    { toFun := fun p => toLex ((), (ofLex p).1)
      invFun := fun q => toLex ((ofLex q).2, ())
      left_inv := fun p => by
        rcases p with ⟨ξ, u⟩
        cases u; rfl
      right_inv := fun q => by
        rcases q with ⟨u, ξ⟩
        cases u; rfl
      map_rel_iff' := by
        rintro ⟨ξ1, u1⟩ ⟨ξ2, u2⟩
        cases u1; cases u2
        change (toLex ((), ξ1) : Unit ×ₗ W1) ≤ toLex ((), ξ2) ↔
          (toLex (ξ1, ()) : W1 ×ₗ Unit) ≤ toLex (ξ2, ())
        rw [Prod.Lex.le_iff, Prod.Lex.le_iff]
        simp only [ofLex_toLex]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact absurd h (lt_irrefl ())
          · rcases eq_or_lt_of_le h with rfl | hlt
            · exact Or.inr ⟨rfl, le_rfl⟩
            · exact Or.inl hlt
        · rintro (h | ⟨rfl, _⟩)
          · exact Or.inr ⟨trivial, le_of_lt h⟩
          · exact Or.inr ⟨trivial, le_rfl⟩ }
  | m + 1 =>
    { toFun := fun p =>
        toLex (w1PowCons m (toLex ((ofLex p).1, (ofLex (ofLex p).2).1)), (ofLex (ofLex p).2).2)
      invFun := fun q =>
        let r := (w1PowCons m).symm (ofLex q).1
        toLex ((ofLex r).1, toLex ((ofLex r).2, (ofLex q).2))
      left_inv := fun p => by
        rcases p with ⟨ξ, ⟨x, γ⟩⟩
        change toLex ((ofLex ((w1PowCons m).symm (w1PowCons m (toLex (ξ, x))))).1,
          toLex ((ofLex ((w1PowCons m).symm (w1PowCons m (toLex (ξ, x))))).2, γ)) =
          toLex (ξ, toLex (x, γ))
        simp
      right_inv := fun q => by
        rcases q with ⟨y, γ⟩
        change toLex (w1PowCons m (toLex ((ofLex ((w1PowCons m).symm y)).1,
          (ofLex ((w1PowCons m).symm y)).2)), γ) = toLex (y, γ)
        simp
      map_rel_iff' := by
        rintro ⟨ξ1, ⟨x1, γ1⟩⟩ ⟨ξ2, ⟨x2, γ2⟩⟩
        change (toLex (w1PowCons m (toLex (ξ1, x1)), γ1) : W1Pow (m + 1) ×ₗ W1) ≤
            toLex (w1PowCons m (toLex (ξ2, x2)), γ2) ↔
          (toLex (ξ1, (toLex (x1, γ1) : W1Pow m ×ₗ W1)) : W1 ×ₗ (W1Pow m ×ₗ W1)) ≤
            toLex (ξ2, (toLex (x2, γ2) : W1Pow m ×ₗ W1))
        rw [Prod.Lex.le_iff, Prod.Lex.le_iff]
        simp only [ofLex_toLex]
        have hlt_iff : w1PowCons m (toLex (ξ1, x1)) < w1PowCons m (toLex (ξ2, x2)) ↔
            (toLex (ξ1, x1) : W1 ×ₗ W1Pow m) < toLex (ξ2, x2) := (w1PowCons m).lt_iff_lt
        have heq_iff : w1PowCons m (toLex (ξ1, x1)) = w1PowCons m (toLex (ξ2, x2)) ↔
            (toLex (ξ1, x1) : W1 ×ₗ W1Pow m) = toLex (ξ2, x2) :=
          (w1PowCons m).injective.eq_iff
        rw [hlt_iff, heq_iff]
        simp only [Prod.Lex.lt_iff, Prod.Lex.le_iff, ofLex_toLex, Prod.mk.injEq,
          EmbeddingLike.apply_eq_iff_eq]
        constructor
        · rintro ((hξ | ⟨rfl, hx⟩) | ⟨⟨rfl, rfl⟩, hγ⟩)
          · exact Or.inl hξ
          · exact Or.inr ⟨rfl, Or.inl hx⟩
          · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hγ⟩⟩
        · rintro (hξ | ⟨rfl, (hx | ⟨rfl, hγ⟩)⟩)
          · exact Or.inl (Or.inl hξ)
          · exact Or.inl (Or.inr ⟨rfl, hx⟩)
          · exact Or.inr ⟨⟨rfl, rfl⟩, hγ⟩ }

/-- Thin a family of injections `F : T → W1Pow (m + 1) → I` (`#T ≤ ℵ_ 1`) to have globally
disjoint, strictly order-preserving embeddings! -/
private lemma w1Pow_disjoint_thinning {T I : Type} (hT : #T ≤ ℵ_ 1) (m : ℕ)
    (F : T → W1Pow (m + 1) → I) (hF : ∀ t, Function.Injective (F t)) :
    ∃ g : T → (W1Pow (m + 1) ↪o W1Pow (m + 1)),
      Function.Injective (fun p : T × W1Pow (m + 1) => F p.1 (g p.1 p.2)) := by
  let P := T × W1Pow m
  have hP : #P ≤ ℵ_ 1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    have hmul : #T * #(W1Pow m) ≤ ℵ_ 1 * ℵ_ 1 := mul_le_mul' hT (w1Pow_card_le m)
    exact hmul.trans_eq (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one))
  let F' : P → W1 → I := fun p γ => F p.1 (toLex (p.2, γ))
  have hF' : ∀ p, Function.Injective (F' p) := fun p γ1 γ2 hEq => by
    have h1 := hF p.1 hEq
    exact congrArg (fun z => (ofLex z).2) h1
  obtain ⟨h, hh_mono, hh_inj⟩ := omega1_thin_1d hP F' hF'
  let gfun : T → W1Pow (m + 1) → W1Pow (m + 1) := fun t x =>
    toLex ((ofLex x).1, h (t, (ofLex x).1) (ofLex x).2)
  have hg_mono : ∀ t, StrictMono (gfun t) := by
    intro t x y hxy
    have hlex : Prod.Lex ((· < ·) : W1Pow m → _) ((· < ·) : W1 → _) (ofLex x) (ofLex y) := hxy
    change Prod.Lex ((· < ·) : W1Pow m → _) ((· < ·) : W1 → _)
      ((ofLex x).1, h (t, (ofLex x).1) (ofLex x).2)
      ((ofLex y).1, h (t, (ofLex y).1) (ofLex y).2)
    rw [Prod.lex_def] at hlex ⊢
    rcases hlex with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨h1, ?_⟩
      rw [h1]
      exact hh_mono (t, (ofLex y).1) h2
  refine ⟨fun t => OrderEmbedding.ofStrictMono (gfun t) (hg_mono t), ?_⟩
  rintro ⟨t1, x1⟩ ⟨t2, x2⟩ hEq
  have h1 : ((t1, (ofLex x1).1), (ofLex x1).2) = ((t2, (ofLex x2).1), (ofLex x2).2) :=
    hh_inj (a₁ := ((t1, (ofLex x1).1), (ofLex x1).2))
      (a₂ := ((t2, (ofLex x2).1), (ofLex x2).2)) hEq
  have ht : t1 = t2 := congrArg (fun z : P × W1 => z.1.1) h1
  have hx1 : (ofLex x1).1 = (ofLex x2).1 := congrArg (fun z : P × W1 => z.1.2) h1
  have hx2 : (ofLex x1).2 = (ofLex x2).2 := congrArg (fun z : P × W1 => z.2) h1
  have hx : x1 = x2 := by
    apply ofLex.injective
    exact Prod.ext hx1 hx2
  exact Prod.ext ht hx

/-- Uncountable pigeonhole over a countable codomain. -/
private lemma w1_pigeonhole_countable {ι : Type} [Countable ι]
    {S : Set W1} (hS : ¬ S.Countable) (f : W1 → ι) :
    ∃ c : ι, ¬ {ξ ∈ S | f ξ = c}.Countable := by
  by_contra hnone
  apply hS
  have hall : ∀ c : ι, {ξ ∈ S | f ξ = c}.Countable := fun c =>
    Classical.byContradiction (fun h => hnone ⟨c, h⟩)
  have hsub : S ⊆ ⋃ c : ι, {ξ ∈ S | f ξ = c} := fun ξ hξ =>
    Set.mem_iUnion.mpr ⟨f ξ, hξ, rfl⟩
  exact (Set.countable_iUnion hall).mono hsub

/-- An uncountable subset of `W1` has order type `ω_ 1`, hence admits an order embedding from `W1`. -/
private lemma w1_embedding_of_uncountable {S : Set W1} (hS : ¬ S.Countable) :
    ∃ g : W1 ↪o W1, ∀ ξ, g ξ ∈ S := by
  have hotp : ω_ 1 ≤ otp S := by
    by_contra hlt
    have hcard : #S ≤ ℵ₀ := by
      have := card_le_aleph0_of_lt_omega1 (lt_of_not_ge hlt)
      rwa [otp, Ordinal.card_type] at this
    exact hS (Cardinal.le_aleph0_iff_set_countable.mp hcard)
  have hle : typeLT W1 ≤ typeLT S := by rwa [Ordinal.type_toType]
  obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hle
  let g : W1 → W1 := fun ξ => (seg ξ).1
  have hg_mono : StrictMono g := fun _ _ hlt => seg.map_rel_iff.mpr hlt
  exact ⟨OrderEmbedding.ofStrictMono g hg_mono, fun ξ => (seg ξ).2⟩

/-- If `S ⊆ W1` is uncountable and every fiber `{ξ ∈ S | f ξ = i}` is countable, then there is an
order embedding `g : W1 ↪o W1` into `S` on which `f ∘ g` is injective. -/
private lemma w1_distinct_of_countable_fibers {I : Type} {S : Set W1} (hS : ¬ S.Countable)
    (f : W1 → I) (hfib : ∀ i : I, {ξ ∈ S | f ξ = i}.Countable) :
    ∃ g : W1 ↪o W1, (∀ ξ, g ξ ∈ S) ∧ Function.Injective (fun ξ => f (g ξ)) := by
  classical
  have hstep : ∀ (ξ : W1) (prev : ∀ ζ, ζ < ξ → W1),
      ∃ η ∈ S, (∀ ζ (hζ : ζ < ξ), prev ζ hζ < η) ∧
        (∀ ζ (hζ : ζ < ξ), f η ≠ f (prev ζ hζ)) := by
    intro ξ prev
    let Pred : Set W1 := Set.Iio ξ
    have hPred_cnt : Pred.Countable := (w1_iic_countable ξ).mono Set.Iio_subset_Iic_self
    have hPred_inst : Countable Pred := hPred_cnt.to_subtype
    let prevVals : Set W1 := Set.range (fun z : Pred => prev z.1 z.2)
    have hpv_cnt : prevVals.Countable := @Set.countable_range _ _ hPred_inst _
    let badFibs : Set W1 := ⋃ z : Pred, {η ∈ S | f η = f (prev z.1 z.2)}
    have hbf_cnt : badFibs.Countable := @Set.countable_iUnion _ _ _ hPred_inst (fun z => hfib _)
    obtain ⟨lb, hlb⟩ := w1_exists_gt_countable hpv_cnt
    have hbad : (Set.Iic lb ∪ badFibs).Countable := (w1_iic_countable lb).union hbf_cnt
    have hne : (S \ (Set.Iic lb ∪ badFibs)).Nonempty := by
      by_contra hempty
      have hsub : S ⊆ Set.Iic lb ∪ badFibs := Set.sdiff_eq_empty.mp
        (Set.not_nonempty_iff_eq_empty.mp hempty)
      exact hS (hbad.mono hsub)
    obtain ⟨η, hηS, hηnot⟩ := hne
    refine ⟨η, hηS, ?_, ?_⟩
    · intro ζ hζ
      have hlt_lb : prev ζ hζ < lb := hlb _ ⟨⟨ζ, hζ⟩, rfl⟩
      have hgt_lb : lb < η := lt_of_not_ge (fun hle => hηnot (Or.inl hle))
      exact lt_trans hlt_lb hgt_lb
    · intro ζ hζ heq
      apply hηnot
      right
      exact Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hηS, heq⟩
  let gfun : W1 → W1 := WellFounded.fix wellFounded_lt (fun ξ ih => Classical.choose (hstep ξ ih))
  have hg_spec : ∀ ξ : W1, gfun ξ ∈ S ∧ (∀ ζ < ξ, gfun ζ < gfun ξ) ∧
      (∀ ζ < ξ, f (gfun ξ) ≠ f (gfun ζ)) := by
    intro ξ
    have hEq : gfun ξ = Classical.choose (hstep ξ (fun ζ _ => gfun ζ)) :=
      WellFounded.fix_eq wellFounded_lt _ ξ
    rw [hEq]
    have hs := Classical.choose_spec (hstep ξ (fun ζ _ => gfun ζ))
    exact ⟨hs.1, fun ζ hζ => hs.2.1 ζ hζ, fun ζ hζ => hs.2.2 ζ hζ⟩
  refine ⟨OrderEmbedding.ofStrictMono gfun (fun _ _ hlt => (hg_spec _).2.1 _ hlt),
    fun ξ => (hg_spec ξ).1, ?_⟩
  intro ξ1 ξ2 hEq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hg_spec ξ2).2.2 ξ1 hlt hEq.symm
  · exact (hg_spec ξ1).2.2 ξ2 hgt hEq

/-- Sum bound over `W1`: if `D : W1 → Set V` are strictly ordered blocks each of order type
`< ω_ 1 ^ n` (`n ≥ 1`), then `otp (⋃ ξ, D ξ) ≤ ω_ 1 ^ n`. -/
private lemma otp_iUnion_w1_le_pow {V : Type} [LinearOrder V] [WellFoundedLT V]
    {D : W1 → Set V} (hD_lt : ∀ ξ1 ξ2, ξ1 < ξ2 → ∀ x ∈ D ξ1, ∀ y ∈ D ξ2, x < y)
    {n : ℕ} (hn : 1 ≤ n) (hD_small : ∀ ξ : W1, otp (D ξ) < ω_ 1 ^ (n : Ordinal.{0})) :
    otp (⋃ ξ, D ξ) ≤ ω_ 1 ^ (n : Ordinal.{0}) := by
  classical
  have h1n : (n : Ordinal.{0}) = ((n - 1 : ℕ) : Ordinal.{0}) + 1 := by norm_cast; omega
  have hpow_eq : ω_ 1 ^ (n : Ordinal.{0}) = ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) * ω_ 1 := by
    rw [h1n, Ordinal.opow_add, Ordinal.opow_one]
  have hbase_pos : (0 : Ordinal.{0}) < ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) :=
    Ordinal.opow_pos _ omega1_pos
  -- For each `ξ`, write `otp (D ξ) < ω_ 1 ^ (n - 1) * γ_ξ` with `γ_ξ < ω_ 1`!
  have hγ_ex : ∀ ξ : W1, ∃ γ : Ordinal.{0}, γ < ω_ 1 ∧
      otp (D ξ) ≤ ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) * γ := by
    intro ξ
    have hlt := hD_small ξ
    rw [hpow_eq] at hlt
    have hdiv : otp (D ξ) / ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) < ω_ 1 :=
      (Ordinal.lt_mul_iff_div_lt (ne_of_gt hbase_pos)).mp hlt
    refine ⟨Order.succ (otp (D ξ) / ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0})), ?_, ?_⟩
    · exact omega1_isSuccLimit.succ_lt hdiv
    · exact le_of_lt ((Ordinal.lt_mul_iff_div_lt (ne_of_gt hbase_pos)).mpr (Order.lt_succ _))
  let γ : W1 → Ordinal.{0} := fun ξ => Classical.choose (hγ_ex ξ)
  have hγ_lt : ∀ ξ, γ ξ < ω_ 1 := fun ξ => (Classical.choose_spec (hγ_ex ξ)).1
  have hγ_le : ∀ ξ, otp (D ξ) ≤ ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) * γ ξ :=
    fun ξ => (Classical.choose_spec (hγ_ex ξ)).2
  -- Embed each `γ ξ` as an initial segment `{η : W1 | typein η < γ ξ}` inside `W1`!
  let segW1 : W1 → Set W1 := fun ξ =>
    {η : W1 | Ordinal.typein ((· < ·) : W1 → W1 → Prop) η < γ ξ}
  have hseg_otp : ∀ ξ, otp (segW1 ξ) = γ ξ := by
    intro ξ
    let U1 : Set W1 := Set.univ
    have hlt : γ ξ < otp U1 := by
      let e : U1 ≃o W1 :=
        { toFun := fun x => x.1, invFun := fun x => ⟨x, Set.mem_univ x⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      have hu : otp U1 = ω_ 1 :=
        (Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩).trans (Ordinal.type_toType (ω_ 1))
      rw [hu]; exact hγ_lt ξ
    obtain ⟨x, _, hx⟩ := exists_cut_of_lt_otp hlt
    have hEq : segW1 ξ = {a ∈ U1 | a < x} := by
      ext η
      simp only [segW1, U1, Set.mem_univ, true_and]
      have htx : Ordinal.typein ((· < ·) : W1 → W1 → Prop) x = γ ξ := by
        have hsub1 := otp_init_eq_typein (A := U1) ⟨x, Set.mem_univ x⟩
        let e : {a ∈ U1 | a < x} ≃o Set.Iio x :=
          { toFun := fun a => ⟨a.1, a.2.2⟩, invFun := fun a => ⟨a.1, Set.mem_univ _, a.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        have h2 : otp {a ∈ U1 | a < x} = Ordinal.typein ((· < ·) : W1 → W1 → Prop) x := by
          calc otp {a ∈ U1 | a < x} = typeLT (Set.Iio x) := Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩
            _ = Ordinal.typein ((· < ·) : W1 → W1 → Prop) x := Ordinal.type_Iio_lt x
        exact h2.symm.trans hx
      rw [← htx]
      exact (Ordinal.typein ((· < ·) : W1 → W1 → Prop)).map_rel_iff
    rw [hEq, hx]
  let Sig : Set (W1 ×ₗ W1) := {p | (ofLex p).2 ∈ segW1 (ofLex p).1}
  have hSig_otp : otp Sig ≤ ω_ 1 := by
    apply otp_le_of_forall_init_lt
    rintro p hp
    have hsub : {q ∈ Sig | q < p} ⊆
        ⋃ ζ ∈ Set.Iic (ofLex p).1, (fun η : W1 => toLex (ζ, η)) '' segW1 ζ := by
      intro q hq
      have hlex : Prod.Lex (· < ·) (· < ·) (ofLex q) (ofLex p) := hq.2
      have hle : (ofLex q).1 ≤ (ofLex p).1 := by
        rw [Prod.lex_def] at hlex
        rcases hlex with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      exact Set.mem_iUnion₂.mpr ⟨(ofLex q).1, hle, (ofLex q).2, hq.1, rfl⟩
    have hcnt : (⋃ ζ ∈ Set.Iic (ofLex p).1, (fun η : W1 => toLex (ζ, η)) '' segW1 ζ).Countable := by
      refine (w1_iic_countable (ofLex p).1).biUnion (fun ζ _ => ?_)
      have hseg_cnt : (segW1 ζ).Countable := by
        rw [← Cardinal.le_aleph0_iff_set_countable]
        have hc := card_le_aleph0_of_lt_omega1 (hγ_lt ζ)
        rwa [← hseg_otp ζ, otp, Ordinal.card_type] at hc
      exact hseg_cnt.image _
    have hcnt2 := hcnt.mono hsub
    have hord : otp {q ∈ Sig | q < p} < (ℵ_ 1 : Cardinal.{0}).ord := by
      rw [Cardinal.lt_ord, otp, Ordinal.card_type]
      exact lt_of_le_of_lt (Cardinal.le_aleph0_iff_set_countable.mpr hcnt2)
        Cardinal.aleph0_lt_aleph_one
    rwa [Cardinal.ord_aleph] at hord
  have hD_emb : ∀ ξ : W1, ∃ e : ((· < ·) : D ξ → _) ↪r
      ((· < ·) : ((segW1 ξ) ×ₗ W1Pow (n - 1)) → _), True := by
    intro ξ
    have htype : typeLT ((segW1 ξ) ×ₗ W1Pow (n - 1)) =
        ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) * γ ξ := by
      change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = _
      rw [Ordinal.type_prod_lex, w1Pow_type]
      exact congrArg _ (hseg_otp ξ)
    have hle : typeLT (D ξ) ≤ typeLT ((segW1 ξ) ×ₗ W1Pow (n - 1)) := by
      rw [htype]; exact hγ_le ξ
    obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hle
    exact ⟨seg.toRelEmbedding, trivial⟩
  let f : (ξ : W1) → ((· < ·) : D ξ → _) ↪r ((· < ·) : ((segW1 ξ) ×ₗ W1Pow (n - 1)) → _) :=
    fun ξ => Classical.choose (hD_emb ξ)
  let which : (⋃ ξ, D ξ : Set V) → W1 := fun v => Classical.choose (Set.mem_iUnion.mp v.2)
  have hwhich : ∀ v : (⋃ ξ, D ξ : Set V), v.1 ∈ D (which v) :=
    fun v => Classical.choose_spec (Set.mem_iUnion.mp v.2)
  let Gfun : (⋃ ξ, D ξ : Set V) → Sig ×ₗ W1Pow (n - 1) := fun v =>
    let p := f (which v) ⟨v.1, hwhich v⟩
    toLex (⟨toLex (which v, (ofLex p).1.1), (ofLex p).1.2⟩, (ofLex p).2)
  have hG_lt : ∀ u v : (⋃ ξ, D ξ : Set V), u < v → Gfun u < Gfun v := by
    intro u v huv
    change Prod.Lex (· < ·) (· < ·) (ofLex (Gfun u)) (ofLex (Gfun v))
    rw [Prod.lex_def]
    rcases lt_trichotomy (which u) (which v) with hlt | heq | hgt
    · left
      change Prod.Lex (· < ·) (· < ·) (which u, _) (which v, _)
      exact Prod.Lex.left _ _ hlt
    · have hsame : ∀ (ξ1 ξ2 : W1) (h12 : ξ1 = ξ2) (hu1 : u.1 ∈ D ξ1) (hv2 : v.1 ∈ D ξ2),
          let pu := f ξ1 ⟨u.1, hu1⟩
          let pv := f ξ2 ⟨v.1, hv2⟩
          (ofLex pu).1.1 < (ofLex pv).1.1 ∨
            ((ofLex pu).1.1 = (ofLex pv).1.1 ∧ (ofLex pu).2 < (ofLex pv).2) := by
        rintro ξ1 _ rfl hu1 hv2
        have hlt_sub : (⟨u.1, hu1⟩ : D ξ1) < ⟨v.1, hv2⟩ := huv
        have hp_lt := (f ξ1).map_rel_iff.mpr hlt_sub
        have hlex : Prod.Lex (· < ·) (· < ·)
            (ofLex (f ξ1 ⟨u.1, hu1⟩)) (ofLex (f ξ1 ⟨v.1, hv2⟩)) := hp_lt
        rw [Prod.lex_def] at hlex
        rcases hlex with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨congrArg Subtype.val h1, h2⟩
      rcases hsame (which u) (which v) heq (hwhich u) (hwhich v) with h1 | ⟨h1, h2⟩
      · left
        change Prod.Lex (· < ·) (· < ·) (which u, _) (which v, _)
        rw [Prod.lex_def]
        exact Or.inr ⟨heq, h1⟩
      · right
        refine ⟨Subtype.ext (ofLex.injective (Prod.ext heq h1)), h2⟩
    · exfalso
      exact lt_asymm huv (hD_lt (which v) (which u) hgt v.1 (hwhich v) u.1 (hwhich u))
  have hG_inj : Function.Injective Gfun := by
    intro u v hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (hEq ▸ hG_lt u v hlt)
    · exact lt_irrefl _ (hEq ▸ hG_lt v u hgt)
  let Gemb : ((· < ·) : (⋃ ξ, D ξ : Set V) → _) ↪r ((· < ·) : (Sig ×ₗ W1Pow (n - 1)) → _) :=
    ⟨⟨Gfun, hG_inj⟩, by
      intro u v
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt (hG_lt v u hgt)
      · exact hG_lt u v⟩
  calc otp (⋃ ξ, D ξ) ≤ typeLT (Sig ×ₗ W1Pow (n - 1)) := Gemb.ordinal_type_le
    _ = ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) * otp Sig := by
        change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = _
        rw [Ordinal.type_prod_lex, w1Pow_type]; rfl
    _ ≤ ω_ 1 ^ ((n - 1 : ℕ) : Ordinal.{0}) * ω_ 1 :=
        (Ordinal.isNormal_mul_right hbase_pos).monotone hSig_otp
    _ = ω_ 1 ^ (n : Ordinal.{0}) := hpow_eq.symm

/-- Corollary: if `S ⊆ ⋃ ξ, B ξ` (`otp (B ξ) = ω_ 1 ^ n`, `n ≥ 1`) has `ω_ 1 ^ (n + 1) ≤ otp S`,
then `{ξ : W1 | ω_ 1 ^ n ≤ otp (S ∩ B ξ)}` is uncountable! -/
private lemma uncountable_full_blocks_of_pow_succ {V : Type} [LinearOrder V] [WellFoundedLT V]
    {B : W1 → Set V} (hB_lt : ∀ ξ1 ξ2, ξ1 < ξ2 → ∀ x ∈ B ξ1, ∀ y ∈ B ξ2, x < y)
    {n : ℕ} (hn : 1 ≤ n) (hB_otp : ∀ ξ, otp (B ξ) ≤ ω_ 1 ^ (n : Ordinal.{0}))
    {S : Set V} (hS_sub : S ⊆ ⋃ ξ, B ξ) (hS_otp : ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp S) :
    ¬ {ξ : W1 | ω_ 1 ^ (n : Ordinal.{0}) ≤ otp (S ∩ B ξ)}.Countable := by
  intro hcnt
  obtain ⟨ξ0, hξ0⟩ := w1_exists_gt_countable hcnt
  -- Split `S` into `{ξ < ξ0}` and `{ξ ≥ ξ0}`.
  let S_lo : Set V := ⋃ ξ ∈ Set.Iio ξ0, (S ∩ B ξ)
  let S_hi : Set V := ⋃ ξ : W1, if ξ0 ≤ ξ then S ∩ B ξ else ∅
  have hS_cov : S ⊆ S_lo ∪ S_hi := by
    intro v hv
    obtain ⟨ξ, hvB⟩ := Set.mem_iUnion.mp (hS_sub hv)
    rcases lt_or_ge ξ ξ0 with hlt | hge
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨ξ, hlt, hv, hvB⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ξ, by simp [hge, hv, hvB]⟩)
  have hlo_lt : otp S_lo < ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
    have hD_lt : ∀ ξ1 ξ2 : W1, ξ1 < ξ2 →
        ∀ x ∈ (if ξ1 < ξ0 then S ∩ B ξ1 else ∅),
        ∀ y ∈ (if ξ2 < ξ0 then S ∩ B ξ2 else ∅), x < y := by
      intro ξ1 ξ2 h12 x hx y hy
      by_cases h1 : ξ1 < ξ0 <;> by_cases h2 : ξ2 < ξ0 <;> simp [h1, h2] at hx hy
      exact hB_lt ξ1 ξ2 h12 x hx.2 y hy.2
    -- `S_lo` is a union over `Set.Iio ξ0` (order type `typein ξ0 < ω_ 1`) of sets of type `≤ ω_ 1 ^ n`.
    have hIio_lt : typeLT (Set.Iio ξ0) < ω_ 1 := by
      have h1 := Ordinal.type_Iio_lt ξ0
      have h2 := Ordinal.typein_lt_type ((· < ·) : W1 → W1 → Prop) ξ0
      rw [Ordinal.type_toType] at h2
      rwa [h1]
    -- Embed `S_lo` into `(Set.Iio ξ0) ×ₗ W1Pow n`!
    have hemb : ∀ ξ : Set.Iio ξ0, ∃ e : ((· < ·) : (S ∩ B ξ.1 : Set V) → _) ↪r
        ((· < ·) : W1Pow n → _), True := by
      intro ξ
      have hle : typeLT (S ∩ B ξ.1 : Set V) ≤ typeLT (W1Pow n) := by
        rw [w1Pow_type]
        exact le_trans (otp_mono Set.inter_subset_right) (hB_otp ξ.1)
      obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hle
      exact ⟨seg.toRelEmbedding, trivial⟩
    let f : (ξ : Set.Iio ξ0) → ((· < ·) : (S ∩ B ξ.1 : Set V) → _) ↪r ((· < ·) : W1Pow n → _) :=
      fun ξ => Classical.choose (hemb ξ)
    let which : S_lo → Set.Iio ξ0 := fun v =>
      let h := Set.mem_iUnion₂.mp v.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hwhich : ∀ v : S_lo, v.1 ∈ S ∩ B (which v).1 := fun v =>
      (Classical.choose_spec (Set.mem_iUnion₂.mp v.2)).2
    let Gfun : S_lo → (Set.Iio ξ0) ×ₗ W1Pow n := fun v =>
      toLex (which v, f (which v) ⟨v.1, hwhich v⟩)
    have hG_lt : ∀ u v : S_lo, u < v → Gfun u < Gfun v := by
      intro u v huv
      change Prod.Lex (· < ·) (· < ·) (ofLex (Gfun u)) (ofLex (Gfun v))
      rw [Prod.lex_def]
      rcases lt_trichotomy (which u) (which v) with hlt | heq | hgt
      · exact Or.inl hlt
      · right
        refine ⟨heq, ?_⟩
        have haux : ∀ (ξ1 ξ2 : Set.Iio ξ0) (h12 : ξ1 = ξ2)
            (hu1 : u.1 ∈ S ∩ B ξ1.1) (hv2 : v.1 ∈ S ∩ B ξ2.1),
            f ξ1 ⟨u.1, hu1⟩ < f ξ2 ⟨v.1, hv2⟩ := by
          rintro ξ1 _ rfl hu1 hv2
          exact (f ξ1).map_rel_iff.mpr (show (⟨u.1, hu1⟩ : ↑(S ∩ B ξ1.1)) < ⟨v.1, hv2⟩ from huv)
        exact haux (which u) (which v) heq (hwhich u) (hwhich v)
      · exfalso
        exact lt_asymm huv (hB_lt (which v).1 (which u).1 hgt v.1 (hwhich v).2 u.1 (hwhich u).2)
    have hG_inj : Function.Injective Gfun := by
      intro u v hEq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_irrefl _ (hEq ▸ hG_lt u v hlt)
      · exact lt_irrefl _ (hEq ▸ hG_lt v u hgt)
    let Gemb : ((· < ·) : S_lo → _) ↪r ((· < ·) : ((Set.Iio ξ0) ×ₗ W1Pow n) → _) :=
      ⟨⟨Gfun, hG_inj⟩, by
        intro u v
        constructor
        · intro hlt
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
          · exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hG_lt v u hgt)
        · exact hG_lt u v⟩
    have hpow_pos : (0 : Ordinal.{0}) < ω_ 1 ^ (n : Ordinal.{0}) := Ordinal.opow_pos _ omega1_pos
    have hcast : ((n + 1 : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) + 1 := by norm_cast
    calc otp S_lo ≤ typeLT ((Set.Iio ξ0) ×ₗ W1Pow n) := Gemb.ordinal_type_le
      _ = ω_ 1 ^ (n : Ordinal.{0}) * typeLT (Set.Iio ξ0) := by
          change Ordinal.type (Prod.Lex (· < ·) (· < ·)) = _
          rw [Ordinal.type_prod_lex, w1Pow_type]
      _ < ω_ 1 ^ (n : Ordinal.{0}) * ω_ 1 :=
          (Ordinal.isNormal_mul_right hpow_pos).strictMono hIio_lt
      _ = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := by rw [hcast, Ordinal.opow_add, Ordinal.opow_one]
  have hhi_lt : otp S_hi < ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
    have hle : otp S_hi ≤ ω_ 1 ^ (n : Ordinal.{0}) := by
      refine otp_iUnion_w1_le_pow (D := fun ξ => if ξ0 ≤ ξ then S ∩ B ξ else ∅) ?_ hn ?_
      · intro ξ1 ξ2 h12 x hx y hy
        by_cases h1 : ξ0 ≤ ξ1 <;> by_cases h2 : ξ0 ≤ ξ2 <;> simp [h1, h2] at hx hy
        exact hB_lt ξ1 ξ2 h12 x hx.2 y hy.2
      · intro ξ
        by_cases hge : ξ0 ≤ ξ
        · simp only [if_pos hge]
          by_contra hbig
          have hmem : ξ ∈ {ζ : W1 | ω_ 1 ^ (n : Ordinal.{0}) ≤ otp (S ∩ B ζ)} :=
            le_of_not_gt hbig
          exact not_lt_of_ge hge (hξ0 ξ hmem)
        · simp only [if_neg hge, otp_empty]
          exact Ordinal.opow_pos _ omega1_pos
    have hlt_pow : ω_ 1 ^ (n : Ordinal.{0}) < ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) :=
      (Ordinal.isNormal_opow one_lt_omega1).strictMono (by norm_cast; omega)
    exact lt_of_le_of_lt hle hlt_pow
  have hlt_union : otp (S_lo ∪ S_hi) < ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
    rw [omega1_opow_eq_omega0_opow] at hlo_lt hhi_lt ⊢
    exact otp_union_lt_omega0_opow _ S_lo S_hi hlo_lt hhi_lt
  exact not_lt_of_ge (le_trans hS_otp (otp_mono hS_cov)) hlt_union

/-- Master `ω_1 ^ n` Injective-Block Theorem (Class 2a): every partition of a set of order type
`≥ ω_ 1 ^ n` (`n ≥ 1`) into pieces of order type `< ω_ 1 ^ n` admits `k < n`, a strictly ordered
block family `E : W1Pow (n - k) → Set V`, and an injective map `f : W1Pow (n - k) → I` such that
`ω_ 1 ^ k ≤ otp (E x ∩ C (f x))` for all `x`. -/
private lemma master_omega1_pow_blocks :
    ∀ n : ℕ, 1 ≤ n → ∀ {V I : Type} [LinearOrder V] [WellFoundedLT V]
      (A : Set V) (C : I → Set V),
      ω_ 1 ^ (n : Ordinal.{0}) ≤ otp A →
      A ⊆ ⋃ i, C i →
      Pairwise (fun i1 i2 => Disjoint (C i1) (C i2)) →
      (∀ i, otp (A ∩ C i) < ω_ 1 ^ (n : Ordinal.{0})) →
      ∃ (k : ℕ), k < n ∧ ∃ (E : W1Pow (n - k) → Set V) (f : W1Pow (n - k) → I),
        Function.Injective f ∧
        (∀ x, E x ⊆ A) ∧
        (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
        (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (by omega)
  | succ m ih =>
    intro _ V I _ _ A C hA hcov hdisj hsmall
    classical
    by_cases hm0 : m = 0
    · -- Base case `n = 1`: `ω_ 1`, every piece is countable!
      subst hm0
      simp only [Nat.zero_add, Nat.cast_one, Ordinal.opow_one] at hA hsmall ⊢
      have hA_uncnt : ¬ A.Countable := by
        intro hAcnt
        have hcard : #A ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hAcnt
        have hlt : otp A < ω_ 1 := by
          have hord : otp A < (ℵ_ 1 : Cardinal.{0}).ord := by
            rw [Cardinal.lt_ord, otp, Ordinal.card_type]
            exact lt_of_le_of_lt hcard Cardinal.aleph0_lt_aleph_one
          rwa [Cardinal.ord_aleph] at hord
        exact not_lt_of_ge hA hlt
      -- Pick one point per nonempty piece `A ∩ C i`!
      let active : Set I := {i | (A ∩ C i).Nonempty}
      have hact_uncnt : ¬ active.Countable := by
        intro hact_cnt
        apply hA_uncnt
        have hsub : A ⊆ ⋃ i ∈ active, (A ∩ C i) := by
          intro v hvA
          obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hcov hvA)
          exact Set.mem_iUnion₂.mpr ⟨i, ⟨v, hvA, hvi⟩, hvA, hvi⟩
        refine (hact_cnt.biUnion (fun i _ => ?_)).mono hsub
        rw [← Cardinal.le_aleph0_iff_set_countable]
        have hcard := card_le_aleph0_of_lt_omega1 (hsmall i)
        rwa [otp, Ordinal.card_type] at hcard
      let pt : active → V := fun i => Classical.choose i.2
      have hpt_mem : ∀ i : active, pt i ∈ A ∩ C i.1 := fun i => Classical.choose_spec i.2
      let T : Set V := Set.range pt
      have hpt_inj : Function.Injective pt := by
        intro i1 i2 hEq
        by_contra hne
        have hne1 : i1.1 ≠ i2.1 := fun h => hne (Subtype.ext h)
        exact Set.disjoint_left.mp (hdisj hne1) (hpt_mem i1).2 (hEq ▸ (hpt_mem i2).2)
      have hT_uncnt : ¬ T.Countable := by
        intro hTcnt
        have hact_sub : (Set.univ : Set active).Countable := by
          have h1 : (Set.range pt).Countable := hTcnt
          have h2 : Countable T := h1.to_subtype
          have h3 : Function.Injective (fun i : active => (⟨pt i, i, rfl⟩ : T)) :=
            fun a b h => hpt_inj (congrArg Subtype.val h)
          have h4 : Countable active := h3.countable
          exact Set.to_countable Set.univ
        have hact_eq : active = Subtype.val '' (Set.univ : Set active) := by
          ext i; simp
        exact hact_uncnt (hact_eq ▸ hact_sub.image Subtype.val)
      have hT_otp : ω_ 1 ≤ otp T := by
        by_contra hlt
        have hcard := card_le_aleph0_of_lt_omega1 (lt_of_not_ge hlt)
        rw [otp, Ordinal.card_type, Cardinal.le_aleph0_iff_set_countable] at hcard
        exact hT_uncnt hcard
      have hle : typeLT (W1Pow 1) ≤ typeLT T := by
        have ht1 : typeLT (W1Pow 1) = ω_ 1 := by
          simpa using w1Pow_type 1
        rw [ht1]; exact hT_otp
      obtain ⟨seg⟩ := Ordinal.type_le_iff.mp hle
      let E : W1Pow 1 → Set V := fun x => {(seg x).1}
      let f : W1Pow 1 → I := fun x => (Classical.choose (seg x).2).1
      have hf_mem : ∀ x, (seg x).1 ∈ A ∩ C (f x) := fun x => by
        have hEq : pt (Classical.choose (seg x).2) = (seg x).1 :=
          Classical.choose_spec (seg x).2
        exact hEq ▸ hpt_mem (Classical.choose (seg x).2)
      refine ⟨0, Nat.zero_lt_one, E, f, ?_, ?_, ?_, ?_⟩
      · intro x y hEq
        have hx := (hf_mem x).2
        have hy := (hf_mem y).2
        by_contra hne
        have h1 : (seg x).1 ≠ (seg y).1 := fun h => hne (seg.injective (Subtype.ext h))
        -- Wait: `f x = f y` implies `(Classical.choose (seg x).2) = (Classical.choose (seg y).2)`!
        have hch : Classical.choose (seg x).2 = Classical.choose (seg y).2 := Subtype.ext hEq
        have hptx : pt (Classical.choose (seg x).2) = (seg x).1 := Classical.choose_spec (seg x).2
        have hpty : pt (Classical.choose (seg y).2) = (seg y).1 := Classical.choose_spec (seg y).2
        exact h1 (hptx.symm.trans ((congrArg pt hch).trans hpty))
      · intro x v hv
        rw [Set.mem_singleton_iff] at hv
        exact hv ▸ (hf_mem x).1
      · intro x y hxy u hu v hv
        rw [Set.mem_singleton_iff] at hu hv
        subst hu; subst hv
        exact seg.map_rel_iff.mpr hxy
      · intro x
        rw [Nat.cast_zero, Ordinal.opow_zero]
        have hEq : E x ∩ C (f x) = {(seg x).1} := by
          ext v; simp only [E, Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
          rintro rfl; exact (hf_mem x).2
        rw [hEq, otp_singleton]
    · -- Inductive step `m + 1` with `1 ≤ m`!
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hcast : ((m + 1 : ℕ) : Ordinal.{0}) = (m : Ordinal.{0}) + 1 := by norm_cast
      have hprod : ω_ 1 ^ (m : Ordinal.{0}) * ω_ 1 ≤ otp A := by
        have hEq : ω_ 1 ^ (m : Ordinal.{0}) * ω_ 1 = ω_ 1 ^ ((m + 1 : ℕ) : Ordinal.{0}) := by
          rw [hcast, Ordinal.opow_add, Ordinal.opow_one]
        rwa [hEq]
      obtain ⟨B, hB_sub, hB_lt, hB_otp⟩ := split_into_blocks hprod
      let Sbig : Set W1 := {ξ | ∃ i : I, ω_ 1 ^ (m : Ordinal.{0}) ≤ otp (B ξ ∩ C i)}
      by_cases hSbig : ¬ Sbig.Countable
      · -- Case 1: uncountably many `ξ` have a single `i_ξ` with `ω_ 1 ^ m ≤ otp (B ξ ∩ C i_ξ)`!
        have hBne : ∀ ξ : W1, (B ξ).Nonempty := fun ξ =>
          otp_pos_iff.mp (by rw [hB_otp ξ]; exact Ordinal.opow_pos _ omega1_pos)
        let pick : W1 → I := fun ξ =>
          if h : ξ ∈ Sbig then Classical.choose h
          else Classical.choose (Set.mem_iUnion.mp (hcov (hB_sub ξ (Classical.choose_spec (hBne ξ)))))
        have hpick_spec : ∀ ξ ∈ Sbig, ω_ 1 ^ (m : Ordinal.{0}) ≤ otp (B ξ ∩ C (pick ξ)) := by
          intro ξ hξ
          simp only [pick, dif_pos hξ]
          exact Classical.choose_spec hξ
        have hfib_cnt : ∀ i : I, {ξ ∈ Sbig | pick ξ = i}.Countable := by
          intro i
          by_contra huncnt
          obtain ⟨g, hg_mem⟩ := w1_embedding_of_uncountable huncnt
          have hbig_i : ω_ 1 ^ ((m + 1 : ℕ) : Ordinal.{0}) ≤ otp (A ∩ C i) := by
            have hsub : (⋃ ζ : W1, (B (g ζ) ∩ C i)) ⊆ A ∩ C i :=
              Set.iUnion_subset (fun ζ => Set.inter_subset_inter_left (C i) (hB_sub (g ζ)))
            have hge := otp_iUnion_blocks_ge (S := fun ζ : W1 => B (g ζ) ∩ C i)
              (fun ζ1 ζ2 h12 x hx y hy => hB_lt (g ζ1) (g ζ2) (g.lt_iff_lt.mpr h12) x hx.1 y hy.1)
              (fun ζ => by
                have hmem := hg_mem ζ
                have := hpick_spec (g ζ) hmem.1
                rwa [hmem.2] at this)
            have hEq_pow : ω_ 1 ^ (m : Ordinal.{0}) * ω_ 1 = ω_ 1 ^ ((m + 1 : ℕ) : Ordinal.{0}) := by
              rw [hcast, Ordinal.opow_add, Ordinal.opow_one]
            rw [Ordinal.type_toType, hEq_pow] at hge
            exact le_trans hge (otp_mono hsub)
          exact not_lt_of_ge hbig_i (hsmall i)
        obtain ⟨g, hg_mem, hg_inj⟩ := w1_distinct_of_countable_fibers hSbig pick hfib_cnt
        let e1 : W1Pow ((m + 1) - m) ≃o W1 :=
          (w1PowCast (show (m + 1) - m = 1 by omega)).trans
            ((w1PowCons 0).symm.trans
              { toFun := fun p => (ofLex p).1
                invFun := fun ξ => toLex (ξ, ())
                left_inv := fun p => by rcases p with ⟨ξ, u⟩; cases u; rfl
                right_inv := fun _ => rfl
                map_rel_iff' := by
                  rintro ⟨ξ1, u1⟩ ⟨ξ2, u2⟩; cases u1; cases u2
                  change ξ1 ≤ ξ2 ↔ (toLex (ξ1, ()) : W1 ×ₗ Unit) ≤ toLex (ξ2, ())
                  rw [Prod.Lex.le_iff]
                  simp only [ofLex_toLex]
                  constructor
                  · intro h
                    rcases eq_or_lt_of_le h with rfl | hlt
                    · exact Or.inr ⟨rfl, le_rfl⟩
                    · exact Or.inl hlt
                  · rintro (hlt | ⟨rfl, _⟩)
                    · exact le_of_lt hlt
                    · exact le_rfl })
        refine ⟨m, Nat.lt_succ_self m, fun x => B (g (e1 x)), fun x => pick (g (e1 x)), ?_, ?_, ?_, ?_⟩
        · intro x y hEq
          exact e1.injective (hg_inj hEq)
        · intro x; exact hB_sub (g (e1 x))
        · intro x y hxy u hu v hv
          exact hB_lt _ _ (g.lt_iff_lt.mpr (e1.lt_iff_lt.mpr hxy)) u hu v hv
        · intro x; exact hpick_spec (g (e1 x)) (hg_mem (e1 x))
      · -- Case 2: `Sbig` is countable, so `Ssmall := Sbigᶜ` is uncountable!
        have hSsmall : ¬ Sbigᶜ.Countable := by
          intro hsc
          have huniv : (Set.univ : Set W1).Countable :=
            (Set.Countable.union (Classical.not_not.mp hSbig) hsc).mono (fun ξ _ => em (ξ ∈ Sbig))
          have hle : #W1 ≤ ℵ₀ := by
            rw [← Cardinal.mk_univ]; exact Cardinal.le_aleph0_iff_set_countable.mpr huniv
          rw [w1_card] at hle
          exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
        have hih_each : ∀ ξ : W1, ξ ∈ Sbigᶜ →
            ∃ k, k < m ∧ ∃ (E : W1Pow (m - k) → Set V) (f : W1Pow (m - k) → I),
              Function.Injective f ∧ (∀ x, E x ⊆ B ξ) ∧
              (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
              (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := by
          intro ξ hξ
          have hsm : ∀ i, otp (B ξ ∩ C i) < ω_ 1 ^ (m : Ordinal.{0}) := fun i =>
            lt_of_not_ge (fun h => hξ ⟨i, h⟩)
          exact ih hm1 (B ξ) C (hB_otp ξ).ge (Set.Subset.trans (hB_sub ξ) hcov) hdisj hsm
        let kOf : W1 → ℕ := fun ξ =>
          if h : ξ ∈ Sbigᶜ then Classical.choose (hih_each ξ h) else 0
        obtain ⟨k, hk_uncnt⟩ := w1_pigeonhole_countable hSsmall kOf
        obtain ⟨g0, hg0_mem⟩ := w1_embedding_of_uncountable hk_uncnt
        have hk_lt_m : k < m := by
          have h0 := hg0_mem (Classical.arbitrary W1)
          have hk0 : kOf (g0 (Classical.arbitrary W1)) = k := h0.2
          simp only [kOf, dif_pos h0.1] at hk0
          rw [← hk0]
          exact (Classical.choose_spec (hih_each (g0 (Classical.arbitrary W1)) h0.1)).1
        -- Uniformize `m - k = d + 1`!
        let d : ℕ := m - k - 1
        have hmk : m - k = d + 1 := by omega
        have hmk1 : (m + 1) - k = d + 2 := by omega
        have hex_d : ∀ ζ : W1, ∃ (E : W1Pow (d + 1) → Set V) (f : W1Pow (d + 1) → I),
            Function.Injective f ∧ (∀ x, E x ⊆ B (g0 ζ)) ∧
            (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
            (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := by
          intro ζ
          have hmem := hg0_mem ζ
          have hk_eq : Classical.choose (hih_each (g0 ζ) hmem.1) = k := by
            have h2 := hmem.2
            change (if h : g0 ζ ∈ Sbigᶜ then Classical.choose (hih_each (g0 ζ) h) else 0) = k at h2
            rwa [dif_pos hmem.1] at h2
          have hspec := Classical.choose_spec (hih_each (g0 ζ) hmem.1)
          generalize hkgen : Classical.choose (hih_each (g0 ζ) hmem.1) = k0 at hk_eq hspec
          subst hk_eq
          obtain ⟨_, E0, f0, hf0_inj, hE0_sub, hE0_lt, hE0_otp⟩ := hspec
          let ec : W1Pow (d + 1) ≃o W1Pow (m - k0) := w1PowCast hmk.symm
          exact ⟨fun x => E0 (ec x), fun x => f0 (ec x),
            fun _ _ h => ec.injective (hf0_inj h),
            fun x => hE0_sub (ec x),
            fun _ _ hxy => hE0_lt _ _ (ec.lt_iff_lt.mpr hxy),
            fun x => hE0_otp (ec x)⟩
        choose E_fam f_fam hf_inj hE_sub hE_lt hE_otp using hex_d
        obtain ⟨thin, hthin_inj⟩ := w1Pow_disjoint_thinning (le_of_eq w1_card) d f_fam hf_inj
        let e2 : W1Pow ((m + 1) - k) ≃o (W1 ×ₗ W1Pow (d + 1)) :=
          (w1PowCast hmk1).trans (w1PowCons (d + 1)).symm
        let Efinal : W1Pow ((m + 1) - k) → Set V := fun x =>
          let p := ofLex (e2 x)
          E_fam p.1 (thin p.1 p.2)
        let ffinal : W1Pow ((m + 1) - k) → I := fun x =>
          let p := ofLex (e2 x)
          f_fam p.1 (thin p.1 p.2)
        refine ⟨k, Nat.lt_succ_of_lt hk_lt_m, Efinal, ffinal, ?_, ?_, ?_, ?_⟩
        · intro x y hEq
          have h1 := hthin_inj (a₁ := ofLex (e2 x)) (a₂ := ofLex (e2 y)) hEq
          exact e2.injective (ofLex.injective h1)
        · intro x
          exact Set.Subset.trans (hE_sub _ _) (hB_sub _)
        · intro x y hxy u hu v hv
          have hlex : Prod.Lex (· < ·) (· < ·) (ofLex (e2 x)) (ofLex (e2 y)) := e2.lt_iff_lt.mpr hxy
          rw [Prod.lex_def] at hlex
          rcases hlex with h1 | ⟨h1, h2⟩
          · exact hB_lt _ _ (g0.lt_iff_lt.mpr h1) u (hE_sub _ _ hu) v (hE_sub _ _ hv)
          · change u ∈ E_fam (ofLex (e2 x)).1 (thin (ofLex (e2 x)).1 (ofLex (e2 x)).2) at hu
            change v ∈ E_fam (ofLex (e2 y)).1 (thin (ofLex (e2 y)).1 (ofLex (e2 y)).2) at hv
            have hu' : u ∈ E_fam (ofLex (e2 y)).1 (thin (ofLex (e2 y)).1 (ofLex (e2 x)).2) := by
              rw [← h1]; exact hu
            exact hE_lt (ofLex (e2 y)).1 _ _ ((thin _).lt_iff_lt.mpr h2) u hu' v hv
        · intro x
          exact hE_otp _ _

/-- Class 2a Halving: `HasHalving (ω_ 1 ^ n)` for all `n ≥ 1`. -/
private lemma hasHalving_omega1_pow (n : ℕ) (hn : 1 ≤ n) :
    HasHalving (ω_ 1 ^ (n : Ordinal.{0})) := by
  intro V I _ _ A C hA hcov hdisj hsmall
  obtain ⟨k, _, E, f, hf_inj, hE_sub, hE_lt, hE_otp⟩ :=
    master_omega1_pow_blocks n hn A C hA.ge hcov hdisj hsmall
  -- Split the least-significant `W1` coordinate of `W1Pow (n - k)` into even vs odd (`2 * ξ` vs `2 * ξ + 1` via `W1` split)!
  have hnk : 1 ≤ n - k := by omega
  let d := n - k - 1
  have hd : n - k = d + 1 := by omega
  -- Split `W1` into two disjoint uncountable subsets `W_even` and `W_odd` using `W1 ≃ W1 × Bool`!
  have hmk_bool : #(W1 × Bool) = #W1 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, w1_card]
    have h2 : (2 : Cardinal.{0}) ≤ ℵ_ 1 := le_of_lt
      (lt_trans (by exact_mod_cast (show (2 : ℕ) < ℵ₀ from Cardinal.natCast_lt_aleph0))
        Cardinal.aleph0_lt_aleph_one)
    exact Cardinal.mul_eq_left (le_of_lt Cardinal.aleph0_lt_aleph_one) h2 two_ne_zero
  obtain ⟨eB⟩ := Cardinal.eq.mp hmk_bool
  let S0 : Set W1 := Set.range (fun ξ : W1 => eB (ξ, false))
  let S1 : Set W1 := Set.range (fun ξ : W1 => eB (ξ, true))
  have hS01_disj : Disjoint S0 S1 := by
    rw [Set.disjoint_left]
    rintro _ ⟨ξ1, rfl⟩ ⟨ξ2, hEq⟩
    have h := congrArg Prod.snd (eB.injective hEq)
    simp at h
  have hS0_uncnt : ¬ S0.Countable := by
    intro hcnt
    have hcard : #W1 ≤ ℵ₀ := by
      have h1 : #W1 = #S0 := by
        refine Cardinal.eq.mpr ⟨Equiv.ofBijective (fun ξ => ⟨eB (ξ, false), ξ, rfl⟩)
          ⟨fun a b h => congrArg Prod.fst (eB.injective (congrArg Subtype.val h)),
           fun ⟨_, ξ, h⟩ => ⟨ξ, Subtype.ext h⟩⟩⟩
      rw [h1]
      exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [w1_card] at hcard
    exact not_lt_of_ge hcard Cardinal.aleph0_lt_aleph_one
  have hS1_uncnt : ¬ S1.Countable := by
    intro hcnt
    have hcard : #W1 ≤ ℵ₀ := by
      have h1 : #W1 = #S1 := by
        refine Cardinal.eq.mpr ⟨Equiv.ofBijective (fun ξ => ⟨eB (ξ, true), ξ, rfl⟩)
          ⟨fun a b h => congrArg Prod.fst (eB.injective (congrArg Subtype.val h)),
           fun ⟨_, ξ, h⟩ => ⟨ξ, Subtype.ext h⟩⟩⟩
      rw [h1]
      exact Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [w1_card] at hcard
    exact not_lt_of_ge hcard Cardinal.aleph0_lt_aleph_one
  obtain ⟨g0, hg0⟩ := w1_embedding_of_uncountable hS0_uncnt
  obtain ⟨g1, hg1⟩ := w1_embedding_of_uncountable hS1_uncnt
  let ec : W1Pow (n - k) ≃o W1Pow (d + 1) := w1PowCast hd
  let liftG : (W1 ↪o W1) → (W1Pow (n - k) ↪o W1Pow (n - k)) := fun g =>
    ec.toOrderEmbedding.trans
      ((OrderEmbedding.ofStrictMono
        (fun x : W1Pow (d + 1) => toLex ((ofLex x).1, g (ofLex x).2))
        (fun x y hxy => by
          have hlex : Prod.Lex ((· < ·) : W1Pow d → _) ((· < ·) : W1 → _) (ofLex x) (ofLex y) := hxy
          change Prod.Lex ((· < ·) : W1Pow d → _) ((· < ·) : W1 → _)
            ((ofLex x).1, g (ofLex x).2) ((ofLex y).1, g (ofLex y).2)
          rw [Prod.lex_def] at hlex ⊢
          rcases hlex with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, g.lt_iff_lt.mpr h2⟩)).trans ec.symm.toOrderEmbedding)
  let G0 := liftG g0
  let G1 := liftG g1
  have hG01_disj : Disjoint (Set.range G0) (Set.range G1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hEq⟩
    have hEq' : ec (G0 x) = ec (G1 y) := congrArg ec hEq.symm
    have h2 : g0 (ofLex (ec x)).2 = g1 (ofLex (ec y)).2 := by
      have h3 := congrArg (fun z : W1Pow (d + 1) => (ofLex z).2) hEq'
      simpa [G0, G1, liftG, OrderEmbedding.ofStrictMono] using h3
    exact Set.disjoint_left.mp hS01_disj (hg0 _) (h2.symm ▸ hg1 _)
  let I₀ : Set I := f '' Set.range G0
  have hkn : (k : Ordinal.{0}) + ((n - k : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) := by
    norm_cast; omega
  refine ⟨I₀, ?_, ?_⟩
  · have hge := otp_iUnion_blocks_ge (S := fun x : W1Pow (n - k) => E (G0 x) ∩ C (f (G0 x)))
      (fun x y hxy u hu v hv => hE_lt _ _ (G0.lt_iff_lt.mpr hxy) u hu.1 v hv.1)
      (fun x => hE_otp (G0 x))
    rw [w1Pow_type, ← Ordinal.opow_add, hkn] at hge
    refine le_trans hge (otp_mono (Set.iUnion_subset (fun x v ⟨hvE, hvC⟩ => ?_)))
    exact ⟨hE_sub _ hvE, Set.mem_iUnion₂.mpr ⟨f (G0 x), ⟨G0 x, ⟨x, rfl⟩, rfl⟩, hvC⟩⟩
  · have hge := otp_iUnion_blocks_ge (S := fun x : W1Pow (n - k) => E (G1 x) ∩ C (f (G1 x)))
      (fun x y hxy u hu v hv => hE_lt _ _ (G1.lt_iff_lt.mpr hxy) u hu.1 v hv.1)
      (fun x => hE_otp (G1 x))
    rw [w1Pow_type, ← Ordinal.opow_add, hkn] at hge
    refine le_trans hge (otp_mono (Set.iUnion_subset (fun x v ⟨hvE, hvC⟩ => ?_)))
    refine ⟨hE_sub _ hvE, Set.mem_iUnion₂.mpr ⟨f (G1 x), ?_, hvC⟩⟩
    rintro ⟨z, hz0, hfeq⟩
    have hz1 : z = G1 x := hf_inj hfeq
    exact Set.disjoint_left.mp hG01_disj hz0 (hz1 ▸ ⟨x, rfl⟩)

/-- Class 2a: `HasIndep (ω_ 1 ^ n)` for all `n ≥ 1`. -/
private lemma hasIndep_omega1_pow : ∀ n : ℕ, 1 ≤ n → HasIndep (ω_ 1 ^ (n : Ordinal.{0})) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ _ G A hray hA
    have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
    have hlim : Order.IsSuccLimit (ω_ 1 ^ (n : Ordinal.{0})) := by
      rw [omega1_opow_eq_omega0_opow]
      exact isSuccLimit_omega0_opow (one_le_omega1_mul_of_pos (by exact_mod_cast hn))
    revert hA
    induction hR with
    | @finite U hUfin =>
      intro hU
      exfalso
      have hcard : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
      have hlt : otp U < ω_ 1 := by
        have hord : otp U < (ℵ_ 1 : Cardinal.{0}).ord := by
          rw [Cardinal.lt_ord, otp, Ordinal.card_type]
          exact lt_trans hcard Cardinal.aleph0_lt_aleph_one
        rwa [Cardinal.ord_aleph] at hord
      have hge : ω_ 1 ≤ ω_ 1 ^ (n : Ordinal.{0}) := by
        simpa [Ordinal.opow_one] using
          Ordinal.opow_le_opow_right omega1_pos (by exact_mod_cast hn : (1 : Ordinal.{0}) ≤ n)
      exact not_lt_of_ge (hU ▸ hge) hlt
    | @split U F hF hC ihR =>
      intro hU
      classical
      have hUf : otp (U \ F) = ω_ 1 ^ (n : Ordinal.{0}) :=
        (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim) hF).trans hU
      let Comp := (G.induce (U \ F)).ConnectedComponent
      let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
      have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
        intro c1 c2 hne
        rw [Set.disjoint_left]
        rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq⟩
        exact hne (ha1.symm.trans ((Subtype.ext hEq.symm) ▸ ha2))
      have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
        Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
      by_cases hbig : ∃ c : Comp, ω_ 1 ^ (n : Ordinal.{0}) ≤ otp ((U \ F) ∩ Cset c)
      · obtain ⟨c, hc⟩ := hbig
        have hEq_c : otp (Cset c) = ω_ 1 ^ (n : Ordinal.{0}) := le_antisymm
          ((otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU)
          (le_trans hc (otp_mono Set.inter_subset_right))
        obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
        exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
      · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω_ 1 ^ (n : Ordinal.{0}) := fun c =>
          lt_of_not_ge (fun h => hbig ⟨c, h⟩)
        obtain ⟨k, hk, E, f, hf_inj, hE_sub, hE_lt, hE_otp⟩ :=
          master_omega1_pow_blocks n hn (U \ F) Cset hUf.ge hcov hdisj hsmall
        have hpick : ∀ x : W1Pow (n - k), ∃ S ⊆ E x ∩ Cset (f x),
            G.IsIndepSet S ∧ ω_ 1 ^ (k : Ordinal.{0}) ≤ otp S := by
          intro x
          by_cases hk0 : k = 0
          · subst hk0
            rw [Nat.cast_zero, Ordinal.opow_zero] at hE_otp ⊢
            have hne : (E x ∩ Cset (f x)).Nonempty :=
              otp_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hE_otp x))
            obtain ⟨v, hv⟩ := hne
            exact ⟨{v}, Set.singleton_subset_iff.mpr hv, by simp, (otp_singleton v).ge⟩
          · exact hasIndep_of_le (ih k hk (Nat.pos_of_ne_zero hk0)) hray (hE_otp x)
        choose S hS_sub hS_ind hS_otp using hpick
        refine ⟨⋃ x, S x, ?_, ?_, ?_⟩
        · exact Set.iUnion_subset (fun x => Set.Subset.trans (hS_sub x)
            (Set.Subset.trans Set.inter_subset_left (Set.Subset.trans (hE_sub x) Set.sdiff_subset)))
        · intro u hu v hv huv
          rcases Set.mem_iUnion.mp hu with ⟨x, hux⟩
          rcases Set.mem_iUnion.mp hv with ⟨y, hvy⟩
          by_cases hxy : x = y
          · subst hxy; exact hS_ind x hux hvy huv
          · exact not_adj_of_ne_component (fun h => hxy (hf_inj h))
              (hS_sub x hux).2 (hS_sub y hvy).2
        · have hge := otp_iUnion_blocks_ge (S := S)
            (fun x y hxy u hu v hv => hE_lt x y hxy u (hS_sub x hu).1 v (hS_sub y hv).1) hS_otp
          have hkn : (k : Ordinal.{0}) + ((n - k : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) := by
            norm_cast; omega
          rwa [w1Pow_type, ← Ordinal.opow_add, hkn] at hge

end Omega1BlocksAndClasses23

section ProductLiftAndClass3

/-- An ordinal `κ` has `HasCountableDisjointSplit κ` if for every countable family of sets
`B : T → Set V` of order type `≥ κ` and disjoint `C : I → Set V` covering `⋃ t, B t` with every
piece `B t ∩ C i` of order type `< κ`, there exist pairwise disjoint index sets `J : T → Set I`
such that `κ ≤ otp (B t ∩ ⋃ i ∈ J t, C i)` for all `t`. -/
private def HasCountableDisjointSplit (κ : Ordinal.{0}) : Prop :=
  ∀ (V T I : Type) [LinearOrder V] [WellFoundedLT V] [Countable T]
    (B : T → Set V) (C : I → Set V),
    (∀ t, κ ≤ otp (B t)) →
    (∀ t, B t ⊆ ⋃ i, C i) →
    Pairwise (fun i1 i2 => Disjoint (C i1) (C i2)) →
    (∀ t i, otp (B t ∩ C i) < κ) →
    ∃ J : T → Set I, Pairwise (fun t1 t2 => Disjoint (J t1) (J t2)) ∧
      ∀ t, κ ≤ otp (B t ∩ ⋃ i ∈ J t, C i)

/-- `HasCountableDisjointSplit κ` immediately implies `HasHalving κ` (take `T = Bool`!). -/
private lemma hasHalving_of_countableDisjointSplit {κ : Ordinal.{0}}
    (hS : HasCountableDisjointSplit κ) : HasHalving κ := by
  intro V I _ _ A C hA hcov hdisj hsmall
  obtain ⟨J, hJ_disj, hJ_hit⟩ := hS V Bool I (fun _ => A) C
    (fun _ => hA.ge) (fun _ => hcov) hdisj (fun _ => hsmall)
  refine ⟨J false, hJ_hit false, le_trans (hJ_hit true) (otp_mono ?_)⟩
  intro v ⟨hvA, hvU⟩
  rcases Set.mem_iUnion₂.mp hvU with ⟨i, hiT, hvi⟩
  refine ⟨hvA, Set.mem_iUnion₂.mpr ⟨i, ?_, hvi⟩⟩
  intro hiF
  exact Set.disjoint_left.mp (hJ_disj (by decide : false ≠ true)) hiF hiT

/-- Unified Halving Lift (Classes 2b, 4, 6): if `κ = ω ^ η` (`η ≥ 1`) satisfies
`HasCountableDisjointSplit κ`, then `κ * ω ^ δ` satisfies `HasHalving` for ALL `1 ≤ δ < ω_ 1`! -/
private lemma hasHalving_mul_countable_opow {η : Ordinal.{0}}
    (hS : HasCountableDisjointSplit (ω ^ η))
    {δ : Ordinal.{0}} (hδ1 : 1 ≤ δ) (hδlt : δ < ω_ 1) :
    HasHalving (ω ^ η * ω ^ δ) := by
  intro V I _ _ A C hA hcov hdisj hsmall
  classical
  have hβlt : ω ^ δ < ω_ 1 := Ordinal.isPrincipal_opow_omega 1 omega0_lt_omega1 hδlt
  have hTcnt : Countable (ω ^ δ).ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact card_le_aleph0_of_lt_omega1 hβlt
  obtain ⟨B, hB_sub, hB_lt, hB_otp⟩ := split_into_blocks hA.ge
  let Tbig : Set (ω ^ δ).ToType := {t | ∃ i : I, ω ^ η ≤ otp (B t ∩ C i)}
  have hTuniv : otp (Set.univ : Set (ω ^ δ).ToType) = ω ^ δ := by
    let e : (Set.univ : Set (ω ^ δ).ToType) ≃o (ω ^ δ).ToType :=
      { toFun := fun x => x.1, invFun := fun x => ⟨x, Set.mem_univ x⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
    exact (Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩).trans (Ordinal.type_toType (ω ^ δ))
  have hcases : ω ^ δ ≤ otp Tbig ∨ ω ^ δ ≤ otp Tbigᶜ := by
    have hun : Tbig ∪ Tbigᶜ = Set.univ := Set.union_compl_self Tbig
    exact opow_le_otp_union_cases (by rw [hun, hTuniv])
  rcases hcases with hbig | hsmallT
  · -- Case 1: `ω ^ δ ≤ otp Tbig`. Pick `i_t` for each `t ∈ Tbig` and apply `countable_halving`!
    obtain ⟨U, hUsub, hUotp⟩ := exists_subset_otp_eq hbig
    let pick : (ω ^ δ).ToType → I := fun t =>
      if h : t ∈ Tbig then Classical.choose h
      else
        let hne : (B t).Nonempty := otp_pos_iff.mp (by rw [hB_otp t]; exact Ordinal.opow_pos η Ordinal.omega0_pos)
        Classical.choose (Set.mem_iUnion.mp (hcov (hB_sub t (Classical.choose_spec hne))))
    have hpick_spec : ∀ t ∈ Tbig, ω ^ η ≤ otp (B t ∩ C (pick t)) := fun t ht => by
      simp only [pick, dif_pos ht]
      exact Classical.choose_spec ht
    let Fib : I → Set (ω ^ δ).ToType := fun i => {t | pick t = i}
    have hFib_cov : U ⊆ ⋃ i, Fib i := fun t _ => Set.mem_iUnion.mpr ⟨pick t, rfl⟩
    have hFib_disj : Pairwise (fun i1 i2 => Disjoint (Fib i1) (Fib i2)) := by
      intro i1 i2 hne
      rw [Set.disjoint_left]
      intro t h1 h2
      exact hne (h1.symm.trans h2)
    have hFib_small : ∀ i : I, otp (U ∩ Fib i) < ω ^ δ := by
      intro i
      by_contra hge
      have hge' : ω ^ δ ≤ otp (U ∩ Fib i) := le_of_not_gt hge
      have hsub : (⋃ t : ↑(U ∩ Fib i), (B t.1 ∩ C i)) ⊆ A ∩ C i :=
        Set.iUnion_subset (fun t => Set.inter_subset_inter_left (C i) (hB_sub t.1))
      have hge_tot := otp_iUnion_blocks_ge (S := fun t : ↑(U ∩ Fib i) => B t.1 ∩ C i)
        (fun t1 t2 h12 x hx y hy => hB_lt t1.1 t2.1 h12 x hx.1 y hy.1)
        (fun t => by
          have := hpick_spec t.1 (hUsub t.2.1)
          have heq : pick t.1 = i := t.2.2
          rwa [heq] at this)
      have hpos : (0 : Ordinal.{0}) < ω ^ η := Ordinal.opow_pos η Ordinal.omega0_pos
      have hge_prod : ω ^ η * ω ^ δ ≤ otp (A ∩ C i) :=
        le_trans ((Ordinal.isNormal_mul_right hpos).monotone hge') (le_trans hge_tot (otp_mono hsub))
      exact not_lt_of_ge hge_prod (hsmall i)
    obtain ⟨I₀, hI0, hI1⟩ := countable_halving hβlt hUotp hFib_cov hFib_disj hFib_small
    have hpos : (0 : Ordinal.{0}) < ω ^ η := Ordinal.opow_pos η Ordinal.omega0_pos
    refine ⟨I₀, ?_, ?_⟩
    · let S0 : Set (ω ^ δ).ToType := U ∩ ⋃ i ∈ I₀, Fib i
      have hge_tot := otp_iUnion_blocks_ge (S := fun t : S0 => B t.1 ∩ C (pick t.1))
        (fun t1 t2 h12 x hx y hy => hB_lt t1.1 t2.1 h12 x hx.1 y hy.1)
        (fun t => hpick_spec t.1 (hUsub t.2.1))
      have hsub : (⋃ t : S0, (B t.1 ∩ C (pick t.1))) ⊆ A ∩ ⋃ i ∈ I₀, C i := by
        refine Set.iUnion_subset (fun t v ⟨hvB, hvC⟩ => ⟨hB_sub t.1 hvB, ?_⟩)
        rcases Set.mem_iUnion₂.mp t.2.2 with ⟨i, hi0, hti⟩
        have heq : pick t.1 = i := hti
        exact Set.mem_iUnion₂.mpr ⟨i, hi0, heq ▸ hvC⟩
      exact le_trans ((Ordinal.isNormal_mul_right hpos).monotone hI0) (le_trans hge_tot (otp_mono hsub))
    · let S1 : Set (ω ^ δ).ToType := U ∩ ⋃ i ∈ I₀ᶜ, Fib i
      have hge_tot := otp_iUnion_blocks_ge (S := fun t : S1 => B t.1 ∩ C (pick t.1))
        (fun t1 t2 h12 x hx y hy => hB_lt t1.1 t2.1 h12 x hx.1 y hy.1)
        (fun t => hpick_spec t.1 (hUsub t.2.1))
      have hsub : (⋃ t : S1, (B t.1 ∩ C (pick t.1))) ⊆ A ∩ ⋃ i ∈ I₀ᶜ, C i := by
        refine Set.iUnion_subset (fun t v ⟨hvB, hvC⟩ => ⟨hB_sub t.1 hvB, ?_⟩)
        rcases Set.mem_iUnion₂.mp t.2.2 with ⟨i, hi1, hti⟩
        have heq : pick t.1 = i := hti
        exact Set.mem_iUnion₂.mpr ⟨i, hi1, heq ▸ hvC⟩
      exact le_trans ((Ordinal.isNormal_mul_right hpos).monotone hI1) (le_trans hge_tot (otp_mono hsub))
  · -- Case 2: `ω ^ δ ≤ otp Tbigᶜ`. Apply `HasCountableDisjointSplit (ω ^ η)` to `B` on `Tbigᶜ`!
    obtain ⟨U, hUsub, hUotp⟩ := exists_subset_otp_eq hsmallT
    have hUcnt : Countable U := Subtype.countable
    obtain ⟨J, hJ_disj, hJ_hit⟩ := hS V U I (fun u => B u.1) C
      (fun u => (hB_otp u.1).ge)
      (fun u => Set.Subset.trans (hB_sub u.1) hcov)
      hdisj
      (fun u i => lt_of_not_ge (fun h => hUsub u.2 ⟨i, h⟩))
    -- Split `U` into two subsets of order type `ω ^ δ` using `countable_halving` on singletons!
    have h1lt : (1 : Ordinal.{0}) < ω ^ δ := by
      have hω1 : (ω : Ordinal.{0}) ≤ ω ^ δ := by
        simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos hδ1
      exact lt_of_lt_of_le Ordinal.one_lt_omega0 hω1
    obtain ⟨U0, hU0, hU1⟩ := countable_halving hβlt hUotp (C := fun u : U => ({u.1} : Set (ω ^ δ).ToType))
      (fun t ht => Set.mem_iUnion.mpr ⟨⟨t, ht⟩, rfl⟩)
      (fun u1 u2 hne => Set.disjoint_singleton.mpr (fun h => hne (Subtype.ext h)))
      (fun u => lt_of_le_of_lt (otp_mono Set.inter_subset_right) ((otp_singleton u.1).symm ▸ h1lt))
    let I₀ : Set I := ⋃ u ∈ U0, J u
    have hpos : (0 : Ordinal.{0}) < ω ^ η := Ordinal.opow_pos η Ordinal.omega0_pos
    refine ⟨I₀, ?_, ?_⟩
    · let S0 : Set (ω ^ δ).ToType := U ∩ ⋃ u ∈ U0, ({u.1} : Set (ω ^ δ).ToType)
      have hge_tot := otp_iUnion_blocks_ge
        (S := fun t : S0 => B t.1 ∩ ⋃ i ∈ J ⟨t.1, t.2.1⟩, C i)
        (fun t1 t2 h12 x hx y hy => hB_lt t1.1 t2.1 h12 x hx.1 y hy.1)
        (fun t => hJ_hit ⟨t.1, t.2.1⟩)
      have hsub : (⋃ t : S0, (B t.1 ∩ ⋃ i ∈ J ⟨t.1, t.2.1⟩, C i)) ⊆ A ∩ ⋃ i ∈ I₀, C i := by
        refine Set.iUnion_subset (fun t v ⟨hvB, hvU⟩ => ⟨hB_sub t.1 hvB, ?_⟩)
        rcases Set.mem_iUnion₂.mp hvU with ⟨i, hiJ, hvi⟩
        rcases Set.mem_iUnion₂.mp t.2.2 with ⟨u, hu0, htu⟩
        have hueq : (⟨t.1, t.2.1⟩ : U) = u := Subtype.ext htu
        exact Set.mem_iUnion₂.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨u, hu0, hueq ▸ hiJ⟩, hvi⟩
      exact le_trans ((Ordinal.isNormal_mul_right hpos).monotone hU0) (le_trans hge_tot (otp_mono hsub))
    · let S1 : Set (ω ^ δ).ToType := U ∩ ⋃ u ∈ U0ᶜ, ({u.1} : Set (ω ^ δ).ToType)
      have hge_tot := otp_iUnion_blocks_ge
        (S := fun t : S1 => B t.1 ∩ ⋃ i ∈ J ⟨t.1, t.2.1⟩, C i)
        (fun t1 t2 h12 x hx y hy => hB_lt t1.1 t2.1 h12 x hx.1 y hy.1)
        (fun t => hJ_hit ⟨t.1, t.2.1⟩)
      have hsub : (⋃ t : S1, (B t.1 ∩ ⋃ i ∈ J ⟨t.1, t.2.1⟩, C i)) ⊆ A ∩ ⋃ i ∈ I₀ᶜ, C i := by
        refine Set.iUnion_subset (fun t v ⟨hvB, hvU⟩ => ⟨hB_sub t.1 hvB, ?_⟩)
        rcases Set.mem_iUnion₂.mp hvU with ⟨i, hiJ, hvi⟩
        rcases Set.mem_iUnion₂.mp t.2.2 with ⟨u, hu1, htu⟩
        have hueq : (⟨t.1, t.2.1⟩ : U) = u := Subtype.ext htu
        refine Set.mem_iUnion₂.mpr ⟨i, ?_, hvi⟩
        intro hi0
        rcases Set.mem_iUnion₂.mp hi0 with ⟨u', hu'0, hiJ'⟩
        have hne : u ≠ u' := fun h => hu1 (h ▸ hu'0)
        exact Set.disjoint_left.mp (hJ_disj hne) (hueq ▸ hiJ) hiJ'
      exact le_trans ((Ordinal.isNormal_mul_right hpos).monotone hU1) (le_trans hge_tot (otp_mono hsub))

/-- Unified `HasIndep` Lift (Classes 2b, 4, 6): if `κ = ω ^ η` (`η ≥ 1`) satisfies BOTH
`HasIndep (ω ^ η)` AND `HasCountableDisjointSplit (ω ^ η)`, then `ω ^ η * ω ^ δ` satisfies
`HasIndep` for ALL `1 ≤ δ < ω_ 1`! -/
private lemma hasIndep_mul_countable_opow {η : Ordinal.{0}} (hη1 : 1 ≤ η)
    (hI0 : HasIndep (ω ^ η)) (hS : HasCountableDisjointSplit (ω ^ η)) :
    ∀ δ : Ordinal.{0}, 1 ≤ δ → δ < ω_ 1 → HasIndep (ω ^ η * ω ^ δ) := by
  intro δ
  induction δ using Ordinal.limitRecOn with
  | zero => intro h1; exact absurd h1 (not_le_of_gt zero_lt_one)
  | add_one γ ih =>
    intro hδ1 hlt V _ _ G A hray hA
    have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
    have hEq_opow : ω ^ η * ω ^ (γ + 1) = ω ^ (η + (γ + 1)) := (Ordinal.opow_add ω η (γ + 1)).symm
    have hlim : Order.IsSuccLimit (ω ^ (η + (γ + 1))) :=
      isSuccLimit_omega0_opow (le_trans hη1 le_self_add)
    have hH : HasHalving (ω ^ (η + (γ + 1))) := by
      rw [← hEq_opow]
      exact hasHalving_mul_countable_opow hS hδ1 hlt
    have hIH_step : HasIndep (ω ^ (η + γ)) := by
      rw [Ordinal.opow_add]
      by_cases hγ0 : γ = 0
      · subst hγ0; simpa [Ordinal.opow_zero, mul_one] using hI0
      · exact ih (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hγ0)) (lt_trans (Order.lt_succ γ) hlt)
    rw [hEq_opow] at hA ⊢
    revert hA
    induction hR with
    | @finite U hUfin =>
      intro hU
      exfalso
      have hcard : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
      have hord : otp U < ω := by
        have : otp U < (ℵ₀ : Cardinal.{0}).ord := by
          rw [Cardinal.lt_ord, otp, Ordinal.card_type]; exact hcard
        simpa using this
      have hge : ω ≤ ω ^ (η + (γ + 1)) := by
        simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos
          (le_trans hη1 le_self_add)
      exact not_lt_of_ge (hU ▸ hge) hord
    | @split U F hF hC ihR =>
      intro hU
      classical
      have hUf : otp (U \ F) = ω ^ (η + (γ + 1)) :=
        (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim) hF).trans hU
      let Comp := (G.induce (U \ F)).ConnectedComponent
      let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
      have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
        intro c1 c2 hne
        rw [Set.disjoint_left]
        rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq⟩
        exact hne (ha1.symm.trans ((Subtype.ext hEq.symm) ▸ ha2))
      have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
        Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
      by_cases hbig : ∃ c : Comp, ω ^ (η + (γ + 1)) ≤ otp ((U \ F) ∩ Cset c)
      · obtain ⟨c, hc⟩ := hbig
        have hEq_c : otp (Cset c) = ω ^ (η + (γ + 1)) := le_antisymm
          ((otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU)
          (le_trans hc (otp_mono Set.inter_subset_right))
        obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
        exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
      · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω ^ (η + (γ + 1)) := fun c =>
          lt_of_not_ge (fun h => hbig ⟨c, h⟩)
        have hlt_exp : η + γ < η + (γ + 1) := by
          rw [← add_assoc]; exact Order.lt_succ (η + γ)
        obtain ⟨J, B, hJ_disj, hB_lt, hB_sub, hB_otp⟩ := dynamic_omega_carving hH
          (fun _ => η + γ) (fun _ => hlt_exp) hUf.ge hcov hdisj hsmall
        have hpick : ∀ n : ℕ, ∃ S ⊆ B n, G.IsIndepSet S ∧ ω ^ (η + γ) ≤ otp S := fun n =>
          hasIndep_of_le hIH_step hray (hB_otp n)
        choose S hS_sub hS_ind hS_otp using hpick
        refine ⟨⋃ n, S n, ?_, ?_, ?_⟩
        · exact Set.iUnion_subset (fun n => Set.Subset.trans (hS_sub n)
            (Set.Subset.trans (hB_sub n) (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
        · intro x hx y hy hxy
          rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
          rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
          by_cases hmn : m = n
          · subst hmn; exact hS_ind m hxm hyn hxy
          · rcases Set.mem_iUnion₂.mp (hB_sub m (hS_sub m hxm)).2 with ⟨c1, hc1, hxc1⟩
            rcases Set.mem_iUnion₂.mp (hB_sub n (hS_sub n hyn)).2 with ⟨c2, hc2, hyc2⟩
            have hcne : c1 ≠ c2 := fun heq =>
              Set.disjoint_left.mp (hJ_disj hmn) hc1 (heq ▸ hc2)
            exact not_adj_of_ne_component hcne hxc1 hyc2
        · rw [← add_assoc, Ordinal.opow_add, Ordinal.opow_one]
          by_contra hlt_prod
          have hpos : (0 : Ordinal.{0}) < ω ^ (η + γ) := Ordinal.opow_pos _ Ordinal.omega0_pos
          have hdiv : otp (⋃ n, S n) / ω ^ (η + γ) < ω :=
            (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mp (lt_of_not_ge hlt_prod)
          obtain ⟨N, hN⟩ := Ordinal.lt_omega0.mp hdiv
          have hlt_N1 : otp (⋃ n, S n) < ω ^ (η + γ) * ((N + 1 : ℕ) : Ordinal.{0}) := by
            apply (Ordinal.lt_mul_iff_div_lt (ne_of_gt hpos)).mpr
            rw [hN]; norm_cast; omega
          have hge_N1 : ω ^ (η + γ) * ((N + 1 : ℕ) : Ordinal.{0}) ≤ otp (⋃ n, S n) :=
            le_trans (otp_iUnion_fin_blocks (fun m n hmn x hx y hy =>
              hB_lt m n hmn x (hS_sub m hx) y (hS_sub n hy)) hS_otp (N + 1))
              (otp_mono (Set.iUnion₂_subset (fun n _ => Set.subset_iUnion S n)))
          exact not_lt_of_ge hge_N1 hlt_N1
  | limit γ hlim ih =>
    intro hδ1 hlt V _ _ G A hray hA
    have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
    have hEq_opow : ω ^ η * ω ^ γ = ω ^ (η + γ) := (Ordinal.opow_add ω η γ).symm
    have hlim_sum : Order.IsSuccLimit (η + γ) := (Ordinal.isNormal_add_right η).map_isSuccLimit hlim
    have hlim_tot : Order.IsSuccLimit (ω ^ (η + γ)) :=
      isSuccLimit_omega0_opow (le_trans hη1 le_self_add)
    have hH : HasHalving (ω ^ (η + γ)) := by
      rw [← hEq_opow]
      exact hasHalving_mul_countable_opow hS hδ1 hlt
    have hcard : γ.card ≤ ℵ₀ := card_le_aleph0_of_lt_omega1 hlt
    have hToType_cnt : Countable γ.ToType := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]; exact hcard
    let emb : γ.ToType → Ordinal.{0} := fun x =>
      Ordinal.typein ((· < ·) : γ.ToType → γ.ToType → Prop) x
    have hrange : Set.range emb = Set.Iio γ := by
      ext o
      constructor
      · rintro ⟨x, rfl⟩
        have := Ordinal.typein_lt_type ((· < ·) : γ.ToType → γ.ToType → Prop) x
        rwa [Ordinal.type_toType] at this
      · intro ho
        exact Ordinal.typein_surj ((· < ·) : γ.ToType → γ.ToType → Prop)
          (by rwa [Ordinal.type_toType])
    have hIio_cnt : (Set.Iio γ).Countable := hrange ▸ @Set.countable_range _ _ hToType_cnt emb
    obtain ⟨seq0, hseq0⟩ := hIio_cnt.exists_eq_range ⟨0, hlim.pos⟩
    let β : ℕ → Ordinal.{0} := fun n => η + (seq0 n + 1)
    have hβ_lt : ∀ n, β n < η + γ := fun n => by
      have hn : seq0 n ∈ Set.Iio γ := hseq0 ▸ ⟨n, rfl⟩
      exact (Ordinal.isNormal_add_right η).strictMono (hlim.succ_lt hn)
    rw [hEq_opow] at hA ⊢
    revert hA
    induction hR with
    | @finite U hUfin =>
      intro hU
      exfalso
      have hcardU : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
      have hord : otp U < ω := by
        have : otp U < (ℵ₀ : Cardinal.{0}).ord := by
          rw [Cardinal.lt_ord, otp, Ordinal.card_type]; exact hcardU
        simpa using this
      have hge : ω ≤ ω ^ (η + γ) := by
        simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos
          (le_trans hη1 le_self_add)
      exact not_lt_of_ge (hU ▸ hge) hord
    | @split U F hF hC ihR =>
      intro hU
      classical
      have hUf : otp (U \ F) = ω ^ (η + γ) :=
        (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim_tot) hF).trans hU
      let Comp := (G.induce (U \ F)).ConnectedComponent
      let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
      have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
        intro c1 c2 hne
        rw [Set.disjoint_left]
        rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq⟩
        exact hne (ha1.symm.trans ((Subtype.ext hEq.symm) ▸ ha2))
      have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
        Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
      by_cases hbig : ∃ c : Comp, ω ^ (η + γ) ≤ otp ((U \ F) ∩ Cset c)
      · obtain ⟨c, hc⟩ := hbig
        have hEq_c : otp (Cset c) = ω ^ (η + γ) := le_antisymm
          ((otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU)
          (le_trans hc (otp_mono Set.inter_subset_right))
        obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
        exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
      · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω ^ (η + γ) := fun c =>
          lt_of_not_ge (fun h => hbig ⟨c, h⟩)
        obtain ⟨J, B, hJ_disj, _, hB_sub, hB_otp⟩ := dynamic_omega_carving hH
          β hβ_lt hUf.ge hcov hdisj hsmall
        have hpick : ∀ n : ℕ, ∃ S ⊆ B n, G.IsIndepSet S ∧ ω ^ β n ≤ otp S := fun n => by
          have hn : seq0 n ∈ Set.Iio γ := hseq0 ▸ ⟨n, rfl⟩
          have hs_lt : seq0 n + 1 < γ := hlim.succ_lt hn
          have hIHn : HasIndep (ω ^ β n) := by
            dsimp only [β]
            rw [Ordinal.opow_add]
            exact ih (seq0 n + 1) hs_lt (Order.one_le_iff_pos.mpr (add_pos_of_right zero_lt_one _))
              (lt_trans hs_lt hlt)
          exact hasIndep_of_le hIHn hray (hB_otp n)
        choose S hS_sub hS_ind hS_otp using hpick
        refine ⟨⋃ n, S n, ?_, ?_, ?_⟩
        · exact Set.iUnion_subset (fun n => Set.Subset.trans (hS_sub n)
            (Set.Subset.trans (hB_sub n) (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
        · intro x hx y hy hxy
          rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
          rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
          by_cases hmn : m = n
          · subst hmn; exact hS_ind m hxm hyn hxy
          · rcases Set.mem_iUnion₂.mp (hB_sub m (hS_sub m hxm)).2 with ⟨c1, hc1, hxc1⟩
            rcases Set.mem_iUnion₂.mp (hB_sub n (hS_sub n hyn)).2 with ⟨c2, hc2, hyc2⟩
            have hcne : c1 ≠ c2 := fun heq =>
              Set.disjoint_left.mp (hJ_disj hmn) hc1 (heq ▸ hc2)
            exact not_adj_of_ne_component hcne hxc1 hyc2
        · have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
          rw [hnorm.apply_of_isSuccLimit hlim_sum]
          refine Ordinal.iSup_le (fun ⟨ξ, hξ⟩ => ?_)
          by_cases hξη : ξ < η
          · have hle : ξ ≤ β 0 := le_trans (le_of_lt hξη) le_self_add
            exact le_trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle)
              (le_trans (hS_otp 0) (otp_mono (Set.subset_iUnion S 0)))
          · have hηle : η ≤ ξ := le_of_not_gt hξη
            have hsub_lt : ξ - η < γ := by
              by_contra hge
              have hle : γ ≤ ξ - η := le_of_not_gt hge
              have : η + γ ≤ ξ := by
                have := (Ordinal.isNormal_add_right η).monotone hle
                rwa [Ordinal.add_sub_cancel_of_le hηle] at this
              exact not_lt_of_ge this hξ
            have hmem : ξ - η ∈ Set.range seq0 := by rw [← hseq0]; exact hsub_lt
            obtain ⟨n, hn⟩ := hmem
            have hle : ξ ≤ β n := by
              calc ξ = η + (ξ - η) := (Ordinal.add_sub_cancel_of_le hηle).symm
                _ ≤ η + (seq0 n + 1) := (Ordinal.isNormal_add_right η).monotone
                    (by rw [hn]; exact Order.le_succ (ξ - η))
            exact le_trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle)
              (le_trans (hS_otp n) (otp_mono (Set.subset_iUnion S n)))

/-- Base 1 (`ω_ 1 ^ n`, `n ≥ 1`): `HasCountableDisjointSplit (ω_ 1 ^ n)` (immediately yields
all of Class 2b via `hasHalving_mul_countable_opow` and `hasIndep_mul_countable_opow`!). -/
private lemma hasCountableDisjointSplit_omega1_pow (n : ℕ) (hn : 1 ≤ n) :
    HasCountableDisjointSplit (ω_ 1 ^ (n : Ordinal.{0})) := by
  intro V T I _ _ hTcnt B C hB_otp hB_cov hdisj hsmall
  classical
  have hblk : ∀ t : T, ∃ k, k < n ∧ ∃ (E : W1Pow (n - k) → Set V) (f : W1Pow (n - k) → I),
      Function.Injective f ∧ (∀ x, E x ⊆ B t) ∧
      (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
      (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := fun t =>
    master_omega1_pow_blocks n hn (B t) C (hB_otp t) (hB_cov t) hdisj (hsmall t)
  let kOf : T → ℕ := fun t => Classical.choose (hblk t)
  have hk_lt : ∀ t, kOf t < n := fun t => (Classical.choose_spec (hblk t)).1
  let dOf : T → ℕ := fun t => n - kOf t - 1
  have hd_eq : ∀ t, n - kOf t = dOf t + 1 := fun t => by have := hk_lt t; dsimp [dOf]; omega
  have hex_t : ∀ t : T, ∃ (E : W1Pow (dOf t + 1) → Set V) (f : W1Pow (dOf t + 1) → I),
      Function.Injective f ∧ (∀ x, E x ⊆ B t) ∧
      (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
      (∀ x, ω_ 1 ^ (kOf t : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := by
    intro t
    obtain ⟨_, E0, f0, hf0, hE0s, hE0l, hE0o⟩ := Classical.choose_spec (hblk t)
    let ec : W1Pow (dOf t + 1) ≃o W1Pow (n - kOf t) := w1PowCast (hd_eq t).symm
    exact ⟨fun x => E0 (ec x), fun x => f0 (ec x),
      fun _ _ h => ec.injective (hf0 h), fun x => hE0s (ec x),
      fun _ _ hxy => hE0l _ _ (ec.lt_iff_lt.mpr hxy), fun x => hE0o (ec x)⟩
  choose E f hf_inj hE_sub hE_lt hE_otp using hex_t
  let P := Σ t : T, W1Pow (dOf t)
  have hP : #P ≤ ℵ_ 1 := by
    rw [Cardinal.mk_sigma]
    have hle1 : Cardinal.sum (fun t : T => #(W1Pow (dOf t))) ≤
        Cardinal.sum (fun _ : T => (ℵ_ 1 : Cardinal.{0})) :=
      Cardinal.sum_le_sum _ _ (fun t => w1Pow_card_le (dOf t))
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id] at hle1
    have hTle : #T ≤ ℵ_ 1 :=
      le_trans Cardinal.mk_le_aleph0 (le_of_lt Cardinal.aleph0_lt_aleph_one)
    exact hle1.trans ((mul_le_mul' hTle le_rfl).trans_eq
      (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one)))
  let F : P → W1 → I := fun p γ => f p.1 (toLex (p.2, γ))
  have hF : ∀ p : P, Function.Injective (F p) := fun p γ1 γ2 hEq =>
    congrArg (fun z : W1Pow (dOf p.1 + 1) => (ofLex z).2) (hf_inj p.1 hEq)
  obtain ⟨h, hh_mono, _, hh_inj⟩ := omega1_thin_1d_avoid hP ∅ Set.countable_empty F hF
  let g : (t : T) → W1Pow (dOf t + 1) ↪o W1Pow (dOf t + 1) := fun t =>
    OrderEmbedding.ofStrictMono
      (fun x => toLex ((ofLex x).1, h ⟨t, (ofLex x).1⟩ (ofLex x).2))
      (fun x y hxy => by
        have hlex : Prod.Lex ((· < ·) : W1Pow (dOf t) → _) ((· < ·) : W1 → _) (ofLex x) (ofLex y) := hxy
        change Prod.Lex ((· < ·) : W1Pow (dOf t) → _) ((· < ·) : W1 → _)
          ((ofLex x).1, h ⟨t, (ofLex x).1⟩ (ofLex x).2)
          ((ofLex y).1, h ⟨t, (ofLex y).1⟩ (ofLex y).2)
        rw [Prod.lex_def] at hlex ⊢
        rcases hlex with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · right
          refine ⟨h1, ?_⟩
          rw [h1]
          exact hh_mono ⟨t, (ofLex y).1⟩ h2)
  let J : T → Set I := fun t => Set.range (fun x : W1Pow (dOf t + 1) => f t (g t x))
  refine ⟨J, ?_, ?_⟩
  · intro t1 t2 hne
    rw [Set.disjoint_left]
    rintro _ ⟨x1, rfl⟩ ⟨x2, hEq⟩
    have h1 := hh_inj (a₁ := (⟨t1, (ofLex x1).1⟩, (ofLex x1).2))
      (a₂ := (⟨t2, (ofLex x2).1⟩, (ofLex x2).2)) hEq.symm
    exact hne (congrArg (fun z : P × W1 => z.1.1) h1)
  · intro t
    have hge := otp_iUnion_blocks_ge
      (S := fun x : W1Pow (dOf t + 1) => E t (g t x) ∩ C (f t (g t x)))
      (fun x y hxy u hu v hv => hE_lt t _ _ ((g t).lt_iff_lt.mpr hxy) u hu.1 v hv.1)
      (fun x => hE_otp t (g t x))
    have hkn : (kOf t : Ordinal.{0}) + ((dOf t + 1 : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) := by
      have := hd_eq t; have := hk_lt t; norm_cast; omega
    rw [w1Pow_type, ← Ordinal.opow_add, hkn] at hge
    refine le_trans hge (otp_mono (Set.iUnion_subset (fun x v ⟨hvE, hvC⟩ => ?_)))
    exact ⟨hE_sub t _ hvE, Set.mem_iUnion₂.mpr ⟨f t (g t x), ⟨x, rfl⟩, hvC⟩⟩

/-- The 3-line cofinality lemma for `ω_ 1 ^ (ω + 1)`: if `B : W1 → Set V` are strictly ordered
blocks and for arbitrarily large `n : ℕ` the set `{ξ : W1 | ω_ 1 ^ (n + 1) ≤ otp (S ∩ B ξ)}` is
uncountable, then `ω_ 1 ^ (ω + 1) ≤ otp S`. -/
private lemma cofinal_omega1_omega_plus_one {V : Type} [LinearOrder V] [WellFoundedLT V]
    {B : W1 → Set V} (hB_lt : ∀ ξ1 ξ2, ξ1 < ξ2 → ∀ x ∈ B ξ1, ∀ y ∈ B ξ2, x < y)
    {S : Set V}
    (hcof : ∀ N : ℕ, ∃ n ≥ N, ¬ {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ)}.Countable) :
    ω_ 1 ^ (ω + 1) ≤ otp S := by
  classical
  have hstep : ∀ (ζ : W1) (prev : ∀ ζ', ζ' < ζ → W1 × W1),
      ∃ p : W1 × W1, p.1 < p.2 ∧
        (∀ ζ' (hζ' : ζ' < ζ), (prev ζ' hζ').2 < p.1) ∧
        ∀ N : ℕ, ∃ n ≥ N, ∃ ξ : W1, p.1 ≤ ξ ∧ ξ < p.2 ∧
          ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ) := by
    intro ζ prev
    let Pred : Set W1 := Set.Iio ζ
    have hPred_cnt : Pred.Countable := (w1_iic_countable ζ).mono Set.Iio_subset_Iic_self
    have hPred_inst : Countable Pred := hPred_cnt.to_subtype
    obtain ⟨a, ha⟩ := w1_exists_gt_countable
      (@Set.countable_range _ _ hPred_inst (fun z : Pred => (prev z.1 z.2).2))
    have hex_N : ∀ N : ℕ, ∃ n ≥ N, ∃ ξ : W1, a ≤ ξ ∧
        ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ) := by
      intro N
      obtain ⟨n, hnN, huncnt⟩ := hcof N
      have hne : ({ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ)} \ Set.Iio a).Nonempty := by
        by_contra hempty
        have hsub := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty)
        exact huncnt (((w1_iic_countable a).mono Set.Iio_subset_Iic_self).mono hsub)
      obtain ⟨ξ, hξS, hξge⟩ := hne
      exact ⟨n, hnN, ξ, le_of_not_gt hξge, hξS⟩
    let ξN : ℕ → W1 := fun N => Classical.choose (Classical.choose_spec (hex_N N)).2
    obtain ⟨b, hb⟩ := w1_exists_gt_countable ((Set.countable_range ξN).insert a)
    refine ⟨(a, b), hb a (Set.mem_insert a _), fun ζ' hζ' => ha _ ⟨⟨ζ', hζ'⟩, rfl⟩, fun N => ?_⟩
    have h1 := (Classical.choose_spec (hex_N N)).1
    have h2 := Classical.choose_spec (Classical.choose_spec (hex_N N)).2
    exact ⟨Classical.choose (hex_N N), h1, ξN N, h2.1, hb (ξN N) (Set.mem_insert_of_mem a ⟨N, rfl⟩), h2.2⟩
  let seg : W1 → W1 × W1 := WellFounded.fix wellFounded_lt (fun ζ ih => Classical.choose (hstep ζ ih))
  have hseg : ∀ ζ : W1, (seg ζ).1 < (seg ζ).2 ∧
      (∀ ζ' < ζ, (seg ζ').2 < (seg ζ).1) ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ ξ : W1, (seg ζ).1 ≤ ξ ∧ ξ < (seg ζ).2 ∧
        ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ) := by
    intro ζ
    have hEq : seg ζ = Classical.choose (hstep ζ (fun ζ' _ => seg ζ')) :=
      WellFounded.fix_eq wellFounded_lt _ ζ
    rw [hEq]
    have hs := Classical.choose_spec (hstep ζ (fun ζ' _ => seg ζ'))
    exact ⟨hs.1, fun ζ' hζ' => hs.2.1 ζ' hζ', hs.2.2⟩
  let D : W1 → Set V := fun ζ => S ∩ ⋃ ξ ∈ Set.Ico (seg ζ).1 (seg ζ).2, B ξ
  have hD_lt : ∀ ζ1 ζ2 : W1, ζ1 < ζ2 → ∀ x ∈ D ζ1, ∀ y ∈ D ζ2, x < y := by
    intro ζ1 ζ2 h12 x hx y hy
    rcases Set.mem_iUnion₂.mp hx.2 with ⟨ξ1, hξ1, hxB⟩
    rcases Set.mem_iUnion₂.mp hy.2 with ⟨ξ2, hξ2, hyB⟩
    have hlt_ξ : ξ1 < ξ2 := lt_of_lt_of_le (lt_trans hξ1.2 ((hseg ζ2).2.1 ζ1 h12)) hξ2.1
    exact hB_lt ξ1 ξ2 hlt_ξ x hxB y hyB
  have hD_otp : ∀ ζ : W1, ω_ 1 ^ (ω : Ordinal.{0}) ≤ otp (D ζ) := by
    intro ζ
    have hnorm := Ordinal.isNormal_opow one_lt_omega1
    rw [hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    refine Ordinal.iSup_le (fun ⟨β, hβ⟩ => ?_)
    obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.mp hβ
    obtain ⟨n, hnN, ξ, hξ1, hξ2, hξotp⟩ := (hseg ζ).2.2 N
    have hsub : S ∩ B ξ ⊆ D ζ := fun v ⟨hvS, hvB⟩ =>
      ⟨hvS, Set.mem_iUnion₂.mpr ⟨ξ, ⟨hξ1, hξ2⟩, hvB⟩⟩
    have hle_exp : (N : Ordinal.{0}) ≤ ((n + 1 : ℕ) : Ordinal.{0}) := by norm_cast; omega
    exact le_trans (Ordinal.opow_le_opow_right omega1_pos hle_exp) (le_trans hξotp (otp_mono hsub))
  have hge := otp_iUnion_blocks_ge hD_lt hD_otp
  rw [Ordinal.type_toType] at hge
  rw [Ordinal.opow_add, Ordinal.opow_one]
  exact le_trans hge (otp_mono (Set.iUnion_subset (fun _ => Set.inter_subset_left)))

/-- Helper: split a set of order type `≥ ω_ 1 ^ ω` into `ℕ`-many strictly ordered blocks of order
type `ω_ 1 ^ (n + 1)`. -/
private lemma split_omega1_omega_blocks {V : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} (hA : ω_ 1 ^ (ω : Ordinal.{0}) ≤ otp A) :
    ∃ B : ℕ → Set V,
      (∀ n, B n ⊆ A) ∧
      (∀ m n, m < n → ∀ x ∈ B m, ∀ y ∈ B n, x < y) ∧
      (∀ n, otp (B n) = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0})) := by
  classical
  -- Carve `B n` sequentially using `exists_cut_of_lt_otp` on the remaining tail of order type `ω_ 1 ^ ω`!
  let above : Option V → Set V := fun o =>
    match o with
    | none => A
    | some u => {v ∈ A | u < v}
  let St := {o : Option V // ω_ 1 ^ (ω : Ordinal.{0}) ≤ otp (above o)}
  let s0 : St := ⟨none, hA⟩
  have hstep : ∀ (n : ℕ) (s : St),
      ∃ (Bn : Set V) (y : V) (s' : St),
        Bn ⊆ above s.1 ∧ s'.1 = some y ∧ (∀ x ∈ Bn, x < y) ∧
        otp Bn = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
    intro n s
    have hlt_pow : ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) < ω_ 1 ^ (ω : Ordinal.{0}) :=
      (Ordinal.isNormal_opow one_lt_omega1).strictMono (Ordinal.natCast_lt_omega0 (n + 1))
    obtain ⟨y, hy, hcut⟩ := exists_cut_of_lt_otp (lt_of_lt_of_le hlt_pow s.2)
    let Bn : Set V := {v ∈ above s.1 | v < y}
    have htail : ω_ 1 ^ (ω : Ordinal.{0}) ≤ otp (above (some y)) := by
      obtain ⟨U, hUs, hU⟩ := exists_subset_otp_eq s.2
      rw [omega1_opow_eq_omega0_opow] at hU ⊢
      let Ule : Set V := {v ∈ U | v ≤ y}
      have hUle_lt : otp Ule < ω ^ (ω_ 1 * ω) := by
        have hsub : Ule ⊆ Bn ∪ {y} := fun v hv => by
          rcases eq_or_lt_of_le hv.2 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hUs hv.1, hlt⟩
        have hlt1 : otp Bn < ω ^ (ω_ 1 * ω) := by
          rw [hcut, ← omega1_opow_eq_omega0_opow]; exact hlt_pow
        have hlt2 : otp ({y} : Set V) < ω ^ (ω_ 1 * ω) := by
          rw [otp_singleton, ← omega1_opow_eq_omega0_opow]
          have h1w : (ω_ 1 : Ordinal.{0}) ≤ ω_ 1 ^ (ω : Ordinal.{0}) := by
            simpa [Ordinal.opow_one] using
              Ordinal.opow_le_opow_right omega1_pos (le_of_lt Ordinal.one_lt_omega0)
          exact lt_of_lt_of_le one_lt_omega1 h1w
        exact lt_of_le_of_lt (otp_mono hsub) (otp_union_lt_omega0_opow _ _ _ hlt1 hlt2)
      have hsd := otp_sdiff_eq_of_lt_opow hU hUle_lt
      have hsub : U \ Ule ⊆ above (some y) := by
        intro v ⟨hvU, hvn⟩
        have hvAb := hUs hvU
        have hvA : v ∈ A := by
          cases ho : s.1 with
          | none => rw [ho] at hvAb; exact hvAb
          | some u => rw [ho] at hvAb; exact hvAb.1
        exact ⟨hvA, lt_of_not_ge (fun hle => hvn ⟨hvU, hle⟩)⟩
      exact hsd.symm.le.trans (otp_mono hsub)
    exact ⟨Bn, y, ⟨some y, htail⟩, fun _ hv => hv.1, rfl, fun _ hv => hv.2, hcut⟩
  let nextSt : ℕ → St → St := fun n s =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep n s)))
  let seq : ℕ → St := Nat.rec s0 nextSt
  let B : ℕ → Set V := fun n => Classical.choose (hstep n (seq n))
  let y : ℕ → V := fun n => Classical.choose (Classical.choose_spec (hstep n (seq n)))
  have hspec : ∀ n, B n ⊆ above (seq n).1 ∧ (seq (n + 1)).1 = some (y n) ∧
      (∀ x ∈ B n, x < y n) ∧ otp (B n) = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := fun n =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep n (seq n))))
  have habove_sub : ∀ o, above o ⊆ A := by
    intro o; cases o with | none => exact Set.Subset.rfl | some _ => exact fun _ h => h.1
  have hy_lt : ∀ m n, m < n → ∀ z ∈ B n, y m < z := by
    intro m n hmn
    have hstep_y : ∀ k, m + 1 ≤ k → ∀ v ∈ above (seq k).1, y m < v := by
      intro k hk
      induction hk with
      | refl =>
        intro v hv
        rw [(hspec m).2.1] at hv
        exact hv.2
      | @step r _ ih =>
        intro v hv
        rw [(hspec r).2.1] at hv
        have hBne : (B r).Nonempty := otp_pos_iff.mp
          (by rw [(hspec r).2.2.2]; exact Ordinal.opow_pos _ omega1_pos)
        obtain ⟨w, hw⟩ := hBne
        exact lt_trans (lt_trans (ih w ((hspec r).1 hw)) ((hspec r).2.2.1 w hw)) hv.2
    intro z hz
    exact hstep_y n hmn z ((hspec n).1 hz)
  exact ⟨B, fun n => Set.Subset.trans (hspec n).1 (habove_sub _),
    fun m n hmn x hx z hz => lt_trans ((hspec m).2.2.1 x hx) (hy_lt m n hmn z hz),
    fun n => (hspec n).2.2.2⟩

/-- Base 2 (`ω_ 1 ^ ω`): `HasCountableDisjointSplit (ω_ 1 ^ ω)` (yields Class 3 Halving AND all
of Class 4!). -/
private lemma hasCountableDisjointSplit_omega1_omega :
    HasCountableDisjointSplit (ω_ 1 ^ (ω : Ordinal.{0})) := by
  intro V T I _ _ hTcnt B C hB_otp hB_cov hdisj hsmall
  classical
  have hblk : ∀ t : T, ∃ Bn : ℕ → Set V, (∀ n, Bn n ⊆ B t) ∧
      (∀ m n, m < n → ∀ x ∈ Bn m, ∀ y ∈ Bn n, x < y) ∧
      (∀ n, otp (Bn n) = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0})) :=
    fun t => split_omega1_omega_blocks (hB_otp t)
  choose Bn hBn_sub hBn_lt hBn_otp using hblk
  -- Split `T` into `TA` (infinitely many `n` have a full piece) and `TB` (tail has all pieces small).
  let isTA : T → Prop := fun t =>
    ∀ N : ℕ, ∃ n ≥ N, ∃ i : I, ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn t n ∩ C i)
  let TA := {t : T // isTA t}
  let TB := {t : T // ¬ isTA t}
  -- For `t : TA`, extract a sequence `(nseq t k, iseq t k)` with `k ≤ nseq t k`,
  -- `ω_ 1 ^ (nseq t k + 1) ≤ otp (Bn t.1 (nseq t k) ∩ C (iseq t k))`, and `iseq t` INJECTIVE!
  have hTA_seq : ∀ t : TA, ∃ (nseq : ℕ → ℕ) (iseq : ℕ → I),
      Function.Injective iseq ∧ (∀ k, k ≤ nseq k) ∧
      (∀ k, ω_ 1 ^ ((nseq k + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn t.1 (nseq k) ∩ C (iseq k))) := by
    intro t
    have hM_ex : ∀ i : I, ∃ M : ℕ, otp (B t.1 ∩ C i) < ω_ 1 ^ (M : Ordinal.{0}) := by
      intro i
      have hlt := hsmall t.1 i
      have hnorm := Ordinal.isNormal_opow one_lt_omega1
      rw [hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0] at hlt
      obtain ⟨⟨β, hβ⟩, hltβ⟩ := Ordinal.lt_iSup_iff.mp hlt
      obtain ⟨M, rfl⟩ := Ordinal.lt_omega0.mp hβ
      exact ⟨M, hltβ⟩
    let Mof : I → ℕ := fun i => Classical.choose (hM_ex i)
    have hM_spec : ∀ i, otp (B t.1 ∩ C i) < ω_ 1 ^ (Mof i : Ordinal.{0}) :=
      fun i => Classical.choose_spec (hM_ex i)
    let pickN : ℕ → ℕ := fun N => Classical.choose (t.2 N)
    let pickI : ℕ → I := fun N => Classical.choose (Classical.choose_spec (t.2 N)).2
    have hpick_spec : ∀ N, N ≤ pickN N ∧
        ω_ 1 ^ ((pickN N + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn t.1 (pickN N) ∩ C (pickI N)) := fun N =>
      ⟨(Classical.choose_spec (t.2 N)).1, Classical.choose_spec (Classical.choose_spec (t.2 N)).2⟩
    let Nseq : ℕ → ℕ := Nat.rec 0 (fun _ acc => max (acc + 1) (Mof (pickI acc)))
    have hN_step : ∀ k, Nseq k + 1 ≤ Nseq (k + 1) ∧ Mof (pickI (Nseq k)) ≤ Nseq (k + 1) :=
      fun k => ⟨le_max_left _ _, le_max_right _ _⟩
    have hN_mono : StrictMono Nseq := strictMono_nat_of_lt_succ (fun k =>
      Nat.lt_of_succ_le (hN_step k).1)
    have hN_ge : ∀ k, k ≤ Nseq k := fun k => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact le_trans (Nat.succ_le_succ ih) (hN_step k).1
    refine ⟨fun k => pickN (Nseq k), fun k => pickI (Nseq k), ?_,
      fun k => le_trans (hN_ge k) (hpick_spec (Nseq k)).1,
      fun k => (hpick_spec (Nseq k)).2⟩
    intro k1 k2 hEq
    by_contra hne
    have hlt_imp : ∀ a b, a < b → pickI (Nseq a) ≠ pickI (Nseq b) := by
      intro a b hab hEq'
      have hMle : Mof (pickI (Nseq a)) ≤ Nseq b :=
        le_trans (hN_step a).2 (hN_mono.monotone hab)
      have hle_exp : (Mof (pickI (Nseq a)) : Ordinal.{0}) ≤ ((pickN (Nseq b) + 1 : ℕ) : Ordinal.{0}) := by
        have := (hpick_spec (Nseq b)).1; norm_cast; omega
      have hlt1 := hM_spec (pickI (Nseq a))
      have hge1 : ω_ 1 ^ ((pickN (Nseq b) + 1 : ℕ) : Ordinal.{0}) ≤ otp (B t.1 ∩ C (pickI (Nseq b))) :=
        le_trans (hpick_spec (Nseq b)).2 (otp_mono (Set.inter_subset_inter_left _ (hBn_sub t.1 _)))
      rw [← hEq'] at hge1
      exact not_lt_of_ge (le_trans (Ordinal.opow_le_opow_right omega1_pos hle_exp) hge1) hlt1
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hlt_imp k1 k2 h1 hEq
    · exact hlt_imp k2 k1 h2 hEq.symm
  choose nseq iseq hiseq_inj hnseq_ge hnseq_hit using hTA_seq
  let U : TA → Set I := fun t => Set.range (iseq t)
  have hU_inf : ∀ t : TA, (U t).Infinite := fun t => Set.infinite_range_of_injective (hiseq_inj t)
  have hTA_cnt : Countable TA := Subtype.countable
  obtain ⟨JA, hJA_disj, hJA_spec⟩ := @disjoint_infinite_subsets TA I hTA_cnt U hU_inf
  have hJA_cnt : ∀ t : TA, (JA t).Countable := fun t =>
    (Set.countable_range (iseq t)).mono (hJA_spec t).1
  let Avoid : Set I := ⋃ t : TA, JA t
  have hAvoid_cnt : Avoid.Countable := @Set.countable_iUnion _ _ _ hTA_cnt hJA_cnt
  -- Every `t : TA` achieves `ω_ 1 ^ ω` using `JA t`!
  have hJA_hit : ∀ t : TA, ω_ 1 ^ (ω : Ordinal.{0}) ≤ otp (B t.1 ∩ ⋃ i ∈ JA t, C i) := by
    intro t
    have hnorm := Ordinal.isNormal_opow one_lt_omega1
    rw [hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0]
    refine Ordinal.iSup_le (fun ⟨β, hβ⟩ => ?_)
    obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.mp hβ
    let FinPrefix : Set I := (iseq t) '' {k : ℕ | k < N}
    have hFin_fin : FinPrefix.Finite := (Set.finite_lt_nat N).image (iseq t)
    obtain ⟨i, hiJA, hiNot⟩ := ((hJA_spec t).2.sdiff hFin_fin).nonempty
    obtain ⟨k, rfl⟩ := (hJA_spec t).1 hiJA
    have hkN : N ≤ k := by
      by_contra hlt
      exact hiNot ⟨k, lt_of_not_ge hlt, rfl⟩
    have hle_exp : (N : Ordinal.{0}) ≤ ((nseq t k + 1 : ℕ) : Ordinal.{0}) := by
      have := hnseq_ge t k; norm_cast; omega
    have hsub : Bn t.1 (nseq t k) ∩ C (iseq t k) ⊆ B t.1 ∩ ⋃ j ∈ JA t, C j :=
      fun v ⟨hvB, hvC⟩ => ⟨hBn_sub t.1 _ hvB, Set.mem_iUnion₂.mpr ⟨iseq t k, hiJA, hvC⟩⟩
    exact le_trans (Ordinal.opow_le_opow_right omega1_pos hle_exp)
      (le_trans (hnseq_hit t k) (otp_mono hsub))
  -- Now handle `TB`: for each `t : TB`, there exists `Nt t` such that for all `n ≥ Nt t`,
  -- all pieces `Bn t.1 n ∩ C i` have order type `< ω_ 1 ^ (n + 1)`.
  have hTB_N : ∀ t : TB, ∃ N : ℕ, ∀ n ≥ N, ∀ i : I,
      otp (Bn t.1 n ∩ C i) < ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) := by
    intro t
    by_contra hno
    apply t.2
    intro N
    by_contra hnoN
    apply hno
    refine ⟨N, fun n hn i => lt_of_not_ge (fun hge => hnoN ⟨n, hn, i, hge⟩)⟩
  choose Nt hNt using hTB_N
  let idxTB : TB × ℕ → ℕ := fun q => Nt q.1 + q.2
  have hblkTB : ∀ q : TB × ℕ, ∃ k, k < idxTB q + 1 ∧
      ∃ (E : W1Pow (idxTB q + 1 - k) → Set V) (f : W1Pow (idxTB q + 1 - k) → I),
      Function.Injective f ∧ (∀ x, E x ⊆ Bn q.1.1 (idxTB q)) ∧
      (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
      (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := fun q =>
    master_omega1_pow_blocks (idxTB q + 1) (Nat.succ_pos _) (Bn q.1.1 (idxTB q)) C
      (hBn_otp q.1.1 (idxTB q)).ge
      (Set.Subset.trans (hBn_sub q.1.1 (idxTB q)) (hB_cov q.1.1))
      hdisj (hNt q.1 (idxTB q) (Nat.le_add_right _ _))
  let kTB : TB × ℕ → ℕ := fun q => Classical.choose (hblkTB q)
  have hkTB_lt : ∀ q, kTB q < idxTB q + 1 := fun q => (Classical.choose_spec (hblkTB q)).1
  let dTB : TB × ℕ → ℕ := fun q => idxTB q + 1 - kTB q - 1
  have hdTB_eq : ∀ q, idxTB q + 1 - kTB q = dTB q + 1 := fun q => by
    have := hkTB_lt q; dsimp [dTB]; omega
  have hexTB : ∀ q : TB × ℕ,
      ∃ (E : W1Pow (dTB q + 1) → Set V) (f : W1Pow (dTB q + 1) → I),
      Function.Injective f ∧ (∀ x, E x ⊆ Bn q.1.1 (idxTB q)) ∧
      (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
      (∀ x, ω_ 1 ^ (kTB q : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := by
    intro q
    obtain ⟨_, E0, f0, hf0, hE0s, hE0l, hE0o⟩ := Classical.choose_spec (hblkTB q)
    let ec : W1Pow (dTB q + 1) ≃o W1Pow (idxTB q + 1 - kTB q) := w1PowCast (hdTB_eq q).symm
    exact ⟨fun x => E0 (ec x), fun x => f0 (ec x),
      fun _ _ h => ec.injective (hf0 h), fun x => hE0s (ec x),
      fun _ _ hxy => hE0l _ _ (ec.lt_iff_lt.mpr hxy), fun x => hE0o (ec x)⟩
  choose ETB fTB hfTB_inj hETB_sub hETB_lt hETB_otp using hexTB
  let P := Σ q : TB × ℕ, W1Pow (dTB q)
  have hP : #P ≤ ℵ_ 1 := by
    rw [Cardinal.mk_sigma]
    have hle1 : Cardinal.sum (fun q : TB × ℕ => #(W1Pow (dTB q))) ≤
        Cardinal.sum (fun _ : TB × ℕ => (ℵ_ 1 : Cardinal.{0})) :=
      Cardinal.sum_le_sum _ _ (fun q => w1Pow_card_le (dTB q))
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id] at hle1
    have hTB_cnt : Countable TB := Subtype.countable
    have hQ_cnt : Countable (TB × ℕ) := inferInstance
    have hQle : #(TB × ℕ) ≤ ℵ_ 1 :=
      le_trans (@Cardinal.mk_le_aleph0 _ hQ_cnt) (le_of_lt Cardinal.aleph0_lt_aleph_one)
    exact hle1.trans ((mul_le_mul' hQle le_rfl).trans_eq
      (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one)))
  let F : P → W1 → I := fun p γ => fTB p.1 (toLex (p.2, γ))
  have hF : ∀ p : P, Function.Injective (F p) := fun p γ1 γ2 hEq =>
    congrArg (fun z : W1Pow (dTB p.1 + 1) => (ofLex z).2) (hfTB_inj p.1 hEq)
  obtain ⟨h, hh_mono, hh_avoid, hh_inj⟩ := omega1_thin_1d_avoid hP Avoid hAvoid_cnt F hF
  let gTB : (q : TB × ℕ) → W1Pow (dTB q + 1) ↪o W1Pow (dTB q + 1) := fun q =>
    OrderEmbedding.ofStrictMono
      (fun x => toLex ((ofLex x).1, h ⟨q, (ofLex x).1⟩ (ofLex x).2))
      (fun x y hxy => by
        have hlex : Prod.Lex ((· < ·) : W1Pow (dTB q) → _) ((· < ·) : W1 → _) (ofLex x) (ofLex y) := hxy
        change Prod.Lex ((· < ·) : W1Pow (dTB q) → _) ((· < ·) : W1 → _)
          ((ofLex x).1, h ⟨q, (ofLex x).1⟩ (ofLex x).2)
          ((ofLex y).1, h ⟨q, (ofLex y).1⟩ (ofLex y).2)
        rw [Prod.lex_def] at hlex ⊢
        rcases hlex with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · right
          refine ⟨h1, ?_⟩
          rw [h1]
          exact hh_mono ⟨q, (ofLex y).1⟩ h2)
  let JB : TB → Set I := fun t =>
    ⋃ m : ℕ, Set.range (fun x : W1Pow (dTB (t, m) + 1) => fTB (t, m) (gTB (t, m) x))
  let J : T → Set I := fun t =>
    if ht : isTA t then JA ⟨t, ht⟩ else JB ⟨t, ht⟩
  refine ⟨J, ?_, ?_⟩
  · intro t1 t2 hne
    dsimp only [J]
    by_cases h1 : isTA t1 <;> by_cases h2 : isTA t2
    · simp only [dif_pos h1, dif_pos h2]
      exact hJA_disj (fun h => hne (congrArg Subtype.val h))
    · simp only [dif_pos h1, dif_neg h2]
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases Set.mem_iUnion.mp hi2 with ⟨m, x, rfl⟩
      exact hh_avoid ⟨(⟨t2, h2⟩, m), (ofLex x).1⟩ (ofLex x).2
        (Set.mem_iUnion.mpr ⟨⟨t1, h1⟩, hi1⟩)
    · simp only [dif_neg h1, dif_pos h2]
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases Set.mem_iUnion.mp hi1 with ⟨m, x, rfl⟩
      exact hh_avoid ⟨(⟨t1, h1⟩, m), (ofLex x).1⟩ (ofLex x).2
        (Set.mem_iUnion.mpr ⟨⟨t2, h2⟩, hi2⟩)
    · simp only [dif_neg h1, dif_neg h2]
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases Set.mem_iUnion.mp hi1 with ⟨m1, x1, rfl⟩
      rcases Set.mem_iUnion.mp hi2 with ⟨m2, x2, hEq⟩
      have hInj := hh_inj (a₁ := (⟨(⟨t1, h1⟩, m1), (ofLex x1).1⟩, (ofLex x1).2))
        (a₂ := (⟨(⟨t2, h2⟩, m2), (ofLex x2).1⟩, (ofLex x2).2)) hEq.symm
      exact hne (congrArg (fun z : P × W1 => z.1.1.1.1) hInj)
  · intro t
    dsimp only [J]
    by_cases ht : isTA t
    · simp only [dif_pos ht]
      exact hJA_hit ⟨t, ht⟩
    · simp only [dif_neg ht]
      let tb : TB := ⟨t, ht⟩
      have hnorm := Ordinal.isNormal_opow one_lt_omega1
      rw [hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0]
      refine Ordinal.iSup_le (fun ⟨β, hβ⟩ => ?_)
      obtain ⟨M, rfl⟩ := Ordinal.lt_omega0.mp hβ
      let q : TB × ℕ := (tb, M)
      have hge := otp_iUnion_blocks_ge
        (S := fun x : W1Pow (dTB q + 1) => ETB q (gTB q x) ∩ C (fTB q (gTB q x)))
        (fun x y hxy u hu v hv => hETB_lt q _ _ ((gTB q).lt_iff_lt.mpr hxy) u hu.1 v hv.1)
        (fun x => hETB_otp q (gTB q x))
      have hkn : (kTB q : Ordinal.{0}) + ((dTB q + 1 : ℕ) : Ordinal.{0}) =
          ((idxTB q + 1 : ℕ) : Ordinal.{0}) := by
        have := hdTB_eq q; have := hkTB_lt q; norm_cast; omega
      rw [w1Pow_type, ← Ordinal.opow_add, hkn] at hge
      have hle_exp : (M : Ordinal.{0}) ≤ ((idxTB q + 1 : ℕ) : Ordinal.{0}) := by
        dsimp [idxTB, q]; norm_cast; omega
      refine le_trans (Ordinal.opow_le_opow_right omega1_pos hle_exp) (le_trans hge (otp_mono ?_))
      refine Set.iUnion_subset (fun x v ⟨hvE, hvC⟩ => ⟨hBn_sub t (idxTB q) (hETB_sub q _ hvE), ?_⟩)
      exact Set.mem_iUnion₂.mpr ⟨fTB q (gTB q x), Set.mem_iUnion.mpr ⟨M, x, rfl⟩, hvC⟩

/-- Class 3 Halving: `HasHalving (ω_ 1 ^ ω)`. -/
private lemma hasHalving_omega1_omega : HasHalving (ω_ 1 ^ (ω : Ordinal.{0})) :=
  hasHalving_of_countableDisjointSplit hasCountableDisjointSplit_omega1_omega

/-- Class 3 `HasIndep`: `HasIndep (ω_ 1 ^ ω)`. -/
private lemma hasIndep_omega1_omega : HasIndep (ω_ 1 ^ (ω : Ordinal.{0})) := by
  intro V _ _ G A hray hA
  have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
  have hEq : ω_ 1 ^ (ω : Ordinal.{0}) = ω ^ (ω_ 1 * ω) := omega1_opow_eq_omega0_opow ω
  have hlim : Order.IsSuccLimit (ω_ 1 ^ (ω : Ordinal.{0})) := by
    rw [hEq]
    apply isSuccLimit_omega0_opow
    have : (1 : Ordinal.{0}) ≤ ω_ 1 := le_of_lt one_lt_omega1
    exact le_trans this (Ordinal.le_mul_left (ω_ 1) Ordinal.omega0_pos)
  have hH : HasHalving (ω ^ (ω_ 1 * ω)) := hEq ▸ hasHalving_omega1_omega
  revert hA
  induction hR with
  | @finite U hUfin =>
    intro hU
    exfalso
    have hcard : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
    have hord : otp U < ω := by
      have : otp U < (ℵ₀ : Cardinal.{0}).ord := by
        rw [Cardinal.lt_ord, otp, Ordinal.card_type]; exact hcard
      simpa using this
    have hge : ω ≤ ω_ 1 ^ (ω : Ordinal.{0}) := by
      rw [hEq]
      simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos
        (le_trans (le_of_lt one_lt_omega1) (Ordinal.le_mul_left (ω_ 1) Ordinal.omega0_pos))
    exact not_lt_of_ge (hU ▸ hge) hord
  | @split U F hF hC ihR =>
    intro hU
    classical
    have hUf : otp (U \ F) = ω_ 1 ^ (ω : Ordinal.{0}) :=
      (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim) hF).trans hU
    let Comp := (G.induce (U \ F)).ConnectedComponent
    let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
    have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
      intro c1 c2 hne
      rw [Set.disjoint_left]
      rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq'⟩
      exact hne (ha1.symm.trans ((Subtype.ext hEq'.symm) ▸ ha2))
    have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
      Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
    by_cases hbig : ∃ c : Comp, ω_ 1 ^ (ω : Ordinal.{0}) ≤ otp ((U \ F) ∩ Cset c)
    · obtain ⟨c, hc⟩ := hbig
      have hEq_c : otp (Cset c) = ω_ 1 ^ (ω : Ordinal.{0}) := le_antisymm
        ((otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU)
        (le_trans hc (otp_mono Set.inter_subset_right))
      obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
      exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
    · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω ^ (ω_ 1 * ω) := fun c => by
        rw [← hEq]; exact lt_of_not_ge (fun h => hbig ⟨c, h⟩)
      let β : ℕ → Ordinal.{0} := fun n => ω_ 1 * ((n + 1 : ℕ) : Ordinal.{0})
      have hβ_lt : ∀ n, β n < ω_ 1 * ω := fun n =>
        (Ordinal.isNormal_mul_right omega1_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 1))
      obtain ⟨J, B, hJ_disj, _, hB_sub, hB_otp⟩ := dynamic_omega_carving hH
        β hβ_lt (hEq ▸ hUf.ge) hcov hdisj hsmall
      have hpick : ∀ n : ℕ, ∃ S ⊆ B n, G.IsIndepSet S ∧
          ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp S := fun n => by
        have hBn' : ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (B n) := by
          rw [omega1_opow_eq_omega0_opow]; exact hB_otp n
        exact hasIndep_of_le (hasIndep_omega1_pow (n + 1) (Nat.succ_pos n)) hray hBn'
      choose S hS_sub hS_ind hS_otp using hpick
      refine ⟨⋃ n, S n, ?_, ?_, ?_⟩
      · exact Set.iUnion_subset (fun n => Set.Subset.trans (hS_sub n)
          (Set.Subset.trans (hB_sub n) (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
      · intro x hx y hy hxy
        rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
        rcases Set.mem_iUnion.mp hy with ⟨n, hyn⟩
        by_cases hmn : m = n
        · subst hmn; exact hS_ind m hxm hyn hxy
        · rcases Set.mem_iUnion₂.mp (hB_sub m (hS_sub m hxm)).2 with ⟨c1, hc1, hxc1⟩
          rcases Set.mem_iUnion₂.mp (hB_sub n (hS_sub n hyn)).2 with ⟨c2, hc2, hyc2⟩
          have hcne : c1 ≠ c2 := fun heq =>
            Set.disjoint_left.mp (hJ_disj hmn) hc1 (heq ▸ hc2)
          exact not_adj_of_ne_component hcne hxc1 hyc2
      · have hnorm := Ordinal.isNormal_opow one_lt_omega1
        rw [hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0]
        refine Ordinal.iSup_le (fun ⟨γ, hγ⟩ => ?_)
        obtain ⟨N, rfl⟩ := Ordinal.lt_omega0.mp hγ
        have hle_exp : (N : Ordinal.{0}) ≤ ((N + 1 : ℕ) : Ordinal.{0}) := by norm_cast; omega
        exact le_trans (Ordinal.opow_le_opow_right omega1_pos hle_exp)
          (le_trans (hS_otp N) (otp_mono (Set.subset_iUnion S N)))

end ProductLiftAndClass3

section Class5Omega1OmegaSucc

private lemma w1_univ_uncountable : ¬ (Set.univ : Set W1).Countable := by
  intro hcnt
  have hle : #(Set.univ : Set W1) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hcnt.to_subtype
  rw [Cardinal.mk_univ, w1_card] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one

/-- `HasIndep (ω_ 1 ^ k)` for ALL `k : ℕ` (including `k = 0`, where `ω_ 1 ^ 0 = 1`). -/
private lemma hasIndep_omega1_pow_all (k : ℕ) : HasIndep (ω_ 1 ^ (k : Ordinal.{0})) := by
  cases k with
  | zero =>
    intro V _ _ G A _ hA
    rw [Nat.cast_zero, Ordinal.opow_zero] at hA ⊢
    obtain ⟨v, hv⟩ := otp_pos_iff.mp (hA.symm ▸ zero_lt_one)
    refine ⟨{v}, Set.singleton_subset_iff.mpr hv, ?_, by rw [otp_singleton]⟩
    intro x hx y hy hxy
    exact absurd (hx.trans hy.symm) hxy
  | succ m =>
    exact hasIndep_omega1_pow (m + 1) (Nat.succ_pos m)

/-- Key extraction for Case B of `ω_ 1 ^ (ω + 1)`: if every index `i` hits at most countably
many `Bn ξ n` with order type `ω_ 1 ^ (n + 1)`, then either:
- (Subcase B1) there is a strictly monotone `e : W1 → W1` and injective `f : W1 → I` hitting
  `Bn (e γ) n` with order type `ω_ 1 ^ (n + 1)`, OR
- (Subcase B2) there exist `k, d` with `k + (d + 1) = n + 1`, strictly monotone `e : W1 → W1`,
  and for each `γ : W1` ordered blocks `E γ : W1Pow (d + 1) → Set V` in `B (e γ)` with injective
  `f γ : W1Pow (d + 1) → I` hitting `E γ x` with order type `ω_ 1 ^ k`. -/
private lemma class5_caseB_extract {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {B : W1 → Set V} {Bn : W1 → ℕ → Set V} {C : I → Set V}
    (hBn_sub : ∀ ξ n, Bn ξ n ⊆ B ξ)
    (hBn_otp : ∀ ξ n, otp (Bn ξ n) = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}))
    (hcov : ∀ ξ, B ξ ⊆ ⋃ i, C i)
    (hdisj : Pairwise (fun i1 i2 => Disjoint (C i1) (C i2)))
    (n : ℕ)
    (hcnt : ∀ i : I, {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C i)}.Countable) :
    (∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → I),
      StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B (e γ)) ∧
      (∀ γ, ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ C (f γ)))) ∨
    (∃ (k d : ℕ) (e : W1 → W1) (E : W1 → W1Pow (d + 1) → Set V) (f : W1 → W1Pow (d + 1) → I),
      k + (d + 1) = n + 1 ∧ StrictMono e ∧ (∀ γ, Function.Injective (f γ)) ∧
      (∀ γ x, E γ x ⊆ B (e γ)) ∧
      (∀ γ x y, x < y → ∀ u ∈ E γ x, ∀ v ∈ E γ y, u < v) ∧
      (∀ γ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E γ x ∩ C (f γ x)))) := by
  classical
  let Sfull : Set W1 := {ξ | ∃ i : I, ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C i)}
  by_cases hfull : ¬ Sfull.Countable
  · left
    let pick : W1 → I := fun ξ =>
      if h : ξ ∈ Sfull then Classical.choose h
      else
        let hne : (Bn ξ n).Nonempty := otp_pos_iff.mp (by rw [hBn_otp ξ n]; exact Ordinal.opow_pos _ omega1_pos)
        Classical.choose (Set.mem_iUnion.mp (hcov ξ (hBn_sub ξ n (Classical.choose_spec hne))))
    have hpick_spec : ∀ ξ ∈ Sfull, ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C (pick ξ)) :=
      fun ξ hξ => by simp only [pick, dif_pos hξ]; exact Classical.choose_spec hξ
    have hfib_cnt : ∀ i : I, {ξ ∈ Sfull | pick ξ = i}.Countable := fun i =>
      (hcnt i).mono (fun ξ ⟨hξS, hEq⟩ => hEq ▸ hpick_spec ξ hξS)
    obtain ⟨e, he_mem, hf_inj⟩ := w1_distinct_of_countable_fibers hfull pick hfib_cnt
    exact ⟨e, fun γ => Bn (e γ) n, fun γ => pick (e γ), e.strictMono, hf_inj,
      fun γ => hBn_sub (e γ) n, fun γ => hpick_spec (e γ) (he_mem γ)⟩
  · right
    have hcompl_uncnt : ¬ Sfullᶜ.Countable := by
      intro hcc
      have hfull_cnt : Sfull.Countable := not_not.mp hfull
      have hun : (Sfull ∪ Sfullᶜ).Countable := hfull_cnt.union hcc
      rw [Set.union_compl_self] at hun
      exact w1_univ_uncountable hun
    have hblk : ∀ ξ : ↑(Sfullᶜ), ∃ k, k < n + 1 ∧
        ∃ (E : W1Pow (n + 1 - k) → Set V) (f : W1Pow (n + 1 - k) → I),
        Function.Injective f ∧ (∀ x, E x ⊆ Bn ξ.1 n) ∧
        (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
        (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := fun ξ =>
      master_omega1_pow_blocks (n + 1) (Nat.succ_pos n) (Bn ξ.1 n) C
        (hBn_otp ξ.1 n).ge (Set.Subset.trans (hBn_sub ξ.1 n) (hcov ξ.1)) hdisj
        (fun i => lt_of_not_ge (fun hge => ξ.2 ⟨i, hge⟩))
    let kOf : W1 → ℕ := fun ξ => if h : ξ ∈ Sfullᶜ then Classical.choose (hblk ⟨ξ, h⟩) else 0
    obtain ⟨k, hSk_uncnt⟩ := w1_pigeonhole_countable hcompl_uncnt kOf
    have hSk_ne : {ξ ∈ Sfullᶜ | kOf ξ = k}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hSk_uncnt
      exact hSk_uncnt Set.countable_empty
    obtain ⟨ξ0, hξ0c, hξ0k⟩ := hSk_ne
    have hk_lt : k < n + 1 := by
      have := (Classical.choose_spec (hblk ⟨ξ0, hξ0c⟩)).1
      simp only [kOf, dif_pos hξ0c] at hξ0k
      rwa [← hξ0k]
    let d : ℕ := n + 1 - k - 1
    have hkd : k + (d + 1) = n + 1 := by dsimp [d]; omega
    have hnd : n + 1 - k = d + 1 := by dsimp [d]; omega
    obtain ⟨e, he_mem⟩ := w1_embedding_of_uncountable hSk_uncnt
    have hex_γ : ∀ γ : W1, ∃ (E : W1Pow (d + 1) → Set V) (f : W1Pow (d + 1) → I),
        Function.Injective f ∧ (∀ x, E x ⊆ B (e γ)) ∧
        (∀ x y, x < y → ∀ u ∈ E x, ∀ v ∈ E y, u < v) ∧
        (∀ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E x ∩ C (f x))) := by
      intro γ
      have hγc : e γ ∈ Sfullᶜ := (he_mem γ).1
      have hγk : Classical.choose (hblk ⟨e γ, hγc⟩) = k := by
        have := (he_mem γ).2
        dsimp only [kOf] at this
        rwa [dif_pos hγc] at this
      obtain ⟨_, E0, f0, hf0, hE0s, hE0l, hE0o⟩ := Classical.choose_spec (hblk ⟨e γ, hγc⟩)
      have heq_dim : d + 1 = n + 1 - Classical.choose (hblk ⟨e γ, hγc⟩) := by rw [hγk, hnd]
      let ec : W1Pow (d + 1) ≃o W1Pow (n + 1 - Classical.choose (hblk ⟨e γ, hγc⟩)) := w1PowCast heq_dim
      refine ⟨fun x => E0 (ec x), fun x => f0 (ec x), fun _ _ h => ec.injective (hf0 h),
        fun x => Set.Subset.trans (hE0s (ec x)) (hBn_sub (e γ) n),
        fun _ _ hxy => hE0l _ _ (ec.lt_iff_lt.mpr hxy), fun x => ?_⟩
      exact le_trans (by rw [← hγk]) (hE0o (ec x))
    choose E f hf_inj hE_sub hE_lt hE_otp using hex_γ
    exact ⟨k, d, e, E, f, hkd, e.strictMono, hf_inj, hE_sub, hE_lt, hE_otp⟩

/-- Helper: given `ω_ 1 ^ (ω + 1) ≤ otp A` and disjoint `C` with `otp (A ∩ C i) < ω_ 1 ^ (ω + 1)`,
every index `i` can hit uncountably many `Bn ξ n` for at most finitely many `n`. -/
private lemma class5_Mof_exists {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {B : W1 → Set V} {Bn : W1 → ℕ → Set V} {C : I → Set V}
    (hB_sub : ∀ ξ, B ξ ⊆ A)
    (hB_lt : ∀ ξ1 ξ2, ξ1 < ξ2 → ∀ x ∈ B ξ1, ∀ y ∈ B ξ2, x < y)
    (hBn_sub : ∀ ξ n, Bn ξ n ⊆ B ξ)
    (hsmall : ∀ i, otp (A ∩ C i) < ω_ 1 ^ (ω + 1)) :
    ∀ i : I, ∃ M : ℕ, ∀ n ≥ M,
      {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C i)}.Countable := by
  intro i
  by_contra hno
  have hcof : ∀ N : ℕ, ∃ n ≥ N,
      ¬ {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp ((A ∩ C i) ∩ B ξ)}.Countable := by
    intro N
    have hnot : ¬ ∀ n ≥ N,
        {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C i)}.Countable :=
      fun h => hno ⟨N, h⟩
    by_contra hnoN
    apply hnot
    intro n hn
    by_contra huncnt
    apply hnoN
    refine ⟨n, hn, fun hcnt => huncnt (hcnt.mono (fun ξ hξ => ?_))⟩
    have hsub : Bn ξ n ∩ C i ⊆ (A ∩ C i) ∩ B ξ :=
      fun v hv => ⟨⟨hB_sub ξ (hBn_sub ξ n hv.1), hv.2⟩, hBn_sub ξ n hv.1⟩
    exact le_trans hξ (otp_mono hsub)
  exact not_lt_of_ge (cofinal_omega1_omega_plus_one hB_lt hcof) (hsmall i)

/-- Helper: in Case A (`∀ N, ∃ n ≥ N, ∃ i, uncountable`), extract strictly-growing `nseq k ≥ k`
and INJECTIVE `iseq : ℕ → I` with `{ξ | ω_ 1 ^ (nseq k + 1) ≤ otp (Bn ξ (nseq k) ∩ C (iseq k))}`
uncountable. -/
private lemma class5_caseA_seq {V I : Type} [LinearOrder V] [WellFoundedLT V]
    {A : Set V} {B : W1 → Set V} {Bn : W1 → ℕ → Set V} {C : I → Set V}
    (hB_sub : ∀ ξ, B ξ ⊆ A)
    (hB_lt : ∀ ξ1 ξ2, ξ1 < ξ2 → ∀ x ∈ B ξ1, ∀ y ∈ B ξ2, x < y)
    (hBn_sub : ∀ ξ n, Bn ξ n ⊆ B ξ)
    (hsmall : ∀ i, otp (A ∩ C i) < ω_ 1 ^ (ω + 1))
    (hCaseA : ∀ N : ℕ, ∃ n ≥ N, ∃ i : I,
      ¬ {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C i)}.Countable) :
    ∃ (nseq : ℕ → ℕ) (iseq : ℕ → I),
      Function.Injective iseq ∧ (∀ k, k ≤ nseq k) ∧
      (∀ k, ¬ {ξ : W1 | ω_ 1 ^ ((nseq k + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ (nseq k) ∩ C (iseq k))}.Countable) := by
  classical
  have hM_ex := class5_Mof_exists hB_sub hB_lt hBn_sub hsmall
  let Mof : I → ℕ := fun i => Classical.choose (hM_ex i)
  have hM_spec : ∀ i, ∀ n ≥ Mof i,
      {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ C i)}.Countable :=
    fun i => Classical.choose_spec (hM_ex i)
  let pickN : ℕ → ℕ := fun N => Classical.choose (hCaseA N)
  let pickI : ℕ → I := fun N => Classical.choose (Classical.choose_spec (hCaseA N)).2
  have hpick_spec : ∀ N, N ≤ pickN N ∧
      ¬ {ξ : W1 | ω_ 1 ^ ((pickN N + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ (pickN N) ∩ C (pickI N))}.Countable :=
    fun N => ⟨(Classical.choose_spec (hCaseA N)).1, Classical.choose_spec (Classical.choose_spec (hCaseA N)).2⟩
  let Nseq : ℕ → ℕ := Nat.rec 0 (fun _ acc => max (acc + 1) (Mof (pickI acc)))
  have hN_step : ∀ k, Nseq k + 1 ≤ Nseq (k + 1) ∧ Mof (pickI (Nseq k)) ≤ Nseq (k + 1) :=
    fun k => ⟨le_max_left _ _, le_max_right _ _⟩
  have hN_mono : StrictMono Nseq := strictMono_nat_of_lt_succ (fun k => Nat.lt_of_succ_le (hN_step k).1)
  have hN_ge : ∀ k, k ≤ Nseq k := fun k => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact le_trans (Nat.succ_le_succ ih) (hN_step k).1
  refine ⟨fun k => pickN (Nseq k), fun k => pickI (Nseq k), ?_,
    fun k => le_trans (hN_ge k) (hpick_spec (Nseq k)).1,
    fun k => (hpick_spec (Nseq k)).2⟩
  intro k1 k2 hEq
  by_contra hne
  have hlt_imp : ∀ a b, a < b → pickI (Nseq a) ≠ pickI (Nseq b) := by
    intro a b hab hEq'
    have hMle : Mof (pickI (Nseq a)) ≤ pickN (Nseq b) :=
      le_trans (hN_step a).2 (le_trans (hN_mono.monotone hab) (hpick_spec (Nseq b)).1)
    have hcnt := hM_spec (pickI (Nseq a)) (pickN (Nseq b)) hMle
    rw [hEq'] at hcnt
    exact (hpick_spec (Nseq b)).2 hcnt
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact hlt_imp k1 k2 h1 hEq
  · exact hlt_imp k2 k1 h2 hEq.symm

/-- Base 3 (`ω_ 1 ^ (ω + 1)`): `HasCountableDisjointSplit (ω_ 1 ^ (ω + 1))` (yields Class 5
Halving AND all of Class 6!). -/
private lemma hasCountableDisjointSplit_omega1_omega_succ :
    HasCountableDisjointSplit (ω_ 1 ^ (ω + 1)) := by
  intro V T I _ _ hTcnt A C hA_otp hA_cov hdisj hsmall
  classical
  have hB_ex : ∀ t : T, ∃ B : W1 → Set V, (∀ ξ, B ξ ⊆ A t) ∧
      (∀ ξ1 ξ2, ξ1 < ξ2 → ∀ x ∈ B ξ1, ∀ y ∈ B ξ2, x < y) ∧
      (∀ ξ, otp (B ξ) = ω_ 1 ^ (ω : Ordinal.{0})) := fun t => by
    have hge : ω_ 1 ^ (ω : Ordinal.{0}) * (ω_ 1) ≤ otp (A t) := by
      have h1 : ω_ 1 ^ (ω + 1) = ω_ 1 ^ (ω : Ordinal.{0}) * ω_ 1 := by
        rw [Ordinal.opow_add, Ordinal.opow_one]
      exact h1 ▸ hA_otp t
    exact split_into_blocks hge
  choose B hB_sub hB_lt hB_otp using hB_ex
  have hBn_ex : ∀ (t : T) (ξ : W1), ∃ Bn : ℕ → Set V, (∀ n, Bn n ⊆ B t ξ) ∧
      (∀ m n, m < n → ∀ x ∈ Bn m, ∀ y ∈ Bn n, x < y) ∧
      (∀ n, otp (Bn n) = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0})) :=
    fun t ξ => split_omega1_omega_blocks (hB_otp t ξ).ge
  choose Bn hBn_sub hBn_lt hBn_otp using hBn_ex
  let isTA : T → Prop := fun t =>
    ∀ N : ℕ, ∃ n ≥ N, ∃ i : I,
      ¬ {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn t ξ n ∩ C i)}.Countable
  let TA := {t : T // isTA t}
  let TB := {t : T // ¬ isTA t}
  have hTA_seq : ∀ t : TA, ∃ (nseq : ℕ → ℕ) (iseq : ℕ → I),
      Function.Injective iseq ∧ (∀ k, k ≤ nseq k) ∧
      (∀ k, ¬ {ξ : W1 | ω_ 1 ^ ((nseq k + 1 : ℕ) : Ordinal.{0}) ≤
        otp (Bn t.1 ξ (nseq k) ∩ C (iseq k))}.Countable) := fun t =>
    class5_caseA_seq (hB_sub t.1) (hB_lt t.1) (hBn_sub t.1) (hsmall t.1) t.2
  choose nseq iseq hiseq_inj hnseq_ge hnseq_uncnt using hTA_seq
  let U : TA → Set I := fun t => Set.range (iseq t)
  have hU_inf : ∀ t : TA, (U t).Infinite := fun t => Set.infinite_range_of_injective (hiseq_inj t)
  have hTA_cnt : Countable TA := Subtype.countable
  obtain ⟨JA, hJA_disj, hJA_spec⟩ := @disjoint_infinite_subsets TA I hTA_cnt U hU_inf
  have hJA_cnt : ∀ t : TA, (JA t).Countable := fun t =>
    (Set.countable_range (iseq t)).mono (hJA_spec t).1
  let Avoid : Set I := ⋃ t : TA, JA t
  have hAvoid_cnt : Avoid.Countable := @Set.countable_iUnion _ _ _ hTA_cnt hJA_cnt
  have hJA_hit : ∀ t : TA, ω_ 1 ^ (ω + 1) ≤ otp (A t.1 ∩ ⋃ i ∈ JA t, C i) := by
    intro t
    apply cofinal_omega1_omega_plus_one (hB_lt t.1)
    intro N
    let FinPrefix : Set I := (iseq t) '' {k : ℕ | k < N}
    have hFin_fin : FinPrefix.Finite := (Set.finite_lt_nat N).image (iseq t)
    obtain ⟨i, hiJA, hiNot⟩ := ((hJA_spec t).2.sdiff hFin_fin).nonempty
    obtain ⟨k, rfl⟩ := (hJA_spec t).1 hiJA
    have hkN : N ≤ k := by
      by_contra hlt
      exact hiNot ⟨k, lt_of_not_ge hlt, rfl⟩
    refine ⟨nseq t k, le_trans hkN (hnseq_ge t k), fun hcnt => hnseq_uncnt t k (hcnt.mono (fun ξ hξ => ?_))⟩
    have hsub : Bn t.1 ξ (nseq t k) ∩ C (iseq t k) ⊆ (A t.1 ∩ ⋃ j ∈ JA t, C j) ∩ B t.1 ξ :=
      fun v hv => ⟨⟨hB_sub t.1 ξ (hBn_sub t.1 ξ _ hv.1), Set.mem_iUnion₂.mpr ⟨iseq t k, hiJA, hv.2⟩⟩,
        hBn_sub t.1 ξ _ hv.1⟩
    exact le_trans hξ (otp_mono hsub)
  have hTB_N : ∀ t : TB, ∃ N : ℕ, ∀ n ≥ N, ∀ i : I,
      {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn t.1 ξ n ∩ C i)}.Countable := by
    intro t
    by_contra hno
    apply t.2
    intro N
    by_contra hnoN
    apply hno
    refine ⟨N, fun n hn i => by
      by_contra huncnt
      exact hnoN ⟨n, hn, i, huncnt⟩⟩
  choose Nt hNt using hTB_N
  let idxTB : TB × ℕ → ℕ := fun q => Nt q.1 + q.2
  have hrow : ∀ q : TB × ℕ,
      (∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → I),
        StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B q.1.1 (e γ)) ∧
        (∀ γ, ω_ 1 ^ ((idxTB q + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ C (f γ)))) ∨
      (∃ (k d : ℕ) (e : W1 → W1) (E : W1 → W1Pow (d + 1) → Set V) (f : W1 → W1Pow (d + 1) → I),
        k + (d + 1) = idxTB q + 1 ∧ StrictMono e ∧ (∀ γ, Function.Injective (f γ)) ∧
        (∀ γ x, E γ x ⊆ B q.1.1 (e γ)) ∧
        (∀ γ x y, x < y → ∀ u ∈ E γ x, ∀ v ∈ E γ y, u < v) ∧
        (∀ γ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E γ x ∩ C (f γ x)))) := fun q =>
    class5_caseB_extract (hBn_sub q.1.1) (hBn_otp q.1.1)
      (fun ξ => Set.Subset.trans (hB_sub q.1.1 ξ) (hA_cov q.1.1)) hdisj
      (idxTB q) (hNt q.1 (idxTB q) (Nat.le_add_right _ _))
  let isB1 : TB × ℕ → Prop := fun q => ∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → I),
    StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B q.1.1 (e γ)) ∧
    (∀ γ, ω_ 1 ^ ((idxTB q + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ C (f γ)))
  let Q1 := {q : TB × ℕ // isB1 q}
  let Q2 := {q : TB × ℕ // ¬ isB1 q}
  have hQ1 : ∀ q : Q1, ∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → I),
      StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B q.1.1.1 (e γ)) ∧
      (∀ γ, ω_ 1 ^ ((idxTB q.1 + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ C (f γ))) := fun q => q.2
  choose e1 E1 f1 he1_mono hf1_inj hE1_sub hE1_otp using hQ1
  have hQ2 : ∀ q : Q2, ∃ (k d : ℕ) (e : W1 → W1) (E : W1 → W1Pow (d + 1) → Set V) (f : W1 → W1Pow (d + 1) → I),
      k + (d + 1) = idxTB q.1 + 1 ∧ StrictMono e ∧ (∀ γ, Function.Injective (f γ)) ∧
      (∀ γ x, E γ x ⊆ B q.1.1.1 (e γ)) ∧
      (∀ γ x y, x < y → ∀ u ∈ E γ x, ∀ v ∈ E γ y, u < v) ∧
      (∀ γ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E γ x ∩ C (f γ x))) := fun q =>
    (hrow q.1).resolve_left q.2
  choose k2 d2 e2 E2 f2 hkd2 he2_mono hf2_inj hE2_sub hE2_lt hE2_otp using hQ2
  let P := Q1 ⊕ (Σ q : Q2, W1 × W1Pow (d2 q))
  have hTB_cnt : Countable TB := Subtype.countable
  have hQ_cnt : Countable (TB × ℕ) := inferInstance
  have hQ1_cnt : Countable Q1 := Subtype.countable
  have hQ2_cnt : Countable Q2 := Subtype.countable
  have hP : #P ≤ ℵ_ 1 := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
    have h1 : #Q1 ≤ ℵ_ 1 :=
      le_trans (@Cardinal.mk_le_aleph0 _ hQ1_cnt) (le_of_lt Cardinal.aleph0_lt_aleph_one)
    have h2 : #(Σ q : Q2, W1 × W1Pow (d2 q)) ≤ ℵ_ 1 := by
      rw [Cardinal.mk_sigma]
      have hterm : ∀ q : Q2, #(W1 × W1Pow (d2 q)) ≤ ℵ_ 1 := fun q => by
        rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, w1_card]
        exact (mul_le_mul' le_rfl (w1Pow_card_le (d2 q))).trans_eq
          (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one))
      have hle1 : Cardinal.sum (fun q : Q2 => #(W1 × W1Pow (d2 q))) ≤
          Cardinal.sum (fun _ : Q2 => (ℵ_ 1 : Cardinal.{0})) :=
        Cardinal.sum_le_sum _ _ hterm
      rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id] at hle1
      have hQ2le : #Q2 ≤ ℵ_ 1 :=
        le_trans (@Cardinal.mk_le_aleph0 _ hQ2_cnt) (le_of_lt Cardinal.aleph0_lt_aleph_one)
      exact hle1.trans ((mul_le_mul' hQ2le le_rfl).trans_eq
        (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one)))
    exact (add_le_add h1 h2).trans_eq (Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one))
  let F : P → W1 → I := fun p δ =>
    match p with
    | Sum.inl q1 => f1 q1 δ
    | Sum.inr ⟨q2, γ, pref⟩ => f2 q2 γ (toLex (pref, δ))
  have hF : ∀ p : P, Function.Injective (F p) := by
    intro p δ1 δ2 hEq
    cases p with
    | inl q1 => exact hf1_inj q1 hEq
    | inr s =>
      rcases s with ⟨q2, γ, pref⟩
      exact congrArg (fun z : W1Pow (d2 q2 + 1) => (ofLex z).2) (hf2_inj q2 γ hEq)
  obtain ⟨h, hh_mono, hh_avoid, hh_inj⟩ := omega1_thin_1d_avoid hP Avoid hAvoid_cnt F hF
  let owner : P → TB := fun p =>
    match p with
    | Sum.inl q1 => q1.1.1
    | Sum.inr ⟨q2, _, _⟩ => q2.1.1
  let JB : TB → Set I := fun t =>
    ⋃ p : {p : P // owner p = t}, Set.range (fun δ : W1 => F p.1 (h p.1 δ))
  let J : T → Set I := fun t =>
    if ht : isTA t then JA ⟨t, ht⟩ else JB ⟨t, ht⟩
  refine ⟨J, ?_, ?_⟩
  · intro t1 t2 hne
    dsimp only [J]
    by_cases h1 : isTA t1 <;> by_cases h2 : isTA t2
    · simp only [dif_pos h1, dif_pos h2]
      exact hJA_disj (fun h => hne (congrArg Subtype.val h))
    · simp only [dif_pos h1, dif_neg h2]
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases Set.mem_iUnion.mp hi2 with ⟨p, δ, rfl⟩
      exact hh_avoid p.1 δ (Set.mem_iUnion.mpr ⟨⟨t1, h1⟩, hi1⟩)
    · simp only [dif_neg h1, dif_pos h2]
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases Set.mem_iUnion.mp hi1 with ⟨p, δ, rfl⟩
      exact hh_avoid p.1 δ (Set.mem_iUnion.mpr ⟨⟨t2, h2⟩, hi2⟩)
    · simp only [dif_neg h1, dif_neg h2]
      rw [Set.disjoint_left]
      intro i hi1 hi2
      rcases Set.mem_iUnion.mp hi1 with ⟨p1, δ1, rfl⟩
      rcases Set.mem_iUnion.mp hi2 with ⟨p2, δ2, hEq⟩
      have hInj := hh_inj (a₁ := (p1.1, δ1)) (a₂ := (p2.1, δ2)) hEq.symm
      have hp : p1.1 = p2.1 := congrArg Prod.fst hInj
      have ho : owner p1.1 = owner p2.1 := congrArg owner hp
      rw [p1.2, p2.2] at ho
      exact hne (congrArg Subtype.val ho)
  · intro t
    dsimp only [J]
    by_cases ht : isTA t
    · simp only [dif_pos ht]
      exact hJA_hit ⟨t, ht⟩
    · simp only [dif_neg ht]
      let tb : TB := ⟨t, ht⟩
      apply cofinal_omega1_omega_plus_one (hB_lt t)
      intro N
      let q : TB × ℕ := (tb, N)
      refine ⟨idxTB q, Nat.le_add_left _ _, ?_⟩
      by_cases hb : isB1 q
      · let q1 : Q1 := ⟨q, hb⟩
        let p0 : P := Sum.inl q1
        let emb : W1 → W1 := fun γ => e1 q1 (h p0 γ)
        have hemb_inj : Function.Injective emb := ((he1_mono q1).comp (hh_mono p0)).injective
        intro hcnt
        have hsub : Set.range emb ⊆
            {ξ : W1 | ω_ 1 ^ ((idxTB q + 1 : ℕ) : Ordinal.{0}) ≤
              otp ((A t ∩ ⋃ i ∈ JB tb, C i) ∩ B t ξ)} := by
          rintro _ ⟨γ, rfl⟩
          have hiJ : f1 q1 (h p0 γ) ∈ JB tb :=
            Set.mem_iUnion.mpr ⟨⟨p0, rfl⟩, γ, rfl⟩
          have hsub' : E1 q1 (h p0 γ) ∩ C (f1 q1 (h p0 γ)) ⊆
              (A t ∩ ⋃ i ∈ JB tb, C i) ∩ B t (emb γ) := fun v ⟨hvE, hvC⟩ =>
            ⟨⟨hB_sub t _ (hE1_sub q1 _ hvE), Set.mem_iUnion₂.mpr ⟨_, hiJ, hvC⟩⟩,
              hE1_sub q1 _ hvE⟩
          exact le_trans (hE1_otp q1 (h p0 γ)) (otp_mono hsub')
        exact w1_univ_uncountable (((hcnt.mono hsub).preimage hemb_inj).mono
          (fun γ _ => Set.mem_range_self (f := emb) γ))
      · let q2 : Q2 := ⟨q, hb⟩
        let mkP : W1 × W1Pow (d2 q2) → P := fun pair => Sum.inr ⟨q2, pair⟩
        let g : W1 → W1Pow (d2 q2 + 1) ↪o W1Pow (d2 q2 + 1) := fun γ =>
          OrderEmbedding.ofStrictMono
            (fun x => toLex ((ofLex x).1, h (mkP (γ, (ofLex x).1)) (ofLex x).2))
            (fun x y hxy => by
              have hlex : Prod.Lex ((· < ·) : W1Pow (d2 q2) → _) ((· < ·) : W1 → _) (ofLex x) (ofLex y) := hxy
              change Prod.Lex ((· < ·) : W1Pow (d2 q2) → _) ((· < ·) : W1 → _)
                ((ofLex x).1, h (mkP (γ, (ofLex x).1)) (ofLex x).2)
                ((ofLex y).1, h (mkP (γ, (ofLex y).1)) (ofLex y).2)
              rw [Prod.lex_def] at hlex ⊢
              rcases hlex with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · right
                refine ⟨h1, ?_⟩
                rw [h1]
                exact hh_mono (mkP (γ, (ofLex y).1)) h2)
        intro hcnt
        have hsub : Set.range (e2 q2) ⊆
            {ξ : W1 | ω_ 1 ^ ((idxTB q + 1 : ℕ) : Ordinal.{0}) ≤
              otp ((A t ∩ ⋃ i ∈ JB tb, C i) ∩ B t ξ)} := by
          rintro _ ⟨γ, rfl⟩
          have hge := otp_iUnion_blocks_ge
            (S := fun x : W1Pow (d2 q2 + 1) => E2 q2 γ (g γ x) ∩ C (f2 q2 γ (g γ x)))
            (fun x y hxy u hu v hv => hE2_lt q2 γ _ _ ((g γ).lt_iff_lt.mpr hxy) u hu.1 v hv.1)
            (fun x => hE2_otp q2 γ (g γ x))
          have hkn : (k2 q2 : Ordinal.{0}) + ((d2 q2 + 1 : ℕ) : Ordinal.{0}) =
              ((idxTB q + 1 : ℕ) : Ordinal.{0}) := by
            have := hkd2 q2; norm_cast
          rw [w1Pow_type, ← Ordinal.opow_add, hkn] at hge
          refine le_trans hge (otp_mono (Set.iUnion_subset (fun x v ⟨hvE, hvC⟩ => ?_)))
          have hiJ : f2 q2 γ (g γ x) ∈ JB tb :=
            Set.mem_iUnion.mpr ⟨⟨mkP (γ, (ofLex x).1), rfl⟩, (ofLex x).2, rfl⟩
          exact ⟨⟨hB_sub t _ (hE2_sub q2 γ _ hvE), Set.mem_iUnion₂.mpr ⟨_, hiJ, hvC⟩⟩,
            hE2_sub q2 γ _ hvE⟩
        exact w1_univ_uncountable (((hcnt.mono hsub).preimage (he2_mono q2).injective).mono
          (fun γ _ => Set.mem_range_self (f := e2 q2) γ))

/-- Class 5 Halving: `HasHalving (ω_ 1 ^ (ω + 1))`. -/
private lemma hasHalving_omega1_omega_succ : HasHalving (ω_ 1 ^ (ω + 1)) :=
  hasHalving_of_countableDisjointSplit hasCountableDisjointSplit_omega1_omega_succ

/-- Class 5 `HasIndep`: `HasIndep (ω_ 1 ^ (ω + 1))`. -/
private lemma hasIndep_omega1_omega_succ : HasIndep (ω_ 1 ^ (ω + 1)) := by
  intro V _ _ G A hray hA
  have hR : Ranked G A := (ranked_of_rayless hray).mono (Set.subset_univ A)
  have hEq : ω_ 1 ^ (ω + 1) = ω ^ (ω_ 1 * (ω + 1)) := omega1_opow_eq_omega0_opow (ω + 1)
  have hlim : Order.IsSuccLimit (ω_ 1 ^ (ω + 1)) := by
    rw [hEq]
    apply isSuccLimit_omega0_opow
    exact le_trans (le_of_lt one_lt_omega1)
      (Ordinal.le_mul_left (ω_ 1) (add_pos_of_right zero_lt_one ω))
  revert hA
  induction hR with
  | @finite U hUfin =>
    intro hU
    exfalso
    have hcard : #U < ℵ₀ := Cardinal.lt_aleph0_iff_set_finite.mpr hUfin
    have hord : otp U < ω := by
      have : otp U < (ℵ₀ : Cardinal.{0}).ord := by
        rw [Cardinal.lt_ord, otp, Ordinal.card_type]; exact hcard
      simpa using this
    have hge : ω ≤ ω_ 1 ^ (ω + 1) := by
      rw [hEq]
      simpa [Ordinal.opow_one] using Ordinal.opow_le_opow_right Ordinal.omega0_pos
        (le_trans (le_of_lt one_lt_omega1)
          (Ordinal.le_mul_left (ω_ 1) (add_pos_of_right zero_lt_one ω)))
    exact not_lt_of_ge (hU ▸ hge) hord
  | @split U F hF hC ihR =>
    intro hU
    classical
    have hUf : otp (U \ F) = ω_ 1 ^ (ω + 1) :=
      (otp_sdiff_finite_of_isSuccLimit (hU.symm ▸ hlim) hF).trans hU
    let Comp := (G.induce (U \ F)).ConnectedComponent
    let Cset : Comp → Set V := fun c => Subtype.val '' c.supp
    have hdisj : Pairwise (fun c1 c2 : Comp => Disjoint (Cset c1) (Cset c2)) := by
      intro c1 c2 hne
      rw [Set.disjoint_left]
      rintro v ⟨a1, ha1, rfl⟩ ⟨a2, ha2, hEq'⟩
      exact hne (ha1.symm.trans ((Subtype.ext hEq'.symm) ▸ ha2))
    have hcov : U \ F ⊆ ⋃ c : Comp, Cset c := fun v hv =>
      Set.mem_iUnion.mpr ⟨(G.induce (U \ F)).connectedComponentMk ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl, rfl⟩⟩
    by_cases hbig : ∃ c : Comp, ω_ 1 ^ (ω + 1) ≤ otp ((U \ F) ∩ Cset c)
    · obtain ⟨c, hc⟩ := hbig
      have hEq_c : otp (Cset c) = ω_ 1 ^ (ω + 1) := le_antisymm
        ((otp_mono (A := Cset c) (B := U) (by rintro v ⟨a, _, rfl⟩; exact a.2.1)).trans_eq hU)
        (le_trans hc (otp_mono Set.inter_subset_right))
      obtain ⟨S, hSc, hSind, hSotp⟩ := ihR c hEq_c
      exact ⟨S, Set.Subset.trans hSc (fun v ⟨a, _, hv⟩ => hv ▸ a.2.1), hSind, hSotp⟩
    · have hsmall : ∀ c : Comp, otp ((U \ F) ∩ Cset c) < ω_ 1 ^ (ω + 1) := fun c =>
        lt_of_not_ge (fun h => hbig ⟨c, h⟩)
      have hge_prod : ω_ 1 ^ (ω : Ordinal.{0}) * ω_ 1 ≤ otp (U \ F) := by
        have h1 : ω_ 1 ^ (ω + 1) = ω_ 1 ^ (ω : Ordinal.{0}) * ω_ 1 := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
        exact h1 ▸ hUf.ge
      obtain ⟨B, hB_sub, hB_lt, hB_otp⟩ := split_into_blocks hge_prod
      have hBn_ex : ∀ ξ : W1, ∃ Bn : ℕ → Set V, (∀ n, Bn n ⊆ B ξ) ∧
          (∀ m n, m < n → ∀ x ∈ Bn m, ∀ y ∈ Bn n, x < y) ∧
          (∀ n, otp (Bn n) = ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0})) :=
        fun ξ => split_omega1_omega_blocks (hB_otp ξ).ge
      choose Bn hBn_sub hBn_lt hBn_otp using hBn_ex
      by_cases hCaseA : ∀ N : ℕ, ∃ n ≥ N, ∃ c : Comp,
          ¬ {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ Cset c)}.Countable
      · -- Case A: extract injective `cseq : ℕ → Comp`, solve `ω_ 1 ^ (nseq k + 2)` inside each `Cset (cseq k)`,
        -- and use `uncountable_full_blocks_of_pow_succ` + `cofinal_omega1_omega_plus_one`!
        obtain ⟨nseq, cseq, hcseq_inj, hnseq_ge, hnseq_uncnt⟩ :=
          class5_caseA_seq hB_sub hB_lt hBn_sub hsmall hCaseA
        have hSk_ex : ∀ k : ℕ, ∃ S ⊆ (U \ F) ∩ Cset (cseq k), G.IsIndepSet S ∧
            ¬ {ξ : W1 | ω_ 1 ^ ((nseq k + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ)}.Countable := by
          intro k
          obtain ⟨e, he_mem⟩ := w1_embedding_of_uncountable (hnseq_uncnt k)
          let Dk : Set V := ⋃ γ : W1, (Bn (e γ) (nseq k) ∩ Cset (cseq k))
          have hDk_otp : ω_ 1 ^ ((nseq k + 2 : ℕ) : Ordinal.{0}) ≤ otp Dk := by
            have hge := otp_iUnion_blocks_ge
              (S := fun γ : W1 => Bn (e γ) (nseq k) ∩ Cset (cseq k))
              (fun γ1 γ2 h12 x hx y hy => hB_lt _ _ (e.strictMono h12) x (hBn_sub _ _ hx.1) y (hBn_sub _ _ hy.1))
              (fun γ => he_mem γ)
            rw [Ordinal.type_toType] at hge
            have heq : ω_ 1 ^ ((nseq k + 2 : ℕ) : Ordinal.{0}) =
                ω_ 1 ^ ((nseq k + 1 : ℕ) : Ordinal.{0}) * ω_ 1 := by
              have h12 : ((nseq k + 2 : ℕ) : Ordinal.{0}) = ((nseq k + 1 : ℕ) : Ordinal.{0}) + 1 := by
                norm_cast
              rw [h12, Ordinal.opow_add, Ordinal.opow_one]
            exact heq.symm ▸ hge
          obtain ⟨S, hSDk, hSind, hSotp⟩ := hasIndep_of_le
            (hasIndep_omega1_pow (nseq k + 2) (Nat.succ_pos _)) hray hDk_otp
          have hS_sub_Bn : S ⊆ ⋃ ξ : W1, Bn ξ (nseq k) := Set.Subset.trans hSDk (Set.iUnion_subset
            (fun γ => Set.Subset.trans Set.inter_subset_left
              (Set.subset_iUnion (fun ξ => Bn ξ (nseq k)) (e γ))))
          have hS_sub_UC : S ⊆ (U \ F) ∩ Cset (cseq k) := Set.Subset.trans hSDk (Set.iUnion_subset
            (fun γ v ⟨hvBn, hvC⟩ => ⟨hB_sub (e γ) (hBn_sub (e γ) (nseq k) hvBn), hvC⟩))
          have huncnt_Bn := uncountable_full_blocks_of_pow_succ
            (fun ξ1 ξ2 h12 x hx y hy => hB_lt ξ1 ξ2 h12 x (hBn_sub ξ1 _ hx) y (hBn_sub ξ2 _ hy))
            (Nat.succ_pos (nseq k)) (fun ξ => (hBn_otp ξ (nseq k)).le) hS_sub_Bn hSotp
          have huncnt : ¬ {ξ : W1 | ω_ 1 ^ ((nseq k + 1 : ℕ) : Ordinal.{0}) ≤ otp (S ∩ B ξ)}.Countable :=
            fun hcnt => huncnt_Bn (hcnt.mono (fun ξ hξ =>
              le_trans hξ (otp_mono (Set.inter_subset_inter_right S (hBn_sub ξ (nseq k))))))
          exact ⟨S, hS_sub_UC, hSind, huncnt⟩
        choose Sk hSk_sub hSk_ind hSk_uncnt using hSk_ex
        refine ⟨⋃ k : ℕ, Sk k, ?_, ?_, ?_⟩
        · exact Set.iUnion_subset (fun k => Set.Subset.trans (hSk_sub k)
            (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset))
        · intro x hx y hy hxy
          rcases Set.mem_iUnion.mp hx with ⟨k1, hxk1⟩
          rcases Set.mem_iUnion.mp hy with ⟨k2, hyk2⟩
          by_cases hk : k1 = k2
          · subst hk; exact hSk_ind k1 hxk1 hyk2 hxy
          · exact not_adj_of_ne_component (fun h => hk (hcseq_inj h))
              (hSk_sub k1 hxk1).2 (hSk_sub k2 hyk2).2
        · apply cofinal_omega1_omega_plus_one hB_lt
          intro N
          refine ⟨nseq N, hnseq_ge N, fun hcnt => hSk_uncnt N (hcnt.mono (fun ξ hξ => ?_))⟩
          exact le_trans hξ (otp_mono (Set.inter_subset_inter_left (B ξ) (Set.subset_iUnion Sk N)))
      · -- Case B: get `N0`, extract B1/B2 row for each `m : ℕ` (`n = N0 + m`), thin all indices
        -- globally via ONE `omega1_thin_1d` call, pick independent sets per distinct component!
        have hN0_ex : ∃ N0 : ℕ, ∀ n ≥ N0, ∀ c : Comp,
            {ξ : W1 | ω_ 1 ^ ((n + 1 : ℕ) : Ordinal.{0}) ≤ otp (Bn ξ n ∩ Cset c)}.Countable := by
          by_contra hno
          apply hCaseA
          intro N
          by_contra hnoN
          apply hno
          refine ⟨N, fun n hn c => by
            by_contra huncnt
            exact hnoN ⟨n, hn, c, huncnt⟩⟩
        obtain ⟨N0, hN0⟩ := hN0_ex
        let idx : ℕ → ℕ := fun m => N0 + m
        have hrow : ∀ m : ℕ,
            (∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → Comp),
              StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B (e γ)) ∧
              (∀ γ, ω_ 1 ^ ((idx m + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ Cset (f γ)))) ∨
            (∃ (k d : ℕ) (e : W1 → W1) (E : W1 → W1Pow (d + 1) → Set V) (f : W1 → W1Pow (d + 1) → Comp),
              k + (d + 1) = idx m + 1 ∧ StrictMono e ∧ (∀ γ, Function.Injective (f γ)) ∧
              (∀ γ x, E γ x ⊆ B (e γ)) ∧
              (∀ γ x y, x < y → ∀ u ∈ E γ x, ∀ v ∈ E γ y, u < v) ∧
              (∀ γ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E γ x ∩ Cset (f γ x)))) := fun m =>
          class5_caseB_extract hBn_sub hBn_otp
            (fun ξ => Set.Subset.trans (hB_sub ξ) hcov) hdisj
            (idx m) (hN0 (idx m) (Nat.le_add_right _ _))
        let isB1 : ℕ → Prop := fun m => ∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → Comp),
          StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B (e γ)) ∧
          (∀ γ, ω_ 1 ^ ((idx m + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ Cset (f γ)))
        let M1 := {m : ℕ // isB1 m}
        let M2 := {m : ℕ // ¬ isB1 m}
        have hM1 : ∀ m : M1, ∃ (e : W1 → W1) (E : W1 → Set V) (f : W1 → Comp),
            StrictMono e ∧ Function.Injective f ∧ (∀ γ, E γ ⊆ B (e γ)) ∧
            (∀ γ, ω_ 1 ^ ((idx m.1 + 1 : ℕ) : Ordinal.{0}) ≤ otp (E γ ∩ Cset (f γ))) := fun m => m.2
        choose e1 E1 f1 he1_mono hf1_inj hE1_sub hE1_otp using hM1
        have hM2 : ∀ m : M2, ∃ (k d : ℕ) (e : W1 → W1) (E : W1 → W1Pow (d + 1) → Set V) (f : W1 → W1Pow (d + 1) → Comp),
            k + (d + 1) = idx m.1 + 1 ∧ StrictMono e ∧ (∀ γ, Function.Injective (f γ)) ∧
            (∀ γ x, E γ x ⊆ B (e γ)) ∧
            (∀ γ x y, x < y → ∀ u ∈ E γ x, ∀ v ∈ E γ y, u < v) ∧
            (∀ γ x, ω_ 1 ^ (k : Ordinal.{0}) ≤ otp (E γ x ∩ Cset (f γ x))) := fun m =>
          (hrow m.1).resolve_left m.2
        choose k2 d2 e2 E2 f2 hkd2 he2_mono hf2_inj hE2_sub hE2_lt hE2_otp using hM2
        let P := M1 ⊕ (Σ m : M2, W1 × W1Pow (d2 m))
        have hM1_cnt : Countable M1 := Subtype.countable
        have hM2_cnt : Countable M2 := Subtype.countable
        have hP : #P ≤ ℵ_ 1 := by
          rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
          have h1 : #M1 ≤ ℵ_ 1 :=
            le_trans (@Cardinal.mk_le_aleph0 _ hM1_cnt) (le_of_lt Cardinal.aleph0_lt_aleph_one)
          have h2 : #(Σ m : M2, W1 × W1Pow (d2 m)) ≤ ℵ_ 1 := by
            rw [Cardinal.mk_sigma]
            have hterm : ∀ m : M2, #(W1 × W1Pow (d2 m)) ≤ ℵ_ 1 := fun m => by
              rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, w1_card]
              exact (mul_le_mul' le_rfl (w1Pow_card_le (d2 m))).trans_eq
                (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one))
            have hle1 : Cardinal.sum (fun m : M2 => #(W1 × W1Pow (d2 m))) ≤
                Cardinal.sum (fun _ : M2 => (ℵ_ 1 : Cardinal.{0})) :=
              Cardinal.sum_le_sum _ _ hterm
            rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id] at hle1
            have hM2le : #M2 ≤ ℵ_ 1 :=
              le_trans (@Cardinal.mk_le_aleph0 _ hM2_cnt) (le_of_lt Cardinal.aleph0_lt_aleph_one)
            exact hle1.trans ((mul_le_mul' hM2le le_rfl).trans_eq
              (Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one)))
          exact (add_le_add h1 h2).trans_eq (Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one))
        let Fmap : P → W1 → Comp := fun p δ =>
          match p with
          | Sum.inl m1 => f1 m1 δ
          | Sum.inr ⟨m2, γ, pref⟩ => f2 m2 γ (toLex (pref, δ))
        have hFmap : ∀ p : P, Function.Injective (Fmap p) := by
          intro p δ1 δ2 hEq
          cases p with
          | inl m1 => exact hf1_inj m1 hEq
          | inr s =>
            rcases s with ⟨m2, γ, pref⟩
            exact congrArg (fun z : W1Pow (d2 m2 + 1) => (ofLex z).2) (hf2_inj m2 γ hEq)
        obtain ⟨h, hh_mono, hh_inj⟩ := omega1_thin_1d hP Fmap hFmap
        let pieceSet : P × W1 → Set V := fun ⟨p, δ⟩ =>
          match p with
          | Sum.inl m1 => E1 m1 (h (Sum.inl m1) δ) ∩ Cset (f1 m1 (h (Sum.inl m1) δ))
          | Sum.inr ⟨m2, γ, pref⟩ =>
            E2 m2 γ (toLex (pref, h (Sum.inr ⟨m2, γ, pref⟩) δ)) ∩
              Cset (f2 m2 γ (toLex (pref, h (Sum.inr ⟨m2, γ, pref⟩) δ)))
        let pieceExp : P × W1 → ℕ := fun ⟨p, _⟩ =>
          match p with
          | Sum.inl m1 => idx m1.1 + 1
          | Sum.inr ⟨m2, _, _⟩ => k2 m2
        have hpiece_otp : ∀ q : P × W1, ω_ 1 ^ (pieceExp q : Ordinal.{0}) ≤ otp (pieceSet q) := by
          rintro ⟨p, δ⟩
          cases p with
          | inl m1 => exact hE1_otp m1 (h (Sum.inl m1) δ)
          | inr s => rcases s with ⟨m2, γ, pref⟩; exact hE2_otp m2 γ _
        have hpiece_C : ∀ q : P × W1, pieceSet q ⊆ (U \ F) ∩ Cset (Fmap q.1 (h q.1 q.2)) := by
          rintro ⟨p, δ⟩ v hv
          cases p with
          | inl m1 => exact ⟨hB_sub _ (hE1_sub m1 _ hv.1), hv.2⟩
          | inr s => rcases s with ⟨m2, γ, pref⟩; exact ⟨hB_sub _ (hE2_sub m2 γ _ hv.1), hv.2⟩
        have hSp_ex : ∀ q : P × W1, ∃ S ⊆ pieceSet q, G.IsIndepSet S ∧
            ω_ 1 ^ (pieceExp q : Ordinal.{0}) ≤ otp S := fun q =>
          hasIndep_of_le (hasIndep_omega1_pow_all (pieceExp q)) hray (hpiece_otp q)
        choose Sp hSp_sub hSp_ind hSp_otp using hSp_ex
        refine ⟨⋃ q : P × W1, Sp q, ?_, ?_, ?_⟩
        · exact Set.iUnion_subset (fun q => Set.Subset.trans (hSp_sub q)
            (Set.Subset.trans (hpiece_C q) (Set.Subset.trans Set.inter_subset_left Set.sdiff_subset)))
        · intro x hx y hy hxy
          rcases Set.mem_iUnion.mp hx with ⟨q1, hxq1⟩
          rcases Set.mem_iUnion.mp hy with ⟨q2, hyq2⟩
          by_cases hq : q1 = q2
          · subst hq; exact hSp_ind q1 hxq1 hyq2 hxy
          · exact not_adj_of_ne_component (fun h => hq (hh_inj h))
              (hpiece_C q1 (hSp_sub q1 hxq1)).2 (hpiece_C q2 (hSp_sub q2 hyq2)).2
        · apply cofinal_omega1_omega_plus_one hB_lt
          intro N
          refine ⟨idx N, Nat.le_add_left _ _, ?_⟩
          by_cases hb : isB1 N
          · let m1 : M1 := ⟨N, hb⟩
            let p0 : P := Sum.inl m1
            let emb : W1 → W1 := fun γ => e1 m1 (h p0 γ)
            have hemb_inj : Function.Injective emb := ((he1_mono m1).comp (hh_mono p0)).injective
            intro hcnt
            have hsub : Set.range emb ⊆
                {ξ : W1 | ω_ 1 ^ ((idx N + 1 : ℕ) : Ordinal.{0}) ≤
                  otp ((⋃ q : P × W1, Sp q) ∩ B ξ)} := by
              rintro _ ⟨γ, rfl⟩
              have hsub' : Sp (p0, γ) ⊆ (⋃ q : P × W1, Sp q) ∩ B (emb γ) :=
                fun v hv => ⟨Set.mem_iUnion.mpr ⟨(p0, γ), hv⟩, hE1_sub m1 (h p0 γ) (hSp_sub (p0, γ) hv).1⟩
              exact le_trans (hSp_otp (p0, γ)) (otp_mono hsub')
            exact w1_univ_uncountable (((hcnt.mono hsub).preimage hemb_inj).mono
              (fun γ _ => Set.mem_range_self (f := emb) γ))
          · let m2 : M2 := ⟨N, hb⟩
            let mkP : W1 × W1Pow (d2 m2) → P := fun pair => Sum.inr ⟨m2, pair⟩
            let g : W1 → W1Pow (d2 m2 + 1) ↪o W1Pow (d2 m2 + 1) := fun γ =>
              OrderEmbedding.ofStrictMono
                (fun x => toLex ((ofLex x).1, h (mkP (γ, (ofLex x).1)) (ofLex x).2))
                (fun x y hxy => by
                  have hlex : Prod.Lex ((· < ·) : W1Pow (d2 m2) → _) ((· < ·) : W1 → _) (ofLex x) (ofLex y) := hxy
                  change Prod.Lex ((· < ·) : W1Pow (d2 m2) → _) ((· < ·) : W1 → _)
                    ((ofLex x).1, h (mkP (γ, (ofLex x).1)) (ofLex x).2)
                    ((ofLex y).1, h (mkP (γ, (ofLex y).1)) (ofLex y).2)
                  rw [Prod.lex_def] at hlex ⊢
                  rcases hlex with h1 | ⟨h1, h2⟩
                  · exact Or.inl h1
                  · right
                    refine ⟨h1, ?_⟩
                    rw [h1]
                    exact hh_mono (mkP (γ, (ofLex y).1)) h2)
            intro hcnt
            have hsub : Set.range (e2 m2) ⊆
                {ξ : W1 | ω_ 1 ^ ((idx N + 1 : ℕ) : Ordinal.{0}) ≤
                  otp ((⋃ q : P × W1, Sp q) ∩ B ξ)} := by
              rintro _ ⟨γ, rfl⟩
              have hge := otp_iUnion_blocks_ge
                (α := ω_ 1 ^ (k2 m2 : Ordinal.{0}))
                (S := fun x : W1Pow (d2 m2 + 1) => Sp (mkP (γ, (ofLex x).1), (ofLex x).2))
                (fun x y hxy u hu v hv =>
                  hE2_lt m2 γ _ _ ((g γ).lt_iff_lt.mpr hxy) u (hSp_sub _ hu).1 v (hSp_sub _ hv).1)
                (fun x => hSp_otp (mkP (γ, (ofLex x).1), (ofLex x).2))
              have hkn : (k2 m2 : Ordinal.{0}) + ((d2 m2 + 1 : ℕ) : Ordinal.{0}) =
                  ((idx N + 1 : ℕ) : Ordinal.{0}) := by
                have := hkd2 m2; norm_cast
              rw [w1Pow_type, ← Ordinal.opow_add, hkn] at hge
              refine le_trans hge (otp_mono (Set.iUnion_subset (fun x v hv => ?_)))
              exact ⟨Set.mem_iUnion.mpr ⟨(mkP (γ, (ofLex x).1), (ofLex x).2), hv⟩,
                hE2_sub m2 γ _ (hSp_sub _ hv).1⟩
            exact w1_univ_uncountable (((hcnt.mono hsub).preimage (he2_mono m2).injective).mono
              (fun γ _ => Set.mem_range_self (f := e2 m2) γ))

end Class5Omega1OmegaSucc

section MainAssembly

/-- Master classification of ALL additively indecomposable ordinals `ω ^ γ < ω_ 1 ^ (ω + 2)`
(`1 ≤ γ`): EVERY such `ω ^ γ` satisfies BOTH `HasIndep (ω ^ γ)` AND `HasHalving (ω ^ γ)`! -/
private lemma hasIndep_and_halving_of_lt {γ : Ordinal.{0}} (hγ1 : 1 ≤ γ)
    (hlt : ω ^ γ < ω_ 1 ^ (ω + 2)) :
    HasIndep (ω ^ γ) ∧ HasHalving (ω ^ γ) := by
  have hγlt : γ < ω_ 1 * (ω + 2) := by
    rw [omega1_opow_eq_omega0_opow] at hlt
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.lt_iff_lt.mp hlt
  let q : Ordinal.{0} := γ / ω_ 1
  let δ : Ordinal.{0} := γ % ω_ 1
  have hdiv : ω_ 1 * q + δ = γ := Ordinal.div_add_mod γ (ω_ 1)
  have hδlt : δ < ω_ 1 := Ordinal.mod_lt γ (ne_of_gt omega1_pos)
  have hqlt : q < ω + 2 := (Ordinal.lt_mul_iff_div_lt (ne_of_gt omega1_pos)).mp hγlt
  have hEq : ω ^ γ = ω_ 1 ^ q * ω ^ δ := by
    rw [← hdiv, Ordinal.opow_add, ← omega1_opow_eq_omega0_opow]
  have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_cast
  have hqle1 : q ≤ ω + 1 := by
    rw [h2, ← add_assoc] at hqlt
    exact Order.lt_succ_iff.mp hqlt
  have hq_cases : q < ω ∨ q = ω ∨ q = ω + 1 := by
    rcases eq_or_lt_of_le hqle1 with h | hlt1
    · exact Or.inr (Or.inr h)
    · have hqle0 : q ≤ ω := Order.lt_succ_iff.mp hlt1
      rcases eq_or_lt_of_le hqle0 with h | hlt0
      · exact Or.inr (Or.inl h)
      · exact Or.inl hlt0
  rw [hEq]
  rcases hq_cases with hq0 | hqw | hqw1
  · -- Classes 1, 2a, 2b (`q < ω`)
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq0
    rw [hn]
    by_cases hn0 : n = 0
    · -- Class 1: `ω ^ δ` (`1 ≤ δ < ω_ 1`)
      subst hn0
      rw [Nat.cast_zero, Ordinal.opow_zero, one_mul]
      have hδ1 : 1 ≤ δ := by
        have hEq_δ : δ = γ := by simpa [hn] using hdiv
        rwa [hEq_δ]
      exact ⟨hasIndep_countable_opow δ hδ1 hδlt,
        fun _ _ _ _ _ _ hA hcov hdisj hsmall =>
          countable_halving (Ordinal.isPrincipal_opow_omega 1 omega0_lt_omega1 hδlt) hA hcov hdisj hsmall⟩
    · -- Classes 2a & 2b (`n ≥ 1`)
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hδ0 : δ = 0
      · -- Class 2a: `ω_ 1 ^ n`
        rw [hδ0, Ordinal.opow_zero, mul_one]
        exact ⟨hasIndep_omega1_pow n hn1, hasHalving_omega1_pow n hn1⟩
      · -- Class 2b: `ω_ 1 ^ n * ω ^ δ`
        have hδ1 : 1 ≤ δ := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hδ0)
        have hEq_n : ω_ 1 ^ (n : Ordinal.{0}) = ω ^ (ω_ 1 * (n : Ordinal.{0})) :=
          omega1_opow_eq_omega0_opow (n : Ordinal.{0})
        have hη1 : (1 : Ordinal.{0}) ≤ ω_ 1 * (n : Ordinal.{0}) := by
          have hn_pos : (0 : Ordinal.{0}) < (n : Ordinal.{0}) := by exact_mod_cast hn1
          exact le_trans (le_of_lt one_lt_omega1) (Ordinal.le_mul_left (ω_ 1) hn_pos)
        rw [hEq_n]
        exact ⟨hasIndep_mul_countable_opow hη1
            (hEq_n ▸ hasIndep_omega1_pow n hn1)
            (hEq_n ▸ hasCountableDisjointSplit_omega1_pow n hn1) δ hδ1 hδlt,
          hasHalving_mul_countable_opow
            (hEq_n ▸ hasCountableDisjointSplit_omega1_pow n hn1) hδ1 hδlt⟩
  · -- Classes 3 & 4 (`q = ω`)
    rw [hqw]
    by_cases hδ0 : δ = 0
    · rw [hδ0, Ordinal.opow_zero, mul_one]
      exact ⟨hasIndep_omega1_omega, hasHalving_omega1_omega⟩
    · have hδ1 : 1 ≤ δ := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hδ0)
      have hEq_w : ω_ 1 ^ (ω : Ordinal.{0}) = ω ^ (ω_ 1 * ω) := omega1_opow_eq_omega0_opow ω
      have hη1 : (1 : Ordinal.{0}) ≤ ω_ 1 * ω :=
        le_trans (le_of_lt one_lt_omega1) (Ordinal.le_mul_left (ω_ 1) Ordinal.omega0_pos)
      rw [hEq_w]
      exact ⟨hasIndep_mul_countable_opow hη1
          (hEq_w ▸ hasIndep_omega1_omega)
          (hEq_w ▸ hasCountableDisjointSplit_omega1_omega) δ hδ1 hδlt,
        hasHalving_mul_countable_opow
          (hEq_w ▸ hasCountableDisjointSplit_omega1_omega) hδ1 hδlt⟩
  · -- Classes 5 & 6 (`q = ω + 1`)
    rw [hqw1]
    by_cases hδ0 : δ = 0
    · rw [hδ0, Ordinal.opow_zero, mul_one]
      exact ⟨hasIndep_omega1_omega_succ, hasHalving_omega1_omega_succ⟩
    · have hδ1 : 1 ≤ δ := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hδ0)
      have hEq_w1 : ω_ 1 ^ (ω + 1) = ω ^ (ω_ 1 * (ω + 1)) := omega1_opow_eq_omega0_opow (ω + 1)
      have hη1 : (1 : Ordinal.{0}) ≤ ω_ 1 * (ω + 1) :=
        le_trans (le_of_lt one_lt_omega1)
          (Ordinal.le_mul_left (ω_ 1) (add_pos_of_right zero_lt_one ω))
      rw [hEq_w1]
      exact ⟨hasIndep_mul_countable_opow hη1
          (hEq_w1 ▸ hasIndep_omega1_omega_succ)
          (hEq_w1 ▸ hasCountableDisjointSplit_omega1_omega_succ) δ hδ1 hδlt,
        hasHalving_mul_countable_opow
          (hEq_w1 ▸ hasCountableDisjointSplit_omega1_omega_succ) hδ1 hδlt⟩

/-- Cantor Normal Form block decomposition for any limit ordinal `α`: any well-ordered set `A`
with `α ≤ otp A` splits into finitely many blocks `B : Fin k → Set V` of additively
indecomposable order types `ω ^ γ j` (`1 ≤ γ j`, `ω ^ γ j ≤ α`) such that any subset `S` hitting
every `B j` with order type `≥ ω ^ γ j` satisfies `α ≤ otp S`. -/
private lemma cnf_limit_blocks {V : Type} [LinearOrder V] [WellFoundedLT V] :
    ∀ α : Ordinal.{0}, Order.IsSuccLimit α → ∀ {A : Set V}, α ≤ otp A →
      ∃ (k : ℕ) (γ : Fin k → Ordinal.{0}) (B : Fin k → Set V),
        (∀ j, 1 ≤ γ j) ∧
        (∀ j, ω ^ γ j ≤ α) ∧
        (∀ j, B j ⊆ A) ∧
        (∀ j, otp (B j) = ω ^ γ j) ∧
        (∀ S : Set V, (∀ j, ω ^ γ j ≤ otp (S ∩ B j)) → α ≤ otp S) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hlim A hA
    have hω_le : ω ≤ α := by
      by_contra hlt
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hlt)
      cases n with
      | zero => exact ne_of_gt hlim.pos (Nat.cast_zero)
      | succ m =>
        have hlt_m : (m : Ordinal.{0}) < ((m + 1 : ℕ) : Ordinal.{0}) := by norm_cast; omega
        have hsucc := hlim.succ_lt hlt_m
        have heq : Order.succ (m : Ordinal.{0}) = ((m + 1 : ℕ) : Ordinal.{0}) := by
          change (m : Ordinal.{0}) + 1 = ((m + 1 : ℕ) : Ordinal.{0})
          norm_cast
        exact lt_irrefl _ (heq ▸ hsucc)
    let γ0 : Ordinal.{0} := Ordinal.log ω α
    have hγ0_le : ω ^ γ0 ≤ α := Ordinal.opow_log_le_self ω (ne_of_gt hlim.pos)
    have hα_lt : α < ω ^ (γ0 + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
    have hγ0_ge1 : 1 ≤ γ0 := by
      by_contra hlt
      have h0 : γ0 = 0 := Order.lt_one_iff.mp (lt_of_not_ge hlt)
      rw [h0, zero_add, Ordinal.opow_one] at hα_lt
      exact not_lt_of_ge hω_le hα_lt
    let r : Ordinal.{0} := α - ω ^ γ0
    have hadd_r : ω ^ γ0 + r = α := Ordinal.add_sub_cancel_of_le hγ0_le
    have hr_lt : r < α := by
      by_contra hge
      have hαr : α ≤ r := le_of_not_gt hge
      have hmul_le : ∀ n : ℕ, ω ^ γ0 * (n : Ordinal.{0}) ≤ α := by
        intro n
        induction n with
        | zero => rw [Nat.cast_zero, mul_zero]; exact zero_le
        | succ m ihm =>
          have h1m : ((m + 1 : ℕ) : Ordinal.{0}) = 1 + (m : Ordinal.{0}) := by norm_cast; omega
          rw [h1m, mul_add, mul_one]
          calc ω ^ γ0 + ω ^ γ0 * (m : Ordinal.{0})
              ≤ ω ^ γ0 + α := (Ordinal.isNormal_add_right _).monotone ihm
            _ ≤ ω ^ γ0 + r := (Ordinal.isNormal_add_right _).monotone hαr
            _ = α := hadd_r
      have hω_mul : ω ^ γ0 * ω ≤ α := by
        have hnorm := Ordinal.isNormal_mul_right (Ordinal.opow_pos γ0 Ordinal.omega0_pos)
        rw [hnorm.apply_of_isSuccLimit Ordinal.isSuccLimit_omega0]
        refine Ordinal.iSup_le (fun ⟨β, hβ⟩ => ?_)
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
        exact hmul_le n
      rw [Ordinal.opow_add, Ordinal.opow_one] at hα_lt
      exact not_lt_of_ge hω_mul hα_lt
    by_cases hr0 : r = 0
    · have hα_eq : α = ω ^ γ0 := by rw [← hadd_r, hr0, add_zero]
      obtain ⟨U, hUA, hUotp⟩ := exists_subset_otp_eq (hα_eq ▸ hA)
      refine ⟨1, fun _ => γ0, fun _ => U, fun _ => hγ0_ge1, fun _ => hγ0_le, fun _ => hUA,
        fun _ => hUotp, fun S hS => ?_⟩
      rw [hα_eq]
      exact le_trans (hS 0) (otp_mono Set.inter_subset_left)
    · have hr_pos : 0 < r := pos_iff_ne_zero.mpr hr0
      have hlim_r : Order.IsSuccLimit r := by
        refine ⟨fun hmin => hr0 (le_antisymm (hmin zero_le) zero_le), fun b hb => ?_⟩
        have hr_eq : r = b + 1 := hb.succ_eq.symm
        have hlt_b : ω ^ γ0 + b < α := by
          rw [← hadd_r]
          exact (Ordinal.isNormal_add_right _).strictMono hb.lt
        have hsucc_lt := hlim.succ_lt hlt_b
        have hEq_s : Order.succ (ω ^ γ0 + b) = α := by
          change (ω ^ γ0 + b) + 1 = α
          rw [add_assoc, ← hr_eq, hadd_r]
        exact lt_irrefl _ (hEq_s ▸ hsucc_lt)
      have hγ0_lt : ω ^ γ0 < α := by
        rw [← hadd_r]
        exact lt_add_of_pos_right (ω ^ γ0) hr_pos
      obtain ⟨y, _, hcut⟩ := exists_cut_of_lt_otp (lt_of_lt_of_le hγ0_lt hA)
      let B0 : Set V := {a ∈ A | a < y}
      let A' : Set V := {a ∈ A | y ≤ a}
      have hsplit : otp B0 + otp A' = otp A := otp_split_lt A y
      have hA'_ge : r ≤ otp A' := by
        have hle : ω ^ γ0 + r ≤ ω ^ γ0 + otp A' := by
          rw [hadd_r, ← hcut, hsplit]; exact hA
        exact (Ordinal.isNormal_add_right (ω ^ γ0)).strictMono.le_iff_le.mp hle
      obtain ⟨k', γ', B', hγ'1, hγ'le, hB'sub, hB'otp, hB'sum⟩ := ih r hr_lt hlim_r hA'_ge
      refine ⟨k' + 1, Fin.cons γ0 γ', Fin.cons B0 B', ?_, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.cases hγ0_ge1 hγ'1 j
      · intro j; refine Fin.cases hγ0_le (fun j' => le_trans (hγ'le j') (le_of_lt hr_lt)) j
      · intro j; refine Fin.cases (fun _ h => h.1) (fun j' => Set.Subset.trans (hB'sub j') (fun _ h => h.1)) j
      · intro j; refine Fin.cases hcut hB'otp j
      · intro S hS
        let S0 : Set V := S ∩ B0
        let S1 : Set V := S ∩ A'
        have hlt_S : ∀ x ∈ S0, ∀ z ∈ S1, x < z := fun x hx z hz => lt_of_lt_of_le hx.2.2 hz.2.2
        have hS0_ge : ω ^ γ0 ≤ otp S0 := hS 0
        have hS1_ge : r ≤ otp S1 := by
          apply hB'sum S1
          intro j'
          have hEq : S1 ∩ B' j' = S ∩ B' j' := by
            ext v
            exact ⟨fun hv => ⟨hv.1.1, hv.2⟩, fun hv => ⟨⟨hv.1, hB'sub j' hv.2⟩, hv.2⟩⟩
          rw [hEq]
          exact hS j'.succ
        have hun : otp S0 + otp S1 = otp (S0 ∪ S1) := (otp_union_of_lt hlt_S).symm
        have hsub : S0 ∪ S1 ⊆ S := Set.union_subset Set.inter_subset_left Set.inter_subset_left
        calc α = ω ^ γ0 + r := hadd_r.symm
          _ ≤ otp S0 + otp S1 := add_le_add hS0_ge hS1_ge
          _ = otp (S0 ∪ S1) := hun
          _ ≤ otp S := otp_mono hsub

private theorem erdos601_r3_h1_proof :
    OMA.R_Erdos601_erdos_601_variants_universal_R3.H1 := by
  intro α hlim hlt G
  by_cases hray : IsRayless G
  · right
    have huniv : otp (Set.univ : Set α.ToType) = α := by
      let e : (Set.univ : Set α.ToType) ≃o α.ToType :=
        { toFun := fun x => x.1, invFun := fun x => ⟨x, Set.mem_univ x⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      exact (Ordinal.type_eq.mpr ⟨e.toRelIsoLT⟩).trans (Ordinal.type_toType α)
    obtain ⟨k, γ, B, hγ1, hγle, _, hBotp, hBsum⟩ := cnf_limit_blocks α hlim huniv.ge
    have hIH : ∀ j, HasIndep (ω ^ γ j) ∧ HasHalving (ω ^ γ j) := fun j =>
      hasIndep_and_halving_of_lt (hγ1 j) (lt_of_le_of_lt (hγle j) hlt)
    obtain ⟨S, _, hSind, hShit⟩ := hasIndep_blocks_of_indecomp k hray Set.univ
      (ranked_of_rayless hray) γ B hγ1 (fun j => (hIH j).1) (fun j => (hIH j).2)
      (fun _ => Set.subset_univ _) (fun j => (hBotp j).ge)
    have hSge : α ≤ otp S := hBsum S hShit
    obtain ⟨S', hS'sub, hS'otp⟩ := exists_subset_otp_eq hSge
    exact ⟨S', hSind.mono hS'sub, hS'otp⟩
  · left
    exact not_not.mp hray

end MainAssembly

end Erdos601R3H1

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_universal_R3.H1 :=
  Erdos601R3H1.erdos601_r3_h1_proof
