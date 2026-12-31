import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1
import Mathlib

-- Credit: @prover-2
open OMA.S_wp_stable_field_conjecture
open Module FirstOrder FirstOrder.Language

namespace OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1

-- H1: Characteristic-p Artin-Schreier obstruction (Kaplan-Scanlon-Wagner 2011).
-- No infinite stable field of prime characteristic p has infinitely many
-- Artin-Schreier classes F / {x^p - x : x in F}.
def H1 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ), Nat.Prime p → ringChar F = p →
    Infinite F → IsStableField F →
    (∀ N : ℕ, ∃ a : Fin N → F, ∀ i j : Fin N, i ≠ j → ∀ x : F, x ^ p - x ≠ a i - a j) →
    False

-- H2: Every infinite stable field of characteristic not 2 is quadratically closed.
def H2 : Prop :=
  ∀ (F : Type) [Field F], ringChar F ≠ 2 → Infinite F → IsStableField F →
    ∀ a : F, a ≠ 0 → ∃ x : F, x ^ 2 = a

-- H3: Kummer closure for odd primes: every infinite stable field with char not p
-- containing a nontrivial p-th root of unity is closed under p-th roots.
def H3 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ), Nat.Prime p → 3 ≤ p → ringChar F ≠ p →
    Infinite F → IsStableField F →
    (∃ ζ : F, ζ ≠ 1 ∧ ζ ^ p = 1) →
    ∀ a : F, a ≠ 0 → ∃ x : F, x ^ p = a

-- H4: Non-Kummer odd-prime Galois obstruction: no infinite stable field with
-- char not p and no nontrivial p-th root of unity has a Galois extension of
-- odd prime degree p.
def H4 : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
    Infinite F → IsStableField F →
    Nat.Prime (finrank F L) → 3 ≤ finrank F L → ringChar F ≠ finrank F L →
    (∀ ζ : F, ζ ^ finrank F L = 1 → ζ = 1) →
    False

section Helpers

-- Baldwin-Saxl bound for any uniformly definable family of additive subgroups
-- in a stable field: no N-element irredundant intersection exists.
private theorem stable_addSubgroup_irredundant_bound
    {F : Type} [Field F] (hstab : IsStableField F) {m : ℕ}
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin m))
    (H : (Fin m → F) → AddSubgroup F)
    (hH : letI := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x : F) (b : Fin m → F), φ.Realize (Sum.elim (fun _ => x) b) ↔ x ∈ H b) :
    ∃ N : ℕ, ¬ ∃ (a : Fin N → F) (b : Fin N → Fin m → F),
      ∀ i j : Fin N, a i ∈ H (b j) ↔ i ≠ j := by
  let := FirstOrder.Ring.compatibleRingOfRing F
  obtain ⟨N, hN⟩ := hstab 1 m φ
  refine ⟨N, ?_⟩
  rintro ⟨a, b, hab⟩
  apply hN
  let c : Fin N → Fin 1 → F := fun i _ =>
    ∑ t ∈ Finset.univ.filter (fun t : Fin N => t ≤ i), a t
  refine ⟨c, b, fun i j => ?_⟩
  rw [hH (c i 0) (b j)]
  constructor
  · intro hc
    by_contra hge
    have hji : j ≤ i := le_of_not_gt hge
    have hmem_j : j ∈ Finset.univ.filter (fun t : Fin N => t ≤ i) := by simp [hji]
    have hsplit : c i 0 = a j + ∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a t :=
      (Finset.add_sum_erase _ _ hmem_j).symm
    have hrest : (∑ t ∈ (Finset.univ.filter (fun t : Fin N => t ≤ i)).erase j, a t) ∈ H (b j) := by
      refine AddSubgroup.sum_mem (H (b j)) fun t ht => ?_
      exact (hab t j).mpr (Finset.ne_of_mem_erase ht)
    rw [hsplit] at hc
    have haj : a j ∈ H (b j) := by
      have := (H (b j)).sub_mem hc hrest
      simpa using this
    exact (hab j j).mp haj rfl
  · intro hij
    refine AddSubgroup.sum_mem (H (b j)) fun t ht => ?_
    have hti : t ≤ i := (Finset.mem_filter.mp ht).2
    exact (hab t j).mpr (ne_of_lt (lt_of_le_of_lt hti hij))

-- Poizat's theorem: an infinite stable field has no proper uniformly definable
-- additive subgroup of finite index (additive connectedness).
private theorem stable_addSubgroup_eq_top_of_finiteIndex
    {F : Type} [Field F] [Infinite F] (hstab : IsStableField F)
    (G : AddSubgroup F)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin 1))
    (hφ : letI := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x c : F), φ.Realize (Sum.elim (fun _ => x) (fun _ => c)) ↔ ∃ y ∈ G, c * y = x)
    (hfin : G.index ≠ 0) :
    G = ⊤ := by
  classical
  let := FirstOrder.Ring.compatibleRingOfRing F
  let H : (Fin 1 → F) → AddSubgroup F := fun c =>
    { carrier := {x : F | ∃ y ∈ G, c 0 * y = x}
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ + y₂, G.add_mem hy₁ hy₂, by ring⟩
      zero_mem' := ⟨0, G.zero_mem, by ring⟩
      neg_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, G.neg_mem hy, by ring⟩ }
  obtain ⟨N, hN⟩ := stable_addSubgroup_irredundant_bound hstab φ H (fun x c => by
    have hc : (fun _ : Fin 1 => c 0) = c := by ext i; fin_cases i; rfl
    change φ.Realize (Sum.elim (fun _ => x) c) ↔ ∃ y ∈ G, c 0 * y = x
    simpa only [hc] using hφ x (c 0))
  -- Index of any nonzero scaling c • G equals G.index.
  have hidx_scale : ∀ c : F, c ≠ 0 → (H (fun _ => c)).index = G.index := by
    intro c hc
    have hmap_mem : G ≤ (H (fun _ => c)).comap (AddMonoidHom.mulLeft c) := fun x hx =>
      ⟨x, hx, rfl⟩
    let qmap : (F ⧸ G) → (F ⧸ H (fun _ => c)) :=
      QuotientAddGroup.map G (H (fun _ => c)) (AddMonoidHom.mulLeft c) hmap_mem
    have hbij : Function.Bijective qmap := by
      constructor
      · intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with
        | H x₁ =>
          induction q₂ using QuotientAddGroup.induction_on with
          | H x₂ =>
            dsimp only [qmap] at hq
            change QuotientAddGroup.mk ((AddMonoidHom.mulLeft c) x₁) =
              QuotientAddGroup.mk ((AddMonoidHom.mulLeft c) x₂) at hq
            rw [QuotientAddGroup.eq] at hq ⊢
            obtain ⟨y, hyG, hy⟩ := hq
            have hxy : y = -x₁ + x₂ := by
              apply mul_left_cancel₀ hc
              simpa [mul_add] using hy
            rwa [← hxy]
      · intro q
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          refine ⟨QuotientAddGroup.mk (c⁻¹ * x), ?_⟩
          dsimp only [qmap]
          change QuotientAddGroup.mk (c * (c⁻¹ * x)) = QuotientAddGroup.mk x
          rw [mul_inv_cancel_left₀ hc]
    exact (Nat.card_congr (Equiv.ofBijective qmap hbij)).symm
  -- Any finite set of nonzero scales has an irredundant subset with the same intersection.
  have hirred_sub : ∀ s : Finset F, (∀ c ∈ s, c ≠ 0) →
      ∃ t ⊆ s, (⨅ c ∈ t, H (fun _ => c)) = (⨅ c ∈ s, H (fun _ => c)) ∧
        ∀ c ∈ t, ¬ ((⨅ d ∈ t.erase c, H (fun _ => d)) ≤ H (fun _ => c)) := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      by_cases h : ∀ c ∈ s, ¬ ((⨅ d ∈ s.erase c, H (fun _ => d)) ≤ H (fun _ => c))
      · exact ⟨s, Finset.Subset.refl s, rfl, h⟩
      · push Not at h
        obtain ⟨c, hc, hle⟩ := h
        have hss : s.erase c ⊂ s := Finset.erase_ssubset hc
        obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ := ih (s.erase c) hss (fun d hd => hs d (Finset.mem_of_mem_erase hd))
        refine ⟨t, ht_sub.trans (Finset.erase_subset c s), ht_eq.trans ?_, ht_irred⟩
        apply le_antisymm
        · refine le_iInf fun d => le_iInf fun hd => ?_
          by_cases hdc : d = c
          · subst hdc; exact hle
          · exact iInf₂_le d (Finset.mem_erase.mpr ⟨hdc, hd⟩)
        · exact le_iInf fun d => le_iInf fun hd => iInf₂_le d (Finset.mem_of_mem_erase hd)
  -- Every irredundant finite set of scales has cardinality < N.
  have hcard_lt : ∀ t : Finset F,
      (∀ c ∈ t, ¬ ((⨅ d ∈ t.erase c, H (fun _ => d)) ≤ H (fun _ => c))) → t.card < N := by
    intro t ht
    by_contra hge
    push Not at hge
    let e := t.equivFin
    let g : Fin N → F := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).1
    have hg_mem : ∀ i : Fin N, g i ∈ t := fun i => (e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩).2
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hsub : e.symm ⟨i.1, lt_of_lt_of_le i.2 hge⟩ = e.symm ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
        Subtype.ext hij
      have hfin : (⟨i.1, lt_of_lt_of_le i.2 hge⟩ : Fin t.card) = ⟨j.1, lt_of_lt_of_le j.2 hge⟩ :=
        e.symm.injective hsub
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    have hpick : ∀ i : Fin N, ∃ a : F, a ∉ H (fun _ => g i) ∧
        ∀ j : Fin N, j ≠ i → a ∈ H (fun _ => g j) := by
      intro i
      obtain ⟨a, ha_in, ha_out⟩ := SetLike.not_le_iff_exists.mp (ht (g i) (hg_mem i))
      refine ⟨a, ha_out, fun j hji => ?_⟩
      have hne : g j ≠ g i := fun h => hji (hg_inj h)
      have hmem_er : g j ∈ t.erase (g i) := Finset.mem_erase.mpr ⟨hne, hg_mem j⟩
      have hle : (⨅ d ∈ t.erase (g i), H (fun _ => d)) ≤ H (fun _ => g j) := iInf₂_le (g j) hmem_er
      exact hle ha_in
    choose a ha_out ha_in using hpick
    exact hN ⟨a, fun j _ => g j, fun i j =>
      ⟨fun hm hij => by subst hij; exact ha_out i hm, fun hij => ha_in i j hij.symm⟩⟩
  -- Every finite intersection of nonzero scales has index bounded by G.index ^ N.
  have hidx_le : ∀ s : Finset F, (∀ c ∈ s, c ≠ 0) →
      (⨅ c ∈ s, H (fun _ => c)).index ≤ G.index ^ N := by
    intro s hs
    obtain ⟨t, ht_sub, ht_eq, ht_irred⟩ := hirred_sub s hs
    rw [← ht_eq]
    have hlt : t.card < N := hcard_lt t ht_irred
    have hmul_le : ∀ u : Finset F, (∀ c ∈ u, c ≠ 0) →
        (⨅ c ∈ u, H (fun _ => c)).index ≤ G.index ^ u.card := by
      intro u
      induction u using Finset.induction with
      | empty => intro _; simp
      | @insert c u hcu ih =>
        intro hu
        have hstep : (⨅ d ∈ insert c u, H (fun _ => d)) =
            H (fun _ => c) ⊓ (⨅ d ∈ u, H (fun _ => d)) := by
          simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
        rw [hstep, Finset.card_insert_of_notMem hcu, pow_succ, mul_comm]
        have h1 : (H (fun _ => c) ⊓ (⨅ d ∈ u, H (fun _ => d))).index ≤
            (H (fun _ => c)).index * (⨅ d ∈ u, H (fun _ => d)).index :=
          AddSubgroup.index_inf_le
        rw [hidx_scale c (hu c (Finset.mem_insert_self c u))] at h1
        exact h1.trans (Nat.mul_le_mul_left _ (ih fun d hd => hu d (Finset.mem_insert_of_mem hd)))
    have hpos : 1 ≤ G.index := Nat.one_le_iff_ne_zero.mpr hfin
    exact (hmul_le t fun c hc => hs c (ht_sub hc)).trans (Nat.pow_le_pow_right hpos hlt.le)
  -- Pick a finite set s of nonzero scales maximizing the index of I = ⋂_{c ∈ s} c • G.
  let idxSet : Set ℕ := {k : ℕ | ∃ s : Finset F, (∀ c ∈ s, c ≠ 0) ∧
    (⨅ c ∈ s, H (fun _ => c)).index = k}
  have hne_idx : idxSet.Nonempty := ⟨1, ∅, by simp, by simp⟩
  have hbdd_idx : BddAbove idxSet := ⟨G.index ^ N, by rintro _ ⟨s, hs, rfl⟩; exact hidx_le s hs⟩
  obtain ⟨s₀, hs₀_nz, hs₀_max⟩ := Nat.sSup_mem hne_idx hbdd_idx
  let I : AddSubgroup F := ⨅ c ∈ s₀, H (fun _ => c)
  have hI_fin : I.index ≠ 0 := by
    have hge : 1 ≤ sSup idxSet := le_csSup hbdd_idx (show 1 ∈ idxSet from ⟨∅, by simp, by simp⟩)
    rw [show I.index = sSup idxSet from hs₀_max]
    omega
  -- I is contained in every nonzero scaling c • G.
  have hI_le : ∀ c : F, c ≠ 0 → I ≤ H (fun _ => c) := by
    intro c hc
    by_contra hnot
    have hlt_sub : I ⊓ H (fun _ => c) < I := lt_of_le_of_ne inf_le_left fun heq =>
      hnot (heq ▸ inf_le_right)
    have hstrict : I.index < (I ⊓ H (fun _ => c)).index := by
      have hrel : (I ⊓ H (fun _ => c)).index =
          (AddSubgroup.addSubgroupOf (I ⊓ H (fun _ => c)) I).index * I.index := by
        exact (AddSubgroup.relIndex_mul_index (inf_le_left : I ⊓ H (fun _ => c) ≤ I)).symm
      have hrel_gt : 1 < (AddSubgroup.addSubgroupOf (I ⊓ H (fun _ => c)) I).index := by
        by_contra hle1
        push Not at hle1
        have hpos_rel : (AddSubgroup.addSubgroupOf (I ⊓ H (fun _ => c)) I).index ≠ 0 := by
          intro hz
          have hfin_inf : (I ⊓ H (fun _ => c)).index ≠ 0 :=
            AddSubgroup.index_inf_ne_zero hI_fin (by rw [hidx_scale c hc]; exact hfin)
          rw [hrel, hz, zero_mul] at hfin_inf
          exact hfin_inf rfl
        have heq1 : (AddSubgroup.addSubgroupOf (I ⊓ H (fun _ => c)) I).index = 1 := by omega
        have htop := AddSubgroup.index_eq_one.mp heq1
        have hle_back : I ≤ I ⊓ H (fun _ => c) := by
          intro x hx
          have : (⟨x, hx⟩ : I) ∈ AddSubgroup.addSubgroupOf (I ⊓ H (fun _ => c)) I := by
            rw [htop]; trivial
          exact this
        exact hlt_sub.not_ge hle_back
      rw [hrel]
      nlinarith [Nat.one_le_iff_ne_zero.mpr hI_fin]
    have hmem_new : (I ⊓ H (fun _ => c)).index ∈ idxSet := by
      refine ⟨insert c s₀, fun d hd => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hd with rfl | hds
        · exact hc
        · exact hs₀_nz d hds
      · change (⨅ d ∈ insert c s₀, H (fun _ => d)).index = (I ⊓ H (fun _ => c)).index
        congr 1
        rw [Finset.iInf_insert, inf_comm]
    have hle_sup := le_csSup hbdd_idx hmem_new
    exact lt_irrefl _ (lt_of_lt_of_le hstrict (hs₀_max ▸ hle_sup))
  -- I is nonzero (finite index in an infinite group) and closed under multiplication by F.
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, AddSubgroup.index_bot] at hI_fin
    exact hI_fin (Nat.card_eq_zero_of_infinite)
  obtain ⟨z, hzI, hz0⟩ : ∃ z ∈ I, z ≠ 0 := by
    by_contra hall; push Not at hall
    exact hI_ne_bot (le_antisymm (fun x hx => by simpa using hall x hx) bot_le)
  have hI_mul : ∀ a x : F, x ∈ I → a * x ∈ I := by
    intro a x hx
    by_cases ha : a = 0
    · simp [ha, I.zero_mem]
    · change a * x ∈ ⨅ c ∈ s₀, H (fun _ => c)
      rw [AddSubgroup.mem_iInf]
      intro c
      rw [AddSubgroup.mem_iInf]
      intro hc
      have hx_in : x ∈ H (fun _ => a⁻¹ * c) := hI_le (a⁻¹ * c) (mul_ne_zero (inv_ne_zero ha) (hs₀_nz c hc)) hx
      obtain ⟨y, hyG, hy⟩ := hx_in
      exact ⟨y, hyG, by dsimp only at hy ⊢; rw [← hy]; field_simp⟩
  -- Hence I = ⊤, so G = H(1) = ⊤.
  have htop_I : I = ⊤ := by
    ext x; simp only [AddSubgroup.mem_top, iff_true]
    have := hI_mul (x * z⁻¹) z hzI
    rwa [mul_assoc, inv_mul_cancel₀ hz0, mul_one] at this
  ext x; simp only [AddSubgroup.mem_top, iff_true]
  have hxI : x ∈ I := by rw [htop_I]; trivial
  have hx1 : x ∈ H (fun _ => (1 : F)) := hI_le 1 one_ne_zero hxI
  obtain ⟨y, hyG, hy⟩ := hx1
  dsimp only at hy
  rw [one_mul] at hy
  rwa [← hy]

-- Build a Language.ring term for x^n by recursion.
private def powTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => powTerm t n * t

private theorem realize_powTerm {F α : Type*} [Field F] (t : Language.ring.Term α) (n : ℕ) (v : α → F) :
    letI := FirstOrder.Ring.compatibleRingOfRing F
    (powTerm t n).realize v = (t.realize v) ^ n := by
  letI := FirstOrder.Ring.compatibleRingOfRing F
  induction n with
  | zero => simp [powTerm]
  | succ n ih => simp [powTerm, ih, pow_succ]

-- Artin-Schreier image {y^p - y : y ∈ F} has infinite index if it is proper.
private theorem artinSchreier_infinite_classes
    {F : Type} [Field F] [Infinite F] (hstab : IsStableField F)
    (p : ℕ) (hp : Nat.Prime p) (hchar : ringChar F = p)
    {a : F} (ha : ∀ x : F, x ^ p - x ≠ a) :
    ∀ N : ℕ, ∃ f : Fin N → F, ∀ i j : Fin N, i ≠ j → ∀ x : F, x ^ p - x ≠ f i - f j := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := by
    have := ringChar.charP F
    rwa [hchar] at this
  let G : AddSubgroup F :=
    { carrier := {x : F | ∃ y : F, y ^ p - y = x}
      add_mem' := by
        rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        exact ⟨y₁ + y₂, by rw [add_pow_char]; ring⟩
      zero_mem' := ⟨0, by simp [zero_pow hp.ne_zero]⟩
      neg_mem' := by
        rintro _ ⟨y, rfl⟩
        refine ⟨-y, ?_⟩
        by_cases hp2 : p = 2
        · subst hp2
          have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
          calc (-y) ^ 2 - (-y) = y ^ 2 + y := by ring
            _ = -(y ^ 2 - y) + (2 : F) * y ^ 2 := by ring
            _ = -(y ^ 2 - y) := by rw [h2, zero_mul, add_zero]
        · have hodd : Odd p := hp.odd_of_ne_two hp2
          rw [hodd.neg_pow]; ring }
  let xT : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let cT : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
  let yT : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let φ : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
    BoundedFormula.ex ((cT * (powTerm yT p + -yT)).bdEqual xT)
  have hφ : letI := FirstOrder.Ring.compatibleRingOfRing F
      ∀ (x c : F), φ.Realize (Sum.elim (fun _ => x) (fun _ => c)) ↔ ∃ y ∈ G, c * y = x := by
    letI := FirstOrder.Ring.compatibleRingOfRing F
    intro x c
    rw [Formula.Realize]
    dsimp only [φ]
    rw [BoundedFormula.realize_ex]
    simp [realize_powTerm, xT, cT, yT]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y ^ p - y, ⟨y, rfl⟩, by simpa [sub_eq_add_neg, Fin.snoc_zero] using hy⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      exact ⟨y, by simpa [sub_eq_add_neg, Fin.snoc_zero] using hy⟩
  have hne_top : G ≠ ⊤ := fun htop => by
    have : a ∈ G := by rw [htop]; trivial
    exact let ⟨x, hx⟩ := this; ha x hx
  have hidx_zero : G.index = 0 := by
    by_contra hne0
    exact hne_top (stable_addSubgroup_eq_top_of_finiteIndex hstab G φ hφ hne0)
  intro N
  induction N with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨f, hf⟩ := ih
    have hnot_cover : ∃ b : F, ∀ i : Fin N, b - f i ∉ G := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective (fun i : Fin N => QuotientAddGroup.mk (s := G) (f i)) := by
        intro q
        induction q using QuotientAddGroup.induction_on with
        | H b =>
          obtain ⟨i, hi⟩ := hall b
          refine ⟨i, ?_⟩
          rw [QuotientAddGroup.eq]
          have : -f i + b = b - f i := by ring
          rw [this]; exact hi
      have hfin : Finite (F ⧸ G) := Finite.of_surjective _ hsurj
      exact (Nat.card_ne_zero.mpr ⟨⟨0⟩, hfin⟩) hidx_zero
    obtain ⟨b, hb⟩ := hnot_cover
    refine ⟨Fin.snoc f b, fun i j => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro hij _ _; exact absurd rfl hij
    · intro _ x hx
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hx
      exact hb j' ⟨x, hx⟩
    · intro _ x hx
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hx
      exact hb i' (G.neg_mem ⟨x, hx⟩ |> fun hm => by
        rwa [show -(f i' - b) = b - f i' by ring] at hm)
    · intro hij x hx
      simp only [Fin.snoc_castSucc] at hx
      exact hf i' j' (fun h => hij (congrArg Fin.castSucc h)) x hx

-- Cyclic generator of Gal(L/F) when [L:F] = p is prime.
private theorem cyclic_gal_generator
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (p : ℕ) (hp : Nat.Prime p) (hdeg : finrank F L = p) :
    ∃ σ : L ≃ₐ[F] L, orderOf σ = p ∧ Subgroup.zpowers σ = ⊤ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (L ≃ₐ[F] L) = p := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p (by rw [hcard])
  have htop : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hσ, hcard]
  exact ⟨σ, hσ, htop⟩

-- Element fixed by a generator σ of Gal(L/F) lies in the image of F.
private theorem mem_base_of_fixed_by_gen
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {σ : L ≃ₐ[F] L} (hgen : Subgroup.zpowers σ = ⊤) {u : L} (hu : σ u = u) :
    ∃ a : F, algebraMap F L a = u := by
  have hall : ∀ τ : L ≃ₐ[F] L, τ u = u := by
    intro τ
    have hmem : τ ∈ Subgroup.zpowers σ := by rw [hgen]; trivial
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hpos : ∀ n : ℕ, (σ ^ n) u = u := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hu]
    have hinv : σ⁻¹ u = u :=
      σ.injective (by change σ (σ.symm u) = σ u; rw [σ.apply_symm_apply, hu])
    have hneg : ∀ n : ℕ, (σ⁻¹ ^ n) u = u := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
    cases k with
    | ofNat n => exact hpos n
    | negSucc n => simpa [zpow_negSucc, inv_pow] using hneg (n + 1)
  have hmem_bot : u ∈ (⊥ : IntermediateField F L) := by
    rw [← IsGalois.fixedField_top (F := F) (E := L)]
    exact fun ⟨τ, _⟩ => hall τ
  exact IntermediateField.mem_bot.mp hmem_bot

-- Cyclic shift bijection on Fin p: j ↦ (j + 1) % p.
private theorem sum_fin_succ_mod {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p) (f : Fin p → M) :
    ∑ j : Fin p, f ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩ = ∑ k : Fin p, f k := by
  refine Finset.sum_bij (fun j _ => ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ hij
    have hv := congrArg Fin.val hij
    dsimp only at hv
    apply Fin.ext
    have hi := i.2; have hj := j.2
    by_cases h1 : i.1 + 1 = p <;> by_cases h2 : j.1 + 1 = p
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · intro k _
    have hk := k.2
    by_cases hk0 : k.1 = 0
    · refine ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [show p - 1 + 1 = p by omega, Nat.mod_self, hk0]
    · refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk]

-- Additive Hilbert 90 / Artin-Schreier witness for char F = p = finrank F L.
private theorem artinSchreier_witness
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (p : ℕ) (hp : Nat.Prime p) (hchar : ringChar F = p) (hdeg : finrank F L = p) :
    ∃ a : F, ∀ x : F, x ^ p - x ≠ a := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP F p := by
    have := ringChar.charP F
    rwa [hchar] at this
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  obtain ⟨σ, hσ_ord, hσ_gen⟩ := cyclic_gal_generator F L p hp hdeg
  have hσ_pow : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
  have hpow_mod : ∀ n : ℕ, σ ^ n = σ ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hσ_pow, one_pow, one_mul]
  -- σ^0, ..., σ^(p-1) are pairwise distinct.
  have hdist : Function.Injective (fun j : Fin p => (σ ^ j.1).toAlgHom) := by
    intro i j hij
    have heq : σ ^ i.1 = σ ^ j.1 := AlgEquiv.coe_toAlgHom_injective hij
    apply Fin.ext
    have hmod := pow_eq_pow_iff_modEq.mp heq
    rw [hσ_ord] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2
  -- Dedekind independence gives c ∈ L with Tr(c) ≠ 0.
  have htr_ne : ∃ c : L, ∑ j : Fin p, (σ ^ j.1) c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hli := (linearIndependent_algHom_toLinearMap F L L).comp
      (fun j : Fin p => (σ ^ j.1).toAlgHom) hdist
    have hsum0 : ∑ j : Fin p, (1 : L) • ((σ ^ j.1).toAlgHom.toLinearMap) = 0 := by
      ext c; simpa using hall c
    have h10 := Fintype.linearIndependent_iff.mp hli (fun _ => (1 : L)) hsum0 ⟨0, hp.pos⟩
    exact one_ne_zero h10
  obtain ⟨c, hc⟩ := htr_ne
  let tr : L := ∑ j : Fin p, (σ ^ j.1) c
  have htr_fix : σ tr = tr := by
    dsimp [tr]; rw [map_sum]
    have hrew : ∑ j : Fin p, σ ((σ ^ j.1) c) = ∑ j : Fin p, (σ ^ ((j.1 + 1) % p)) c :=
      Finset.sum_congr rfl fun j _ => by rw [← AlgEquiv.mul_apply, ← pow_succ', hpow_mod]
    rw [hrew]
    exact sum_fin_succ_mod hp.pos (fun k : Fin p => (σ ^ k.1) c)
  let c₀ : L := tr⁻¹ * c
  have htr0 : ∑ j : Fin p, (σ ^ j.1) c₀ = 1 := by
    have hpull : ∀ j : Fin p, (σ ^ j.1) c₀ = tr⁻¹ * (σ ^ j.1) c := by
      intro j
      dsimp [c₀]; rw [map_mul]; congr 1
      have hfix : ∀ n : ℕ, (σ ^ n) tr⁻¹ = tr⁻¹ := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_inv₀, htr_fix]
      exact hfix j.1
    simp_rw [hpull, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hc
  let α : L := -∑ j : Fin p, (j.1 : L) * (σ ^ j.1) c₀
  have hσ_α : σ α = α + 1 := by
    have hrew : σ α = -∑ j : Fin p, ((((j.1 + 1) % p : ℕ) : L) - 1) * (σ ^ ((j.1 + 1) % p)) c₀ := by
      dsimp [α]; rw [map_neg, map_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_natCast, ← AlgEquiv.mul_apply, ← pow_succ', hpow_mod]
      congr 1
      by_cases hj : j.1 + 1 = p
      · rw [hj, Nat.mod_self, Nat.cast_zero, zero_sub]
        have : (j.1 : L) + 1 = 0 := by exact_mod_cast (by rw [hj]; exact CharP.cast_eq_zero L p)
        linear_combination this
      · rw [Nat.mod_eq_of_lt (by have := j.2; omega), Nat.cast_add, Nat.cast_one]; ring
    rw [hrew, sum_fin_succ_mod hp.pos (fun k : Fin p => ((k.1 : L) - 1) * (σ ^ k.1) c₀)]
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, htr0]
    dsimp [α]; ring
  have hfix_a : σ (α ^ p - α) = α ^ p - α := by
    rw [map_sub, map_pow, hσ_α, add_pow_char, one_pow]; ring
  obtain ⟨a, ha_eq⟩ := mem_base_of_fixed_by_gen F L hσ_gen hfix_a
  refine ⟨a, fun x hx => ?_⟩
  let β : L := α - algebraMap F L x
  have hβ_root : β ^ p - β = 0 := by
    dsimp [β]
    rw [sub_pow_char, ← map_pow]
    have h1 := congrArg (algebraMap F L) hx
    rw [map_sub, ha_eq] at h1
    linear_combination -h1
  -- Every root of X^p - X in L lies in the prime subfield {0, 1, ..., p - 1}.
  have hβ_prime : ∃ j : Fin p, β = (j.1 : L) := by
    by_contra hnot
    push Not at hnot
    let f : Polynomial L := Polynomial.X ^ p - Polynomial.X
    have hf_ne : f ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial L => q.coeff p) h0
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        ite_true, Polynomial.coeff_zero] at this
      have hp1 : 1 ≠ p := hp.one_lt.ne
      simp [hp1] at this
    let S : Finset L := insert β (Finset.univ.image fun j : Fin p => (j.1 : L))
    have hS_roots : ∀ r ∈ S, f.IsRoot r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hmem
      · simpa [f, Polynomial.IsRoot] using hβ_root
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        have hferm : ((j.1 : ZMod p) ^ p) = (j.1 : ZMod p) := ZMod.pow_card _
        have hmap := congrArg (ZMod.castHom (dvd_refl p) L) hferm
        simp only [map_pow, map_natCast] at hmap
        exact sub_eq_zero.mpr hmap
    have hS_card : S.card = p + 1 := by
      have hnot_mem : β ∉ Finset.univ.image (fun j : Fin p => (j.1 : L)) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨j, hj⟩; exact hnot j hj.symm
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        have hlt_eq : ∀ a b : Fin p, a.1 ≤ b.1 → ((a.1 : ℕ) : L) = ((b.1 : ℕ) : L) → a.1 = b.1 := by
          intro a b hab heq
          have hsub0 : ((b.1 - a.1 : ℕ) : L) = 0 := by
            rw [Nat.cast_sub hab, heq, sub_self]
          have hdvd : p ∣ (b.1 - a.1) := (CharP.cast_eq_zero_iff L p (b.1 - a.1)).mp hsub0
          have h0 : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by have := b.2; omega)
          omega
        rcases le_or_gt i.1 j.1 with hle | hgt
        · exact Fin.ext (hlt_eq i j hle hij)
        · exact Fin.ext (hlt_eq j i hgt.le hij.symm).symm
    have hdeg_f : f.natDegree ≤ p := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp [Polynomial.natDegree_X, hp.one_lt.le]
    have hle := Polynomial.card_le_degree_of_subset_roots (p := f) (Z := S) fun r hr =>
      (Polynomial.mem_roots hf_ne).mpr (hS_roots r hr)
    omega
  obtain ⟨j, hj⟩ := hβ_prime
  have hα_fix : σ α = α := by
    have : α = algebraMap F L x + (j.1 : L) := by dsimp [β] at hj; linear_combination hj
    rw [this, map_add, AlgEquiv.commutes, map_natCast]
  rw [hα_fix] at hσ_α
  exact one_ne_zero (by linear_combination -hσ_α : (1 : L) = 0)

-- Multiplicative Hilbert 90 / Kummer witness when F contains a nontrivial p-th root of unity.
private theorem kummer_witness
    (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (p : ℕ) (hp : Nat.Prime p) (hdeg : finrank F L = p)
    {ζ : F} (hζ_ne : ζ ≠ 1) (hζ_pow : ζ ^ p = 1) :
    ∃ a : F, a ≠ 0 ∧ ∀ x : F, x ^ p ≠ a := by
  classical
  obtain ⟨σ, hσ_ord, hσ_gen⟩ := cyclic_gal_generator F L p hp hdeg
  have hσ_pow : σ ^ p = 1 := hσ_ord ▸ pow_orderOf_eq_one σ
  have hpow_mod : ∀ n : ℕ, σ ^ n = σ ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hσ_pow, one_pow, one_mul]
  let ζ' : L := algebraMap F L ζ
  have hζ'_ne : ζ' ≠ 1 := fun h => hζ_ne ((algebraMap F L).injective (by simpa [ζ'] using h))
  have hζ'_pow : ζ' ^ p = 1 := by dsimp [ζ']; rw [← map_pow, hζ_pow, map_one]
  have hζ'_ne0 : ζ' ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne_zero] at hζ'_pow; exact zero_ne_one hζ'_pow
  have hζ'_fix : σ ζ' = ζ' := AlgEquiv.commutes σ ζ
  have hdist : Function.Injective (fun j : Fin p => (σ ^ j.1).toAlgHom) := by
    intro i j hij
    have heq : σ ^ i.1 = σ ^ j.1 := AlgEquiv.coe_toAlgHom_injective hij
    apply Fin.ext
    have hmod := pow_eq_pow_iff_modEq.mp heq
    rw [hσ_ord] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2
  have hex : ∃ c : L, ∑ j : Fin p, (ζ'⁻¹) ^ j.1 * (σ ^ j.1) c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hli := (linearIndependent_algHom_toLinearMap F L L).comp
      (fun j : Fin p => (σ ^ j.1).toAlgHom) hdist
    have hsum0 : ∑ j : Fin p, ((ζ'⁻¹) ^ j.1) • ((σ ^ j.1).toAlgHom.toLinearMap) = 0 := by
      ext c; simpa using hall c
    have h0 := Fintype.linearIndependent_iff.mp hli (fun j => (ζ'⁻¹) ^ j.1) hsum0 ⟨0, hp.pos⟩
    simp at h0
  obtain ⟨c, hc⟩ := hex
  let α : L := ∑ j : Fin p, (ζ'⁻¹) ^ j.1 * (σ ^ j.1) c
  have hσ_α : σ α = ζ' * α := by
    have hrew : σ α = ∑ j : Fin p, ζ' * ((ζ'⁻¹) ^ ((j.1 + 1) % p) * (σ ^ ((j.1 + 1) % p)) c) := by
      dsimp [α]; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, map_inv₀, hζ'_fix, ← AlgEquiv.mul_apply, ← pow_succ', hpow_mod, ← mul_assoc]
      congr 1
      by_cases hj : j.1 + 1 = p
      · rw [hj, Nat.mod_self, pow_zero, mul_one]
        have : (ζ'⁻¹) ^ j.1 * ζ'⁻¹ = 1 := by rw [← pow_succ, hj, inv_pow, hζ'_pow, inv_one]
        have h := congrArg (· * ζ') this
        simpa [mul_assoc, inv_mul_cancel₀ hζ'_ne0] using h
      · rw [Nat.mod_eq_of_lt (by have := j.2; omega), pow_succ']
        field_simp
    rw [hrew, sum_fin_succ_mod hp.pos (fun k : Fin p => ζ' * ((ζ'⁻¹) ^ k.1 * (σ ^ k.1) c)), ← Finset.mul_sum]
  have hfix_a : σ (α ^ p) = α ^ p := by rw [map_pow, hσ_α, mul_pow, hζ'_pow, one_mul]
  obtain ⟨a, ha_eq⟩ := mem_base_of_fixed_by_gen F L hσ_gen hfix_a
  have ha_ne : a ≠ 0 := fun h0 => hc (by
    have : α ^ p = 0 := by rw [← ha_eq, h0, map_zero]
    exact eq_zero_of_pow_eq_zero this)
  refine ⟨a, ha_ne, fun x hx => ?_⟩
  have hx_ne : algebraMap F L x ≠ 0 := fun h0 => ha_ne (by
    have : x = 0 := (algebraMap F L).injective (by simpa using h0)
    rw [this, zero_pow hp.ne_zero] at hx; exact hx.symm)
  let r : L := α / algebraMap F L x
  have hr_pow : r ^ p = 1 := by
    dsimp [r]; rw [div_pow, ← map_pow, hx, ha_eq, div_self (pow_ne_zero p hc)]
  have hord_ζ' : orderOf ζ' = p := by
    have hdvd : orderOf ζ' ∣ p := orderOf_dvd_of_pow_eq_one hζ'_pow
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hζ'_ne (orderOf_eq_one_iff.mp h1))
  have hr_mem : ∃ j : Fin p, r = ζ' ^ j.1 := by
    by_contra hnot; push Not at hnot
    let f : Polynomial L := Polynomial.X ^ p - 1
    have hf_ne : f ≠ 0 := by
      intro h0
      have := congrArg (fun q : Polynomial L => q.coeff p) h0
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true, Polynomial.coeff_zero,
        Polynomial.coeff_one, if_neg hp.ne_zero, sub_zero] at this
      exact one_ne_zero this
    let S : Finset L := insert r (Finset.univ.image fun j : Fin p => ζ' ^ j.1)
    have hS_roots : ∀ u ∈ S, f.IsRoot u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hmem
      · simpa [f, Polynomial.IsRoot] using sub_eq_zero.mpr hr_pow
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
        simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        rw [← pow_mul, mul_comm, pow_mul, hζ'_pow, one_pow, sub_self]
    have hS_card : S.card = p + 1 := by
      have hnot_mem : r ∉ Finset.univ.image (fun j : Fin p => ζ' ^ j.1) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨j, hj⟩; exact hnot j hj.symm
      rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        let u : Lˣ := Units.mk0 ζ' hζ'_ne0
        have hu_eq : u ^ i.1 = u ^ j.1 := Units.ext (by simpa [u] using hij)
        have hmod := pow_eq_pow_iff_modEq.mp hu_eq
        have hord_u : orderOf u = p := by
          rw [← hord_ζ']
          exact orderOf_units.symm
        rw [hord_u] at hmod
        exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod i.2 j.2)
    have hdeg_f : f.natDegree ≤ p := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hle := Polynomial.card_le_degree_of_subset_roots (p := f) (Z := S) fun u hu =>
      (Polynomial.mem_roots hf_ne).mpr (hS_roots u hu)
    omega
  obtain ⟨j, hj⟩ := hr_mem
  have hα_fix : σ α = α := by
    have : α = algebraMap F L x * ζ' ^ j.1 := by
      dsimp [r] at hj; rw [mul_comm]; exact (div_eq_iff hx_ne).mp hj
    rw [this, map_mul, AlgEquiv.commutes, map_pow, hζ'_fix]
  rw [hα_fix] at hσ_α
  have h0 : (ζ' - 1) * α = 0 := by linear_combination -hσ_α
  exact (mul_eq_zero.mp h0).elim (fun h => hζ'_ne (sub_eq_zero.mp h)) hc

end Helpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_stable_field_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 F L _ _ _ _ _ hinf hstab hp
  let p : ℕ := finrank F L
  have hp' : Nat.Prime p := hp
  by_cases hchar : ringChar F = p
  · obtain ⟨a, ha⟩ := artinSchreier_witness F L p hp' hchar rfl
    exact h1 F p hp' hchar hinf hstab (artinSchreier_infinite_classes hstab p hp' hchar ha)
  · by_cases hp2 : p = 2
    · have hchar2 : ringChar F ≠ 2 := by simpa [hp2] using hchar
      have hneg1 : (-1 : F) ≠ 1 := by
        intro h
        have h20 : ((2 : ℕ) : F) = 0 := by push_cast; linear_combination -h
        have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h20
        rcases (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd) with h1' | h2'
        · exact CharP.ringChar_ne_one h1'
        · exact hchar2 h2'
      obtain ⟨a, ha_ne, ha_sq⟩ := kummer_witness F L 2 Nat.prime_two hp2 hneg1 (by norm_num)
      obtain ⟨x, hx⟩ := h2 F hchar2 hinf hstab a ha_ne
      exact ha_sq x hx
    · have hp3 : 3 ≤ p := by have := hp'.two_le; omega
      by_cases hroot : ∃ ζ : F, ζ ≠ 1 ∧ ζ ^ p = 1
      · obtain ⟨ζ, hζ_ne, hζ_pow⟩ := hroot
        obtain ⟨a, ha_ne, ha_pow⟩ := kummer_witness F L p hp' rfl hζ_ne hζ_pow
        obtain ⟨x, hx⟩ := h3 F p hp' hp3 hchar hinf hstab ⟨ζ, hζ_ne, hζ_pow⟩ a ha_ne
        exact ha_pow x hx
      · push Not at hroot
        exact h4 F L hinf hstab hp' hp3 hchar fun ζ hζ => by_contra fun hne => hroot ζ hne hζ

end OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1
