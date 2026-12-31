import OMAStatements.S_mo_154939_c2
import Mathlib

namespace R3Cyc

open Equiv Equiv.Perm Finset

section General
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- one cycle through all points: no proper nonempty closed set -/
def Full {Y : Type*} (τ : Perm Y) : Prop :=
  ∀ I : Set Y, I.Nonempty → (∀ x ∈ I, τ x ∈ I) → I = Set.univ

noncomputable instance fullDecidable {Y : Type*} (τ : Perm Y) : Decidable (Full τ) := Classical.dec _

omit [Fintype Y] [DecidableEq Y] in
lemma full_iff [Finite Y] (τ : Perm Y) : Full τ ↔ ∀ x y, SameCycle τ x y := by
  constructor
  · intro h x y
    have := h {z | SameCycle τ x z} ⟨x, SameCycle.refl _ _⟩
      (fun z hz => sameCycle_apply_right.2 hz)
    exact (Set.eq_univ_iff_forall.1 this) y
  · rintro h I ⟨x, hx⟩ hI
    refine Set.eq_univ_iff_forall.2 fun y => ?_
    obtain ⟨n, rfl⟩ := (h x y).exists_nat_pow_eq
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hI _ ih

omit [Fintype Y] [DecidableEq Y] in
lemma full_inv [Finite Y] (τ : Perm Y) : Full τ⁻¹ ↔ Full τ := by
  simp [full_iff]

omit [Fintype Y] [DecidableEq Y] in
lemma full_conj [Finite Y] (g τ : Perm Y) : Full (g * τ * g⁻¹) ↔ Full τ := by
  rw [full_iff, full_iff]
  constructor
  · intro h x y
    have := h (g x) (g y)
    rw [sameCycle_conj] at this
    simpa using this
  · intro h x y
    rw [sameCycle_conj]
    exact h _ _

omit [Fintype Y] [DecidableEq Y] in
lemma full_permCongr {Z : Type*} (e : Y ≃ Z) (τ : Perm Y) : Full (e.permCongr τ) ↔ Full τ := by
  constructor
  · intro h I hI hc
    have := h (e '' I) (hI.image e) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨τ x, hc x hx, by simp⟩)
    ext y
    have h2 := (Set.eq_univ_iff_forall.1 this) (e y)
    simpa using h2
  · intro h I hI hc
    have := h (e ⁻¹' I) (by
      obtain ⟨x, hx⟩ := hI
      exact ⟨e.symm x, by simpa using hx⟩) (by
      intro x hx
      have := hc _ hx
      simpa using this)
    ext y
    have h2 := (Set.eq_univ_iff_forall.1 this) (e.symm y)
    simpa using h2

lemma full_iff_cycleType (h2 : 2 ≤ Fintype.card Y) (τ : Perm Y) :
    Full τ ↔ τ.cycleType = {Fintype.card Y} := by
  rw [full_iff]
  constructor
  · intro h
    have hs : τ.support = univ := by
      ext x
      simp only [mem_support, mem_univ, iff_true]
      intro hx
      have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 h2
      obtain ⟨y, hy⟩ := exists_ne x
      obtain ⟨n, hn⟩ := (h x y).exists_nat_pow_eq
      rw [pow_apply_eq_self_of_apply_eq_self hx] at hn
      exact hy hn.symm
    have hc : τ.IsCycle := by
      have : Nonempty Y := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨x⟩ := this
      exact ⟨x, by rw [← mem_support, hs]; exact mem_univ x, fun y _ => h x y⟩
    rw [hc.cycleType, hs, Finset.card_univ]
  · intro h x y
    have hc : τ.IsCycle := by
      rw [← card_cycleType_eq_one, h]; simp
    have hs : τ.support = univ := by
      rw [← Finset.card_eq_iff_eq_univ, ← sum_cycleType, h]; simp
    have hx : τ x ≠ x := by rw [← mem_support, hs]; exact mem_univ x
    have hy : τ y ≠ y := by rw [← mem_support, hs]; exact mem_univ y
    exact hc.sameCycle hx hy

lemma card_full [Nonempty Y] :
    (univ.filter (fun τ : Perm Y => Full τ)).card = (Fintype.card Y - 1).factorial := by
  have h0 : 0 < Fintype.card Y := Fintype.card_pos
  by_cases h2 : 2 ≤ Fintype.card Y
  · have : (univ.filter (fun τ : Perm Y => Full τ)) =
        univ.filter (fun τ : Perm Y => τ.cycleType = {Fintype.card Y}) := by
      ext τ; simp [full_iff_cycleType h2]
    rw [this]
    have := card_of_cycleType_singleton (α := Y) h2 le_rfl
    simpa using this
  · have h1 : Fintype.card Y = 1 := by omega
    have : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.1 h1.le
    rw [h1, Finset.filter_true_of_mem]
    · rw [Finset.card_univ, Fintype.card_perm, h1]; rfl
    · intro τ _
      rw [full_iff]
      intro x y
      rw [Subsingleton.elim x y]

lemma sign_full [Nonempty Y] {τ : Perm Y} (h : Full τ) :
    ((sign τ : ℤˣ) : ℤ) = -(-1) ^ Fintype.card Y := by
  have h0 : 0 < Fintype.card Y := Fintype.card_pos
  by_cases h2 : 2 ≤ Fintype.card Y
  · have h3 := (full_iff_cycleType h2 τ).1 h
    rw [sign_of_cycleType, h3]
    simp [pow_succ]
  · have h1 : Fintype.card Y = 1 := by omega
    have : Subsingleton Y := Fintype.card_le_one_iff_subsingleton.1 h1.le
    rw [Subsingleton.elim τ 1, h1]; simp

/-- signature of the restriction, zero when the set is not preserved -/
def s (τ : Perm Y) (S : Finset Y) : ℤ :=
  if h : ∀ x, τ x ∈ S ↔ x ∈ S then ((sign (τ.subtypePerm h) : ℤˣ) : ℤ) else 0

lemma s_union (τ : Perm Y) (S O : Finset Y) (hd : Disjoint S O)
    (hO : ∀ x, τ x ∈ O ↔ x ∈ O) : s τ (S ∪ O) = s τ S * s τ O := by
  have hd' : ∀ x, x ∈ S → x ∉ O := fun x hx => Finset.disjoint_left.1 hd hx
  by_cases hS : ∀ x, τ x ∈ S ↔ x ∈ S
  · have hU : ∀ x, τ x ∈ S ∪ O ↔ x ∈ S ∪ O := by
      intro x; rw [mem_union, mem_union, hS, hO]
    rw [s, s, s, dif_pos hU, dif_pos hS, dif_pos hO]
    rw [← sign_ofSubtype (τ.subtypePerm hU), ← sign_ofSubtype (τ.subtypePerm hS),
      ← sign_ofSubtype (τ.subtypePerm hO), ← Units.val_mul, ← map_mul]
    congr 2
    ext x
    rw [Perm.mul_apply]
    by_cases h1 : x ∈ O
    · have h2 : τ x ∉ S := fun h => hd' _ h ((hO x).2 h1)
      rw [ofSubtype_subtypePerm_of_mem hU (by simp [h1]), ofSubtype_subtypePerm_of_mem hO h1,
        ofSubtype_subtypePerm_of_not_mem hS h2]
    · rw [ofSubtype_subtypePerm_of_not_mem hO h1]
      by_cases h2 : x ∈ S
      · rw [ofSubtype_subtypePerm_of_mem hU (by simp [h2]), ofSubtype_subtypePerm_of_mem hS h2]
      · rw [ofSubtype_subtypePerm_of_not_mem hU (by simp [h1, h2]),
          ofSubtype_subtypePerm_of_not_mem hS h2]
  · have hU : ¬ ∀ x, τ x ∈ S ∪ O ↔ x ∈ S ∪ O := by
      intro hU
      apply hS
      intro x
      have := hU x
      rw [mem_union, mem_union, hO] at this
      by_cases h1 : x ∈ O
      · have h2 : τ x ∉ S := fun h => hd' _ h ((hO x).2 h1)
        have h3 : x ∉ S := fun h => hd' _ h h1
        simp [h2, h3]
      · simpa [h1] using this
    rw [s, s, dif_neg hU, dif_neg hS, zero_mul]

lemma toggle (τ : Perm Y) (x0 : Y) :
    ∑ S : Finset Y, (if x0 ∈ S then (-1 : ℤ) ^ S.card * s τ S else 0) =
      if Full τ then -1 else 0 := by
  have : Nonempty Y := ⟨x0⟩
  split_ifs with hf
  · rw [Finset.sum_eq_single univ]
    · have hU : ∀ x, τ x ∈ (univ : Finset Y) ↔ x ∈ (univ : Finset Y) := by simp
      rw [if_pos (mem_univ _), s, dif_pos hU, ← sign_ofSubtype (τ.subtypePerm hU),
        ofSubtype_subtypePerm hU (fun x _ => mem_univ x), sign_full hf,
        Finset.card_univ, mul_neg, ← mul_pow]
      simp
    · intro S _ hS
      split_ifs with h0
      · rw [s, dif_neg, mul_zero]
        intro h
        apply hS
        have := hf (S : Set Y) ⟨x0, h0⟩ (fun x hx => (h x).2 hx)
        exact_mod_cast this
      · rfl
    · simp
  · rw [full_iff] at hf
    have hy : ∃ y, ¬ SameCycle τ y x0 := by
      by_contra hcon
      push Not at hcon
      exact hf fun x y => (hcon x).trans (hcon y).symm
    obtain ⟨y, hy⟩ := hy
    set O : Finset Y := univ.filter (fun z => SameCycle τ y z) with hOdef
    have hO : ∀ x, τ x ∈ O ↔ x ∈ O := by
      intro x; simp [hOdef]
    have hyO : y ∈ O := by simp [hOdef, SameCycle.refl]
    have hxO : x0 ∉ O := by simpa [hOdef] using hy
    have hsO : (-1 : ℤ) ^ O.card * s τ O = -1 := by
      have : Nonempty {x // x ∈ O} := ⟨⟨y, hyO⟩⟩
      rw [s, dif_pos hO, sign_full, Fintype.card_coe, mul_neg, ← mul_pow]
      · simp
      · rintro I ⟨⟨x, hx⟩, hxI⟩ hI
        have key : ∀ n : ℕ, ∀ h : (τ ^ n) x ∈ O, (⟨(τ ^ n) x, h⟩ : {x // x ∈ O}) ∈ I := by
          intro n
          induction n with
          | zero => intro h; exact hxI
          | succ n ih =>
            intro h
            have h' : (τ ^ n) x ∈ O := by
              rw [pow_succ', Perm.mul_apply] at h
              exact (hO _).1 h
            have := hI _ (ih h')
            convert this using 2
            rw [pow_succ', Perm.mul_apply]; rfl
        refine Set.eq_univ_iff_forall.2 ?_
        rintro ⟨z, hz⟩
        have : SameCycle τ x z := by
          have h1 : SameCycle τ y x := by simpa [hOdef] using hx
          have h2 : SameCycle τ y z := by simpa [hOdef] using hz
          exact h1.symm.trans h2
        obtain ⟨n, rfl⟩ := this.exists_nat_pow_eq
        exact key n hz
    have hdis : ∀ S : Finset Y, Disjoint S O →
        (-1 : ℤ) ^ (S ∪ O).card * s τ (S ∪ O) = - ((-1 : ℤ) ^ S.card * s τ S) := by
      intro S hS
      rw [s_union τ S O hS hO, card_union_of_disjoint hS, pow_add]
      linear_combination ((-1 : ℤ) ^ S.card * s τ S) * hsO
    have hinv : ∀ S : Finset Y, (∀ x, τ x ∈ S ↔ x ∈ S) → Disjoint S O ∨ O ⊆ S := by
      intro S hS
      by_cases h : y ∈ S
      · right
        intro z hz
        have : SameCycle τ y z := by simpa [hOdef] using hz
        obtain ⟨n, rfl⟩ := this.exists_nat_pow_eq
        clear hz this
        induction n with
        | zero => exact h
        | succ n ih => rw [pow_succ', Perm.mul_apply]; exact (hS _).2 ih
      · left
        rw [Finset.disjoint_right]
        intro z hz hzS
        have : SameCycle τ z y := by simpa [hOdef] using (show SameCycle τ y z by simpa [hOdef] using hz).symm
        obtain ⟨n, hn⟩ := this.exists_nat_pow_eq
        apply h
        rw [← hn]
        clear hn
        induction n with
        | zero => exact hzS
        | succ n ih => rw [pow_succ', Perm.mul_apply]; exact (hS _).2 ih
    have hpair : ∀ S : Finset Y, (-1 : ℤ) ^ S.card * s τ S +
        (-1 : ℤ) ^ (symmDiff S O).card * s τ (symmDiff S O) = 0 := by
      intro S
      by_cases hS : ∀ x, τ x ∈ S ↔ x ∈ S
      · rcases hinv S hS with h | h
        · have : symmDiff S O = S ∪ O := h.symmDiff_eq_sup
          rw [this, hdis S h]; ring
        · have h1 : symmDiff S O = S \ O := by
            ext x; simp only [mem_symmDiff, mem_sdiff]
            constructor
            · rintro (h' | h')
              · exact h'
              · exact absurd (h h'.1) h'.2
            · exact Or.inl
          have h2 := hdis (S \ O) Finset.sdiff_disjoint
          rw [Finset.sdiff_union_of_subset h] at h2
          rw [h1, h2]; ring
      · have hS' : ¬ ∀ x, τ x ∈ symmDiff S O ↔ x ∈ symmDiff S O := by
          intro h
          apply hS
          intro x
          have := h x
          rw [mem_symmDiff, mem_symmDiff, hO] at this
          tauto
        rw [s, s, dif_neg hS, dif_neg hS']; ring
    refine Finset.sum_involution (fun S _ => symmDiff S O) ?_ ?_ ?_ ?_
    · intro S _
      have : x0 ∈ symmDiff S O ↔ x0 ∈ S := by rw [mem_symmDiff]; tauto
      simp only [this]
      split_ifs
      · exact hpair S
      · simp
    · intro S _ _ h
      have h1 : y ∈ symmDiff S O ↔ y ∈ S := by rw [h]
      rw [mem_symmDiff] at h1
      tauto
    · intro S _; exact mem_univ _
    · intro S _
      exact symmDiff_symmDiff_cancel_right O S

lemma sum_s (S : Finset Y) (G : Perm Y → ℤ) :
    ∑ τ : Perm Y, s τ S * G τ =
      ∑ a : Perm {x // x ∈ S}, ∑ b : Perm {x // ¬ x ∈ S},
        ((sign a : ℤˣ) : ℤ) * G (Equiv.Perm.subtypeCongr a b) := by
  rw [← Fintype.sum_prod_type']
  symm
  have hmem : ∀ (a : Perm {x // x ∈ S}) (b : Perm {x // ¬ x ∈ S}) x,
      (Equiv.Perm.subtypeCongr a b) x ∈ S ↔ x ∈ S := by
    intro a b x
    by_cases hx : x ∈ S
    · rw [Perm.subtypeCongr.left_apply _ _ hx]; simp [hx]
    · rw [Perm.subtypeCongr.right_apply _ _ hx]; simp only [hx, iff_false]; exact (b _).2
  apply Fintype.sum_of_injective
    (fun p : Perm {x // x ∈ S} × Perm {x // ¬ x ∈ S} => Equiv.Perm.subtypeCongr p.1 p.2)
  · exact Perm.subtypeCongrHom_injective (fun x => x ∈ S)
  · intro τ hτ
    rw [s, dif_neg, zero_mul]
    intro h
    apply hτ
    refine ⟨(τ.subtypePerm h, τ.subtypePerm (fun x => not_congr (h x))), ?_⟩
    ext x
    by_cases hx : x ∈ S
    · simp only [Perm.subtypeCongr.left_apply _ _ hx]; rfl
    · simp only [Perm.subtypeCongr.right_apply _ _ hx]; rfl
  · rintro ⟨a, b⟩
    simp only
    congr 1
    rw [s, dif_pos (hmem a b)]
    congr 2
    ext x
    exact (Perm.subtypeCongr.left_apply a b x.2).symm


/-- one cycle on a subset -/
def FullOn {Y : Type*} (β : Perm Y) (S : Set Y) : Prop :=
  ∀ I : Set Y, I ⊆ S → I.Nonempty → (∀ x ∈ I, β x ∈ I) → I = S

omit [Fintype Y] in
lemma join_half {β : Perm Y} {S : Set Y} (hβ : ∀ x, β x ∈ S ↔ x ∈ S) {p q : Y} (hp : p ∈ S)
    (hq : q ∉ S) (h : Full (β * swap p q)) : FullOn β S := by
  have hne : ∀ x, x ≠ p → x ≠ q → (β * swap p q) x = β x := by
    intro x h1 h2; rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hap : (β * swap p q) p = β q := by simp
  have haq : (β * swap p q) q = β p := by simp
  intro I hIS hI hc
  by_cases hpI : p ∈ I
  · have h1 := h (I ∪ Sᶜ) (hI.mono Set.subset_union_left) (by
      intro x hx
      by_cases h1 : x = p
      · subst h1; rw [hap]; right; exact fun h => hq ((hβ q).1 h)
      by_cases h2 : x = q
      · subst h2; rw [haq]; left; exact hc _ hpI
      rw [hne x h1 h2]
      rcases hx with hx | hx
      · left; exact hc _ hx
      · right; exact fun h => hx ((hβ x).1 h))
    refine Set.Subset.antisymm hIS fun x hx => ?_
    rcases (Set.eq_univ_iff_forall.1 h1) x with h2 | h2
    · exact h2
    · exact absurd hx h2
  · have h1 := h I hI (by
      intro x hx
      rw [hne x (fun h => hpI (h ▸ hx)) (fun h => hq (h ▸ hIS hx))]
      exact hc _ hx)
    exact absurd (h1 ▸ Set.mem_univ p) hpI

omit [Fintype Y] in
lemma join {β : Perm Y} {S : Set Y} (hβ : ∀ x, β x ∈ S ↔ x ∈ S) {p q : Y} (hp : p ∈ S)
    (hq : q ∉ S) : Full (β * swap p q) ↔ FullOn β S ∧ FullOn β Sᶜ := by
  constructor
  · intro h
    refine ⟨join_half hβ hp hq h, join_half (fun x => not_congr (hβ x)) hq (fun h' => h' hp) ?_⟩
    rwa [swap_comm]
  · rintro ⟨h1, h2⟩ I hI hc
    have hne : ∀ x, x ≠ p → x ≠ q → (β * swap p q) x = β x := by
      intro x h1 h2; rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
    have hap : (β * swap p q) p = β q := by simp
    have haq : (β * swap p q) q = β p := by simp
    have pq : ∀ x, x ∈ S → x ≠ q := fun x hx h => hq (h ▸ hx)
    have pp : ∀ x, x ∉ S → x ≠ p := fun x hx h => hx (h ▸ hp)
    have A : (I ∩ S).Nonempty → p ∈ I := by
      intro hn
      by_contra hpI
      have := h1 (I ∩ S) Set.inter_subset_right hn (by
        rintro x ⟨hx, hxS⟩
        have h3 := hc x hx
        rw [hne x (fun h => hpI (h ▸ hx)) (pq x hxS)] at h3
        exact ⟨h3, (hβ x).2 hxS⟩)
      exact hpI (this.symm ▸ hp : p ∈ I ∩ S).1
    have B : (I ∩ Sᶜ).Nonempty → q ∈ I := by
      intro hn
      by_contra hqI
      have := h2 (I ∩ Sᶜ) Set.inter_subset_right hn (by
        rintro x ⟨hx, hxS⟩
        have h3 := hc x hx
        rw [hne x (pp x hxS) (fun h => hqI (h ▸ hx))] at h3
        exact ⟨h3, fun h => hxS ((hβ x).1 h)⟩)
      exact hqI (this.symm ▸ hq : q ∈ I ∩ Sᶜ).1
    have A' : p ∈ I → q ∈ I := by
      intro h
      have h3 := hc p h
      rw [hap] at h3
      exact B ⟨β q, h3, fun h => hq ((hβ q).1 h)⟩
    have B' : q ∈ I → p ∈ I := by
      intro h
      have h3 := hc q h
      rw [haq] at h3
      exact A ⟨β p, h3, (hβ p).2 hp⟩
    have hpqI : p ∈ I ∧ q ∈ I := by
      obtain ⟨x, hx⟩ := hI
      by_cases hxS : x ∈ S
      · have := A ⟨x, hx, hxS⟩; exact ⟨this, A' this⟩
      · have := B ⟨x, hx, hxS⟩; exact ⟨B' this, this⟩
    have hcβ : ∀ x ∈ I, β x ∈ I := by
      intro x hx
      by_cases h3 : x = p
      · subst h3; rw [← haq]; exact hc _ hpqI.2
      by_cases h4 : x = q
      · subst h4; rw [← hap]; exact hc _ hpqI.1
      rw [← hne x h3 h4]; exact hc _ hx
    have e1 := h1 (I ∩ S) Set.inter_subset_right ⟨p, hpqI.1, hp⟩
      (fun x hx => ⟨hcβ x hx.1, (hβ x).2 hx.2⟩)
    have e2 := h2 (I ∩ Sᶜ) Set.inter_subset_right ⟨q, hpqI.2, hq⟩
      (fun x hx => ⟨hcβ x hx.1, fun h => hx.2 ((hβ x).1 h)⟩)
    refine Set.eq_univ_iff_forall.2 fun x => ?_
    by_cases hxS : x ∈ S
    · exact (e1.symm ▸ hxS : x ∈ I ∩ S).1
    · exact (e2.symm ▸ hxS : x ∈ I ∩ Sᶜ).1

omit [Fintype Y] [DecidableEq Y] in
lemma fullOn_iff {β : Perm Y} {P : Y → Prop} (a : Perm {x // P x})
    (h : ∀ x : {x // P x}, β x = a x) : FullOn β {x | P x} ↔ Full a := by
  constructor
  · intro hf I hI hc
    have := hf (Subtype.val '' I) (by rintro _ ⟨x, _, rfl⟩; exact x.2) (hI.image _) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨a x, hc x hx, (h x).symm⟩)
    refine Set.eq_univ_iff_forall.2 fun x => ?_
    have h2 : (x : Y) ∈ Subtype.val '' I := by rw [this]; exact x.2
    obtain ⟨y, hy, hxy⟩ := h2
    rwa [← Subtype.ext hxy]
  · intro hf I hIS hI hc
    have := hf (Subtype.val ⁻¹' I) (by
      obtain ⟨x, hx⟩ := hI
      exact ⟨⟨x, hIS hx⟩, hx⟩) (by
      intro x hx
      have := hc _ hx
      rw [h] at this; exact this)
    refine Set.Subset.antisymm hIS fun x hx => ?_
    exact (Set.eq_univ_iff_forall.1 this) ⟨x, hx⟩

/-- signed count of the permutations preserving a set whose product with `σ` is one cycle -/
noncomputable def W (σ : Perm Y) (S : Finset Y) : ℤ :=
  ∑ a : Perm {x // x ∈ S}, ∑ b : Perm {x // ¬ x ∈ S},
    ((sign a : ℤˣ) : ℤ) * (if Full (Equiv.Perm.subtypeCongr a b * σ) then 1 else 0)

omit [Fintype Y] in
lemma coe_swap {P : Y → Prop} (u v x : {x // P x}) :
    ((swap u v x : {x // P x}) : Y) = swap (u : Y) (v : Y) (x : Y) := by
  rw [swap_apply_def, swap_apply_def]
  simp only [Subtype.ext_iff]
  split_ifs <;> rfl

lemma W_two {σ : Perm Y} (hinv : ∀ x, σ (σ x) = x) {S : Finset Y} {p q : Y} (hpq : p ≠ q)
    (hp : p ∈ S) (hq : q ∈ S) (hp' : σ p ∉ S) (hq' : σ q ∉ S) : W σ S = 0 := by
  classical
  have key : W σ S = - W σ S := by
    conv_lhs => rw [W]
    rw [← _root_.Equiv.sum_comp (Equiv.mulRight (swap (⟨p, hp⟩ : {x // x ∈ S}) ⟨q, hq⟩)), W,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← _root_.Equiv.sum_comp (Equiv.mulLeft (swap (⟨σ p, hp'⟩ : {x // ¬ x ∈ S}) ⟨σ q, hq'⟩)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : Equiv.Perm.subtypeCongr (a * swap (⟨p, hp⟩ : {x // x ∈ S}) ⟨q, hq⟩)
        (swap (⟨σ p, hp'⟩ : {x // ¬ x ∈ S}) ⟨σ q, hq'⟩ * b) * σ =
        swap (σ p) (σ q) * (Equiv.Perm.subtypeCongr a b * σ) * (swap (σ p) (σ q))⁻¹ := by
      have h2 : σ * swap (σ p) (σ q) = swap p q * σ := by
        rw [Equiv.mul_swap_eq_swap_mul, hinv, hinv]
      have h3 : Equiv.Perm.subtypeCongr (a * swap (⟨p, hp⟩ : {x // x ∈ S}) ⟨q, hq⟩)
        (swap (⟨σ p, hp'⟩ : {x // ¬ x ∈ S}) ⟨σ q, hq'⟩ * b) =
          swap (σ p) (σ q) * Equiv.Perm.subtypeCongr a b * swap p q := by
        ext x
        rw [Perm.mul_apply, Perm.mul_apply]
        by_cases hx : x ∈ S
        · have hx' : swap p q x ∈ S := by
            rw [swap_apply_def]; split_ifs <;> assumption
          rw [Perm.subtypeCongr.left_apply _ _ hx, Perm.subtypeCongr.left_apply _ _ hx',
            Perm.mul_apply]
          have e : swap (⟨p, hp⟩ : {x // x ∈ S}) ⟨q, hq⟩ ⟨x, hx⟩ = ⟨swap p q x, hx'⟩ :=
            Subtype.ext (coe_swap _ _ _)
          rw [e]
          exact (swap_apply_of_ne_of_ne (fun h => hp' (h.subst (motive := fun z => z ∈ S) (a _).2))
            (fun h => hq' (h.subst (motive := fun z => z ∈ S) (a _).2))).symm
        · rw [show swap p q x = x from swap_apply_of_ne_of_ne
              (by rintro rfl; exact hx hp) (by rintro rfl; exact hx hq),
            Perm.subtypeCongr.right_apply _ _ hx, Perm.subtypeCongr.right_apply _ _ hx,
            Perm.mul_apply, coe_swap]
      rw [h3, swap_inv, mul_assoc, mul_assoc, mul_assoc, mul_assoc, h2]
    simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, h1, full_conj]
    rw [Equiv.Perm.sign_mul, sign_swap (by simpa using hpq)]
    split_ifs <;> simp
  omega

lemma s_univ (τ : Perm Y) : s τ univ = ((sign τ : ℤˣ) : ℤ) := by
  have hU : ∀ x, τ x ∈ (univ : Finset Y) ↔ x ∈ (univ : Finset Y) := by simp
  rw [s, dif_pos hU, ← sign_ofSubtype (τ.subtypePerm hU),
    ofSubtype_subtypePerm hU (fun x _ => mem_univ x)]

lemma sum_sign_full {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    [DecidablePred (fun a : Perm Z => Full a)] :
    ∑ a : Perm Z, ((sign a : ℤˣ) : ℤ) * (if Full a then 1 else 0) =
      -(-1) ^ Fintype.card Z * ((Fintype.card Z - 1).factorial : ℤ) := by
  classical
  have h : ∀ a : Perm Z, ((sign a : ℤˣ) : ℤ) * (if Full a then 1 else 0) =
      -(-1) ^ Fintype.card Z * (if Full a then 1 else 0) := by
    intro a
    split_ifs with h
    · rw [sign_full h]
    · simp
  rw [Finset.sum_congr rfl (fun a _ => h a), ← Finset.mul_sum, Finset.sum_boole, ← card_full]
  congr!

lemma W_one {σ : Perm Y} {S : Finset Y} {p : Y} (hp : p ∈ S) (hp' : σ p ∉ S)
    (hρ : ∀ x, (σ * swap p (σ p)) x ∈ S ↔ x ∈ S) :
    W σ S = ((sign ((σ * swap p (σ p)).subtypePerm hρ) : ℤˣ) : ℤ) *
      (-(-1) ^ S.card * ((S.card - 1).factorial : ℤ)) *
        ((Fintype.card Y - S.card - 1).factorial : ℤ) := by
  classical
  set ρ := σ * swap p (σ p) with hρd
  have hρ' : ∀ x, ¬ (ρ x ∈ S) ↔ ¬ x ∈ S := fun x => not_congr (hρ x)
  have hσ : σ = ρ * swap p (σ p) := by rw [hρd, mul_assoc, swap_mul_self, mul_one]
  have : Nonempty {x // x ∈ S} := ⟨⟨p, hp⟩⟩
  have : Nonempty {x // ¬ x ∈ S} := ⟨⟨σ p, hp'⟩⟩
  have h1 : ∀ (a : Perm {x // x ∈ S}) (b : Perm {x // ¬ x ∈ S}),
      Equiv.Perm.subtypeCongr a b * σ =
        Equiv.Perm.subtypeCongr (a * ρ.subtypePerm hρ) (b * ρ.subtypePerm hρ') * swap p (σ p) := by
    intro a b
    conv_lhs => rw [hσ]
    rw [← mul_assoc]
    congr 1
    ext x
    rw [Perm.mul_apply]
    by_cases hx : x ∈ S
    · rw [Perm.subtypeCongr.left_apply _ _ hx, Perm.subtypeCongr.left_apply _ _ ((hρ x).2 hx)]; rfl
    · rw [Perm.subtypeCongr.right_apply _ _ hx, Perm.subtypeCongr.right_apply _ _ ((hρ' x).2 hx)]
      rfl
  have h2 : ∀ (a : Perm {x // x ∈ S}) (b : Perm {x // ¬ x ∈ S}),
      Full (Equiv.Perm.subtypeCongr a b * swap p (σ p)) ↔ Full a ∧ Full b := by
    intro a b
    have hm : ∀ x, (Equiv.Perm.subtypeCongr a b) x ∈ {x | x ∈ S} ↔ x ∈ {x | x ∈ S} := by
      intro x
      simp only [Set.mem_ofPred_eq]
      by_cases hx : x ∈ S
      · rw [Perm.subtypeCongr.left_apply _ _ hx]; simp [hx]
      · rw [Perm.subtypeCongr.right_apply _ _ hx]; simp only [hx, iff_false]; exact (b _).2
    rw [join hm (by exact hp) (by exact hp'),
      fullOn_iff a (fun x => Perm.subtypeCongr.left_apply _ _ x.2)]
    have : {x | x ∈ S}ᶜ = {x | ¬ x ∈ S} := rfl
    rw [this, fullOn_iff b (fun x => Perm.subtypeCongr.right_apply _ _ x.2)]
  have h3 : W σ S = ∑ a : Perm {x // x ∈ S}, ∑ b : Perm {x // ¬ x ∈ S},
      ((sign (ρ.subtypePerm hρ) : ℤˣ) : ℤ) *
        ((((sign a : ℤˣ) : ℤ) * (if Full a then 1 else 0)) * (if Full b then 1 else 0)) := by
    rw [W]
    symm
    rw [← _root_.Equiv.sum_comp (Equiv.mulRight (ρ.subtypePerm hρ))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← _root_.Equiv.sum_comp (Equiv.mulRight (ρ.subtypePerm hρ'))]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [h1, h2, Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul]
    have h5 : ((sign (ρ.subtypePerm hρ) : ℤˣ) : ℤ) * ((sign (ρ.subtypePerm hρ) : ℤˣ) : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    by_cases c1 : Full (a * ρ.subtypePerm hρ) <;> by_cases c2 : Full (b * ρ.subtypePerm hρ') <;>
      simp [c1, c2]
    linear_combination ((sign a : ℤˣ) : ℤ) * h5
  rw [h3]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_sign_full, Finset.sum_boole, card_full, Fintype.card_coe, Fintype.card_subtype_compl,
    Fintype.card_coe]
  ring

lemma W_eq (σ : Perm Y) (S : Finset Y) :
    W σ S = ∑ τ : Perm Y, s τ S * (if Full (τ * σ) then 1 else 0) := by
  rw [sum_s, W]

lemma W_univ [Nonempty Y] (σ : Perm Y) :
    W σ univ = ((sign σ : ℤˣ) : ℤ) *
      (-(-1) ^ Fintype.card Y * ((Fintype.card Y - 1).factorial : ℤ)) := by
  classical
  rw [W_eq, ← sum_sign_full, Finset.mul_sum]
  symm
  rw [← _root_.Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h5 : ((sign σ : ℤˣ) : ℤ) * ((sign σ : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]; rfl
  rw [s_univ, Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul]
  linear_combination (((sign τ : ℤˣ) : ℤ) * (if Full (τ * σ) then 1 else 0)) * h5

lemma W_inv {σ : Perm Y} {S : Finset Y} (h : ∀ x, σ x ∈ S ↔ x ∈ S) (h0 : S.Nonempty)
    (h1 : S ≠ univ) : W σ S = 0 := by
  classical
  rw [W_eq]
  refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases hτ : ∀ x, τ x ∈ S ↔ x ∈ S
  · rw [if_neg, mul_zero]
    intro hf
    apply h1
    have := hf (S : Set Y) h0 (fun x hx => (hτ _).2 ((h x).2 hx))
    exact_mod_cast this
  · rw [s, dif_neg hτ, zero_mul]

/-- the main counting identity, summed over all base points -/
lemma count_eq (σ : Perm Y) :
    (Fintype.card Y : ℤ) * ((univ.filter (fun τ : Perm Y => Full τ ∧ Full (τ * σ))).card : ℤ) =
      - ∑ S : Finset Y, (S.card : ℤ) * (-1) ^ S.card * W σ S := by
  have h1 : ∀ τ : Perm Y, (Fintype.card Y : ℤ) * (if Full τ then 1 else 0) =
      - ∑ S : Finset Y, (S.card : ℤ) * (-1) ^ S.card * s τ S := by
    intro τ
    have h2 : ∑ x0 : Y, ∑ S : Finset Y, (if x0 ∈ S then (-1 : ℤ) ^ S.card * s τ S else 0) =
        ∑ x0 : Y, if Full τ then -1 else 0 := Finset.sum_congr rfl fun x _ => toggle τ x
    rw [Finset.sum_comm] at h2
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at h2
    simp only [mul_assoc]
    rw [h2]
    split_ifs <;> simp
  rw [← Finset.sum_boole, Finset.mul_sum]
  have h3 : ∀ τ : Perm Y, (Fintype.card Y : ℤ) * (if Full τ ∧ Full (τ * σ) then 1 else 0) =
      - ∑ S : Finset Y, (S.card : ℤ) * (-1) ^ S.card *
        (s τ S * (if Full (τ * σ) then 1 else 0)) := by
    intro τ
    have := h1 τ
    by_cases c : Full (τ * σ)
    · simpa [c] using this
    · simp [c]
  rw [Finset.sum_congr rfl fun τ _ => h3 τ, Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [W_eq, Finset.mul_sum]

end General

section Concrete
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- exchange the two points over every element of `R` -/
def flp (R : Finset B) : Perm (B × Bool) :=
  Function.Involutive.toPerm (fun x => if x.1 ∈ R then (x.1, !x.2) else x) (by
    rintro ⟨b, e⟩
    by_cases h : b ∈ R <;> simp [h])

omit [Fintype B] in
lemma flip_apply (R : Finset B) (x : B × Bool) :
    flp R x = if x.1 ∈ R then (x.1, !x.2) else x := rfl

lemma sign_flip (R : Finset B) : ((sign (flp R) : ℤˣ) : ℤ) = (-1) ^ R.card := by
  induction R using Finset.induction_on with
  | empty =>
    have : flp (∅ : Finset B) = 1 := by ext x <;> simp [flip_apply]
    simp [this]
  | insert b R hb ih =>
    have : flp (insert b R) = swap (b, false) (b, true) * flp R := by
      apply Equiv.ext
      rintro ⟨c, e⟩
      rw [Perm.mul_apply, flip_apply, flip_apply]
      by_cases h1 : c = b
      · subst h1; cases e <;> simp [hb]
      · by_cases h2 : c ∈ R <;> simp [h1, h2, swap_apply_def]
    rw [this, Equiv.Perm.sign_mul, sign_swap (by simp), card_insert_of_notMem hb, Units.val_mul, ih,
      pow_succ]
    simp

/-- the sets with exactly one crossing pair -/
def mk (x : B × Bool) (R : Finset B) : Finset (B × Bool) := insert x (R ×ˢ univ)

omit [Fintype B] in
lemma mem_mk (x y : B × Bool) (R : Finset B) : y ∈ mk x R ↔ y = x ∨ y.1 ∈ R := by
  simp [mk]

omit [Fintype B] in
lemma card_mk {x : B × Bool} {R : Finset B} (h : x.1 ∉ R) : (mk x R).card = 2 * R.card + 1 := by
  rw [mk, card_insert_of_notMem (by simp [h]), card_product]
  simp [mul_comm]

lemma W_mk {x : B × Bool} {R : Finset B} (h : x.1 ∉ R) :
    W (flp univ) (mk x R) = (-1) ^ R.card * ((2 * R.card).factorial : ℤ) *
      ((2 * Fintype.card B - 2 * R.card - 2).factorial : ℤ) := by
  obtain ⟨b, e⟩ := x
  have hf : flp univ (b, e) = (b, !e) := by simp [flip_apply]
  have hval : ∀ y, y ∈ mk (b, e) R →
      (flp univ * swap (b, e) (flp univ (b, e)) : Perm (B × Bool)) y = flp R y := by
    rintro ⟨c, f⟩ hy
    rw [mem_mk] at hy
    rw [Perm.mul_apply, hf]
    rcases hy with hy | hy
    · rw [hy, swap_apply_left, flip_apply, flip_apply]; simp at h; simp [h]
    · have hcb : c ≠ b := by rintro rfl; exact h hy
      simp only at hy
      rw [swap_apply_of_ne_of_ne (by simp [hcb]) (by simp [hcb]), flip_apply, flip_apply]
      simp [hy]
  have hρ : ∀ y, (flp univ * swap (b, e) (flp univ (b, e)) : Perm (B × Bool)) y ∈ mk (b, e) R ↔
      y ∈ mk (b, e) R := by
    rintro ⟨c, f⟩
    simp only at h
    rw [Perm.mul_apply, hf]
    by_cases hcb : c = b
    · subst hcb
      cases e <;> cases f <;> simp [flip_apply, mem_mk, h]
    · rw [swap_apply_of_ne_of_ne (by simp [hcb]) (by simp [hcb])]
      simp [flip_apply, mem_mk, hcb]
  rw [W_one (p := (b, e)) (by simp [mem_mk]) (by rw [hf]; simp [mem_mk]; simpa using h) hρ,
    card_mk h, ← sign_ofSubtype]
  have h2 : ofSubtype ((flp univ * swap (b, e) (flp univ (b, e))).subtypePerm hρ) = flp R := by
    apply Equiv.ext
    intro y
    by_cases hy : y ∈ mk (b, e) R
    · rw [ofSubtype_subtypePerm_of_mem hρ hy, hval y hy]
    · rw [ofSubtype_subtypePerm_of_not_mem hρ hy, flip_apply, if_neg]
      rw [mem_mk] at hy; tauto
  rw [h2, sign_flip]
  have h3 : Fintype.card (B × Bool) - (2 * R.card + 1) - 1 =
      2 * Fintype.card B - 2 * R.card - 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]; omega
  rw [h3, pow_succ, pow_mul]
  simp

lemma W_other {S : Finset (B × Bool)} (h0 : S.Nonempty) (h1 : S ≠ univ)
    (h2 : ∀ x R, x.1 ∉ R → S ≠ mk x R) : W (flp univ) S = 0 := by
  have hf : ∀ b e, flp (univ : Finset B) (b, e) = (b, !e) := by simp [flip_apply]
  by_cases hi : ∀ x, x ∈ S → flp univ x ∈ S
  · refine W_inv (fun x => ⟨fun h => ?_, hi x⟩) h0 h1
    have := hi _ h
    obtain ⟨b, e⟩ := x
    simpa [hf] using this
  · push Not at hi
    obtain ⟨⟨b, e⟩, hp, hp'⟩ := hi
    by_cases hu : ∃ q ∈ S, q ≠ (b, e) ∧ flp univ q ∉ S
    · obtain ⟨q, hq, hne, hq'⟩ := hu
      exact W_two (by rintro ⟨c, f⟩; simp [hf]) hne.symm hp hq hp' hq'
    · push Not at hu
      rw [hf] at hp'
      exfalso
      refine h2 (b, e) (univ.filter fun c => (c, false) ∈ S ∧ (c, true) ∈ S) ?_ ?_
      · cases e <;> simp_all
      · ext ⟨c, f⟩
        rw [mem_mk]
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hc
          by_cases hcb : (c, f) = (b, e)
          · exact Or.inl hcb
          · right
            have := hu _ hc hcb
            rw [hf] at this
            cases f <;> simp_all
        · rintro (hc | hc)
          · rw [hc]; exact hp
          · cases f
            · exact hc.1
            · exact hc.2

omit [Fintype B] in
lemma mk_inj {x y : B × Bool} {R T : Finset B} (hx : x.1 ∉ R) (hy : y.1 ∉ T)
    (h : mk x R = mk y T) : x = y ∧ R = T := by
  obtain ⟨b, e⟩ := x
  obtain ⟨c, f⟩ := y
  have hm : ∀ z, z ∈ mk (b, e) R ↔ z ∈ mk (c, f) T := by intro z; rw [h]
  simp only [mem_mk] at hm
  simp only at hx hy
  have hbc : b = c := by
    by_contra hbc
    have h1 := hm (b, e)
    have h2 := hm (b, !e)
    simp [hbc, hx] at h1 h2
    exact h2 h1
  subst hbc
  have hef : e = f := by
    have h1 := hm (b, e)
    simpa [hx, hy] using h1
  subst hef
  refine ⟨rfl, ?_⟩
  ext d
  by_cases hd : d = b
  · subst hd; simp [hx, hy]
  · have := hm (d, e)
    simpa [hd] using this

lemma sum_sets [Nonempty B] (f : Finset (B × Bool) → ℤ) (h0 : f ∅ = 0)
    (h : ∀ S, S.Nonempty → S ≠ univ → (∀ x R, x.1 ∉ R → S ≠ mk x R) → f S = 0) :
    ∑ S, f S = f univ + ∑ x : B × Bool, ∑ R ∈ (univ.erase x.1).powerset, f (mk x R) := by
  classical
  have hmem : ∀ (x : B × Bool) R, R ∈ (univ.erase x.1).powerset ↔ x.1 ∉ R := by
    intro x R
    rw [mem_powerset]
    constructor
    · intro h1 h2; simpa using h1 h2
    · intro h1 y hy
      simp only [mem_erase, mem_univ, and_true]
      rintro rfl; exact h1 hy
  rw [← Finset.sum_erase_add _ _ (mem_univ (univ : Finset (B × Bool))), add_comm]
  congr 1
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_of_injOn (fun p : (_ : B × Bool) × Finset B => mk p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨x, R⟩ hp ⟨y, T⟩ hq he
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, hmem] at hp hq
    obtain ⟨h1, h2⟩ := mk_inj hp.2 hq.2 he
    subst h1; subst h2; rfl
  · rintro ⟨x, R⟩ hp
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, hmem] at hp
    simp only [mem_coe, mem_erase, mem_univ, and_true]
    intro he
    have : (x.1, !x.2) ∈ mk x R := by rw [he]; exact mem_univ _
    rw [mem_mk] at this
    rcases this with h1 | h1
    · have := congrArg Prod.snd h1; simp at this
    · exact hp.2 h1
  · intro S hS hn
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact h0
    · refine h S hne (by simpa using hS) ?_
      rintro x R hx rfl
      apply hn
      exact ⟨⟨x, R⟩, by simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, hmem]; exact ⟨mem_univ _, hx⟩, rfl⟩
  · intro _ _; rfl

lemma count_flip [Nonempty B] :
    ((univ.filter (fun τ : Perm (B × Bool) => Full τ ∧ Full (τ * flp univ))).card : ℤ) =
      (-1) ^ Fintype.card B * ((2 * Fintype.card B - 1).factorial : ℤ) +
      ∑ r ∈ range (Fintype.card B), ((Fintype.card B - 1).choose r : ℤ) *
        ((-1) ^ r * ((2 * r + 1).factorial : ℤ) *
          ((2 * Fintype.card B - 2 * r - 2).factorial : ℤ)) := by
  have hc : 0 < Fintype.card B := Fintype.card_pos
  have h1 := count_eq (flp (univ : Finset B))
  rw [sum_sets (fun S => (S.card : ℤ) * (-1) ^ S.card * W (flp univ) S) (by simp)
    (fun S h0 h1 h2 => by rw [W_other h0 h1 h2, mul_zero])] at h1
  have hX : Fintype.card (B × Bool) = 2 * Fintype.card B := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  have h2 : ∀ x : B × Bool, ∑ R ∈ (univ.erase x.1).powerset,
      ((mk x R).card : ℤ) * (-1) ^ (mk x R).card * W (flp univ) (mk x R) =
      - ∑ r ∈ range (Fintype.card B), ((Fintype.card B - 1).choose r : ℤ) *
        ((-1) ^ r * ((2 * r + 1).factorial : ℤ) *
          ((2 * Fintype.card B - 2 * r - 2).factorial : ℤ)) := by
    intro x
    have h3 : ∀ R ∈ (univ.erase x.1).powerset,
        ((mk x R).card : ℤ) * (-1) ^ (mk x R).card * W (flp univ) (mk x R) =
        (fun r : ℕ => - ((-1) ^ r * ((2 * r + 1).factorial : ℤ) *
          ((2 * Fintype.card B - 2 * r - 2).factorial : ℤ))) R.card := by
      intro R hR
      have hx : x.1 ∉ R := by
        intro h; simpa using (mem_powerset.1 hR) h
      rw [W_mk hx, card_mk hx]
      simp only [pow_succ, pow_mul, Nat.factorial_succ]
      push_cast
      simp
      ring
    rw [Finset.sum_congr rfl h3, Finset.sum_powerset_apply_card
        (fun r : ℕ => - ((-1) ^ r * ((2 * r + 1).factorial : ℤ) *
          ((2 * Fintype.card B - 2 * r - 2).factorial : ℤ))), card_erase_of_mem (mem_univ _),
      Finset.card_univ, Nat.sub_add_cancel hc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
  rw [Finset.sum_congr rfl fun x _ => h2 x, W_univ, sign_flip, Finset.sum_const, Finset.card_univ, hX, nsmul_eq_mul] at h1
  have h4 : ((2 * Fintype.card B : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (by omega)
  apply mul_left_cancel₀ h4
  rw [h1]
  simp only [pow_mul]
  simp
  ring

end Concrete

/-- partial sums of the alternating sum -/
lemma telescope (m R : ℕ) (hR : R ≤ m) :
    2 * ((m : ℤ) + 2) * ∑ r ∈ range R, (m.choose r : ℤ) *
        ((-1) ^ r * ((2 * r + 1).factorial : ℤ) * ((2 * (m - r)).factorial : ℤ)) =
      ((2 * m + 1).factorial : ℤ) - (2 * ((m : ℤ) - R) + 1) * ((m.choose R : ℤ) *
        ((-1) ^ R * ((2 * R + 1).factorial : ℤ) * ((2 * (m - R)).factorial : ℤ))) := by
  induction R with
  | zero => simp [Nat.factorial_succ]
  | succ R ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hR
    have e1 : R + 1 + d - R = d + 1 := by omega
    have e2 : R + 1 + d - (R + 1) = d := by omega
    have hch : ((R + 1 + d).choose (R + 1) : ℤ) * (R + 1) = (R + 1 + d).choose R * (d + 1) := by
      have := Nat.choose_succ_right_eq (R + 1 + d) R
      rw [e1] at this
      exact_mod_cast this
    rw [e1, e2]
    have f1 : ((2 * (d + 1)).factorial : ℤ) = (2 * d + 2) * (2 * d + 1) * (2 * d).factorial := by
      rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have f2 : ((2 * (R + 1) + 1).factorial : ℤ) =
        (2 * R + 3) * (2 * R + 2) * (2 * R + 1).factorial := by
      rw [show 2 * (R + 1) + 1 = 2 * R + 1 + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    rw [f1, f2, pow_succ]
    push_cast
    linear_combination (-(2 * (d : ℤ) + 1) * (2 * R + 3) * 2 * (-1) ^ R *
      ((2 * R + 1).factorial : ℤ) * ((2 * d).factorial : ℤ)) * hch

lemma count_final {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B] :
    ((Fintype.card B : ℤ) + 1) *
      ((univ.filter (fun τ : Perm (B × Bool) => Full τ ∧ Full (τ * flp univ))).card : ℤ) * 2 =
      (1 + (-1) ^ Fintype.card B) * ((2 * Fintype.card B - 1).factorial : ℤ) := by
  rw [count_flip]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := B)).ne'
  rw [hm, Finset.sum_range_succ]
  have h := telescope m m le_rfl
  have e : ∀ r, 2 * (m + 1) - 2 * r - 2 = 2 * (m - r) := by intro r; omega
  simp only [Nat.succ_eq_add_one, e, Nat.add_sub_cancel, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  simp only [sub_self, Nat.sub_self, Nat.choose_self] at h ⊢
  push_cast at h ⊢
  rw [pow_succ]
  simp only [mul_zero, Nat.factorial_zero, zero_add] at h ⊢
  push_cast at h ⊢
  linear_combination h

lemma flip_cycleType (k : ℕ) (e : Fin k × Bool ≃ Fin (2 * k)) :
    (e.permCongr (flp univ)).cycleType = Multiset.replicate k 2 := by
  have h2 : (e.permCongr (flp univ)) ^ 2 = 1 := by
    ext x
    rw [pow_two, Perm.mul_apply]
    simp only [permCongr_apply, symm_apply_apply]
    have : ∀ y : Fin k × Bool, flp univ (flp univ y) = y := by
      rintro ⟨b, f⟩; simp [flip_apply]
    rw [this]; simp
  have hs : (e.permCongr (flp univ)).support = univ := by
    ext x
    simp only [mem_support, mem_univ, iff_true, permCongr_apply]
    intro h
    have h3 : flp univ (e.symm x) = e.symm x := by
      apply e.injective; rw [h]; simp
    have h4 := congrArg Prod.snd h3
    simp [flip_apply] at h4
  have h3 := cycleType_of_pow_prime_eq_one (p := 2) h2
  have h4 := sum_cycleType (e.permCongr (flp (univ : Finset (Fin k))))
  rw [hs, Finset.card_univ, Fintype.card_fin, h3, Multiset.sum_replicate, smul_eq_mul] at h4
  rw [h3]
  congr 1
  omega

lemma count_transport (k : ℕ) (hk : 1 ≤ k) (σ : Perm (Fin (2 * k)))
    (hσ : σ.cycleType = Multiset.replicate k 2) :
    ((k : ℤ) + 1) * ((univ.filter
          (fun p : Equiv.Perm (Fin (2 * k)) × Equiv.Perm (Fin (2 * k)) =>
            p.1.cycleType = {2 * k} ∧ p.2.cycleType = {2 * k} ∧ p.1 * p.2 = σ)).card : ℤ) * 2 =
      (1 + (-1) ^ k) * ((2 * k - 1).factorial : ℤ) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h := count_final (B := Fin k)
  rw [Fintype.card_fin] at h
  rw [← h]
  congr 3
  let e : Fin k × Bool ≃ Fin (2 * k) := Fintype.equivOfCardEq (by simp [mul_comm])
  have hcj : IsConj (e.permCongr (flp univ)) σ := by
    rw [isConj_iff_cycleType_eq, hσ, flip_cycleType]
  obtain ⟨g, hg⟩ := isConj_iff.1 hcj
  have hcard : Fintype.card (Fin (2 * k)) = 2 * k := Fintype.card_fin _
  have hF : ∀ τ : Perm (Fin (2 * k)), τ.cycleType = {2 * k} ↔ Full τ := by
    intro τ
    rw [full_iff_cycleType (by rw [hcard]; omega), hcard]
  simp only [hF]
  symm
  let c : Perm (Fin k × Bool) → Perm (Fin (2 * k)) := fun τ => g * e.permCongr τ * g⁻¹
  have hcF : ∀ τ, Full (c τ) ↔ Full τ := fun τ => by
    simp only [c]; rw [full_conj, full_permCongr]
  have hcm : ∀ τ ρ, c (τ * ρ) = c τ * c ρ := by
    intro τ ρ
    simp only [c, Equiv.permCongr_mul]
    group
  have hcs : c (flp univ) = σ := hg
  have hci : ∀ τ, c τ⁻¹ * c τ = 1 := by
    intro τ; rw [← hcm, inv_mul_cancel]
    simp only [c]
    have : e.permCongr (1 : Perm (Fin k × Bool)) = 1 := by ext x; simp
    rw [this]; simp
  have hcinj : Function.Injective c := by
    intro τ ρ h
    simpa [c] using h
  have hcsur : Function.Surjective c := (Finite.injective_iff_surjective_of_equiv
    ((e.permCongr))).1 hcinj
  refine Finset.card_bij (fun τ _ => (c τ⁻¹, c (τ * flp univ))) ?_ ?_ ?_
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    refine ⟨(hcF _).2 ((full_inv _).2 hτ.1), (hcF _).2 hτ.2, ?_⟩
    rw [hcm, ← mul_assoc, hci, one_mul, hcs]
  · intro τ _ ρ _ h
    have := hcinj (Prod.ext_iff.1 h).1
    exact inv_injective this
  · rintro ⟨p, q⟩ hpq
    simp only [mem_filter, mem_univ, true_and] at hpq
    obtain ⟨hp, hq, hpq⟩ := hpq
    obtain ⟨τ, rfl⟩ := hcsur p
    have hq2 : q = c (τ⁻¹ * flp univ) := by
      rw [hcm, hcs, ← hpq, ← mul_assoc, hci, one_mul]
    refine ⟨τ⁻¹, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [hq2] at hq
      exact ⟨(full_inv _).2 ((hcF _).1 hp), (hcF _).1 hq⟩
    · rw [hq2, inv_inv]

end R3Cyc

theorem OMA.solution : type_of% @OMA.S_mo_154939_c2.main := by
  intro k hk σ hσ
  have h := R3Cyc.count_transport k hk σ hσ
  constructor
  · intro ho
    rw [ho.neg_one_pow] at h
    have h1 : ((k : ℤ) + 1) ≠ 0 := by positivity
    simp only [add_neg_cancel, zero_mul, mul_eq_zero, h1, false_or] at h
    rcases h with h | h
    · exact_mod_cast h
    · norm_num at h
  · intro he
    rw [he.neg_one_pow] at h
    have h2 : (((k : ℕ) : ℤ) + 1) * _ = ((2 * k - 1).factorial : ℤ) :=
      mul_right_cancel₀ (two_ne_zero) (h.trans (by ring))
    exact_mod_cast h2
