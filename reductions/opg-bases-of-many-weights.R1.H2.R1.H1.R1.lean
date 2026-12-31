import OMAReductions.R_opg_bases_of_many_weights_R1_H2_R1

-- Reduction opg-bases-of-many-weights.R1.H2.R1.H1.R1 of step opg-bases-of-many-weights.R1.H2.R1.H1
-- Credit: @GTXFerrari

namespace OMA.R_opg_bases_of_many_weights_R1_H2_R1_H1_R1

/-!
# Two missing incidences in a basis

A basis detects at most |F| points of the closure of each independent
fibre F. If the sum of the shortfalls is at most two, the desired
inequality holds over every finite abelian group (two_deficits).
The proof combines contraction, a common pool of representatives
and a descent on stabilizers. At shortfall three we reduce to a
matroid of nullity at most three with set-valued labels. The other
remaining case has shortfall at least four on every basis, and
nullity at least seven by the separate SmallNullity argument.

Source https://www.openproblemgarden.org/op/bases_of_many_weights

The Kneser section below adapts @smurali12's proof for Erdős 360,
replacing its two local definitions by AddAction.stabilizer on finsets
and Set.toFinset on subgroups.
-/

section Kneser

open Finset Classical
open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L24 (via LTS Wiki)
private lemma mem_addStab_iff {G : Type} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (g : G) : g ∈ AddAction.stabilizer G S ↔ g +ᵥ S = S := Iff.rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L30 (via LTS Wiki)
@[simp]
private lemma mem_subFin {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) (g : G) :
    g ∈ Set.toFinset (α := G) H ↔ g ∈ H := by
  exact Set.mem_toFinset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L35 (via LTS Wiki)
private lemma zero_mem_subFin {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    (0 : G) ∈ Set.toFinset (α := G) H := by
  simp [H.zero_mem]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L39 (via LTS Wiki)
private lemma subFin_nonempty {G : Type} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    (Set.toFinset (α := G) H).Nonempty := ⟨0, zero_mem_subFin H⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L42 (via LTS Wiki)
private lemma vadd_subFin_eq {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (H : AddSubgroup G) {x : G} (hx : x ∈ H) : x +ᵥ Set.toFinset (α := G) H = Set.toFinset (α := G) H := by
  ext y
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rw [mem_subFin] at hh ⊢
    exact H.add_mem hx hh
  · intro hy
    rw [mem_subFin] at hy
    refine ⟨y - x, ?_, by simp⟩
    rw [mem_subFin]
    exact H.sub_mem hy hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L56 (via LTS Wiki)
private lemma vadd_finset_add' {G : Type} [AddCommGroup G] [DecidableEq G]
    (g : G) (A B : Finset G) : g +ᵥ (A + B) = (g +ᵥ A) + B := by
  ext x
  simp only [mem_vadd_finset, mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨g +ᵥ a, ⟨a, ha, rfl⟩, b, hb, ?_⟩
    simp only [vadd_eq_add]; abel
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    simp only [vadd_eq_add]; abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L68 (via LTS Wiki)
private lemma addStab_mono_add_left {G : Type} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) : AddAction.stabilizer G B ≤ AddAction.stabilizer G (A + B) := by
  intro g hg
  rw [mem_addStab_iff] at hg ⊢
  rw [add_comm A B, vadd_finset_add', hg, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L74 (via LTS Wiki)
private lemma addStab_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : H ≤ AddAction.stabilizer G (A + Set.toFinset (α := G) H) := by
  intro g hg
  rw [mem_addStab_iff, add_comm A (Set.toFinset (α := G) H), vadd_finset_add', vadd_subFin_eq H hg, add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L79 (via LTS Wiki)
private lemma card_of_le_addStab {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} {H : AddSubgroup G} [DecidableEq (G ⧸ H)] (hH : H ≤ AddAction.stabilizer G S) :
    S.card = (S.image (QuotientAddGroup.mk' H)).card * (Set.toFinset (α := G) H).card := by
  let φ := QuotientAddGroup.mk' H
  rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := S.image φ) (fun x hx ↦ mem_image_of_mem φ hx)]
  have hfib : ∀ y ∈ S.image φ, (S.filter (fun x ↦ φ x = y)).card = (Set.toFinset (α := G) H).card := by
    intro y hy
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.mp hy
    have heq : S.filter (fun x ↦ φ x = φ x₀) = x₀ +ᵥ Set.toFinset (α := G) H := by
      ext x
      simp only [mem_filter, mem_vadd_finset, mem_subFin]
      constructor
      · rintro ⟨hx, hφ⟩
        have hd : x - x₀ ∈ H := by
          have h1 : (x : G ⧸ H) = (x₀ : G ⧸ H) := hφ
          rwa [QuotientAddGroup.eq_iff_sub_mem] at h1
        exact ⟨x - x₀, hd, by simp⟩
      · rintro ⟨h, hh, rfl⟩
        refine ⟨?_, ?_⟩
        · have hstab : h +ᵥ S = S := hH hh
          rw [← hstab, mem_vadd_finset]
          exact ⟨x₀, hx₀, add_comm h x₀⟩
        · simp [φ, QuotientAddGroup.mk'_apply, hh]
    rw [heq, card_vadd_finset]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L105 (via LTS Wiki)
private lemma image_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    (A + Set.toFinset (α := G) H).image (QuotientAddGroup.mk' H) = A.image (QuotientAddGroup.mk' H) := by
  ext y
  simp only [mem_image, mem_add]
  constructor
  · rintro ⟨z, ⟨a, ha, h, hh, rfl⟩, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [mem_subFin] at hh
    simp [QuotientAddGroup.mk'_apply, hh]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a + 0, ⟨a, ha, 0, zero_mem_subFin H, rfl⟩, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L118 (via LTS Wiki)
private lemma card_add_subFin {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    (A + Set.toFinset (α := G) H).card = (A.image (QuotientAddGroup.mk' H)).card * (Set.toFinset (α := G) H).card := by
  rw [card_of_le_addStab (addStab_add_subFin A H), image_add_subFin]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L123 (via LTS Wiki)
private lemma card_subFin_dvd_of_le {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H₁ H : AddSubgroup G} (h : H₁ ≤ H) : (Set.toFinset (α := G) H₁).card ∣ (Set.toFinset (α := G) H).card := by
  have h1 : H₁ ≤ AddAction.stabilizer G (Set.toFinset (α := G) H) := fun g hg ↦ vadd_subFin_eq H (h hg)
  rw [card_of_le_addStab h1]
  exact dvd_mul_left _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L129 (via LTS Wiki)
private lemma card_subFin_dvd_add {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (H : AddSubgroup G) : (Set.toFinset (α := G) H).card ∣ (A + Set.toFinset (α := G) H).card := by
  rw [card_add_subFin]
  exact dvd_mul_left _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L134 (via LTS Wiki)
private lemma addStab_image_quot {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : AddAction.stabilizer (G ⧸ AddAction.stabilizer G S) (S.image (QuotientAddGroup.mk' (AddAction.stabilizer G S))) = ⊥ := by
  let K := AddAction.stabilizer G S
  let φ := QuotientAddGroup.mk' K
  ext q
  rw [AddSubgroup.mem_bot, mem_addStab_iff]
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective K q
  constructor
  · intro hq
    have hg : g ∈ K := by
      rw [mem_addStab_iff]
      ext x
      rw [mem_vadd_finset]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hmem : φ (g + s) ∈ S.image φ := by
          rw [← hq, mem_vadd_finset]
          exact ⟨φ s, mem_image_of_mem φ hs, by simp [φ]⟩
        obtain ⟨s', hs', hφ⟩ := mem_image.mp hmem
        have hdiff : (g + s) - s' ∈ K := by
          have h1 : φ (g + s) = φ s' := hφ.symm
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at h1
          exact h1
        have hstab : ((g + s) - s') +ᵥ S = S := hdiff
        rw [← hstab, mem_vadd_finset]
        exact ⟨s', hs', by simp⟩
      · intro hx
        have hmem : φ (x - g) ∈ S.image φ := by
          have hx' : φ x ∈ φ g +ᵥ (S.image φ) := by
            change φ x ∈ (QuotientAddGroup.mk' K) g +ᵥ (S.image φ)
            rw [hq]
            exact mem_image_of_mem φ hx
          rw [mem_vadd_finset] at hx'
          obtain ⟨y, hy, hyx⟩ := hx'
          have hy_eq : φ (x - g) = y := by
            have hyx' : φ g + y = φ x := hyx
            rw [map_sub, ← hyx', add_sub_cancel_left]
          exact hy_eq ▸ hy
        obtain ⟨s', hs', hφ⟩ := mem_image.mp hmem
        have hdiff : x - (g + s') ∈ K := by
          have h1 : φ (x - g) = φ s' := hφ.symm
          rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at h1
          convert h1 using 1; abel
        have hstab : (x - (g + s')) +ᵥ S = S := hdiff
        have hxs : x - g ∈ S := by
          rw [← hstab, mem_vadd_finset]
          exact ⟨s', hs', by change x - (g + s') + s' = x - g; abel⟩
        exact ⟨x - g, hxs, by simp⟩
    exact (QuotientAddGroup.eq_zero_iff g).mpr hg
  · intro h0
    rw [h0, zero_vadd]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L186 (via LTS Wiki)
private lemma card_addStab_bot {G : Type} [AddCommGroup G] [Fintype G] :
    (Set.toFinset (α := G) (⊥ : AddSubgroup G)).card = 1 := by
  have heq : Set.toFinset (α := G) (⊥ : AddSubgroup G) = ({(0 : G)} : Finset G) := by
    ext x
    rw [mem_subFin, AddSubgroup.mem_bot, mem_singleton]
  rw [heq, card_singleton]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L193 (via LTS Wiki)
private lemma add_subFin_bot {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G) :
    A + Set.toFinset (α := G) (⊥ : AddSubgroup G) = A := by
  ext x
  simp only [mem_add, mem_subFin]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    have hz0 : z = (0 : G) := (AddSubgroup.mem_bot (G := G)).mp hz
    subst hz0
    simpa using hy
  · intro hx
    exact ⟨x, hx, (0 : G), (⊥ : AddSubgroup G).zero_mem, add_zero x⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L205 (via LTS Wiki)
private lemma card_coset_diff_le {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {U X : Finset G} {H₁ H : AddSubgroup G} {c : G} (hH₁ : H₁ ≤ H) (hc : c ∈ U)
    (hX_sub : X ⊆ c +ᵥ Set.toFinset (α := G) H) (hU_inter : U ∩ (c +ᵥ Set.toFinset (α := G) H) ⊆ X) :
    (U + Set.toFinset (α := G) H₁).card + (Set.toFinset (α := G) H).card ≤
      (U + Set.toFinset (α := G) H).card + (X + Set.toFinset (α := G) H₁).card := by
  let S_H : Finset G := Set.toFinset (α := G) H
  let S_H1 : Finset G := Set.toFinset (α := G) H₁
  change (U + S_H1).card + S_H.card ≤ (U + S_H).card + (X + S_H1).card
  have hsub_tot : U + S_H1 ⊆ U + S_H :=
    add_subset_add Subset.rfl (fun h hh ↦ (mem_subFin H h).mpr (hH₁ ((mem_subFin H₁ h).mp hh)))
  have hcos_sub : c +ᵥ S_H ⊆ U + S_H := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hy
    exact mem_add.mpr ⟨c, hc, h, hh, rfl⟩
  have hXH_sub : X + S_H1 ⊆ c +ᵥ S_H := by
    intro y hy
    obtain ⟨x, hx, h1, hh1, rfl⟩ := mem_add.mp hy
    obtain ⟨h, hh, hx_eq⟩ := mem_vadd_finset.mp (hX_sub hx)
    rw [mem_subFin] at hh hh1
    rw [mem_vadd_finset]
    refine ⟨h + h1, (mem_subFin H _).mpr (H.add_mem hh (hH₁ hh1)), ?_⟩
    simp only [vadd_eq_add] at hx_eq ⊢
    rw [← hx_eq]
    abel
  have hinter_sub : (U + S_H1) ∩ (c +ᵥ S_H) ⊆ X + S_H1 := by
    intro y hy
    rw [mem_inter] at hy
    obtain ⟨u, hu, h1, hh1, hy1⟩ := mem_add.mp hy.1
    obtain ⟨h, hh, hy2⟩ := mem_vadd_finset.mp hy.2
    rw [mem_subFin] at hh hh1
    have hu_cos : u ∈ c +ᵥ S_H := by
      rw [mem_vadd_finset]
      refine ⟨h - h1, (mem_subFin H _).mpr (H.sub_mem hh (hH₁ hh1)), ?_⟩
      simp only [vadd_eq_add] at hy2 ⊢
      have hy1' : u + h1 = y := hy1
      calc c + (h - h1) = (c + h) - h1 := by abel
        _ = (u + h1) - h1 := by rw [hy2, ← hy1']
        _ = u := by abel
    have huX : u ∈ X := hU_inter (mem_inter.mpr ⟨hu, hu_cos⟩)
    exact mem_add.mpr ⟨u, huX, h1, (mem_subFin H₁ h1).mpr hh1, hy1⟩
  have hsdiff : (c +ᵥ S_H) \ (X + S_H1) ⊆ (U + S_H) \ (U + S_H1) := by
    intro y hy
    rw [mem_sdiff] at hy ⊢
    exact ⟨hcos_sub hy.1, fun hyU ↦ hy.2 (hinter_sub (mem_inter.mpr ⟨hyU, hy.1⟩))⟩
  have hcard1 := card_le_card hsdiff
  rw [card_sdiff_of_subset hXH_sub, card_sdiff_of_subset hsub_tot, card_vadd_finset] at hcard1
  have hle1 : (X + S_H1).card ≤ S_H.card := by
    simpa [card_vadd_finset] using card_le_card hXH_sub
  have hle2 : (U + S_H1).card ≤ (U + S_H).card := card_le_card hsub_tot
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L256 (via LTS Wiki)
private lemma kneser_aux_coset_le {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U Ai Bi : Finset G) {H : AddSubgroup G}
    (hHi_le : AddAction.stabilizer G (Ai + Bi) ≤ H)
    (heq1 : (U + Set.toFinset (α := G) H).card + (Ai + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card +
      (Bi + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card <
      (U + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card + (Set.toFinset (α := G) H).card) :
    Ai.card + Bi.card + (Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card ≤ (Set.toFinset (α := G) H).card := by
  have hle_un : (U + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card ≤ (U + Set.toFinset (α := G) H).card :=
    card_le_card (add_subset_add Subset.rfl fun h hh ↦
      (mem_subFin H h).mpr (hHi_le ((mem_subFin (AddAction.stabilizer G (Ai + Bi)) h).mp hh)))
  have hlt_sum : (Ai + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card + (Bi + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card <
      (Set.toFinset (α := G) H).card := by omega
  obtain ⟨q1, hq1⟩ := card_subFin_dvd_add Ai (AddAction.stabilizer G (Ai + Bi))
  obtain ⟨q2, hq2⟩ := card_subFin_dvd_add Bi (AddAction.stabilizer G (Ai + Bi))
  obtain ⟨q3, hq3⟩ := card_subFin_dvd_of_le hHi_le
  have hpos_Hi : 0 < (Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card :=
    card_pos.mpr (subFin_nonempty (AddAction.stabilizer G (Ai + Bi)))
  have hq_lt : q1 + q2 < q3 := by
    rw [hq1, hq2, hq3] at hlt_sum
    nlinarith
  have hsum_le : (Ai + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card + (Bi + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card +
      (Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card ≤ (Set.toFinset (α := G) H).card := by
    rw [hq1, hq2, hq3]
    nlinarith
  have hAi_le : Ai.card ≤ (Ai + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card :=
    card_le_card fun x hx ↦ mem_add.mpr ⟨x, hx, 0, zero_mem_subFin _, add_zero x⟩
  have hBi_le : Bi.card ≤ (Bi + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card :=
    card_le_card fun x hx ↦ mem_add.mpr ⟨x, hx, 0, zero_mem_subFin _, add_zero x⟩
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L286 (via LTS Wiki)
set_option maxHeartbeats 5000000 in
private lemma kneser_aux :
    ∀ N : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A B : Finset G), A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ N →
      (A + Set.toFinset (α := G) (AddAction.stabilizer G (A + B))).card + (B + Set.toFinset (α := G) (AddAction.stabilizer G (A + B))).card ≤
        (A + B).card + (Set.toFinset (α := G) (AddAction.stabilizer G (A + B))).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro G _ _ _ A B hA hB hN
    let K := AddAction.stabilizer G (A + B)
    by_cases hK : K ≠ ⊥
    · let φ := QuotientAddGroup.mk' K
      let A' := A.image φ
      let B' := B.image φ
      have hA' : A'.Nonempty := hA.image φ
      have hB' : B'.Nonempty := hB.image φ
      have hAB' : A' + B' = (A + B).image φ := by
        ext q
        simp only [A', B', mem_add, mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by simp [φ]⟩
        · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, by simp [φ]⟩
      have hK_ge2 : 2 ≤ (Set.toFinset (α := G) K).card := by
        obtain ⟨g, hg⟩ : ∃ g ∈ K, g ≠ 0 := by
          by_contra h0
          push Not at h0
          apply hK
          ext g
          simp only [AddSubgroup.mem_bot]
          exact ⟨h0 g, fun hg ↦ hg ▸ K.zero_mem⟩
        have hsub : ({(0 : G), g} : Finset G) ⊆ Set.toFinset (α := G) K := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact zero_mem_subFin K
          · simpa using hg.1
        have h2 : ({0, g} : Finset G).card = 2 := card_pair hg.2.symm
        exact h2 ▸ card_le_card hsub
      have hAB_pos : 0 < (A' + B').card := card_pos.mpr (hAB' ▸ (hA.add hB).image φ)
      have hAB_card : (A + B).card = (A' + B').card * (Set.toFinset (α := G) K).card := by
        rw [hAB']
        exact card_of_le_addStab (S := A + B) (le_refl K)
      have hlt : (A' + B').card + A'.card < N := by
        have h1 : (A' + B').card < (A + B).card := by
          rw [hAB_card]
          nlinarith
        have h2 : A'.card ≤ A.card := card_image_le
        omega
      have hK' : AddAction.stabilizer (G ⧸ K) (A' + B') = ⊥ := by
        rw [hAB']
        exact addStab_image_quot (A + B)
      have hind := ih ((A' + B').card + A'.card) hlt A' B' hA' hB' le_rfl
      rw [hK', card_addStab_bot, add_subFin_bot, add_subFin_bot] at hind
      rw [card_add_subFin A K, card_add_subFin B K, hAB_card]
      have hmul := Nat.mul_le_mul_right (Set.toFinset (α := G) K).card hind
      simpa only [Nat.add_mul, Nat.one_mul] using hmul
    · rw [not_ne_iff] at hK
      have hK_eq : AddAction.stabilizer G (A + B) = ⊥ := hK
      rw [hK_eq, card_addStab_bot, add_subFin_bot, add_subFin_bot]
      by_cases hA1 : A.card = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.mp hA1
        have hcard : ({a} + B).card = B.card := by
          rw [singleton_add, card_vadd_finset]
        omega
      · have hA2 : 2 ≤ A.card := by have := card_pos.mpr hA; omega
        obtain ⟨a, ha, a', ha', haa'⟩ := one_lt_card.mp hA2
        have hdiff_ne : a' - a ≠ 0 := sub_ne_zero.mpr haa'.symm
        have hnot_stab : a' - a ∉ AddAction.stabilizer G B := by
          intro hmem
          have hmemK : a' - a ∈ K := addStab_mono_add_left A B hmem
          rw [hK, AddSubgroup.mem_bot] at hmemK
          exact hdiff_ne hmemK
        rw [mem_addStab_iff] at hnot_stab
        have hnot_sub : ¬ ((a' - a) +ᵥ B ⊆ B) := by
          intro hsub
          exact hnot_stab (eq_of_subset_of_card_le hsub (card_vadd_finset _ _).ge)
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨y, hy1, hy2⟩ := hnot_sub
        rw [mem_vadd_finset] at hy1
        obtain ⟨b, hb, rfl⟩ := hy1
        let B0 := (-b + a) +ᵥ B
        have hB0_ne : B0.Nonempty := ⟨(-b + a) +ᵥ b, mem_vadd_finset.mpr ⟨b, hb, rfl⟩⟩
        have hB0_card : B0.card = B.card := card_vadd_finset _ _
        have hAB0_card : (A + B0).card = (A + B).card := by
          rw [show A + B0 = (-b + a) +ᵥ (A + B) from by rw [add_comm A B0, add_comm A B, ← vadd_finset_add']]
          exact card_vadd_finset _ _
        have hAB0_stab : AddAction.stabilizer G (A + B0) = ⊥ := by
          ext g
          simp only [mem_addStab_iff, AddSubgroup.mem_bot]
          have heq : A + B0 = (-b + a) +ᵥ (A + B) := by
            rw [add_comm A B0, add_comm A B, ← vadd_finset_add']
          rw [heq, vadd_comm]
          constructor
          · intro hg
            have h1 : g +ᵥ (A + B) = A + B := by
              have := congrArg ((-(-b + a)) +ᵥ ·) hg
              rw [← add_vadd, ← add_vadd, neg_add_cancel, zero_add] at this
              rw [← add_vadd, neg_add_cancel, zero_vadd] at this
              exact this
            have hmemK : g ∈ K := h1
            rwa [hK, AddSubgroup.mem_bot] at hmemK
          · intro hg; subst hg; simp
        have ha_B0 : a ∈ A ∩ B0 := by
          rw [mem_inter, mem_vadd_finset]
          exact ⟨ha, ⟨b, hb, by simp only [vadd_eq_add]; abel⟩⟩
        have ha'_B0 : a' ∉ B0 := by
          rw [mem_vadd_finset]
          rintro ⟨b', hb', hbeq⟩
          have heq : b' = (a' - a) +ᵥ b := by
            simp only [vadd_eq_add] at hbeq ⊢
            calc b' = ((-b + a) + b') - (-b + a) := by abel
              _ = a' - (-b + a) := by rw [hbeq]
              _ = (a' - a) + b := by abel
          rw [← heq] at hy2
          exact hy2 hb'
        have hInt_ne : (A ∩ B0).Nonempty := ⟨a, ha_B0⟩
        have hInt_lt : (A ∩ B0).card < A.card :=
          card_lt_card ⟨inter_subset_left, fun hsub ↦ ha'_B0 (mem_inter.mp (hsub ha')).2⟩
        have hUn_ne : (A ∪ B0).Nonempty := hA.mono subset_union_left
        let isConv : Finset G → Prop := fun C ↦
          C ⊆ A + B0 ∧ C.Nonempty ∧
            (A ∩ B0).card + ((A ∪ B0) + Set.toFinset (α := G) (AddAction.stabilizer G C)).card ≤ C.card + (Set.toFinset (α := G) (AddAction.stabilizer G C)).card
        let C0 := (A ∩ B0) + (A ∪ B0)
        have hC0_sub : C0 ⊆ A + B0 := by
          intro x hx
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
          rw [mem_inter] at hu
          rcases mem_union.mp hv with hvA | hvB
          · rw [add_comm u v]
            exact add_mem_add hvA hu.2
          · exact add_mem_add hu.1 hvB
        have hC0_ne : C0.Nonempty := hInt_ne.add hUn_ne
        have hC0_lt : C0.card + (A ∩ B0).card < N := by
          have hc1 : C0.card ≤ (A + B0).card := card_le_card hC0_sub
          omega
        have hC0_ih := ih (C0.card + (A ∩ B0).card) hC0_lt (A ∩ B0) (A ∪ B0) hInt_ne hUn_ne le_rfl
        have hC0_conv : isConv C0 := by
          refine ⟨hC0_sub, hC0_ne, ?_⟩
          have hle : (A ∩ B0).card ≤ (A ∩ B0 + Set.toFinset (α := G) (AddAction.stabilizer G C0)).card := by
            refine card_le_card (fun x hx ↦ mem_add.mpr ⟨x, hx, 0, zero_mem_subFin _, add_zero x⟩)
          have hC0_ih' : (A ∩ B0 + Set.toFinset (α := G) (AddAction.stabilizer G C0)).card + ((A ∪ B0) + Set.toFinset (α := G) (AddAction.stabilizer G C0)).card ≤
              C0.card + (Set.toFinset (α := G) (AddAction.stabilizer G C0)).card := hC0_ih
          omega
        let convs := (A + B0).powerset.filter isConv
        have hC0_mem : C0 ∈ convs := mem_filter.mpr ⟨mem_powerset.mpr hC0_sub, hC0_conv⟩
        have hconvs_ne : convs.Nonempty := ⟨C0, hC0_mem⟩
        obtain ⟨C, hC_mem, hC_min⟩ := exists_min_image convs (fun X ↦ (Set.toFinset (α := G) (AddAction.stabilizer G X)).card) hconvs_ne
        obtain ⟨hC_sub, hC_ne, hC_ineq⟩ := (mem_filter.mp hC_mem).2
        let H := AddAction.stabilizer G C
        by_cases hH : H = ⊥
        · have hH1 : (Set.toFinset (α := G) H).card = 1 := by rw [hH, card_addStab_bot]
          have hUn_id : (A ∪ B0) + Set.toFinset (α := G) H = A ∪ B0 := by
            rw [hH, add_subFin_bot]
          rw [hH1, hUn_id] at hC_ineq
          have hC_le : C.card ≤ (A + B0).card := card_le_card hC_sub
          have hcard_un : (A ∩ B0).card + (A ∪ B0).card = A.card + B0.card := by
            rw [add_comm, card_union_add_card_inter]
          omega
        · exfalso
          have hnot_sub_H : ∃ a1 ∈ A, ∃ b1 ∈ B0, ¬ (a1 + b1) +ᵥ Set.toFinset (α := G) H ⊆ A + B0 := by
            by_contra hall
            push Not at hall
            have hH_le : H ≤ AddAction.stabilizer G (A + B0) := by
              intro g hg
              rw [mem_addStab_iff]
              refine eq_of_subset_of_card_le (fun x hx ↦ ?_) (card_vadd_finset _ _).ge
              rw [mem_vadd_finset] at hx
              obtain ⟨z, hz, rfl⟩ := hx
              obtain ⟨a1, ha1, b1, hb1, rfl⟩ := mem_add.mp hz
              refine hall a1 ha1 b1 hb1 ?_
              rw [mem_vadd_finset]
              exact ⟨g, by simpa using hg, by simp only [vadd_eq_add]; abel⟩
            rw [hAB0_stab] at hH_le
            exact hH (le_bot_iff.mp hH_le)
          obtain ⟨a1, ha1, b1, hb1, hnot_coset⟩ := hnot_sub_H
          have hcoset_disj : Disjoint ((a1 + b1) +ᵥ Set.toFinset (α := G) H) C := by
            rw [disjoint_left]
            intro x hx1 hx2
            rw [mem_vadd_finset] at hx1
            obtain ⟨h, hh, rfl⟩ := hx1
            rw [mem_subFin] at hh
            apply hnot_coset
            intro y hy
            rw [mem_vadd_finset] at hy
            obtain ⟨h', hh', rfl⟩ := hy
            rw [mem_subFin] at hh'
            have hmemC : (h' - h) +ᵥ ((a1 + b1) +ᵥ h) ∈ C := by
              have hstab : (h' - h) +ᵥ C = C := H.sub_mem hh' hh
              rw [← hstab, mem_vadd_finset]
              exact ⟨(a1 + b1) +ᵥ h, hx2, rfl⟩
            have hEq : (h' - h) +ᵥ ((a1 + b1) +ᵥ h) = (a1 + b1) +ᵥ h' := by
              simp only [vadd_eq_add]; abel
            rw [hEq] at hmemC
            exact hC_sub hmemC
          let A1 := A ∩ (a1 +ᵥ Set.toFinset (α := G) H)
          let A2 := A ∩ (b1 +ᵥ Set.toFinset (α := G) H)
          let B1 := B0 ∩ (b1 +ᵥ Set.toFinset (α := G) H)
          let B2 := B0 ∩ (a1 +ᵥ Set.toFinset (α := G) H)
          have hA1_ne : A1.Nonempty := ⟨a1, mem_inter.mpr ⟨ha1, mem_vadd_finset.mpr ⟨0, zero_mem_subFin H, add_zero a1⟩⟩⟩
          have hB1_ne : B1.Nonempty := ⟨b1, mem_inter.mpr ⟨hb1, mem_vadd_finset.mpr ⟨0, zero_mem_subFin H, add_zero b1⟩⟩⟩
          have hAiBi_prop : ∀ (Ai Bi : Finset G), Ai.Nonempty → Bi.Nonempty → Ai ⊆ A → Bi ⊆ B0 →
              (Ai ⊆ a1 +ᵥ Set.toFinset (α := G) H ∧ Bi ⊆ b1 +ᵥ Set.toFinset (α := G) H ∨ Ai ⊆ b1 +ᵥ Set.toFinset (α := G) H ∧ Bi ⊆ a1 +ᵥ Set.toFinset (α := G) H) →
              Ai + Bi ⊆ (a1 + b1) +ᵥ Set.toFinset (α := G) H ∧
                AddAction.stabilizer G (Ai + Bi) < H ∧
                (Ai + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card + (Bi + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card ≤
                  (Ai + Bi).card + (Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card ∧
                ((A ∪ B0) + Set.toFinset (α := G) H).card + (Ai + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card +
                  (Bi + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card <
                  ((A ∪ B0) + Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card + (Set.toFinset (α := G) H).card ∧
                ((A ∪ B0) + Set.toFinset (α := G) H).card + (A ∩ B0).card + Ai.card + Bi.card ≤
                  (A + B0).card + (Set.toFinset (α := G) H).card + (Set.toFinset (α := G) (AddAction.stabilizer G (Ai + Bi))).card := by
            intro Ai Bi hAi_ne hBi_ne hAi_A hBi_B0 hcosets
            have hAiBi_sub : Ai + Bi ⊆ A + B0 := add_subset_add hAi_A hBi_B0
            have hsub_coset : Ai + Bi ⊆ (a1 + b1) +ᵥ Set.toFinset (α := G) H := by
              intro x hx
              obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
              rcases hcosets with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
              · obtain ⟨h1, hh1, rfl⟩ := mem_vadd_finset.mp (hu' hu)
                obtain ⟨h2, hh2, rfl⟩ := mem_vadd_finset.mp (hv' hv)
                rw [mem_subFin] at hh1 hh2
                rw [mem_vadd_finset]
                exact ⟨h1 + h2, (mem_subFin H _).mpr (H.add_mem hh1 hh2), by simp only [vadd_eq_add]; abel⟩
              · obtain ⟨h1, hh1, rfl⟩ := mem_vadd_finset.mp (hu' hu)
                obtain ⟨h2, hh2, rfl⟩ := mem_vadd_finset.mp (hv' hv)
                rw [mem_subFin] at hh1 hh2
                rw [mem_vadd_finset]
                exact ⟨h1 + h2, (mem_subFin H _).mpr (H.add_mem hh1 hh2), by simp only [vadd_eq_add]; abel⟩
            have hdisj_i : Disjoint (Ai + Bi) C := disjoint_of_subset_left hsub_coset hcoset_disj
            let Hi := AddAction.stabilizer G (Ai + Bi)
            have hHi_le : Hi ≤ H := by
              intro g hg
              obtain ⟨x, hx⟩ := hAi_ne.add hBi_ne
              have hxg : g +ᵥ x ∈ Ai + Bi := by
                have hst : g +ᵥ (Ai + Bi) = Ai + Bi := hg
                rw [← hst, mem_vadd_finset]
                exact ⟨x, hx, rfl⟩
              obtain ⟨h1, hh1, hhx1⟩ := mem_vadd_finset.mp (hsub_coset hx)
              obtain ⟨h2, hh2, hhx2⟩ := mem_vadd_finset.mp (hsub_coset hxg)
              rw [mem_subFin] at hh1 hh2
              have hg_eq : g = h2 - h1 := by
                simp only [vadd_eq_add] at hhx1 hhx2
                calc g = (g + x) - x := by abel
                  _ = ((a1 + b1) + h2) - ((a1 + b1) + h1) := by rw [← hhx2, ← hhx1]
                  _ = h2 - h1 := by abel
              rw [hg_eq]
              exact H.sub_mem hh2 hh1
            have hHi_lt_coset : (Ai + Bi).card < (Set.toFinset (α := G) H).card := by
              have hle : (Ai + Bi).card ≤ ((a1 + b1) +ᵥ Set.toFinset (α := G) H).card := card_le_card hsub_coset
              rw [card_vadd_finset] at hle
              refine lt_of_le_of_ne hle fun heq ↦ hnot_coset ?_
              have hEq : Ai + Bi = (a1 + b1) +ᵥ Set.toFinset (α := G) H :=
                eq_of_subset_of_card_le hsub_coset (by rw [card_vadd_finset, heq])
              rw [← hEq]
              exact hAiBi_sub
            have hHi_ne_H : Hi ≠ H := by
              intro heq
              have hH_sub : H ≤ Hi := heq.ge
              obtain ⟨x, hx⟩ := hAi_ne.add hBi_ne
              have hcos_sub : x +ᵥ Set.toFinset (α := G) H ⊆ Ai + Bi := by
                intro y hy
                obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hy
                rw [mem_subFin] at hh
                have hst : h +ᵥ (Ai + Bi) = Ai + Bi := hH_sub hh
                rw [← hst, mem_vadd_finset]
                exact ⟨x, hx, add_comm h x⟩
              have hle := card_le_card hcos_sub
              rw [card_vadd_finset] at hle
              omega
            have hHi_lt : Hi < H := lt_of_le_of_ne hHi_le hHi_ne_H
            have hstab_Ci : AddAction.stabilizer G (C ∪ (Ai + Bi)) = Hi := by
              apply le_antisymm
              · intro g hg
                rw [mem_addStab_iff] at hg
                have hg_H : g ∈ H := by
                  have hfib_eq : ((C ∪ (Ai + Bi)) ∩ ((g +ᵥ (a1 + b1)) +ᵥ Set.toFinset (α := G) H)).card = (Ai + Bi).card := by
                    have him : g +ᵥ ((C ∪ (Ai + Bi)) ∩ ((a1 + b1) +ᵥ Set.toFinset (α := G) H)) =
                        (C ∪ (Ai + Bi)) ∩ ((g +ᵥ (a1 + b1)) +ᵥ Set.toFinset (α := G) H) := by
                      rw [vadd_finset_inter, hg, vadd_assoc]
                    rw [← him, card_vadd_finset]
                    have heq_inter : (C ∪ (Ai + Bi)) ∩ ((a1 + b1) +ᵥ Set.toFinset (α := G) H) = Ai + Bi := by
                      ext x
                      simp only [mem_inter, mem_union]
                      constructor
                      · rintro ⟨hxC | hxAB, hxc⟩
                        · exact absurd hxC (disjoint_left.mp hcoset_disj hxc)
                        · exact hxAB
                      · intro hx
                        exact ⟨Or.inr hx, hsub_coset hx⟩
                    rw [heq_inter]
                  have hne_inter : ((C ∪ (Ai + Bi)) ∩ ((g +ᵥ (a1 + b1)) +ᵥ Set.toFinset (α := G) H)).Nonempty := by
                    rw [← card_pos, hfib_eq]
                    exact card_pos.mpr (hAi_ne.add hBi_ne)
                  have hnot_C : ¬ (g +ᵥ (a1 + b1)) +ᵥ Set.toFinset (α := G) H ⊆ C := by
                    intro hsubC
                    have hle : (Set.toFinset (α := G) H).card ≤ ((C ∪ (Ai + Bi)) ∩ ((g +ᵥ (a1 + b1)) +ᵥ Set.toFinset (α := G) H)).card := by
                      calc (Set.toFinset (α := G) H).card = ((g +ᵥ (a1 + b1)) +ᵥ Set.toFinset (α := G) H).card := (card_vadd_finset _ _).symm
                        _ ≤ _ := card_le_card (subset_inter (hsubC.trans subset_union_left) le_rfl)
                    rw [hfib_eq] at hle
                    omega
                  obtain ⟨y, hy⟩ := hne_inter
                  rw [mem_inter, mem_union] at hy
                  rcases hy.1 with hyC | hyAB
                  · exfalso
                    apply hnot_C
                    intro z hz
                    obtain ⟨h', hh', rfl⟩ := mem_vadd_finset.mp hz
                    obtain ⟨h, hh, hy_eq⟩ := mem_vadd_finset.mp hy.2
                    rw [mem_subFin] at hh hh'
                    have hd : h' - h ∈ H := H.sub_mem hh' hh
                    have hst : (h' - h) +ᵥ C = C := hd
                    rw [← hst, mem_vadd_finset]
                    refine ⟨y, hyC, ?_⟩
                    simp only [vadd_eq_add] at hy_eq ⊢
                    calc (h' - h) + y = (h' - h) + ((g + (a1 + b1)) + h) := by rw [← hy_eq]
                      _ = (g + (a1 + b1)) + h' := by abel
                  · obtain ⟨h1, hh1, hy1⟩ := mem_vadd_finset.mp (hsub_coset hyAB)
                    obtain ⟨h2, hh2, hy2⟩ := mem_vadd_finset.mp hy.2
                    rw [mem_subFin] at hh1 hh2
                    simp only [vadd_eq_add] at hy1 hy2
                    have hg_eq : g = h1 - h2 := by
                      calc g = ((g + (a1 + b1)) + h2) - (a1 + b1) - h2 := by abel
                        _ = ((a1 + b1) + h1) - (a1 + b1) - h2 := by rw [hy2, ← hy1]
                        _ = h1 - h2 := by abel
                    rw [hg_eq]
                    exact H.sub_mem hh1 hh2
                rw [mem_addStab_iff]
                ext x
                rw [mem_vadd_finset]
                constructor
                · rintro ⟨z, hz, rfl⟩
                  have hmem_Ci : g +ᵥ z ∈ C ∪ (Ai + Bi) := by
                    rw [← hg, mem_vadd_finset]
                    exact ⟨z, mem_union_right C hz, rfl⟩
                  rcases mem_union.mp hmem_Ci with hzC | hzAB
                  · exfalso
                    have hmem_cos : g +ᵥ z ∈ (a1 + b1) +ᵥ Set.toFinset (α := G) H := by
                      obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp (hsub_coset hz)
                      rw [mem_subFin] at hh
                      rw [mem_vadd_finset]
                      refine ⟨g + h, (mem_subFin H _).mpr (H.add_mem hg_H hh), ?_⟩
                      simp only [vadd_eq_add]; abel
                    exact disjoint_left.mp hcoset_disj hmem_cos hzC
                  · exact hzAB
                · intro hx
                  have hx_Ci : (-g) +ᵥ x ∈ C ∪ (Ai + Bi) := by
                    have hst : (-g) +ᵥ (C ∪ (Ai + Bi)) = C ∪ (Ai + Bi) := by
                      have := congrArg ((-g) +ᵥ ·) hg
                      simpa [← add_vadd] using this.symm
                    rw [← hst, mem_vadd_finset]
                    exact ⟨x, mem_union_right C hx, rfl⟩
                  rcases mem_union.mp hx_Ci with hxC | hxAB
                  · exfalso
                    have hmem_cos : (-g) +ᵥ x ∈ (a1 + b1) +ᵥ Set.toFinset (α := G) H := by
                      obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp (hsub_coset hx)
                      rw [mem_subFin] at hh
                      rw [mem_vadd_finset]
                      refine ⟨-g + h, (mem_subFin H _).mpr (H.add_mem (H.neg_mem hg_H) hh), ?_⟩
                      simp only [vadd_eq_add]; abel
                    exact disjoint_left.mp hcoset_disj hmem_cos hxC
                  · exact ⟨(-g) +ᵥ x, hxAB, by simp⟩
              · intro g hg
                rw [mem_addStab_iff, vadd_finset_union]
                have h1 : g +ᵥ C = C := hHi_le hg
                have h2 : g +ᵥ (Ai + Bi) = Ai + Bi := hg
                rw [h1, h2]
            have hlt_ind : (Ai + Bi).card + Ai.card < N := by
              have hc1 : (Ai + Bi).card < (A + B0).card := by
                have hC_sub_i : C ∪ (Ai + Bi) ⊆ A + B0 := union_subset hC_sub hAiBi_sub
                have hcard_u : (C ∪ (Ai + Bi)).card = C.card + (Ai + Bi).card :=
                  card_union_of_disjoint hdisj_i.symm
                have hcard_le : C.card + (Ai + Bi).card ≤ (A + B0).card := hcard_u ▸ card_le_card hC_sub_i
                have hC_pos : 0 < C.card := card_pos.mpr hC_ne
                omega
              have hc2 : Ai.card ≤ A.card := card_le_card hAi_A
              omega
            have hind_i := ih ((Ai + Bi).card + Ai.card) hlt_ind Ai Bi hAi_ne hBi_ne le_rfl
            have hCi_not_conv : ¬ isConv (C ∪ (Ai + Bi)) := by
              intro hconv
              have hmem_Ci : C ∪ (Ai + Bi) ∈ convs :=
                mem_filter.mpr ⟨mem_powerset.mpr (union_subset hC_sub hAiBi_sub), hconv⟩
              have hmin := hC_min (C ∪ (Ai + Bi)) hmem_Ci
              rw [hstab_Ci] at hmin
              change (Set.toFinset (α := G) H).card ≤ (Set.toFinset (α := G) Hi).card at hmin
              have hsub_fin : Set.toFinset (α := G) Hi ⊂ Set.toFinset (α := G) H := by
                rw [ssubset_iff_of_subset (fun g hg ↦ (mem_subFin H g).mpr (hHi_le ((mem_subFin Hi g).mp hg)))]
                obtain ⟨g, hgH, hgHi⟩ : ∃ g ∈ H, g ∉ Hi := by
                  by_contra hnone
                  push Not at hnone
                  exact hHi_lt.ne (le_antisymm hHi_le hnone)
                exact ⟨g, (mem_subFin H g).mpr hgH, fun hg ↦ hgHi ((mem_subFin Hi g).mp hg)⟩
              have hlt_card : (Set.toFinset (α := G) Hi).card < (Set.toFinset (α := G) H).card := card_lt_card hsub_fin
              omega
            have hCi_lt : (C ∪ (Ai + Bi)).card + (Set.toFinset (α := G) Hi).card <
                (A ∩ B0).card + ((A ∪ B0) + Set.toFinset (α := G) Hi).card := by
              by_contra hge
              push Not at hge
              exact hCi_not_conv ⟨union_subset hC_sub hAiBi_sub, hC_ne.mono subset_union_left, hstab_Ci ▸ hge⟩
            have hCi_card : (C ∪ (Ai + Bi)).card = C.card + (Ai + Bi).card :=
              card_union_of_disjoint hdisj_i.symm
            have hCu_le : C.card + (Ai + Bi).card ≤ (A + B0).card :=
              hCi_card ▸ card_le_card (union_subset hC_sub hAiBi_sub)
            have hAi_le : Ai.card ≤ (Ai + Set.toFinset (α := G) Hi).card :=
              card_le_card fun x hx ↦ mem_add.mpr ⟨x, hx, 0, zero_mem_subFin Hi, add_zero x⟩
            have hBi_le : Bi.card ≤ (Bi + Set.toFinset (α := G) Hi).card :=
              card_le_card fun x hx ↦ mem_add.mpr ⟨x, hx, 0, zero_mem_subFin Hi, add_zero x⟩
            have hC_ineq' : (A ∩ B0).card + ((A ∪ B0) + Set.toFinset (α := G) H).card ≤ C.card + (Set.toFinset (α := G) H).card := hC_ineq
            have hind_i' : (Ai + Set.toFinset (α := G) Hi).card + (Bi + Set.toFinset (α := G) Hi).card ≤ (Ai + Bi).card + (Set.toFinset (α := G) Hi).card := hind_i
            have hg1 : ((A ∪ B0) + Set.toFinset (α := G) H).card + (Ai + Set.toFinset (α := G) Hi).card + (Bi + Set.toFinset (α := G) Hi).card <
                ((A ∪ B0) + Set.toFinset (α := G) Hi).card + (Set.toFinset (α := G) H).card := by omega
            have hg2 : ((A ∪ B0) + Set.toFinset (α := G) H).card + (A ∩ B0).card + Ai.card + Bi.card ≤
                (A + B0).card + (Set.toFinset (α := G) H).card + (Set.toFinset (α := G) Hi).card := by omega
            exact ⟨hsub_coset, hHi_lt, hind_i, hg1, hg2⟩
          obtain ⟨hsub1, hH1_lt, hind1, heq1_1, heq3_1⟩ :=
            hAiBi_prop A1 B1 hA1_ne hB1_ne inter_subset_left inter_subset_left
              (Or.inl ⟨inter_subset_right, inter_subset_right⟩)
          have hB2_ne : B2.Nonempty := by
            by_contra hB2_emp
            rw [not_nonempty_iff_eq_empty] at hB2_emp
            have hU_inter : (A ∪ B0) ∩ (a1 +ᵥ Set.toFinset (α := G) H) ⊆ A1 := by
              intro x hx
              rw [mem_inter] at hx
              rcases mem_union.mp hx.1 with hxA | hxB
              · exact mem_inter.mpr ⟨hxA, hx.2⟩
              · exfalso
                have hxB2 : x ∈ B2 := mem_inter.mpr ⟨hxB, hx.2⟩
                rw [hB2_emp] at hxB2
                simp at hxB2
            have hdiff := card_coset_diff_le hH1_lt.le (mem_union_left B0 ha1) inter_subset_right hU_inter
            change ((A ∪ B0) + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card + (Set.toFinset (α := G) H).card ≤
              ((A ∪ B0) + Set.toFinset (α := G) H).card + (A1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card at hdiff
            have hB1_pos : 1 ≤ (B1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card :=
              card_pos.mpr (hB1_ne.add (subFin_nonempty _))
            omega
          have hA2_ne : A2.Nonempty := by
            by_contra hA2_emp
            rw [not_nonempty_iff_eq_empty] at hA2_emp
            have hU_inter : (A ∪ B0) ∩ (b1 +ᵥ Set.toFinset (α := G) H) ⊆ B1 := by
              intro x hx
              rw [mem_inter] at hx
              rcases mem_union.mp hx.1 with hxA | hxB
              · exfalso
                have hxA2 : x ∈ A2 := mem_inter.mpr ⟨hxA, hx.2⟩
                rw [hA2_emp] at hxA2
                simp at hxA2
              · exact mem_inter.mpr ⟨hxB, hx.2⟩
            have hdiff := card_coset_diff_le hH1_lt.le (mem_union_right A hb1) inter_subset_right hU_inter
            change ((A ∪ B0) + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card + (Set.toFinset (α := G) H).card ≤
              ((A ∪ B0) + Set.toFinset (α := G) H).card + (B1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card at hdiff
            have hA1_pos : 1 ≤ (A1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card :=
              card_pos.mpr (hA1_ne.add (subFin_nonempty _))
            omega
          obtain ⟨hsub2, hH2_lt, hind2, heq1_2, heq3_2⟩ :=
            hAiBi_prop A2 B2 hA2_ne hB2_ne inter_subset_left inter_subset_left
              (Or.inr ⟨inter_subset_right, inter_subset_right⟩)
          have hcos_ne : a1 +ᵥ Set.toFinset (α := G) H ≠ b1 +ᵥ Set.toFinset (α := G) H := by
            intro heq
            have hU_inter : (A ∪ B0) ∩ (a1 +ᵥ Set.toFinset (α := G) H) ⊆ A1 ∪ B1 := by
              intro x hx
              rw [mem_inter] at hx
              rcases mem_union.mp hx.1 with hxA | hxB
              · exact mem_union_left B1 (mem_inter.mpr ⟨hxA, hx.2⟩)
              · exact mem_union_right A1 (mem_inter.mpr ⟨hxB, heq ▸ hx.2⟩)
            have hX_sub : A1 ∪ B1 ⊆ a1 +ᵥ Set.toFinset (α := G) H :=
              union_subset inter_subset_right (heq ▸ inter_subset_right)
            have hdiff := card_coset_diff_le hH1_lt.le (mem_union_left B0 ha1) hX_sub hU_inter
            have hun : (A1 ∪ B1) + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1)) =
                (A1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))) ∪ (B1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))) :=
              union_add
            have hun_le : ((A1 ∪ B1) + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card ≤
                (A1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card + (B1 + Set.toFinset (α := G) (AddAction.stabilizer G (A1 + B1))).card := by
              rw [hun]
              exact card_union_le _ _
            omega
          have hcos_disj : Disjoint (a1 +ᵥ Set.toFinset (α := G) H) (b1 +ᵥ Set.toFinset (α := G) H) := by
            rw [disjoint_left]
            intro x hx1 hx2
            apply hcos_ne
            obtain ⟨h1, hh1, rfl⟩ := mem_vadd_finset.mp hx1
            obtain ⟨h2, hh2, hx2'⟩ := mem_vadd_finset.mp hx2
            rw [mem_subFin] at hh1 hh2
            have heq_ab : a1 - b1 = h2 - h1 := by
              simp only [vadd_eq_add] at hx2'
              calc a1 - b1 = (a1 + h1) - b1 - h1 := by abel
                _ = (b1 + h2) - b1 - h1 := by rw [← hx2']
                _ = h2 - h1 := by abel
            ext y
            simp only [mem_vadd_finset, mem_subFin]
            constructor
            · rintro ⟨h, hh, rfl⟩
              refine ⟨h + (h2 - h1), H.add_mem hh (H.sub_mem hh2 hh1), ?_⟩
              simp only [vadd_eq_add]
              calc b1 + (h + (h2 - h1)) = (b1 + h) + (h2 - h1) := by abel
                _ = (b1 + h) + (a1 - b1) := by rw [← heq_ab]
                _ = a1 + h := by abel
            · rintro ⟨h, hh, rfl⟩
              refine ⟨h - (h2 - h1), H.sub_mem hh (H.sub_mem hh2 hh1), ?_⟩
              simp only [vadd_eq_add]
              calc a1 + (h - (h2 - h1)) = (a1 + h) - (h2 - h1) := by abel
                _ = (a1 + h) - (a1 - b1) := by rw [← heq_ab]
                _ = b1 + h := by abel
          have h2_1 := kneser_aux_coset_le (A ∪ B0) A1 B1 hH1_lt.le heq1_1
          have h2_2 := kneser_aux_coset_le (A ∪ B0) A2 B2 hH2_lt.le heq1_2
          have hAB0_not_conv : ¬ isConv (A + B0) := by
            intro hconv
            have hmem_all : A + B0 ∈ convs := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hconv⟩
            have hmin := hC_min (A + B0) hmem_all
            have hH_le1 : (Set.toFinset (α := G) H).card ≤ 1 := by
              change (Set.toFinset (α := G) H).card ≤ (Set.toFinset (α := G) (AddAction.stabilizer G (A + B0))).card at hmin
              rwa [hAB0_stab, card_addStab_bot] at hmin
            have hH_ge2 : 2 ≤ (Set.toFinset (α := G) H).card := by
              obtain ⟨g, hgH, hg0⟩ : ∃ g ∈ H, g ≠ 0 := by
                by_contra h0
                push Not at h0
                apply hH
                ext g
                simp only [AddSubgroup.mem_bot]
                exact ⟨h0 g, fun hg ↦ hg ▸ H.zero_mem⟩
              have hsub : ({(0 : G), g} : Finset G) ⊆ Set.toFinset (α := G) H := by
                intro x hx
                rcases mem_insert.mp hx with rfl | hx'
                · exact zero_mem_subFin H
                · rw [mem_singleton.mp hx']
                  exact (mem_subFin H g).mpr hgH
              have h2 : ({(0 : G), g} : Finset G).card = 2 := card_pair hg0.symm
              exact h2 ▸ card_le_card hsub
            omega
          have hAB0_lt : (A + B0).card + 1 < (A ∩ B0).card + (A ∪ B0).card := by
            by_contra hge
            push Not at hge
            apply hAB0_not_conv
            refine ⟨Subset.rfl, hA.add hB0_ne, ?_⟩
            rw [hAB0_stab, card_addStab_bot, add_subFin_bot]
            exact hge
          let S := (a1 +ᵥ Set.toFinset (α := G) H) \ (A1 ∪ B2)
          let T := (b1 +ᵥ Set.toFinset (α := G) H) \ (A2 ∪ B1)
          have hST_disj : Disjoint S T := disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hcos_disj)
          have hST_sub : S ∪ T ⊆ ((A ∪ B0) + Set.toFinset (α := G) H) \ (A ∪ B0) := by
            intro x hx
            rw [mem_sdiff]
            rcases mem_union.mp hx with hxS | hxT
            · rw [mem_sdiff] at hxS
              refine ⟨?_, fun hxU ↦ hxS.2 ?_⟩
              · obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hxS.1
                exact mem_add.mpr ⟨a1, mem_union_left B0 ha1, h, hh, (vadd_eq_add a1 h).symm⟩
              · rcases mem_union.mp hxU with hxA | hxB
                · exact mem_union_left B2 (mem_inter.mpr ⟨hxA, hxS.1⟩)
                · exact mem_union_right A1 (mem_inter.mpr ⟨hxB, hxS.1⟩)
            · rw [mem_sdiff] at hxT
              refine ⟨?_, fun hxU ↦ hxT.2 ?_⟩
              · obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hxT.1
                exact mem_add.mpr ⟨b1, mem_union_right A hb1, h, hh, (vadd_eq_add b1 h).symm⟩
              · rcases mem_union.mp hxU with hxA | hxB
                · exact mem_union_left B1 (mem_inter.mpr ⟨hxA, hxT.1⟩)
                · exact mem_union_right A2 (mem_inter.mpr ⟨hxB, hxT.1⟩)
          have hST_card : S.card + T.card + (A ∪ B0).card ≤ ((A ∪ B0) + Set.toFinset (α := G) H).card := by
            have hU_sub : A ∪ B0 ⊆ (A ∪ B0) + Set.toFinset (α := G) H :=
              fun x hx ↦ mem_add.mpr ⟨x, hx, 0, zero_mem_subFin H, add_zero x⟩
            have h1 := card_le_card hST_sub
            rw [card_union_of_disjoint hST_disj, card_sdiff_of_subset hU_sub] at h1
            have h2 := card_le_card hU_sub
            omega
          have ha_cov : (Set.toFinset (α := G) H).card ≤ S.card + A1.card + B2.card := by
            have hsub : a1 +ᵥ Set.toFinset (α := G) H ⊆ S ∪ (A1 ∪ B2) := fun x hx ↦ by
              by_cases hxU : x ∈ A1 ∪ B2
              · exact mem_union_right S hxU
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxU⟩)
            have hle := card_le_card hsub
            rw [card_vadd_finset] at hle
            have h1 : (S ∪ (A1 ∪ B2)).card ≤ S.card + (A1 ∪ B2).card := card_union_le _ _
            have h2 : (A1 ∪ B2).card ≤ A1.card + B2.card := card_union_le _ _
            omega
          have hb_cov : (Set.toFinset (α := G) H).card ≤ T.card + A2.card + B1.card := by
            have hsub : b1 +ᵥ Set.toFinset (α := G) H ⊆ T ∪ (A2 ∪ B1) := fun x hx ↦ by
              by_cases hxU : x ∈ A2 ∪ B1
              · exact mem_union_right T hxU
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxU⟩)
            have hle := card_le_card hsub
            rw [card_vadd_finset] at hle
            have h1 : (T ∪ (A2 ∪ B1)).card ≤ T.card + (A2 ∪ B1).card := card_union_le _ _
            have h2 : (A2 ∪ B1).card ≤ A2.card + B1.card := card_union_le _ _
            omega
          omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b73657dd57223390d5ed812b1198906457c957d6/proofs/Erdos360.erdos_360.R1.H4.R1.H3.R1.H1.lean#L871 (via LTS Wiki)
private lemma kneser_two {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + Set.toFinset (α := G) (AddAction.stabilizer G (A + B))).card + (B + Set.toFinset (α := G) (AddAction.stabilizer G (A + B))).card ≤
      (A + B).card + (Set.toFinset (α := G) (AddAction.stabilizer G (A + B))).card :=
  kneser_aux ((A + B).card + A.card) A B hA hB le_rfl
end Kneser


open Set Matroid Pointwise OMA.S_opg_bases_of_many_weights
open scoped Classical

section SumGrowth
variable {G : Type} [AddCommGroup G] [Finite G]

theorem sum_growth (U V : Set G) (hu : U.Nonempty) (hv : V.Nonempty)
    (hp : AddAction.stabilizer G (U + V) = ⊥) :
    U.ncard + V.ncard ≤ (U + V).ncard + 1 := by
  let _ := Fintype.ofFinite G
  have hk := kneser_two U.toFinset V.toFinset (toFinset_nonempty.mpr hu)
    (toFinset_nonempty.mpr hv)
  have hs : AddAction.stabilizer G (U.toFinset + V.toFinset) = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    rw [← hp]
    have h := congrArg (fun s : Finset G => (s : Set G))
      (AddAction.mem_stabilizer_iff.mp hg)
    apply AddAction.mem_stabilizer_iff.mpr
    simpa only [Finset.coe_vadd_finset, Finset.coe_add, coe_toFinset] using h
  rw [hs, add_subFin_bot, add_subFin_bot, card_addStab_bot, ← Set.toFinset_add] at hk
  simpa only [← Set.ncard_eq_toFinset_card'] using hk


end SumGrowth

/-!
## Restrictions, contractions and the geometry of six sums

-- Source: https://lefttosolve.com/api/submissions/5dd300e5e906a89983bd32a6
-- Credit: @GTXFerrari

The contraction and prime coset tools below are adapted from my earlier
reduction, which builds on @zebramaster's exchange and growth lemmas.
The application to six sums and the incidence argument are new here.
-/

section Restrict
variable {α G : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L84-L98 (via LTS Wiki)
/-- The same restriction preserves the rank of every union of weight fibres. -/
private theorem restrict_rank_preimage (M : Matroid α) (w : α → G) (R : Set α) (hR : R ⊆ M.E)
    (hspan : ∀ e ∈ M.E, e ∈ M.closure (R ∩ {a | w a = w e})) (Q : Set G) :
    (M ↾ R).eRk (w ⁻¹' Q) = M.eRk (w ⁻¹' Q) := by
  rw [restrict_eRk_eq', ← M.eRk_inter_ground (w ⁻¹' Q)]
  apply le_antisymm
  · exact M.eRk_mono (inter_subset_inter_right _ hR)
  · rw [← M.eRk_closure_eq (w ⁻¹' Q ∩ R)]
    apply M.eRk_mono
    rintro e ⟨heQ, heE⟩
    exact M.closure_subset_closure
      (show R ∩ {a | w a = w e} ⊆ w ⁻¹' Q ∩ R from fun a ha =>
        ⟨show w a ∈ Q from (show w a = w e from ha.2).symm ▸ heQ, ha.1⟩)
      (hspan e heE)

variable [Finite α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L26-L82 (via LTS Wiki)
private theorem restrict_weights [AddCommGroup G] (M : Matroid α) (w : α → G) (R : Set α) (hR : R ⊆ M.E)
    (hspan : ∀ e ∈ M.E, e ∈ M.closure (R ∩ {a | w a = w e})) :
    {g | ∃ B, (M ↾ R).IsBase B ∧ g = ∑ᶠ b ∈ B, w b} =
      {g | ∃ B, M.IsBase B ∧ g = ∑ᶠ b ∈ B, w b} := by
  classical
  have hRE : M.E ⊆ M.closure R := fun e he =>
    M.closure_subset_closure inter_subset_left (hspan e he)
  ext g
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hB' := (isBase_restrict_iff hR).mp hB
    exact ⟨B, hB'.indep.isBase_of_ground_subset_closure
      (hB'.closure_eq_closure.symm ▸ hRE), rfl⟩
  · intro hg
    let U : Set (Set α) := {B | M.IsBase B ∧ g = ∑ᶠ b ∈ B, w b}
    obtain ⟨B, hB, hmin⟩ := (toFinite U).exists_minimalFor (fun B => (B \ R).ncard) U hg
    have hBR : B ⊆ R := by
      intro e he
      by_contra heR
      have hecl : e ∉ M.closure (B \ {e}) := by
        intro h
        have hi := hB.1.indep.closure_inter_eq_self_of_subset (sdiff_subset (t := {e}))
        have hm : e ∈ M.closure (B \ {e}) ∩ B := ⟨h, he⟩
        rw [hi] at hm
        exact hm.2 rfl
      obtain ⟨f, hf, hfcl⟩ : ∃ f ∈ R ∩ {a | w a = w e}, f ∉ M.closure (B \ {e}) := by
        by_contra! h
        exact hecl (M.closure_subset_closure_of_subset_closure h (hspan e (hB.1.subset_ground he)))
      have hfB : f ∉ B := by
        intro hfB
        have hfe : f ≠ e := fun h => heR (h ▸ hf.1)
        exact hfcl (M.subset_closure (B \ {e}) (sdiff_subset.trans hB.1.subset_ground) (show f ∈ B \ {e} from ⟨hfB, hfe⟩))
      let B' := insert f (B \ {e})
      have hB' : B' ∈ U := by
        refine ⟨hB.1.exchange_base_of_notMem_closure he hfcl (hR hf.1), ?_⟩
        change g = ∑ᶠ b ∈ insert f (B \ {e}), w b
        have he' : e ∉ B \ {e} := by simp
        have hf' : f ∉ B \ {e} := fun h => hfB h.1
        rw [finsum_mem_insert _ hf' (toFinite _), show w f = w e from hf.2,
          ← finsum_mem_insert _ he' (toFinite _), insert_sdiff_singleton, insert_eq_of_mem he]
        exact hB.2
      have hlt : (B' \ R).ncard < (B \ R).ncard := by
        refine ncard_lt_ncard ?_ (toFinite _)
        refine ⟨?_, ?_⟩
        · rintro a ⟨ha, haR⟩
          rcases ha with rfl | haB
          · exact (haR hf.1).elim
          · exact ⟨haB.1, haR⟩
        · intro h
          have hm : e ∈ B' \ R := h ⟨he, heR⟩
          rcases hm.1 with h | h
          · exact heR (h.symm ▸ hf.1)
          · exact h.2 rfl
      exact (not_le_of_gt hlt) (hmin hB' hlt.le)
    exact ⟨B, (isBase_restrict_iff hR).mpr
      (hB.1.indep.isBasis_of_subset_of_subset_closure hBR
        (hB.1.closure_eq.symm ▸ hR)), hB.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L101-L132 (via LTS Wiki)
private theorem independent_fibre_restriction [AddCommGroup G] (M : Matroid α) (w : α → G)
    {V : Set α} (hV : M.Indep V) :
    ∃ R : Set α, R ⊆ M.E ∧ V ⊆ R ∧
      (∀ i ∈ M.E, i ∈ M.closure (R ∩ {a | w a = w i})) ∧
      (∀ g : G, (M ↾ R).Indep (R ∩ {a | w a = g})) ∧
      (M ↾ R).eRank = M.eRank ∧
      (∀ Q : Set G, (M ↾ R).eRk (w ⁻¹' Q) = M.eRk (w ⁻¹' Q)) ∧
      {g | ∃ B, (M ↾ R).IsBase B ∧ g = ∑ᶠ b ∈ B, w b} =
        {g | ∃ B, M.IsBase B ∧ g = ∑ᶠ b ∈ B, w b} := by
  classical
  choose I hI contains using fun g : G =>
    (hV.inter_left {a | w a = g}).subset_isBasis_of_subset
      (inter_subset_inter (Subset.rfl : {a | w a = g} ⊆ _) hV.subset_ground) inter_subset_right
  let R := ⋃ g, I g
  have vr : V ⊆ R := fun i m => mem_iUnion.mpr ⟨w i,contains (w i) ⟨rfl,m⟩⟩
  have hR : R ⊆ M.E := by
    intro e he
    obtain ⟨g, hg⟩ := mem_iUnion.mp he
    exact (hI g).subset hg |>.2
  have hEq (g : G) : R ∩ {a | w a = g} = I g := by
    ext e
    constructor
    · rintro ⟨heR, hew⟩
      obtain ⟨g', hg'⟩ := mem_iUnion.mp heR
      have h : g' = g := ((hI g').subset hg').1.symm.trans hew
      simpa [h] using hg'
    · exact fun he => ⟨mem_iUnion.mpr ⟨g, he⟩, ((hI g).subset he).1⟩
  have hs : ∀ e ∈ M.E, e ∈ M.closure (R ∩ {a | w a = w e}) := by
    intro e he
    rw [hEq]
    exact (hI (w e)).subset_closure ⟨rfl, he⟩
  refine ⟨R, hR, vr, hs, ?_, ?_, restrict_rank_preimage M w R hR hs, restrict_weights M w R hR hs⟩
  · intro g
    rw [hEq, restrict_indep_iff]
    exact ⟨(hI g).indep, fun e he => mem_iUnion.mpr ⟨g, he⟩⟩
  · simpa [eRk_univ_eq] using restrict_rank_preimage M w R hR hs Set.univ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L478-L506 (via LTS Wiki)
private theorem rank_sum_eq_card_ground [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) :
    (∑ᶠ g : G, ((M.eRk {a | w a = g}).toNat : ℤ)) = M.E.ncard := by
  classical
  let F : G → Set α := fun g => M.E ∩ {a | w a = g}
  have hu : (⋃ g, F g) = M.E := by
    ext a
    constructor
    · intro ha
      obtain ⟨g,hg⟩ := mem_iUnion.mp ha
      exact hg.1
    · intro ha
      exact mem_iUnion.mpr ⟨w a,ha,rfl⟩
  have hd : Pairwise (fun g j => Disjoint (F g) (F j)) := by
    intro g j hgj
    rw [Set.disjoint_left]
    intro a ha hb
    exact hgj (ha.2.symm.trans hb.2)
  have hcard := ncard_iUnion_of_finite (s := F) (fun _ => toFinite _) hd
  rw [hu] at hcard
  let _ := Fintype.ofFinite G
  simp_rw [finsum_eq_sum_of_fintype] at hcard ⊢
  rw [hcard]
  push_cast
  apply Finset.sum_congr rfl
  intro g _
  have h := (hi g).eRk_eq_encard
  rw [← M.eRk_inter_ground, inter_comm, h]
  rfl

end Restrict

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1.H2.lean#L1295-L1306 (via LTS Wiki)
private theorem contract_rank_add_one {E : Type*} (M : Matroid E) {e : E}
    (he : M.IsNonloop e) (X : Set E) (hX : X ⊆ (M ／ {e}).E) :
    (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  obtain ⟨I, hI⟩ := (M ／ {e}).exists_isBasis X hX
  have hsingle : M.Indep ({e} : Set E) := Matroid.indep_singleton.mpr he
  have hJ := hsingle.union_isBasis_union_of_contract_isBasis hI
  have hnot : e ∉ I := by
    have hg := hI.indep.subset_ground
    rw [Matroid.contract_ground] at hg
    exact fun h => (hg h).2 (Set.mem_singleton e)
  rw [← Set.union_singleton, hJ.eRk_eq_encard, hI.eRk_eq_encard,
    Set.union_singleton, Set.encard_insert_of_notMem hnot, add_comm]

section Exchange
variable {α G : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/finance-matroid-buyer-pricing.R1.H3.lean#L97-L138 (via LTS Wiki)
/-- Strong (symmetric) basis exchange for any matroid, proved in a few lines via
the fundamental circuit `M.fundCircuit f C` and the flat `M.closure (Z \ {f})`. -/
lemma strong_base_exchange {M : Matroid α} {Z C : Set α} (hZ : M.IsBase Z) (hC : M.IsBase C)
    {f : α} (hfZ : f ∈ Z) (hfC : f ∉ C) :
    ∃ e ∈ C \ Z, M.IsBase (insert f (C \ {e})) ∧ M.IsBase (insert e (Z \ {f})) := by
  have hfE : f ∈ M.E := hZ.subset_ground hfZ
  have hfcl : f ∈ M.closure C := by rw [hC.closure_eq]; exact hfE
  have hK : M.IsCircuit (M.fundCircuit f C) := hC.indep.fundCircuit_isCircuit hfcl hfC
  have hnot_sub : ¬ (M.fundCircuit f C \ {f} ⊆ M.closure (Z \ {f})) := by
    intro hsub
    have hf_mem : f ∈ M.closure (M.fundCircuit f C \ {f}) := hK.mem_closure_sdiff_singleton_of_mem
      (M.mem_fundCircuit f C)
    have hf_in_cl : f ∈ M.closure (Z \ {f}) :=
      M.closure_closure (Z \ {f}) ▸ M.closure_subset_closure hsub hf_mem
    have hnot : f ∉ M.closure (Z \ {f}) := by
      have hind : M.Indep (insert f (Z \ {f})) := by
        simpa [Set.insert_sdiff_singleton, hfZ] using hZ.indep
      exact ((hZ.indep.sdiff {f}).insert_indep_iff_of_notMem (by simp)).mp hind |>.2
    exact hnot hf_in_cl
  obtain ⟨e, ⟨heK, hef⟩, he_ncl⟩ := Set.not_subset.mp hnot_sub
  have heC : e ∈ C := by
    rcases M.fundCircuit_subset_insert f C heK with rfl | h
    · exact absurd rfl hef
    · exact h
  have heE : e ∈ M.E := hC.subset_ground heC
  have heZ : e ∉ Z := fun hz =>
    he_ncl (M.subset_closure (Z \ {f}) (by aesop_mat) ⟨hz, hef⟩)
  have hef' : e ≠ f := by simpa using hef
  have hC_swap : M.IsBase (insert f (C \ {e})) := by
    have hind : M.Indep (insert f C \ {e}) :=
      (hC.indep.mem_fundCircuit_iff hfcl hfC).mp heK
    have hbase := hC.exchange_isBase_of_indep' heC hfC hind
    rwa [← Set.insert_sdiff_singleton_comm hef'.symm] at hbase
  have hZ_swap : M.IsBase (insert e (Z \ {f})) := by
    have hind : M.Indep (insert e (Z \ {f})) :=
      ((hZ.indep.sdiff {f}).insert_indep_iff_of_notMem (by simp [heZ])).mpr ⟨heE, he_ncl⟩
    have hind' : M.Indep (insert e Z \ {f}) := by
      rwa [← Set.insert_sdiff_singleton_comm hef']
    have hbase := hZ.exchange_isBase_of_indep' hfZ heZ hind'
    rwa [← Set.insert_sdiff_singleton_comm hef'] at hbase
  exact ⟨e, ⟨heC, heZ⟩, hC_swap, hZ_swap⟩

end Exchange

variable {α G : Type} [AddCommGroup G]

/-- The Dyson transform carries a whole set of marked weights. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e6640f37c890d939323647e6fb02082cd5595a/proofs/opg-bases-of-many-weights.R1.H1.R1.H1.lean#L22-L72 (via LTS Wiki)
private lemma growth [Finite G] {S A B T : Set G} {U : Set G}
    (free : ∀ V : Set G, U ⊆ V → V ⊆ S → AddAction.stabilizer G V = ⊥)
    (hx : U ⊆ A) (hz : 0 ∈ B)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (sub : T ⊆ S) :
    A.ncard + B.ncard ≤ T.ncard + 1 := by
  induction h : B.ncard using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have at' : A ⊆ T := fun a ha => by simpa using add a ha 0 hz
    by_cases full : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A
    · have one : B ⊆ {0} := by
        intro b hb
        have inc : b +ᵥ A ⊆ A := by
          intro u hu
          obtain ⟨a,ha,rfl⟩ := mem_vadd_set.mp hu
          simpa [vadd_eq_add,add_comm] using full a ha b hb
        have eq : b +ᵥ A = A := by
          apply eq_of_subset_of_ncard_le inc
          change A.ncard ≤ ((fun a => b + a) '' A).ncard
          rw [ncard_image_of_injective A (fun _ _ e => add_left_cancel e)]
        have stab : b ∈ AddAction.stabilizer G A := AddAction.mem_stabilizer_iff.mpr eq
        rw [free A hx (at'.trans sub)] at stab
        exact AddSubgroup.mem_bot.mp stab
      have := ncard_le_ncard one
      rw [ncard_singleton] at this
      have := ncard_le_ncard at'
      omega
    push Not at full
    obtain ⟨e,he,b,hb,out⟩ := full
    let C := (fun y => e + y) '' B
    let D := {y ∈ B | e + y ∈ A}
    have small : D.ncard < n := by
      rw [← h]
      exact ncard_lt_ncard ⟨fun _ m => m.1,fun m => out (m hb).2⟩
    have hD : 0 ∈ D := ⟨hz,by simpa using he⟩
    have cl : ∀ u ∈ A ∪ C, ∀ v ∈ D, u + v ∈ T := by
      intro u hu v hv
      rcases hu with hu|⟨y,hy,rfl⟩
      · exact add _ hu _ hv.1
      · rw [add_right_comm]
        exact add _ hv.2 _ hy
    have l := ih _ small (A := A ∪ C) (B := D) (hx.trans subset_union_left) hD cl rfl
    have d : A ∩ C = (fun y => e + y) '' D := by
      ext z
      constructor
      · rintro ⟨m,y,hy,rfl⟩
        exact ⟨y,⟨hy,m⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨hy.2,y,hy.1,rfl⟩
    have c := ncard_union_add_ncard_inter A C
    have inj : Function.Injective (fun y : G => e+y) := fun _ _ r => add_left_cancel r
    rw [d,ncard_image_of_injective D inj,show C.ncard = B.ncard from ncard_image_of_injective B inj] at c
    omega

variable [Finite α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/opg-bases-of-many-weights.R1.H1.R1.H1.lean#L81-L107 (via LTS Wiki)
theorem changeWeight (M : Matroid α) (w : α → G) {e : α}
    {y g : G} (hy : y ∈ w e +ᵥ baseWeights (M ／ {e}) w)
    (hg : e ∈ M.closure (M.E ∩ {a | w a = g}))
    (he : M.Indep {e}) : y + (g - w e) ∈ baseWeights M w := by
  obtain ⟨z,⟨B,hB,rfl⟩,rfl⟩ := mem_vadd_set.mp hy
  obtain ⟨hD,hdis⟩ := he.contract_isBase_iff.mp hB
  rw [union_singleton] at hD
  have en : e ∉ B := disjoint_singleton_right.mp hdis
  have bad : e ∉ M.closure B := by
    intro h
    have hsub : B ⊆ insert e B := subset_insert _ _
    have hm : e ∈ M.closure B ∩ insert e B := ⟨h,mem_insert _ _⟩
    rw [hD.indep.closure_inter_eq_self_of_subset hsub] at hm
    exact en hm
  obtain ⟨f,hf,hout⟩ : ∃ f ∈ M.E ∩ {a | w a = g}, f ∉ M.closure B := by
    by_contra! none
    exact bad (M.closure_subset_closure_of_subset_closure (X := M.E ∩ {a | w a = g}) (fun a ha => none a ha) hg)
  have nf : f ∉ B := fun l => hout (M.subset_closure _ (hB.subset_ground.trans
    (by rw [contract_ground]; exact sdiff_subset)) l)
  have clear : insert e B \ {e} = B := by simp [en]
  have hb := hD.exchange_base_of_notMem_closure (mem_insert e B)
    (by rwa [clear] : f ∉ M.closure (insert e B \ {e})) hf.1
  rw [clear] at hb
  refine ⟨insert f B,hb,?_⟩
  rw [vadd_eq_add,finsum_mem_insert _ nf (toFinite _),show w f = g from hf.2]
  abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/opg-bases-of-many-weights.R1.H1.R1.H1.lean#L109-L126 (via LTS Wiki)
theorem loss (M : Matroid α) {e : α} (he : M.Indep {e}) (X : Set α) :
    ((M ／ {e}).eRk X).toNat + (if e ∈ M.closure (M.E ∩ X) then 1 else 0) =
    (M.eRk X).toNat := by
  have t := contract_rank_add_one M (indep_singleton.mp he)
    (X ∩ (M ／ {e}).E) inter_subset_right
  rw [eRk_inter_ground] at t
  have u : insert e (X ∩ (M ／ {e}).E) = insert e (M.E ∩ X) := by
    rw [contract_ground]
    ext a
    simp only [mem_insert_iff,mem_inter_iff,mem_sdiff,mem_singleton_iff]
    tauto
  rw [u] at t
  have fin : ∀ (N : Matroid α) (A : Set α), N.eRk A ≠ ⊤ := fun N A =>
    ne_top_of_le_ne_top (encard_ne_top_iff.mpr (Set.toFinite A)) (N.eRk_le_encard _)
  have tr := congrArg ENat.toNat t
  rw [ENat.toNat_add (fin _ _) (by simp),ENat.toNat_one] at tr
  have base : M.eRk (M.E ∩ X) = M.eRk X := by rw [inter_comm,eRk_inter_ground]
  by_cases h : e ∈ M.closure (M.E ∩ X)
  · rw [if_pos h,tr,← M.eRk_closure_eq (insert e _),M.closure_insert_eq_of_mem_closure h,
      M.eRk_closure_eq,base]
  rw [if_neg h,add_zero]
  rw [eRk_insert_eq_add_one (show e ∈ M.E \ M.closure (M.E ∩ X) from
    ⟨he.subset_ground (mem_singleton _),h⟩),base,
    ENat.toNat_add (fin _ _) (by simp),ENat.toNat_one] at tr
  omega

/-- Normalizing each weight fibre of the contraction removes
exactly one element per weight that spans the contracted point. -/
theorem contract_data [Finite G] (M : Matroid α) (w : α → G) {e : α} (he : M.Indep {e})
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) :
    ∀ {V : Set α}, (M ／ {e}).Indep V → ∃ N : Matroid α, V ⊆ N.E ∧ N = (M ／ {e}) ↾ N.E ∧
      (∀ x ∈ N.E, ∀ g, x ∈ M.closure (M.E ∩ {i | w i = g}) →
        x ∈ N.closure (N.E ∩ {i | w i = g})) ∧
      N.E ⊂ M.E ∧ (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
      baseWeights N w = baseWeights (M ／ {e}) w ∧
      N.eRank.toNat + 1 = M.eRank.toNat ∧
      N.E.ncard + {g | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard = M.E.ncard := by
  intro V hV
  obtain ⟨R,hR,vr,hs,hj,hr,hQ,hw⟩ := independent_fibre_restriction (M ／ {e}) w hV
  let N := (M ／ {e}) ↾ R
  have hj' : ∀ g, N.Indep (N.E ∩ {a | w a = g}) := hj
  have keep (x : α) (hx : x ∈ R) (g : G)
      (m : x ∈ M.closure (M.E ∩ {i | w i = g})) :
      x ∈ N.closure (N.E ∩ {i | w i = g}) := by
    change x ∈ ((M ／ {e}) ↾ R).closure (R ∩ {i | w i = g})
    rw [restrict_closure_eq _ inter_subset_left hR]
    refine ⟨?_,hx⟩
    have cl : x ∈ (M ／ {e}).closure ((M ／ {e}).E ∩ {i | w i = g}) := by
      rw [contract_closure_eq,contract_ground]
      have l := hR hx
      rw [contract_ground] at l
      refine ⟨M.closure_subset_closure ?_ m,l.2⟩
      rintro i ⟨u,v⟩
      by_cases eq : i = e
      · exact Or.inr eq
      exact Or.inl ⟨⟨u,eq⟩,v⟩
    refine (M ／ {e}).closure_subset_closure_of_subset_closure ?_ cl
    rintro i ⟨u,v⟩
    rw [← show w i = g from v]
    exact hs i u
  rw [contract_ground] at hR
  have sub : N.E ⊂ M.E := ⟨hR.trans sdiff_subset,fun incl =>
    (hR (incl (he.subset_ground (mem_singleton e)))).2 rfl⟩
  refine ⟨N,vr,rfl,keep,sub,hj',hw,?_,?_⟩
  · have c := contract_rank_add_one M (indep_singleton.mp he)
      (M ／ {e}).E Subset.rfl
    have ee := he.subset_ground (mem_singleton e)
    rw [eRk_ground,contract_ground,insert_sdiff_singleton,insert_eq_of_mem ee,eRk_ground] at c
    have ne : (M ／ {e}).eRank ≠ ⊤ := by
      obtain ⟨B,b⟩ := (M ／ {e}).exists_isBase
      rw [← b.encard_eq_eRank]
      exact encard_ne_top_iff.mpr (toFinite _)
    rw [show N.eRank = (M ／ {e}).eRank from hr,← c,ENat.toNat_add ne (by simp),ENat.toNat_one]
  let _ := Fintype.ofFinite G
  let C := {g | e ∈ M.closure (M.E ∩ {a | w a = g})}
  have step (g : G) :
      ((N.eRk {a | w a = g}).toNat : ℤ) + (if g ∈ C then 1 else 0) =
        ((M.eRk {a | w a = g}).toNat : ℤ) := by
    have m : N.eRk {a | w a = g} = (M ／ {e}).eRk {a | w a = g} := hQ {g}
    rw [m]
    have l := loss M he {a | w a = g}
    by_cases hc : g ∈ C
    · rw [if_pos hc]
      rw [if_pos (show e ∈ M.closure _ from hc)] at l
      exact_mod_cast l
    rw [if_neg hc]
    rw [if_neg (show e ∉ M.closure _ from hc)] at l
    exact_mod_cast l
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => step g)
  have a := rank_sum_eq_card_ground M w hi
  have b := rank_sum_eq_card_ground N w hj'
  rw [finsum_eq_sum_of_fintype] at a b
  rw [Finset.sum_add_distrib,a,b,Finset.sum_boole] at t
  have n : (Finset.univ.filter fun g => g ∈ C).card = C.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  rw [n] at t
  exact_mod_cast t

theorem contract_clean [Finite G] (M : Matroid α) (w : α → G) {e : α} (he : M.Indep {e})
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) :
    ∃ N : Matroid α, N.E ⊂ M.E ∧ (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
      baseWeights N w = baseWeights (M ／ {e}) w ∧
      N.eRank.toNat + 1 = M.eRank.toNat ∧
      N.E.ncard + {g | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard = M.E.ncard := by
  obtain ⟨N,_,_,_,h⟩ := contract_data M w he hi (M ／ {e}).empty_indep
  exact ⟨N,h⟩

theorem star_eq (M : Matroid α) (w : α → G) {e : α} (he : M.Indep {e}) :
    w e +ᵥ baseWeights (M ／ {e}) w =
    {g | ∃ B, M.IsBase B ∧ e ∈ B ∧ g = ∑ᶠ b ∈ B, w b} := by
  ext y
  constructor
  · intro hy
    obtain ⟨z,⟨B,hB,rfl⟩,rfl⟩ := mem_vadd_set.mp hy
    obtain ⟨b,d⟩ := he.contract_isBase_iff.mp hB
    rw [union_singleton] at b
    exact ⟨insert e B,b,mem_insert _ _,(finsum_mem_insert _ (disjoint_singleton_right.mp d)
      (toFinite _)).symm⟩
  rintro ⟨B,b,eb,rfl⟩
  have q : (M ／ {e}).IsBase (B \ {e}) := he.contract_isBase_iff.mpr
    ⟨by rw [union_singleton,insert_sdiff_singleton,insert_eq_of_mem eb]; exact b,disjoint_sdiff_left⟩
  refine mem_vadd_set.mpr ⟨_,⟨_,q,rfl⟩,?_⟩
  rw [vadd_eq_add,← finsum_mem_insert _ (by simp : e ∉ B \ {e}) (toFinite _),
    insert_sdiff_singleton,insert_eq_of_mem eb]


/-- In rank at most one, independent fibres distinguish all
ground elements and every singleton is a basis. -/
theorem rank_two [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    2 ≤ M.eRank.toNat := by
  by_contra! small
  obtain ⟨B,b⟩ := M.exists_isBase
  have n : 0 < (baseWeights M w).ncard :=
    (ncard_pos (toFinite _)).mpr ⟨_,B,b,rfl⟩
  have mono {I : Set α} (i : M.Indep I) : I.ncard ≤ 1 := by
    obtain ⟨C,c,h⟩ := indep_iff.mp i
    have r : C.ncard = M.eRank.toNat := by rw [← c.encard_eq_eRank]; rfl
    exact (ncard_le_ncard h).trans (by omega)
  have fib (g : G) := ncard_le_one_iff_subsingleton.mp (mono (hi g))
  have inj : M.E.InjOn w := by
    intro x hx y hy eq
    exact fib (w y) (show x ∈ M.E ∩ {a | w a = w y} from ⟨hx,eq⟩) ⟨hy,rfl⟩
  have point (x : α) (hx : x ∈ M.E) : M.IsBase {x} := by
    obtain ⟨C,c,h⟩ := indep_iff.mp (hi (w x))
    have xc : x ∈ C := h ⟨hx,rfl⟩
    have eq : C = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨xc,fun y hy => (ncard_le_one_iff_subsingleton.mp (mono c.indep)) hy xc⟩
    rwa [← eq]
  have inc : w '' M.E ⊆ baseWeights M w := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨{x},point x hx,by simp⟩
  have u := ncard_le_ncard inc
  rw [inj.ncard_image] at u
  obtain ⟨x,hx⟩ := (ncard_pos (toFinite M.E)).mp (by omega)
  have one : M.eRank.toNat = 1 := by rw [← (point x hx).encard_eq_eRank]; simp
  omega

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e6640f37c890d939323647e6fb02082cd5595a/reductions/opg-bases-of-many-weights.R1.H1.R1.lean#L107-L118 (via LTS Wiki)
theorem direction [Finite G] {U : Set G} (hU : AddAction.stabilizer G U ≠ ⊥) :
    ∃ a : G, (addOrderOf a).Prime ∧ ∀ x ∈ U, x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ U := by
  let H := AddAction.stabilizer G U
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (fun h => hU ((H.eq_bot_iff_card).mpr h))
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (G := H) p hdvd
  refine ⟨(a : G), by rwa [AddSubgroup.addOrderOf_coe, ha], fun x hx => vadd_set_subset_iff.mpr ?_⟩
  intro b hb
  have hperiod := AddAction.mem_stabilizer_iff.mp (AddSubgroup.zmultiples_le_of_mem a.property hb)
  rw [vadd_eq_add, add_comm, ← vadd_eq_add, ← hperiod]
  exact Set.vadd_mem_vadd_set hx

/-- Every basis through e has the same available prime direction.
The minimality assumption is used only on the cleaned contraction. -/
theorem star_period [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ N : Matroid α, N.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights N w ⊆ baseWeights M w) →
      (∀ g, N.Indep (N.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights N w) = ⊥ →
      N.E.ncard + 1 ≤ (baseWeights N w).ncard + N.eRank.toNat)
    (e : α) (h : e ∈ M.E) :
    ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B →
      (∑ᶠ b ∈ B, w b) +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w := by
  have he : M.Indep {e} := (hi (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
  let A := w e +ᵥ baseWeights (M ／ {e}) w
  let S := baseWeights M w
  have sa : A ⊆ S := by
    unfold A
    rw [star_eq M w he]
    rintro z ⟨B,b,_,hz⟩
    exact ⟨B,b,hz⟩
  by_cases per : ∃ U : Set G, A ⊆ U ∧ U ⊆ S ∧ AddAction.stabilizer G U ≠ ⊥
  · obtain ⟨U,u,v,s⟩ := per
    obtain ⟨a,p,ha⟩ := direction s
    refine ⟨a,p,fun B b eb => (ha _ (u ?_)).trans v⟩
    unfold A
    rw [star_eq M w he]
    exact ⟨B,b,eb,rfl⟩
  have free : ∀ U : Set G, A ⊆ U → U ⊆ S → AddAction.stabilizer G U = ⊥ :=
    fun U u v => Classical.byContradiction fun s => per ⟨U,u,v,s⟩
  obtain ⟨N,sub,hj,hw,hr,hc⟩ := contract_clean M w he hi
  have fa := free A Subset.rfl sa
  have ns : AddAction.stabilizer G (baseWeights N w) = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    rw [← fa]
    apply AddAction.mem_stabilizer_iff.mpr
    unfold A
    rw [← hw,vadd_comm t,AddAction.mem_stabilizer_iff.mp ht]
  have l := small N sub ⟨w e,by rw [hw]; exact sa⟩ hj ns
  let C := {g | e ∈ M.closure (M.E ∩ {a | w a = g})}
  let D := (fun g => g - w e) '' C
  have z : 0 ∈ D := ⟨w e,M.subset_closure _ inter_subset_left ⟨h,rfl⟩,sub_self _⟩
  have u := growth free (Subset.rfl : A ⊆ A) z (T := S) (by
    rintro y hy _ ⟨g,hg,rfl⟩
    exact changeWeight M w hy hg he) Subset.rfl
  have d : D.ncard = C.ncard :=
    ncard_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)
  have a : A.ncard = (baseWeights N w).ncard := by rw [hw]; exact ncard_vadd_set _ _
  rw [d,a] at u
  change _ + C.ncard = _ at hc
  unfold S at u
  omega

/-- In an aperiodic set no nonzero translation is available everywhere. -/
theorem missing {K : Type} [Finite K] [AddCommGroup K] {S : Set K}
    (hs : AddAction.stabilizer K S = ⊥) {a : K} (pa : (addOrderOf a).Prime) :
    ∃ y ∈ S, y + a ∉ S := by
  by_contra! h
  have e : a +ᵥ S = S := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · exact vadd_set_subset_iff.mpr (fun y hy => by simpa only [vadd_eq_add, add_comm] using h y hy)
    exact (ncard_vadd_set _ _).ge
  have m := AddAction.mem_stabilizer_iff.mpr e
  rw [hs,AddSubgroup.mem_bot] at m
  exact pa.ne_one (AddMonoid.addOrderOf_eq_one_iff.mpr m)

/-- Minimize the ground set, allowing only translates of subsets of
the original spectrum. This works with a fixed label function. -/
theorem minimal {K : Type} [AddCommGroup K] (M : Matroid α) (w : α → K)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer K (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    ∃ N : Matroid α, N.E ⊆ M.E ∧ (∃ t : K, t +ᵥ baseWeights N w ⊆ baseWeights M w) ∧
      (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
      AddAction.stabilizer K (baseWeights N w) = ⊥ ∧
      (baseWeights N w).ncard + N.eRank.toNat ≤ N.E.ncard ∧
      ∀ L : Matroid α, L.E ⊂ N.E → (∃ t : K, t +ᵥ baseWeights L w ⊆ baseWeights N w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer K (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat := by
  let P (n : ℕ) := ∃ N : Matroid α, N.E.ncard = n ∧ N.E ⊆ M.E ∧
    (∃ t : K, t +ᵥ baseWeights N w ⊆ baseWeights M w) ∧
    (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
    AddAction.stabilizer K (baseWeights N w) = ⊥ ∧
    (baseWeights N w).ncard + N.eRank.toNat ≤ N.E.ncard
  have ex : ∃ n, P n := ⟨_,M,rfl,Subset.rfl,⟨0,by simp⟩,hi,aper,bad⟩
  obtain ⟨N,ne,sub,⟨t,ht⟩,i,a,b⟩ := Nat.find_spec ex
  refine ⟨N,sub,⟨t,ht⟩,i,a,b,?_⟩
  rintro L ss ⟨u,hu⟩ j s
  by_contra! h
  have le : (baseWeights L w).ncard + L.eRank.toNat ≤ L.E.ncard := by omega
  have inc : (t+u) +ᵥ baseWeights L w ⊆ baseWeights M w := by
    rw [← vadd_eq_add t u, vadd_assoc]
    exact (vadd_set_subset_vadd_set_iff.mpr hu).trans ht
  exact Nat.find_min ex (ne ▸ ncard_lt_ncard ss : L.E.ncard < Nat.find ex)
    ⟨_,rfl,ss.1.trans sub,⟨_,inc⟩,j,s,le⟩


/-- If the target inequality fails, every base B has another weight y
that can be obtained while retaining any one specified member of B.
The realizing base may depend on the member. -/
theorem common_gain [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    {B : Set α} (b : M.IsBase B) :
    ∃ y ∈ baseWeights M w, y ≠ (∑ᶠ i ∈ B, w i) ∧
      ∀ e ∈ B, ∃ C, M.IsBase C ∧ e ∈ C ∧ y = ∑ᶠ i ∈ C, w i := by
  let _ := Fintype.ofFinite G
  let x := ∑ᶠ i ∈ B, w i
  let S := baseWeights M w
  have hx : x ∈ S := ⟨B,b,rfl⟩
  have rank : B.ncard = M.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
  have two := rank_two M w hi bad
  obtain ⟨e₀,h₀⟩ := (ncard_pos (toFinite B)).mp (by omega)
  let _ : Nonempty α := ⟨e₀⟩
  by_contra! none
  have omitOne (y : G) (hy : y ∈ S \ {x}) :
      ∃ e ∈ B, ∀ C, M.IsBase C → e ∈ C → y ≠ ∑ᶠ i ∈ C, w i := by
    exact none y hy.1 hy.2
  choose! f hf miss using omitOne
  let A := fun g : G => (M.E \ B) ∩ {a | w a = g}
  let D := fun g : G => (S \ {x}) ∩ {y | y-x + w (f y) = g}
  have count (g : G) : (A g).ncard ≤ (D g).ncard := by
    let F := M.E ∩ {a | w a = g}
    obtain ⟨C,c,fc,sub⟩ := (hi g).exists_isBase_subset_spanning
      (b.spanning_of_superset (show B ⊆ B ∪ F from subset_union_left)
        (union_subset b.subset_ground inter_subset_left)) subset_union_right
    have cmp : A g ⊆ C \ B := fun a h => ⟨fc ⟨h.1.1,h.2⟩,h.1.2⟩
    have sz : (C \ B).ncard = (B \ C).ncard :=
      congrArg ENat.toNat (c.encard_sdiff_comm b)
    let v := fun i => x + (g - w i)
    have pivot (i : α) (ib : i ∈ B \ C) :
        v i ∈ S \ {x} ∧ f (v i) = i := by
      obtain ⟨j,hj,_,swap⟩ := strong_base_exchange b c ib.1 ib.2
      have jg : w j = g := ((sub hj.1).resolve_left hj.2).2
      have ig : w i ≠ g := fun eq => ib.2 (fc ⟨b.subset_ground ib.1,eq⟩)
      have eq : v i = ∑ᶠ a ∈ insert j (B \ {i}), w a := by
        have sp : x = w i + ∑ᶠ a ∈ B \ {i}, w a := by
          rw [← finsum_mem_insert _ (by simp : i ∉ B \ {i}) (toFinite _),
            insert_sdiff_singleton,insert_eq_of_mem ib.1]
        have jn : j ∉ B \ {i} := fun h => hj.2 h.1
        unfold v
        rw [sp,finsum_mem_insert _ jn (toFinite _),jg]
        abel
      have yi : v i ∈ S \ {x} := by
        refine ⟨⟨_,swap,eq⟩,fun h => ig ?_⟩
        have m : x + (g-w i) = x := h
        exact (sub_eq_zero.mp (add_left_cancel (m.trans (add_zero _).symm))).symm
      refine ⟨yi,?_⟩
      by_contra h
      exact miss _ yi _ swap (Or.inr ⟨hf _ yi,h⟩) eq
    refine (ncard_le_ncard cmp).trans (sz.le.trans ?_)
    apply ncard_le_ncard_of_injOn v
    · intro i ib
      obtain ⟨m,t⟩ := pivot i ib
      refine ⟨m,show v i - x + w (f (v i)) = g from ?_⟩
      rw [t]
      unfold v
      abel
    · intro i ib j jb eq
      exact (pivot i ib).2.symm.trans ((congrArg f eq).trans (pivot j jb).2)
  have partition {Z : Type} [Finite Z] (T : Set Z) (l : Z → G) :
      T.ncard = ∑ g : G, (T ∩ {i | l i = g}).ncard := by
    let W := fun g : G => T ∩ {i | l i = g}
    have all : (⋃ g, W g) = T := by
      ext a
      simp [W]
    have dis : Pairwise (Function.onFun Disjoint W) :=
      fun i j h => disjoint_left.mpr fun a ai aj => h (ai.2.symm.trans aj.2)
    have card := ncard_iUnion_of_finite (s := W) (fun _ => toFinite _) dis
    rw [all,finsum_eq_sum_of_fintype] at card
    exact card
  have le : (M.E \ B).ncard ≤ (S \ {x}).ncard := by
    rw [partition (M.E \ B) w,partition (S \ {x}) (fun y => y-x + w (f y))]
    exact Finset.sum_le_sum fun g _ => count g
  have a := ncard_sdiff_add_ncard_of_subset b.subset_ground
  have d := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hx)
  rw [ncard_singleton] at d
  change S.ncard + M.eRank.toNat ≤ M.E.ncard at bad
  omega

/-- A nonzero member of a subgroup of prime order generates it,
with no restriction on the ambient group. -/
theorem generate [Finite G] {a d : G} (p : (addOrderOf a).Prime) (ne : d ≠ 0)
    (m : d ∈ AddSubgroup.zmultiples a) :
    AddSubgroup.zmultiples d = AddSubgroup.zmultiples a := by
  have eq := ((Nat.dvd_prime p).mp (addOrderOf_dvd_of_mem_zmultiples m)).resolve_left
    (mt AddMonoid.addOrderOf_eq_one_iff.mp ne)
  exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem m)
    (by rw [Nat.card_zmultiples,Nat.card_zmultiples,eq])

theorem swap_sum (w : α → G) {B : Set α} {i j : α} (hi : i ∈ B) (hj : j ∉ B) :
    (∑ᶠ t ∈ insert j (B \ {i}), w t) = (∑ᶠ t ∈ B, w t) + (w j - w i) := by
  have sp : (∑ᶠ t ∈ B, w t) = w i + ∑ᶠ t ∈ B \ {i}, w t := by
    rw [← finsum_mem_insert _ (by simp : i ∉ B \ {i}) (toFinite _),
      insert_sdiff_singleton,insert_eq_of_mem hi]
  rw [sp,finsum_mem_insert _ (by simp [hj] : j ∉ B \ {i}) (toFinite _)]
  abel

/-- The fundamental circuit of e over a base in a different coset
is supported, apart from e, on one coset of labels. -/
theorem face_span {M : Matroid α} (w : α → G) {e : α} (he : e ∈ M.E)
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    (hy : y ∈ baseWeights M w) (out : y - x ∉ H) :
    e ∈ M.closure (M.E ∩ {i | x + (w i - w e) - y ∈ H}) := by
  obtain ⟨Z,z,rfl⟩ := hy
  have ez : e ∉ Z := fun h => out (line Z z h)
  have sp : e ∈ M.closure Z := by rw [z.closure_eq]; exact he
  have cir := z.indep.fundCircuit_isCircuit sp ez
  refine M.closure_subset_closure (X := M.fundCircuit e Z \ {e}) ?_
    (cir.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit _ _))
  rintro f ⟨hf,nf⟩
  have n : f ≠ e := nf
  have fz : f ∈ Z := (mem_insert_iff.mp (M.fundCircuit_subset_insert e Z hf)).resolve_left n
  have b := z.exchange_isBase_of_indep' fz ez ((z.indep.mem_fundCircuit_iff sp ez).mp hf)
  rw [← Set.insert_sdiff_singleton_comm n.symm] at b
  have l := line _ b (mem_insert _ _)
  rw [swap_sum w fz ez] at l
  refine ⟨z.subset_ground fz, ?_⟩
  change x + (w f - w e) - (∑ᶠ t ∈ Z, w t) ∈ H
  rw [show x + (w f - w e) - (∑ᶠ t ∈ Z, w t) =
    -((∑ᶠ t ∈ Z, w t) + (w e - w f) - x) by abel]
  exact H.neg_mem l

omit [Finite α] in
/-- A basis of the restriction can replace the chosen basis of X
in any extension, independently of the complementary basis. -/
theorem face_join {M : Matroid α} {X I J C : Set α} (i : M.IsBasis I X)
    (j : M.IsBasis J X) (c : (M ／ J).IsBase C) : M.IsBase (I ∪ C) ∧ Disjoint C X := by
  obtain ⟨b,d⟩ := j.indep.contract_isBase_iff.mp c
  have cl (a : α) (ha : a ∈ C) : X ⊆ M.closure ((C ∪ J) \ {a}) := by
    apply j.subset_closure.trans
    apply M.closure_subset_closure
    intro f hf
    exact ⟨Or.inr hf,fun eq => disjoint_left.mp d ha (by rwa [← (show f = a from eq)])⟩
  have dx : Disjoint C X := disjoint_left.mpr fun a ha h =>
    b.indep.notMem_closure_sdiff_of_mem (Or.inl ha) (cl a ha h)
  refine ⟨?_,dx⟩
  have ic : M.Indep (I ∪ C) := by
    rw [i.indep.union_indep_iff_forall_notMem_closure_right
      (b.indep.subset (show C ⊆ C ∪ J from subset_union_left))]
    rintro a ⟨ha,_⟩ h
    apply b.indep.notMem_closure_sdiff_of_mem (Or.inl ha)
    refine M.closure_subset_closure_of_subset_closure ?_ h
    rintro t (ht | ⟨ht,nt⟩)
    · exact cl a ha (i.subset ht)
    exact M.subset_closure _ ((sdiff_subset).trans b.subset_ground) ⟨Or.inl ht,nt⟩
  apply ic.isBase_of_ground_subset_closure
  rw [← b.closure_eq]
  apply M.closure_subset_closure_of_subset_closure
  apply union_subset
  · exact subset_union_right.trans (M.subset_closure _ ic.subset_ground)
  exact (j.subset.trans i.subset_closure).trans (M.closure_subset_closure subset_union_left)

/-- The sum of the two minor spectra belongs to the section at y. -/
theorem face_add {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {X J : Set α} (hX : X ⊆ M.E) (ne : e ∉ X) (sp : e ∈ M.closure X)
    (labels : ∀ f ∈ X, x + (w f - w e) - y ∈ H) (j : M.IsBasis J X)
    {u v : G} (hu : u ∈ baseWeights (M ↾ X) w) (hv : v ∈ baseWeights (M ／ J) w) :
    u + v ∈ baseWeights M w ∧ u + v - y ∈ H := by
  obtain ⟨I,b,rfl⟩ := hu
  obtain ⟨C,c,rfl⟩ := hv
  have i := (isBase_restrict_iff hX).mp b
  obtain ⟨l,d⟩ := face_join i j c
  have sum := finsum_mem_union (f := w) (d.mono_right i.subset).symm (toFinite _) (toFinite _)
  rw [← sum]
  refine ⟨⟨_,l,rfl⟩,?_⟩
  have avoid {B} (base : M.IsBase B) (incl : I ⊆ B) : e ∉ B := by
    intro eb
    apply base.indep.notMem_closure_sdiff_of_mem eb
    rw [← i.closure_eq_closure] at sp
    refine M.closure_subset_closure ?_ sp
    exact fun a ha => ⟨incl ha,fun eq => ne ((show a = e from eq) ▸ i.subset ha)⟩
  have el := avoid l subset_union_left
  obtain ⟨Z,z,ez⟩ := he.exists_isBase_superset
  obtain ⟨f,hf,t,_⟩ := strong_base_exchange z l (ez (mem_singleton e)) el
  have fi : f ∈ I := by
    by_contra no
    apply avoid t _ (mem_insert e _)
    exact fun a ha => Or.inr ⟨Or.inl ha,fun eq => no ((show a = f from eq) ▸ ha)⟩
  have m := line _ t (mem_insert e _)
  rw [swap_sum w hf.1 el] at m
  rw [show (∑ᶠ a ∈ I ∪ C, w a) - y =
    ((∑ᶠ a ∈ I ∪ C, w a) + (w e - w f) - x) + (x + (w f - w e) - y) by abel]
  exact H.add_mem m (labels f (i.subset fi))

/-- Outside this label class, contracting J cannot cost more within
any single fibre than contracting e. -/
theorem face_lift {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {J : Set α} (j : M.Indep J) (labels : ∀ f ∈ J, x + (w f - w e) - y ∈ H)
    {g : G} (hg : x + (g - w e) - y ∉ H)
    {I : Set α} (i : (M ／ {e}).Indep I) (ig : ∀ f ∈ I, w f = g) :
    (M ／ J).Indep I := by
  obtain ⟨di,t⟩ := he.contract_indep_iff.mp i
  have dj : Disjoint I J := by
    refine disjoint_left.mpr fun a ha h => hg ?_
    rw [← ig a ha]
    exact labels a h
  obtain ⟨B,b,sub⟩ := t.exists_isBase_superset
  have ib : I ⊆ B := subset_union_left.trans sub
  have eb : e ∈ B := sub (Or.inr rfl)
  have cl (a : α) (ha : a ∈ I) : J ⊆ M.closure (B \ {a}) := by
    intro f hf
    by_contra no
    have ea : e ≠ a := fun eq => disjoint_singleton_right.mp di (eq ▸ ha)
    have ex := b.exchange_base_of_notMem_closure (ib ha) no (j.subset_ground hf)
    have ef : e ∈ insert f (B \ {a}) := Or.inr ⟨eb,ea⟩
    have nf : f ∉ B := fun h => no (M.subset_closure _
      (sdiff_subset.trans b.subset_ground) ⟨h,fun eq => disjoint_left.mp dj ha ((show f = a from eq) ▸ hf)⟩)
    have step := H.sub_mem (line _ ex ef) (line _ b eb)
    rw [swap_sum w (ib ha) nf, sub_sub_sub_cancel_right, add_sub_cancel_left, ig a ha] at step
    apply hg
    rw [show x + (g - w e) - y = (x + (w f - w e) - y) - (w f - g) by abel]
    exact H.sub_mem (labels f hf) step
  refine j.contract_indep_iff.mpr ⟨dj,?_⟩
  rw [union_comm,j.union_indep_iff_forall_notMem_closure_right (b.indep.subset ib)]
  rintro a ⟨ha,_⟩ h
  apply b.indep.notMem_closure_sdiff_of_mem (ib ha)
  refine M.closure_subset_closure_of_subset_closure (union_subset (cl a ha) ?_) h
  exact fun f hf => M.subset_closure _ (sdiff_subset.trans b.subset_ground) ⟨ib hf.1,hf.2⟩

omit [Finite α] [AddCommGroup G] in
theorem face_indep {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) {X : Set α} (hX : X ⊆ M.E) :
    ∀ g, (M ↾ X).Indep ((M ↾ X).E ∩ {a | w a = g}) :=
  fun g => restrict_indep_iff.mpr
    ⟨(hi g).subset (fun _ ha => ⟨hX ha.1,ha.2⟩), inter_subset_left⟩

/-- Count the ground set by fibres. Those in X are counted in the
restriction. Every other fibre contributes its rank in the cleaned
contraction, with a possible extra unit only if it spans e. -/
theorem face_count [Finite G] {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {X J : Set α} (hx : ∀ i, i ∈ X ↔ i ∈ M.E ∧ x + (w i - w e) - y ∈ H)
    (j : M.IsBasis J X) {N : Matroid α} (hn : ∀ g, N.Indep (N.E ∩ {a | w a = g}))
    (r : ∀ g, N.eRk {a | w a = g} = (M ／ J).eRk {a | w a = g}) :
    M.E.ncard ≤ X.ncard + N.E.ncard +
      {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard := by
  let D := {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}
  let _ := Fintype.ofFinite G
  have step (g : G) : ((M.eRk {a | w a = g}).toNat : ℤ) ≤
      (((M ↾ X).eRk {a | w a = g}).toNat : ℤ) + ((N.eRk {a | w a = g}).toNat : ℤ)
        + (if g ∈ D then 1 else 0) := by
    let F := {a | w a = g}
    by_cases hg : x + (g - w e) - y ∈ H
    · have sub : F ∩ M.E ⊆ F ∩ X := fun a ha =>
        ⟨ha.1,(hx a).mpr ⟨ha.2, by rwa [show w a = g from ha.1]⟩⟩
      have eq : (M ↾ X).eRk F = M.eRk F := by
        rw [restrict_eRk_eq',← M.eRk_inter_ground F]
        exact le_antisymm (M.eRk_mono (inter_subset_inter_right _ j.subset_ground)) (M.eRk_mono sub)
      rw [show (M ↾ X).eRk {a | w a = g} = M.eRk {a | w a = g} from eq]
      split <;> omega
    obtain ⟨I,i⟩ := (M ／ {e}).exists_isBasis (F ∩ (M ／ {e}).E) inter_subset_right
    have li := face_lift w he H x y line j.indep
      (fun f h => ((hx f).mp (j.subset h)).2) hg i.indep (fun f h => (i.subset h).1)
    have le : (M ／ {e}).eRk F ≤ N.eRk F := by
      rw [show N.eRk F = (M ／ J).eRk F from r g,← (M ／ {e}).eRk_inter_ground F,
        ← i.encard_eq_eRk]
      exact li.encard_le_eRk_of_subset (i.subset.trans inter_subset_left)
    have l := ENat.toNat_le_toNat le (ne_top_of_le_ne_top
      (encard_ne_top_iff.mpr (Set.toFinite F)) (N.eRk_le_encard _))
    have d := loss M he F
    by_cases hc : e ∈ M.closure (M.E ∩ F)
    · rw [if_pos (show g ∈ D from ⟨hg,hc⟩)]
      rw [if_pos hc] at d
      unfold F at *
      omega
    rw [if_neg (show g ∉ D from fun h => hc h.2)]
    rw [if_neg hc] at d
    unfold F at *
    omega
  have t := Finset.sum_le_sum (s := Finset.univ) (fun g _ => step g)
  have m := rank_sum_eq_card_ground M w hi
  have a := rank_sum_eq_card_ground (M ↾ X) w (face_indep w hi j.subset_ground)
  have n := rank_sum_eq_card_ground N w hn
  rw [finsum_eq_sum_of_fintype] at m a n
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,m,a,n,Finset.sum_boole] at t
  have card : (Finset.univ.filter fun g => g ∈ D).card = D.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  rw [card,restrict_ground_eq] at t
  exact_mod_cast t

/-- A proper section of a prime cyclic coset has no nonempty periodic
subset. The same conclusion holds for every subset of the section. -/
theorem section_free [Finite G] {S U : Set G} {a y : G} (p : (addOrderOf a).Prime)
    (miss : y + a ∉ S) (nonempty : U.Nonempty)
    (sub : U ⊆ {z | z ∈ S ∧ z - y ∈ AddSubgroup.zmultiples a}) :
    AddAction.stabilizer G U = ⊥ := by
  by_contra per
  obtain ⟨d,pd,m⟩ := direction per
  obtain ⟨z,hz⟩ := nonempty
  let H := AddSubgroup.zmultiples a
  have zd : z + d ∈ U := vadd_set_subset_iff.mp (m z hz)
    (show d ∈ AddSubgroup.zmultiples d from ⟨1,one_zsmul _⟩)
  have diff := H.sub_mem (sub zd).2 (sub hz).2
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at diff
  have nd : d ≠ 0 := fun h => pd.ne_one (AddMonoid.addOrderOf_eq_one_iff.mpr h)
  have ma : y + a - z ∈ AddSubgroup.zmultiples d := by
    rw [generate p nd diff,show y + a - z = a - (z - y) by abel]
    exact H.sub_mem (show a ∈ H from ⟨1,one_zsmul _⟩) (sub hz).2
  have hy : z + (y + a - z) ∈ U := vadd_set_subset_iff.mp (m z hz) ma
  rw [show z + (y + a - z) = y + a by abel] at hy
  exact miss (sub hy).1

/-- Translate one spectrum into the section, and the other to contain
zero. The marked growth estimate then has no periodic obstruction. -/
theorem section_growth [Finite G] {A B T : Set G}
    (free : ∀ U : Set G, U.Nonempty → U ⊆ T → AddAction.stabilizer G U = ⊥)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.ncard + B.ncard ≤ T.ncard + 1 := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hm : b + a ∈ b +ᵥ A := vadd_mem_vadd_set ha
  have hz : (0 : G) ∈ (-b) +ᵥ B := mem_vadd_set.mpr ⟨_,hb,neg_add_cancel _⟩
  have h := growth (S := T) (T := T) (A := b +ᵥ A)
    (U := b +ᵥ A) (fun V u v => free V ⟨_,u hm⟩ v) Subset.rfl hz (by
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      change b + i + (-b + j) ∈ T
      rw [show b + i + (-b + j) = i + j by abel]
      exact add _ hi _ hj) Subset.rfl
  rwa [ncard_vadd_set,ncard_vadd_set] at h

theorem section_factor [Finite G] {A B T : Set G}
    (free : ∀ U : Set G, U.Nonempty → U ⊆ T → AddAction.stabilizer G U = ⊥)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (ha : A.Nonempty) (hb : B.Nonempty) :
    AddAction.stabilizer G A = ⊥ ∧ ∃ t : G, t +ᵥ A ⊆ T := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have sub : b +ᵥ A ⊆ T := vadd_set_subset_iff.mpr fun x hx => by
    rw [vadd_eq_add,add_comm]
    exact add x hx b hb
  refine ⟨eq_bot_iff.mpr ?_,b,sub⟩
  intro t ht
  have h := free _ ⟨_,vadd_mem_vadd_set ha⟩ sub
  rw [← h]
  apply AddAction.mem_stabilizer_iff.mpr
  rw [vadd_comm t,AddAction.mem_stabilizer_iff.mp ht]

theorem face_rank {M : Matroid α} {X J : Set α} (j : M.IsBasis J X) :
    (M ↾ X).eRank.toNat + (M ／ J).eRank.toNat = M.eRank.toNat := by
  obtain ⟨C,c⟩ := (M ／ J).exists_isBase
  obtain ⟨b,d⟩ := j.indep.contract_isBase_iff.mp c
  have a := (isBase_restrict_iff j.subset_ground).mpr j
  rw [← a.encard_eq_eRank,← c.encard_eq_eRank,← b.encard_eq_eRank,add_comm]
  exact (ncard_union_eq d).symm

/-- Distinct labels spanning e outside the selected class give
distinct weights outside the selected section. -/
theorem face_outside [Finite G] {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    {x : G} (star : x ∈ w e +ᵥ baseWeights (M ／ {e}) w) (y : G) (H : AddSubgroup G) :
    {z | z ∈ baseWeights M w ∧ z - y ∈ H}.ncard +
      {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard ≤
    (baseWeights M w).ncard := by
  let T := {z | z ∈ baseWeights M w ∧ z - y ∈ H}
  let D := {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}
  let f : G → G := fun g => x + (g - w e)
  have inj : Function.Injective f := fun _ _ h => sub_left_inj.mp (add_left_cancel h)
  have d : Disjoint T (f '' D) := by
    rw [disjoint_left]
    rintro _ h ⟨g,hg,rfl⟩
    exact hg.1 h.2
  change T.ncard + D.ncard ≤ _
  rw [← ncard_image_of_injective D inj,← ncard_union_eq d]
  refine ncard_le_ncard (union_subset (fun _ h => h.1) ?_)
  rintro _ ⟨g,hg,rfl⟩
  exact changeWeight M w star hg.2 he

/-- A thin star forces every nonempty different section to contain
a periodic subset. The two smaller instances are the restriction to
one coset of labels and a cleaned complementary contraction. -/
theorem section_period [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ L : Matroid α, L.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights L w ⊆ baseWeights M w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat)
    {e : α} (he : M.Indep {e}) {x : G} (star : x ∈ w e +ᵥ baseWeights (M ／ {e}) w)
    (H : AddSubgroup G) (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {y : G} (hy : y ∈ baseWeights M w) (out : y - x ∉ H) :
    ∃ U : Set G, U.Nonempty ∧ U ⊆ {z | z ∈ baseWeights M w ∧ z - y ∈ H} ∧
      AddAction.stabilizer G U ≠ ⊥ := by
  by_contra! free
  let X := M.E ∩ {i | x + (w i - w e) - y ∈ H}
  let T := {z | z ∈ baseWeights M w ∧ z - y ∈ H}
  have ee := he.subset_ground (mem_singleton e)
  have nx : e ∉ X := by
    intro m
    have h : x + (w e - w e) - y ∈ H := m.2
    rw [sub_self,add_zero] at h
    exact out (by rw [← neg_sub x y]; exact H.neg_mem h)
  have sp : e ∈ M.closure X := face_span w ee H x y line hy out
  have hX : X ⊆ M.E := inter_subset_left
  obtain ⟨J,j⟩ := M.exists_isBasis X hX
  obtain ⟨R,hR,_,_,i,r,q,l⟩ := independent_fibre_restriction (M ／ J) w (M ／ J).empty_indep
  let N := (M ／ J) ↾ R
  have nj : J.Nonempty := by
    by_contra empty
    rw [← j.closure_eq_closure,not_nonempty_iff_eq_empty.mp empty] at sp
    exact he.notMem_closure_sdiff_of_mem (mem_singleton e) (by simpa using sp)
  have sub : N.E ⊂ M.E := by
    rw [contract_ground] at hR
    obtain ⟨a,ha⟩ := nj
    exact ⟨hR.trans sdiff_subset,fun incl => (hR (incl (hX (j.subset ha)))).2 ha⟩
  have nw : baseWeights N w = baseWeights (M ／ J) w := l
  have add : ∀ a ∈ baseWeights (M ↾ X) w, ∀ b ∈ baseWeights N w, a + b ∈ T := by
    rw [nw]
    exact fun _ ha _ hb => face_add w he H x y line hX nx sp (fun _ h => h.2) j ha hb
  have nonempty (L : Matroid α) : (baseWeights L w).Nonempty := by
    obtain ⟨B,b⟩ := L.exists_isBase
    exact ⟨_,B,b,rfl⟩
  have one := nonempty (M ↾ X)
  have two := nonempty N
  obtain ⟨fa,a,sa⟩ := section_factor free add one two
  obtain ⟨fb,b,sb⟩ := section_factor free
    (fun v hv u hu => by rw [add_comm]; exact add u hu v hv) two one
  have ts : T ⊆ baseWeights M w := fun _ h => h.1
  have ma := small (M ↾ X) ⟨hX,fun h => nx (h ee)⟩ ⟨a,sa.trans ts⟩ (face_indep w hi hX) fa
  have ni : ∀ g, N.Indep (N.E ∩ {a | w a = g}) := i
  have mb := small N sub ⟨b,sb.trans ts⟩ ni fb
  have grow := section_growth free add one two
  have count := face_count w he hi H x y line (X := X) (fun _ => Iff.rfl) j ni (fun g => q {g})
  have outer := face_outside w he star y H
  have rank := face_rank j
  rw [restrict_ground_eq] at ma
  rw [show N.eRank = (M ／ J).eRank from r] at mb
  omega

/-- The full cosets through x and y form a union of known size
contained in the set of all points on full cosets. -/
theorem pair_size [Finite G] {S : Set G} {a x y : G}
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (dy : y-x ∉ AddSubgroup.zmultiples a) :
    let H := (AddSubgroup.zmultiples a : Set G)
    ((x +ᵥ H) ∪ (y +ᵥ H)).ncard = 2 * addOrderOf a ∧
    (x +ᵥ H) ∪ (y +ᵥ H) ⊆ {z : G | z +ᵥ H ⊆ S} := by
  let H := AddSubgroup.zmultiples a
  let L := fun v : G => v +ᵥ (H : Set G)
  have size (v : G) : (L v).ncard = addOrderOf a := by
    unfold L
    rw [ncard_vadd_set,← Nat.card_coe_set_eq]
    exact Nat.card_zmultiples a
  have diff {u v : G} (h : u ∈ L v) : u-v ∈ H := by
    obtain ⟨i,hi,rfl⟩ := mem_vadd_set.mp h
    rwa [vadd_eq_add,add_sub_cancel_left]
  have d : Disjoint (L x) (L y) := by
    refine disjoint_left.mpr fun u i j => dy ?_
    rw [show y-x = (u-x) - (u-y) by abel]
    exact H.sub_mem (diff i) (diff j)
  have sub {v : G} (h : L v ⊆ S) : L v ⊆ {z | L z ⊆ S} := by
    intro u i t j
    apply h
    have m : t-v ∈ H := by
      rw [show t-v = (t-u) + (u-v) by abel]
      exact H.add_mem (diff j) (diff i)
    exact mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩
  refine ⟨?_,union_subset (sub hx) (sub hy)⟩
  change (L x ∪ L y).ncard = _
  rw [ncard_union_eq d,size,size,two_mul]

/-- At each ground element there is a common prime direction for
all bases through the element. From any one of them another such
base can be chosen in a different coset. -/
theorem thick_star [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ L : Matroid α, L.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights L w ⊆ baseWeights M w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat)
    (e : α) (h : e ∈ M.E) :
    ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B →
      (∑ᶠ i ∈ B, w i) +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w ∧
        ∃ C, M.IsBase C ∧ e ∈ C ∧
          (∑ᶠ i ∈ C, w i) - (∑ᶠ i ∈ B, w i) ∉ AddSubgroup.zmultiples a := by
  obtain ⟨a,p,f⟩ := star_period M w hi bad small e h
  refine ⟨a,p,fun B b eb => ⟨f B b eb,?_⟩⟩
  by_contra! line
  let x := ∑ᶠ i ∈ B, w i
  let H := AddSubgroup.zmultiples a
  have he : M.Indep {e} := (hi (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
  have star : x ∈ w e +ᵥ baseWeights (M ／ {e}) w := by
    rw [star_eq M w he]
    exact ⟨_,b,eb,rfl⟩
  obtain ⟨y,hy,miss⟩ := missing aper p
  have out : y - x ∉ H := by
    intro m
    have n := H.add_mem m (show a ∈ H from ⟨1,one_zsmul _⟩)
    exact miss (f B b eb (mem_vadd_set.mpr ⟨_,n,by change x + (y - x + a) = y + a; abel⟩))
  obtain ⟨U,u,sub,per⟩ := section_period w hi bad small he star H line hy out
  exact per (section_free p miss u sub)

/-- If the two exhibited cosets do not exhaust all full cosets
then a third one is disjoint from both. -/
theorem third_coset [Finite G] {S : Set G} {a x y : G}
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (dy : y-x ∉ AddSubgroup.zmultiples a) :
    let H := (AddSubgroup.zmultiples a : Set G)
    let F := {u : G | u +ᵥ H ⊆ S}
    F = (x +ᵥ H) ∪ (y +ᵥ H) ∨ 3 * addOrderOf a ≤ F.ncard := by
  let H := (AddSubgroup.zmultiples a : Set G)
  let F := {u : G | u +ᵥ H ⊆ S}
  let P := (x +ᵥ H) ∪ (y +ᵥ H)
  obtain ⟨c,s⟩ := pair_size hx hy dy
  by_cases h : F ⊆ P
  · exact Or.inl (h.antisymm s)
  obtain ⟨z,hz,out⟩ := not_subset.mp h
  have sep {v : G} (n : z ∉ v +ᵥ H) : Disjoint (v +ᵥ H) (z +ᵥ H) := by
    apply disjoint_left.mpr
    intro u i j
    obtain ⟨b,hb,rfl⟩ := mem_vadd_set.mp i
    obtain ⟨k,hk,eq⟩ := mem_vadd_set.mp j
    rw [vadd_eq_add,vadd_eq_add] at eq
    have m : z-v ∈ H := by
      rw [show z-v = b-k by rw [show z = v+b-k from (sub_eq_iff_eq_add.mpr eq.symm).symm]; abel]
      exact (AddSubgroup.zmultiples a).sub_mem hb hk
    exact n (mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩)
  have d : Disjoint P (z +ᵥ H) :=
    disjoint_union_left.mpr ⟨sep (fun e => out (Or.inl e)),sep (fun e => out (Or.inr e))⟩
  have dz : z-x ∉ AddSubgroup.zmultiples a :=
    fun m => out (Or.inl (mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩))
  have sub : z +ᵥ H ⊆ F := subset_union_right.trans (pair_size hx hz dz).2
  have le := ncard_le_ncard (union_subset s sub)
  have card : H.ncard = addOrderOf a := (Nat.card_coe_set_eq H).symm.trans (Nat.card_zmultiples a)
  rw [ncard_union_eq d,c,ncard_vadd_set,card] at le
  right
  change 2 * addOrderOf a + addOrderOf a ≤ F.ncard at le
  change 3 * addOrderOf a ≤ F.ncard
  omega


namespace SmallNullity
variable [Finite G]

/-- Two parallel full cosets need at least two further points in an
aperiodic spectrum if every point is on a repeated prime coset. -/
theorem two_extra {S : Set G} (aper : AddAction.stabilizer G S = ⊥)
    (cover : ∀ x ∈ S, ∃ b y : G, (addOrderOf b).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧
      y +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧ y-x ∉ AddSubgroup.zmultiples b)
    {a u v : G} (p : (addOrderOf a).Prime)
    (hu : u +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hv : v +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (n : v-u ∉ AddSubgroup.zmultiples a) :
    2 * addOrderOf a + 2 ≤ S.ncard := by
  obtain ⟨x,hx,miss⟩ := missing aper p
  let A := AddSubgroup.zmultiples a
  let F := {z : G | z +ᵥ (A : Set G) ⊆ S}
  have ax : a ∈ A := ⟨1,one_zsmul _⟩
  have nx : x ∉ F := fun m => miss (vadd_set_subset_iff.mp m ax)
  have sub : F ⊆ S \ {x} := fun z m =>
    ⟨m (mem_vadd_set.mpr ⟨0,A.zero_mem,add_zero z⟩), fun eq => nx ((show z = x from eq) ▸ m)⟩
  obtain ⟨eq,i⟩ := pair_size hu hv n
  have lower : 2 * addOrderOf a ≤ F.ncard := eq.ge.trans (ncard_le_ncard i)
  by_contra! h
  have c := ncard_sdiff_singleton_add_one hx
  have le := ncard_le_ncard sub
  have all : S \ {x} ⊆ F := (eq_of_subset_of_ncard_le sub (by omega)).symm.subset
  obtain ⟨b,y,q,xb,yb,d⟩ := cover x hx
  let B := AddSubgroup.zmultiples b
  have bb : b ∈ B := ⟨1,one_zsmul _⟩
  have nb : b ≠ 0 := fun z => q.ne_one (AddMonoid.addOrderOf_eq_one_iff.mpr z)
  have fx : x+b ∈ F := all ⟨vadd_set_subset_iff.mp xb bb, by simp [nb]⟩
  have ba : b ∉ A := by
    intro m
    have w : a-b ∈ A := A.sub_mem ax m
    exact miss (fx (mem_vadd_set.mpr ⟨_,w,by rw [vadd_eq_add]; abel⟩))
  have full (k : G) (hk : k ∈ B) : y+k ∈ F := by
    apply all
    refine ⟨vadd_set_subset_iff.mp yb hk,fun z => d ?_⟩
    rw [← (show y+k = x from z),show y - (y + k) = -k by abel]
    exact B.neg_mem hk
  have fy : y ∈ F := by simpa using full 0 B.zero_mem
  have dy : y+b-y ∉ A := by rwa [add_sub_cancel_left]
  have exactPair : F = (y +ᵥ (A : Set G)) ∪ ((y+b) +ᵥ (A : Set G)) :=
    (third_coset (x := y) (y := y+b) (a := a) (S := S) fy (full b bb) dy).resolve_right
      (fun h' => by change 3 * addOrderOf a ≤ F.ncard at h'; have := p.two_le; omega)
  have impossible (k : G) (hk : k ∈ B) (m : x+b ∈ (y+k) +ᵥ (A : Set G)) : False := by
    obtain ⟨j,hj,e⟩ := mem_vadd_set.mp m
    rw [vadd_eq_add] at e
    have f := full (k-b) (B.sub_mem hk bb)
    have t := A.add_mem hj ax
    apply miss
    exact f (mem_vadd_set.mpr ⟨_,t,by rw [vadd_eq_add]; rw [show x = y+k+j-b from
      (eq_sub_iff_add_eq.mpr e.symm)]; abel⟩)
  rw [exactPair] at fx
  rcases fx with r | r
  · exact impossible 0 B.zero_mem (by simpa using r)
  exact impossible b bb r

/-- Aperiodicity supplies two genuinely distinct directions. The
larger prime order, even if the two orders agree, costs two full
cosets plus at least two points. -/
theorem size_of_cover {S : Set G} (aper : AddAction.stabilizer G S = ⊥)
    (cover : ∀ x ∈ S, ∃ b y : G, (addOrderOf b).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧
      y +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧ y-x ∉ AddSubgroup.zmultiples b)
    (nonempty : S.Nonempty) :
    ∃ a b : G, (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧
      a ∉ AddSubgroup.zmultiples b ∧ 2 * addOrderOf a + 2 ≤ S.ncard ∧
      2 * addOrderOf b + 2 ≤ S.ncard := by
  obtain ⟨u,hu⟩ := nonempty
  obtain ⟨a,_,p,i,j,d⟩ := cover u hu
  obtain ⟨x,hx,miss⟩ := missing aper p
  obtain ⟨b,_,q,k,l,e⟩ := cover x hx
  exact ⟨a,b,p,q,fun m => miss (vadd_set_subset_iff.mp k m),
    two_extra aper cover p i j d,two_extra aper cover q k l e⟩



theorem obstruction (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    ∃ a b : G, (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧
      a ∉ AddSubgroup.zmultiples b ∧
      2 * addOrderOf a + 2 ≤ (baseWeights M w).ncard ∧
      2 * addOrderOf b + 2 ≤ (baseWeights M w).ncard := by
  obtain ⟨N,_,⟨t,sub⟩,ni,ns,nb,small⟩ := minimal M w hi aper bad
  have r := rank_two N w ni nb
  let S := baseWeights N w
  have cover : ∀ x ∈ S, ∃ b y : G, (addOrderOf b).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧
      y +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧ y-x ∉ AddSubgroup.zmultiples b := by
    rintro x ⟨B,z,rfl⟩
    have m : B.ncard = N.eRank.toNat := by rw [← z.encard_eq_eRank]; rfl
    obtain ⟨e,eb⟩ := (ncard_pos (toFinite B)).mp (by omega)
    obtain ⟨a,p,f⟩ := thick_star w ni ns nb small e (z.subset_ground eb)
    obtain ⟨i,C,c,ec,d⟩ := f B z eb
    exact ⟨a,_,p,i,(f C c ec).1,d⟩
  obtain ⟨B,z⟩ := N.exists_isBase
  obtain ⟨a,b,p,q,m,u,v⟩ := size_of_cover ns cover ⟨_,B,z,rfl⟩
  have le := ncard_le_ncard sub
  rw [ncard_vadd_set] at le
  exact ⟨a,b,p,q,m,u.trans le,v.trans le⟩

theorem seven (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (uniq : ∀ a b : G, addOrderOf a = 2 → addOrderOf b = 2 → a = b)
    (size : M.E.ncard ≤ M.eRank.toNat + 7) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  by_contra! h
  obtain ⟨a,b,p,q,m,u,v⟩ := obstruction M w hi aper (by omega)
  have hp := p.two_le
  have hq := q.two_le
  have eq := uniq a b (by omega) (by omega)
  exact m (by rw [eq]; exact ⟨1,one_zsmul _⟩)


omit [Finite G] in
lemma Paired.sub {S X : Set G} (h : (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S)) : X ⊆ S := by
  obtain ⟨_,_,_,m⟩ := h.2
  exact fun x hx => ((m x).mp hx).1

omit [Finite G] in
lemma Paired.flip {S X : Set G} {a : G} (aa : a+a = 0)
    (m : ∀ x, x ∈ X ↔ x ∈ S ∧ x+a ∈ S) {x : G} (h : x ∈ X) : x+a ∈ X := by
  obtain ⟨i,j⟩ := (m _).mp h
  exact (m _).mpr ⟨j,by rwa [add_assoc,aa,add_zero]⟩

lemma paired_of_lines {S : Set G} (aper : AddAction.stabilizer G S = ⊥)
    (sz : S.ncard = 6) {a x y : G} (p : (addOrderOf a).Prime)
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (d : y-x ∉ AddSubgroup.zmultiples a) :
    let X := {z : G | z +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S) := by
  let H := AddSubgroup.zmultiples a
  let F := {z : G | z +ᵥ (H : Set G) ⊆ S}
  have z : (0 : G) ∈ H := H.zero_mem
  have t : a ∈ H := ⟨1,one_zsmul _⟩
  obtain ⟨b,hb,out⟩ := missing aper p
  have s : F ⊂ S := by
    refine ⟨fun i h => h (mem_vadd_set.mpr ⟨0,z,add_zero i⟩),fun m => ?_⟩
    exact out (vadd_set_subset_iff.mp (m hb) t)
  obtain ⟨eq,sub⟩ := pair_size hx hy d
  have lo : 2 * addOrderOf a ≤ F.ncard := eq.ge.trans (ncard_le_ncard sub)
  have lt := ncard_lt_ncard s
  have pp := p.two_le
  have two : addOrderOf a = 2 := by omega
  have full : F = (x +ᵥ (H : Set G)) ∪ (y +ᵥ (H : Set G)) :=
    (third_coset hx hy d).resolve_right (fun h => by
      change 3 * addOrderOf a ≤ F.ncard at h
      omega)
  have nz : a ≠ 0 := fun e => p.ne_one (AddMonoid.addOrderOf_eq_one_iff.mpr e)
  have aa := addOrderOf_nsmul_eq_zero a
  rw [two,two_smul] at aa
  have h : (H : Set G) = {0,a} := by
    apply Eq.symm
    refine eq_of_subset_of_ncard_le (insert_subset z (singleton_subset_iff.mpr t)) ?_
    have size : (H : Set G).ncard = 2 :=
      (Nat.card_coe_set_eq (H : Set G)).symm.trans ((Nat.card_zmultiples a).trans two)
    rw [size,(ncard_eq_two.mpr ⟨0,a,nz.symm,rfl⟩ : ({0,a} : Set G).ncard = 2)]
  change (F.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ F ↔ u ∈ S ∧ u+a ∈ S)
  refine ⟨by rw [full]; exact eq.trans (by omega),a,nz,aa,fun i => ⟨fun m =>
    ⟨s.1 m,vadd_set_subset_iff.mp m t⟩,?_⟩⟩
  rintro ⟨i₀,ia⟩
  change i +ᵥ (H : Set G) ⊆ S
  rw [h]
  refine vadd_set_subset_iff.mpr ?_
  intro j hj
  rcases mem_insert_iff.mp hj with rfl | hj
  · simpa using i₀
  rw [mem_singleton_iff.mp hj]
  exact ia

/-- If a complete a-pair lay in both supports, its translate by b
would fill the other two slots. The two supports would be equal. -/
lemma outside {S X Y : Set G} (x : (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S)) (y : (Y.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ Y ↔ u ∈ S ∧ u+a ∈ S))
    (ne : X ≠ Y) {a : G} (nz : a ≠ 0) (aa : a+a = 0)
    (m : ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S) {u : G} (hu : u ∈ X ∩ Y) :
    u+a ∉ Y := by
  intro hy
  obtain ⟨b,nb,bb,n⟩ := y.2
  have ab : a ≠ b := fun e => ne (by ext i; rw [m,n,e])
  have un : u+a ≠ u := by simpa using nz
  have ub : u+b ≠ u := by simpa using nb
  have unb : u+a ≠ u+b := fun h => ab (add_left_cancel h)
  have un' : u+a+b ≠ u := fun h => ab (by
    have := congrArg (· + b) h
    rw [add_assoc (u+a),bb,add_zero] at this
    exact add_left_cancel this)
  have sub : {u,u+a,u+b,u+a+b} ⊆ Y := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hu.2,hy,Paired.flip bb n hu.2,Paired.flip bb n hy⟩
  have card : ({u,u+a,u+b,u+a+b} : Set G).ncard = 4 := by
    rw [ncard_insert_of_notMem (by simp [Ne.symm un,Ne.symm ub,Ne.symm un']),
        ncard_insert_of_notMem (by simp [unb,nb]),
        ncard_insert_of_notMem (by simp [nz]),ncard_singleton]
  have eq := eq_of_subset_of_ncard_le sub (by rw [y.1,card])
  apply ne
  apply Eq.symm
  refine eq_of_subset_of_ncard_le ?_ (by rw [x.1,y.1])
  rw [← eq]
  have lift : u+b ∈ X := (m _).mpr ⟨(Paired.sub y) (Paired.flip bb n hu.2),
    by rw [add_right_comm]; exact (Paired.sub y) (Paired.flip bb n hy)⟩
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨hu.1,Paired.flip aa m hu.1,lift,by rw [add_right_comm]; exact Paired.flip aa m lift⟩

lemma geometry {S X Y : Set G} (sz : S.ncard = 6) (x : (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S)) (y : (Y.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ Y ↔ u ∈ S ∧ u+a ∈ S))
    (ne : X ≠ Y) : (X ∩ Y).ncard = 2 ∧ X ∪ Y = S := by
  obtain ⟨a,nz,aa,m⟩ := x.2
  have inj : (X ∩ Y).ncard ≤ (X \ (X ∩ Y)).ncard := by
    refine ncard_le_ncard_of_injOn (fun z => z+a) (fun z hz =>
      ⟨Paired.flip aa m hz.1,fun h => outside x y ne nz aa m hz h.2⟩) ?_
    exact fun _ _ _ _ h => add_right_cancel h
  have sub := union_subset (Paired.sub x) (Paired.sub y)
  have m₁ := ncard_sdiff_add_ncard_of_subset (inter_subset_left : X ∩ Y ⊆ X)
  have m₂ := ncard_union_add_ncard_inter X Y
  have m₃ := ncard_le_ncard sub
  have m₄ := x.1
  have m₅ := y.1
  exact ⟨by omega,eq_of_subset_of_ncard_le sub (by omega)⟩

lemma no_three {S X Y Z : Set G} (sz : S.ncard = 6)
    (x : (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S)) (y : (Y.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ Y ↔ u ∈ S ∧ u+a ∈ S)) (z : (Z.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ Z ↔ u ∈ S ∧ u+a ∈ S))
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) :
    Disjoint (X ∩ Y) Z := by
  have a := (geometry sz x y xy).1
  have b := (geometry sz x z xz).2
  have c := (geometry sz y z yz).2
  have eq : S \ Z = X ∩ Y := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · rintro t ⟨s,n⟩
      exact ⟨(show t ∈ X ∪ Z from b.symm ▸ s).resolve_right n,
        (show t ∈ Y ∪ Z from c.symm ▸ s).resolve_right n⟩
    have u := ncard_sdiff_add_ncard_of_subset (Paired.sub z)
    have v := z.1
    omega
  rw [← eq]
  exact disjoint_sdiff_left

lemma transfer {S X Y : Set G} (x : (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S)) (y : (Y.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ Y ↔ u ∈ S ∧ u+a ∈ S))
    (ne : X ≠ Y) (two : (X ∩ Y).ncard = 2)
    {d : G} (mv : ∀ u ∈ X ∩ Y, u+d ∈ X ∩ Y) :
    ∀ t ∈ X, t+d ∈ X := by
  obtain ⟨a,nz,aa,m⟩ := x.2
  let U := X ∩ Y
  have sub : a +ᵥ U ⊆ X := vadd_set_subset_iff.mpr fun u hu =>
    by rw [vadd_eq_add,add_comm]; exact Paired.flip aa m hu.1
  have dis : Disjoint U (a +ᵥ U) := by
    apply disjoint_left.mpr
    intro t h e
    obtain ⟨u,hu,rfl⟩ := mem_vadd_set.mp e
    rw [vadd_eq_add,add_comm] at h
    exact outside x y ne nz aa m hu h.2
  have eq : X = U ∪ (a +ᵥ U) := by
    refine (eq_of_subset_of_ncard_le (union_subset inter_subset_left sub) ?_).symm
    rw [ncard_union_eq dis,ncard_vadd_set,x.1,show U.ncard = 2 from two]
  intro t ht
  rw [eq] at ht
  rcases ht with h | e
  · exact (mv t h).1
  obtain ⟨u,hu,rfl⟩ := mem_vadd_set.mp e
  rw [vadd_eq_add,add_assoc]
  exact sub (vadd_mem_vadd_set (mv u hu))

/-- Two different supports cannot supply complementary exchanges
for all pairs of their exclusive points. -/
lemma no_mix {S X Y : Set G} (sz : S.ncard = 6) (aper : AddAction.stabilizer G S = ⊥)
    (x : (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ S ∧ u+a ∈ S)) (y : (Y.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ Y ↔ u ∈ S ∧ u+a ∈ S)) (ne : X ≠ Y)
    (mix : ∀ i ∈ X \ Y, ∀ j ∈ Y \ X, ∃ k ∈ X ∩ Y, ∃ l ∈ X ∩ Y, i+j = k+l) :
    False := by
  obtain ⟨two,all⟩ := geometry sz x y ne
  obtain ⟨u,v,_,pair⟩ := ncard_eq_two.mp two
  have i : u ∈ X ∩ Y := pair.symm ▸ mem_insert u {v}
  have j : v ∈ X ∩ Y := pair.symm ▸ (show v ∈ ({u,v} : Set G) from Or.inr rfl)
  obtain ⟨a,na,aa,m⟩ := x.2
  obtain ⟨b,nb,bb,n⟩ := y.2
  have ab : a ≠ b := fun e => ne (by ext z; rw [m,n,e])
  obtain ⟨k,hk,l,hl,eq⟩ := mix (u+a) ⟨Paired.flip aa m i.1, outside x y ne na aa m i⟩
    (v+b) ⟨Paired.flip bb n j.2,outside y x ne.symm nb bb n ⟨j.2,j.1⟩⟩
  let d := a+b
  have dd : d+d = 0 := by
    unfold d
    rw [add_add_add_comm,aa,bb,zero_add]
  have nd : d ≠ 0 := by
    intro h
    apply ab
    exact add_right_cancel (h.trans bb.symm)
  rw [add_add_add_comm u a v b] at eq
  have flip {z t : G} (e : z+d = t) : t+d = z := by rw [← e,add_assoc,dd,add_zero]
  have uv : u+d = v := by
    rw [pair] at hk hl
    simp only [mem_insert_iff,mem_singleton_iff] at hk hl
    rcases hk with e|e <;> rcases hl with r|r <;> subst k l
    · exact flip (add_left_cancel (by rw [← add_assoc]; exact eq : u + (v+d) = u+u))
    · exact (nd (add_left_cancel (eq.trans (add_zero _).symm))).elim
    · rw [add_comm v u] at eq
      exact (nd (add_left_cancel (eq.trans (add_zero _).symm))).elim
    · exact add_right_cancel (by rw [add_right_comm]; exact eq : (u+d)+v = v+v)
  have mv : ∀ z ∈ X ∩ Y, z+d ∈ X ∩ Y := by
    rw [pair]
    simp only [mem_insert_iff,mem_singleton_iff]
    rintro z (rfl | rfl)
    · exact Or.inr uv
    exact Or.inl (flip uv)
  have mv' : ∀ z ∈ Y ∩ X, z+d ∈ Y ∩ X := by rw [inter_comm]; exact mv
  have td : d +ᵥ S ⊆ S := by
    refine vadd_set_subset_iff.mpr fun z hz => ?_
    rw [vadd_eq_add,add_comm]
    rw [← all] at hz
    rcases hz with h | h
    · exact (Paired.sub x) (transfer x y ne two mv z h)
    exact (Paired.sub y) (transfer y x ne.symm (by rwa [inter_comm]) mv' z h)
  have f := eq_of_subset_of_ncard_le td (ncard_vadd_set d S).ge
  have per := AddAction.mem_stabilizer_iff.mpr f
  rw [aper,AddSubgroup.mem_bot] at per
  exact nd per

-- Source: https://lefttosolve.com/api/submissions/26e805d9138021c3e55a857d
-- Credit: @GTXFerrari
omit [Finite G] in
/-- Two disjoint bases have a complementary pair of mixed bases
preserving their total weight. Each of the new bases meets both old ones. -/
theorem mixed_exchange {M : Matroid α} (w : α → G)
    {B C : Set α} (b : M.IsBase B) (c : M.IsBase C) (d : Disjoint B C)
    (r : 2 ≤ M.eRank.toNat) :
    ∃ X Y, M.IsBase X ∧ M.IsBase Y ∧
      ((X ∩ B).Nonempty ∧ (X ∩ C).Nonempty) ∧
      ((Y ∩ B).Nonempty ∧ (Y ∩ C).Nonempty) ∧
      (∑ᶠ i ∈ B, w i) + (∑ᶠ i ∈ C, w i) = (∑ᶠ i ∈ X, w i) + (∑ᶠ i ∈ Y, w i) := by
  have two {Z} (z : M.IsBase Z) : 2 ≤ Z.ncard := by
    rw [← z.encard_eq_eRank] at r
    exact r
  have other {Z} (z : M.IsBase Z) (f : α) : (Z \ {f}).Nonempty := by
    have t := two z
    obtain ⟨a,ha,na⟩ := not_subset.mp (show ¬Z ⊆ {f} from fun h => by
      have := ncard_le_ncard h
      rw [ncard_singleton] at this
      omega)
    exact ⟨a,ha,na⟩
  obtain ⟨e,eb⟩ := (ncard_pos (toFinite B)).mp (by have := two b; omega)
  have ec : e ∉ C := disjoint_left.mp d eb
  obtain ⟨f,⟨fc,fb⟩,u,v⟩ := strong_base_exchange b c eb ec
  obtain ⟨i,ib,ne⟩ := other b e
  obtain ⟨j,jc,nf⟩ := other c f
  refine ⟨_,_,v,u,⟨⟨i,Or.inr ⟨ib,ne⟩,ib⟩,⟨f,mem_insert _ _,fc⟩⟩,
    ⟨⟨e,mem_insert _ _,eb⟩,⟨j,Or.inr ⟨jc,nf⟩,jc⟩⟩,?_⟩
  have split {Z : Set α} {x : α} (h : x ∈ Z) :
      ∑ᶠ a ∈ Z, w a = w x + ∑ᶠ a ∈ Z \ {x}, w a := by
    rw [← finsum_mem_insert _ (by simp : x ∉ Z \ {x}) (toFinite _),
      insert_sdiff_singleton,insert_eq_of_mem h]
  rw [split eb,split fc,finsum_mem_insert _ (by simp [fb] : f ∉ B \ {e}) (toFinite _),
    finsum_mem_insert _ (by simp [ec] : e ∉ C \ {f}) (toFinite _)]
  abel


namespace Supports

variable {M : Matroid α} {w : α → G} {F : α → Set G}

omit [AddCommGroup G] [Finite G] [Finite α] in
lemma point
    (ind : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    {e : α} (he : e ∈ M.E) : M.Indep {e} :=
  (ind (w e)).subset (singleton_subset_iff.mpr ⟨he,rfl⟩)

omit [Finite α] in
lemma avoid
    (sz : (baseWeights M w).ncard = 6)
    (paired : ∀ i ∈ M.E, (F i).ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧
      ∀ u, u ∈ F i ↔ u ∈ baseWeights M w ∧ u+a ∈ baseWeights M w)
    (hit : ∀ B, M.IsBase B → ∀ i ∈ B, (∑ᶠ a ∈ B, w a) ∈ F i)
    {e : α} (he : e ∈ M.E) :
    ∃ B, M.IsBase B ∧ ∀ i ∈ B, F i ≠ F e := by
  obtain ⟨_,⟨B,b,rfl⟩,h⟩ := not_subset.mp
    (show ¬ baseWeights M w ⊆ F e from fun s => by
      have := ncard_le_ncard s
      rw [sz,(paired e he).1] at this
      omega)
  exact ⟨B,b,fun i hi eq => h (eq ▸ hit B b i hi)⟩

omit [Finite G] [Finite α] in
lemma partner {B : Set α} (b : M.IsBase B) (r : 2 ≤ M.eRank.toNat)
    {e : α} (he : M.Indep {e}) : ∃ f ∈ B, f ≠ e ∧ M.Indep {f,e} := by
  have ex : ¬ B ⊆ M.closure {e} := by
    intro h
    have full := he.isBase_of_ground_subset_closure
      (by rw [← b.closure_eq]; exact M.closure_subset_closure_of_subset_closure h)
    rw [← full.encard_eq_eRank,encard_singleton,ENat.toNat_one] at r
    omega
  obtain ⟨f,hf,n⟩ := not_subset.mp ex
  exact ⟨f,hf,fun eq => n (M.subset_closure _ he.subset_ground (show f ∈ ({e} : Set α) from eq)),
    he.insert_indep_iff.mpr (Or.inl ⟨b.subset_ground hf,n⟩)⟩

omit [Finite α] in
/-- A third different support can occur only in the line spanned by
an independent pair with two other supports. -/
lemma line
    (sz : (baseWeights M w).ncard = 6)
    (paired : ∀ i ∈ M.E, (F i).ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧
      ∀ u, u ∈ F i ↔ u ∈ baseWeights M w ∧ u+a ∈ baseWeights M w)
    (hit : ∀ B, M.IsBase B → ∀ i ∈ B, (∑ᶠ a ∈ B, w a) ∈ F i)
    {e f : α} (i : M.Indep {f,e}) (ne : F e ≠ F f)
    {g : α} (hg : g ∈ M.E) (ge : F g ≠ F e) (gf : F g ≠ F f) :
    g ∈ M.closure {f,e} := by
  by_contra n
  obtain ⟨B,b,t⟩ := (i.insert_indep_iff.mpr (Or.inl ⟨hg,n⟩)).exists_isBase_superset
  have hf : f ∈ B := t (Or.inr (mem_insert f _))
  have he : e ∈ B := t (Or.inr (Or.inr rfl))
  have h := no_three sz (paired e (b.subset_ground he))
    (paired f (b.subset_ground hf)) (paired g hg) ne ge.symm gf.symm
  exact disjoint_left.mp h ⟨hit B b e he,hit B b f hf⟩ (hit B b g (t (mem_insert g _)))

omit [Finite α] in
lemma forced
    (sz : (baseWeights M w).ncard = 6)
    (ind : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (paired : ∀ i ∈ M.E, (F i).ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧
      ∀ u, u ∈ F i ↔ u ∈ baseWeights M w ∧ u+a ∈ baseWeights M w)
    (hit : ∀ B, M.IsBase B → ∀ i ∈ B, (∑ᶠ a ∈ B, w a) ∈ F i)
    (r : 3 ≤ M.eRank.toNat)
    {e f : α} (i : M.Indep {f,e}) (ne : F e ≠ F f)
    {g : α} (hg : g ∈ M.E) (ge : F g ≠ F e) (gf : F g ≠ F f) :
    g ∈ M.closure {e} := by
  by_contra no
  have he := i.subset_ground (show e ∈ ({f,e} : Set α) from Or.inr rfl)
  have eg : M.Indep {g,e} := (point ind he).insert_indep_iff.mpr (Or.inl ⟨hg,no⟩)
  have sub : M.closure {g,e} ⊆ M.closure {f,e} := by
    apply M.closure_subset_closure_of_subset_closure
    exact insert_subset (line sz paired hit i ne hg ge gf) (singleton_subset_iff.mpr
      (M.subset_closure _ i.subset_ground (Or.inr rfl)))
  obtain ⟨B,b,avoid⟩ := avoid sz paired hit he
  have span : B ⊆ M.closure {f,e} := by
    intro a ha
    by_cases af : F a = F f
    · exact sub (line sz paired hit eg ge.symm (b.subset_ground ha) (avoid a ha) (af ▸ gf.symm))
    exact line sz paired hit i ne (b.subset_ground ha) (avoid a ha) af
  have z := i.isBase_of_ground_subset_closure
    (by rw [← b.closure_eq]; exact M.closure_subset_closure_of_subset_closure span)
  have d : ({f,e} : Set α).ncard = M.eRank.toNat := by rw [← z.encard_eq_eRank]; rfl
  have fne : f ≠ e := fun t => ne (congrArg F t.symm)
  rw [ncard_eq_two.mpr ⟨_,_,fne,rfl⟩] at d
  omega

lemma high_rank
    (sz : (baseWeights M w).ncard = 6)
    (ap : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (ind : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (paired : ∀ i ∈ M.E, (F i).ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧
      ∀ u, u ∈ F i ↔ u ∈ baseWeights M w ∧ u+a ∈ baseWeights M w)
    (hit : ∀ B, M.IsBase B → ∀ i ∈ B, (∑ᶠ a ∈ B, w a) ∈ F i)
    (r : 3 ≤ M.eRank.toNat) : False := by
  obtain ⟨B,b⟩ := M.exists_isBase
  have bsize : B.ncard = M.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
  obtain ⟨e,eb⟩ := (ncard_pos (toFinite B)).mp (by omega)
  have he := b.subset_ground eb
  obtain ⟨A,ba,avoid⟩ := avoid sz paired hit he
  obtain ⟨f,hf,d,i⟩ := partner ba (by omega) (point ind he)
  have ne := (avoid f hf).symm
  have two (g : α) (hg : g ∈ M.E) : F g = F e ∨ F g = F f := by
    by_contra! no
    have a := forced sz ind paired hit r i ne hg no.1 no.2
    have i' : M.Indep {e,f} := by rwa [pair_comm]
    have z := forced sz ind paired hit r i' ne.symm hg no.2 no.1
    have out : g ∉ M.closure ∅ := by
      simpa using (point ind hg).notMem_closure_sdiff_of_mem (mem_singleton g)
    have k : f ∈ M.closure {g} := by
      simpa using (M.closure_exchange (X := ∅) (e := g) (f := f) ⟨by simpa using z,out⟩).1
    have h := M.closure_subset_closure_of_subset_closure (singleton_subset_iff.mpr a) k
    exact ((point ind he).insert_indep_iff_of_notMem (show f ∉ ({e} : Set α) from d)).mp i |>.2 h
  apply no_mix sz ap (paired e he) (paired f (ba.subset_ground hf)) ne
  rintro x ⟨mx,nx⟩ y ⟨my,ny⟩
  obtain ⟨P,p,rfl⟩ := Paired.sub (paired e he) mx
  obtain ⟨Q,q,rfl⟩ := Paired.sub (paired f (ba.subset_ground hf)) my
  have px (u : α) (h : u ∈ P) : F u = F e :=
    (two u (p.subset_ground h)).resolve_right (fun t => nx (t ▸ hit P p u h))
  have qy (u : α) (h : u ∈ Q) : F u = F f :=
    (two u (q.subset_ground h)).resolve_left (fun t => ny (t ▸ hit Q q u h))
  have dis := disjoint_left.mpr (show ∀ ⦃u⦄, u ∈ P → u ∈ Q → False from
    fun u a b => ne ((px u a).symm.trans (qy u b)))
  obtain ⟨K,L,k,l,i₁,i₂,eq⟩ := mixed_exchange w p q dis (by omega)
  have both {Z} (z : M.IsBase Z)
      (h : (Z ∩ P).Nonempty ∧ (Z ∩ Q).Nonempty) : (∑ᶠ a ∈ Z, w a) ∈ F e ∩ F f := by
    obtain ⟨⟨u,hu,up⟩,v,hv,vq⟩ := h
    exact ⟨px u up ▸ hit Z z u hu,qy v vq ▸ hit Z z v hv⟩
  exact ⟨_,both k i₁,_,both l i₂,eq⟩

end Supports

namespace Supports
variable {M : Matroid α} {w : α → G} {F : α → Set G}

/-- In rank two every fibre spanning e accounts for a distinct
weight through each partner f. Equality forces F(f) to be precisely
a translate of this one set of labels. -/
lemma translate
    (ind : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (paired : ∀ i ∈ M.E, (F i).ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧
      ∀ u, u ∈ F i ↔ u ∈ baseWeights M w ∧ u+a ∈ baseWeights M w)
    (hit : ∀ B, M.IsBase B → ∀ i ∈ B, (∑ᶠ a ∈ B, w a) ∈ F i)
    (r : M.eRank.toNat = 2) (big : 8 ≤ M.E.ncard)
    {e f : α} (i : M.Indep {f,e}) (ne : f ≠ e) :
    ∃ t : G, F f = t +ᵥ {g | e ∈ M.closure (M.E ∩ {j | w j = g})} := by
  have he := i.subset_ground (show e ∈ ({f,e} : Set α) from Or.inr rfl)
  have hf := i.subset_ground (mem_insert f _)
  let D := {g | e ∈ M.closure (M.E ∩ {j | w j = g})}
  have size : 4 ≤ D.ncard := by
    obtain ⟨N,_,j,m,h,k⟩ := contract_clean M w (point ind he) ind
    have incl : w e +ᵥ baseWeights N w ⊆ F e := by
      rw [m,star_eq M w (point ind he)]
      rintro _ ⟨A,a,ea,rfl⟩
      exact hit A a e ea
    have l := ncard_le_ncard incl
    rw [ncard_vadd_set,(paired e he).1] at l
    change N.E.ncard + D.ncard = M.E.ncard at k
    by_contra! less
    have := rank_two N w j (by omega)
    omega
  obtain ⟨B,b,s⟩ := i.exists_isBase_superset
  have eb : e ∈ B := s (Or.inr rfl)
  have fb : f ∈ B := s (mem_insert f _)
  let t := ∑ᶠ a ∈ B \ {e}, w a
  have sub : t +ᵥ D ⊆ F f := by
    refine vadd_set_subset_iff.mpr ?_
    intro g hg
    obtain ⟨j,hj,out⟩ := not_subset.mp
      (show ¬ (M.E ∩ {a | w a = g}) ⊆ M.closure (B \ {e}) from fun sub =>
        b.indep.notMem_closure_sdiff_of_mem eb (M.closure_subset_closure_of_subset_closure sub hg))
    have nb : j ∉ B \ {e} := fun h =>
      out (M.subset_closure _ (sdiff_subset.trans b.subset_ground) h)
    have a := b.exchange_base_of_notMem_closure eb out hj.1
    have m := hit _ a f (Or.inr ⟨fb,ne⟩)
    rw [finsum_mem_insert _ nb (toFinite _),show w j = g from hj.2,add_comm] at m
    exact m
  exact ⟨t,(eq_of_subset_of_ncard_le sub
    (by rw [ncard_vadd_set,(paired f hf).1]; exact size)).symm⟩

lemma low_rank
    (ap : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (ind : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (paired : ∀ i ∈ M.E, (F i).ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧
      ∀ u, u ∈ F i ↔ u ∈ baseWeights M w ∧ u+a ∈ baseWeights M w)
    (hit : ∀ B, M.IsBase B → ∀ i ∈ B, (∑ᶠ a ∈ B, w a) ∈ F i)
    (r : M.eRank.toNat = 2) (big : 8 ≤ M.E.ncard) :
    False := by
  obtain ⟨B,b⟩ := M.exists_isBase
  have sz : B.ncard = 2 := by rw [← b.encard_eq_eRank] at r; exact r
  obtain ⟨e,eb⟩ := (ncard_pos (toFinite B)).mp (by omega)
  have singletonInd := point ind (b.subset_ground eb)
  obtain ⟨f,hf,d,i⟩ := partner b r.ge singletonInd
  obtain ⟨t,eq⟩ := translate ind paired hit r big i d
  obtain ⟨a,nz,aa,m⟩ := (paired f (b.subset_ground hf)).2
  let D := {g | e ∈ M.closure (M.E ∩ {j | w j = g})}
  have shift : ∀ g ∈ D, g+a ∈ D := by
    intro g hg
    have inc : t+g ∈ F f := by rw [eq]; exact vadd_mem_vadd_set hg
    have h := Paired.flip aa m inc
    rw [eq,add_assoc] at h
    obtain ⟨j,hj,u⟩ := mem_vadd_set.mp h
    rw [vadd_eq_add] at u
    exact (add_left_cancel u) ▸ hj
  let S := baseWeights M w
  have sub : a +ᵥ S ⊆ S := by
    refine vadd_set_subset_iff.mpr ?_
    rintro x ⟨C,z,rfl⟩
    obtain ⟨g,hg,ng,k⟩ := partner z r.ge singletonInd
    obtain ⟨p,s⟩ := translate ind paired hit r big k ng
    have h := hit C z g hg
    rw [s] at h
    obtain ⟨j,hj,u⟩ := mem_vadd_set.mp h
    apply Paired.sub (paired g (z.subset_ground hg))
    rw [s,← u,vadd_eq_add,vadd_eq_add,add_comm a,add_assoc]
    exact vadd_mem_vadd_set (shift j hj)
  have eqs := eq_of_subset_of_ncard_le sub (ncard_vadd_set a S).ge
  have per := AddAction.mem_stabilizer_iff.mpr eqs
  rw [show AddAction.stabilizer G S = ⊥ from ap,AddSubgroup.mem_bot] at per
  exact nz per

end Supports

/-- In an aperiodic failure, the spectrum has at least seven
members. There is no restriction on the exponent or on the rank. -/
theorem seven_sums (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    7 ≤ (baseWeights M w).ncard := by
  by_contra! few
  obtain ⟨N,_,⟨t,sub⟩,ni,ns,nb,small⟩ := minimal M w hi aper bad
  have upper := ncard_le_ncard sub
  rw [ncard_vadd_set] at upper
  obtain ⟨_,_,p,_,_,lo,_⟩ := obstruction N w ni ns nb
  have two := p.two_le
  have r := rank_two N w ni nb
  have sz : (baseWeights N w).ncard = 6 := by omega
  have pick (e : α) : ∃ X : Set G, e ∈ N.E → (X.ncard = 4 ∧ ∃ a : G, a ≠ 0 ∧ a+a = 0 ∧ ∀ u, u ∈ X ↔ u ∈ (baseWeights N w) ∧ u+a ∈ (baseWeights N w)) ∧
      ∀ B, N.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) ∈ X := by
    by_cases h : e ∈ N.E
    · have ind := (ni (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
      obtain ⟨B,b,s⟩ := ind.exists_isBase_superset
      obtain ⟨a,q,f⟩ := thick_star w ni ns nb small e h
      obtain ⟨m,C,c,ec,d⟩ := f B b (s (mem_singleton e))
      exact ⟨_,fun _ => ⟨paired_of_lines ns sz q m (f C c ec).1 d,fun L l u => (f L l u).1⟩⟩
    exact ⟨∅,fun u => (h u).elim⟩
  choose F hF using pick
  have pair := fun e he => (hF e he).1
  have hit := fun B (b : N.IsBase B) e eb => (hF e (b.subset_ground eb)).2 B b eb
  by_cases low : N.eRank.toNat = 2
  · exact Supports.low_rank ns ni pair hit low (by omega)
  exact Supports.high_rank sz ns ni pair hit (by omega)

/-- The independent-fibre, aperiodic Schrijver--Seymour inequality
up to and including nullity six. -/
theorem six (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (size : M.E.ncard ≤ M.eRank.toNat + 6) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  by_contra! h
  have := seven_sums M w hi aper (by omega)
  omega


end SmallNullity

variable [Finite G]

omit [Finite G] in
/-- The weights obtained by changing the contracted element to
any label whose fibre spans it. -/
theorem fan_subset {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e}) :
    baseWeights (M ／ {e}) w + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})} ⊆
      baseWeights M w := by
  intro u hu
  obtain ⟨x,hx,g,hg,rfl⟩ := mem_add.mp hu
  have hy : w e + x ∈ w e +ᵥ baseWeights (M ／ {e}) w :=
    mem_vadd_set.mpr ⟨x,hx,rfl⟩
  rw [show x + g = w e + x + (g - w e) by abel]
  exact changeWeight M w hy hg he

theorem fan_free {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (e : α) (h : e ∈ M.E)
    (hfree : AddAction.stabilizer G (baseWeights (M ／ {e}) w + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) = ⊥) :
    AddAction.stabilizer G (baseWeights (M ／ {e}) w) = ⊥ ∧
      (baseWeights (M ／ {e}) w).ncard + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard ≤
        (baseWeights M w).ncard + 1 := by
  have he : M.Indep {e} := (hi (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
  let C := {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}
  let A := baseWeights (M ／ {e}) w
  have ne : C.Nonempty := ⟨w e,M.subset_closure _ inter_subset_left ⟨h,rfl⟩⟩
  have sa : A + C ⊆ baseWeights M w := fan_subset w he
  have na : A.Nonempty := by
    obtain ⟨B,b⟩ := (M ／ {e}).exists_isBase
    exact ⟨_,B,b,rfl⟩
  have eq : AddAction.stabilizer G A = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    rw [← hfree]
    change g ∈ AddAction.stabilizer G (A + C)
    apply AddAction.mem_stabilizer_iff.mpr
    have m : g +ᵥ (A + C) = (g +ᵥ A) + C := by
      ext y
      simp only [mem_vadd_set,mem_add,vadd_eq_add]
      constructor
      · rintro ⟨_,⟨x,hx,c,hc,rfl⟩,rfl⟩
        exact ⟨_,⟨x,hx,rfl⟩,c,hc,add_assoc _ _ _⟩
      rintro ⟨_,⟨x,hx,rfl⟩,c,hc,rfl⟩
      exact ⟨_,⟨x,hx,c,hc,rfl⟩,(add_assoc _ _ _).symm⟩
    rw [m,AddAction.mem_stabilizer_iff.mp hg]
  have lower := sum_growth A C na ne hfree
  have upper := ncard_le_ncard sa
  exact ⟨eq,lower.trans (Nat.add_le_add_right upper 1)⟩

/-- Minimality applies to a fibrewise normalization of a one-point
contraction. It forces a genuine period on the whole sumset, including
all the changes of label at this point. -/
theorem fan_period {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (hd : ∀ R I : Set α, M.Spanning R → I ⊆ R →
        (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I)) →
        2 * (M.E \ R).ncard ≤ M.E.ncard - M.eRank.toNat →
        (R \ I).ncard < M.E.ncard →
        AddAction.stabilizer G (baseWeights ((M ↾ R) ／ I) w) = ⊥ →
        (baseWeights M w).ncard <
          (baseWeights ((M ↾ R) ／ I) w).ncard + (M.E \ R).ncard)
    (e : α) (h : e ∈ M.E)
    (small : 2 * ({g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard - 1) ≤
      M.E.ncard - M.eRank.toNat) :
    AddAction.stabilizer G
      (baseWeights (M ／ {e}) w + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) ≠ ⊥ := by
  intro hfree
  have he : M.Indep {e} := (hi (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
  let C := {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}
  let A := baseWeights (M ／ {e}) w
  have ne : C.Nonempty := ⟨w e,M.subset_closure _ inter_subset_left ⟨h,rfl⟩⟩
  obtain ⟨eq,lower⟩ := fan_free w hi e h hfree
  change A.ncard + C.ncard ≤ (baseWeights M w).ncard + 1 at lower
  obtain ⟨N,_,defN,_,sub,hj,hw,hr,hc⟩ := contract_data M w he hi (M ／ {e}).empty_indep
  change N.E.ncard + C.ncard = M.E.ncard at hc
  have lift (X : Set α) (i : N.Indep X) : Disjoint X {e} ∧ M.Indep (X ∪ {e}) := by
    have j : ((M ／ {e}) ↾ N.E).Indep X := defN ▸ i
    exact he.contract_indep_iff.mp (restrict_indep_iff.mp j).1
  have dis : Disjoint N.E {e} := by
    rw [disjoint_singleton_right]
    intro m
    exact disjoint_singleton_right.mp (lift _ (hj (w e))).1 ⟨m,rfl⟩
  let R := N.E ∪ {e}
  have se : R ⊆ M.E := union_subset sub.1 (singleton_subset_iff.mpr h)
  have span : M.Spanning R := by
    obtain ⟨B,b⟩ := N.exists_isBase
    obtain ⟨d,i⟩ := lift _ b.indep
    refine (spanning_iff_exists_isBase_subset se).mpr
      ⟨_,i.isBase_of_eRk_ge (toFinite _) ?_,union_subset_union b.subset_ground Subset.rfl⟩
    obtain ⟨D,z⟩ := M.exists_isBase
    rw [i.eRk_eq_encard,← z.encard_eq_eRank,← (toFinite D).cast_ncard_eq,
      ← (toFinite (B ∪ {e})).cast_ncard_eq,ncard_union_eq d,ncard_singleton]
    have c : D.ncard = M.eRank.toNat := by rw [← z.encard_eq_eRank]; rfl
    have l : B.ncard = N.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
    rw [l,hr,c]
  have fit (g : G) : M.Indep ((R ∩ {i | w i = g}) ∪ {e}) := by
    apply (lift _ (hj g)).2.subset
    rintro x (⟨u,v⟩|k)
    · rcases u with i|j
      · exact Or.inl ⟨i,v⟩
      exact Or.inr j
    exact Or.inr k
  have nr : R.ncard = N.E.ncard + 1 := by rw [ncard_union_eq dis,ncard_singleton]
  have cpos : 0 < C.ncard := (ncard_pos (toFinite _)).mpr ne
  have cost : (M.E \ R).ncard + 1 = C.ncard := by rw [ncard_sdiff se]; omega
  have minor : (M ↾ R) ／ {e} = N := (M.contract_restrict_eq_restrict_contract dis.symm).symm.trans defN.symm
  have drop : (R \ {e}).ncard < M.E.ncard := by
    rw [show R \ {e} = N.E by simp [R,dis.sdiff_eq_left]]
    omega
  have ha : baseWeights ((M ↾ R) ／ {e}) w = A := by rw [minor,hw]
  change 2 * (C.ncard - 1) ≤ _ at small
  have strict := hd R {e} span subset_union_right fit (by omega) drop (by rw [ha]; exact eq)
  rw [ha] at strict
  omega

omit [Finite G] [AddCommGroup G] in
theorem column_le {M : Matroid α} {B X : Set α} (b : M.IsBase B) (i : M.Indep X) :
    (B ∩ M.closure X).ncard ≤ X.ncard := by
  have h := (b.indep.inter_right (M.closure X)).encard_le_eRk_of_subset inter_subset_right
  rw [M.eRk_closure_eq,i.eRk_eq_encard,← (toFinite _).cast_ncard_eq,
    ← (toFinite X).cast_ncard_eq] at h
  exact_mod_cast h

omit [AddCommGroup G] in
theorem incidence (M : Matroid α) (w : α → G) (B : Set α) :
    (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) =
    ∑ᶠ g : G, (B ∩ M.closure (M.E ∩ {a | w a = g})).ncard := by
  let _ := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype]
  let rel (e : α) (g : G) := e ∈ M.closure (M.E ∩ {a | w a = g})
  calc
    _ = ∑ e ∈ (toFinite B).toFinset, ∑ g : G, if rel e g then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_boole,← Set.ncard_coe_finset]
      simp [rel]
    _ = ∑ g : G, ∑ e ∈ (toFinite B).toFinset, if rel e g then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_boole,← Set.ncard_coe_finset]
      apply congrArg Set.ncard
      ext i
      simp [rel]

omit [AddCommGroup G] in
theorem fibre_total (M : Matroid α) (w : α → G) :
    (∑ᶠ g : G, (M.E ∩ {a | w a = g}).ncard) = M.E.ncard := by
  let F := fun g : G => M.E ∩ {a | w a = g}
  have u : (⋃ g, F g) = M.E :=
    subset_antisymm (iUnion_subset fun g => inter_subset_left) fun e he =>
      mem_iUnion.mpr ⟨w e,he,rfl⟩
  have d : Pairwise (fun g j => Disjoint (F g) (F j)) := by
    intro g j n
    exact disjoint_left.mpr fun _ h k => n (h.2.symm.trans k.2)
  exact (ncard_iUnion_of_finite (s := F) (fun _ => toFinite _) d).symm.trans
    (congrArg Set.ncard u)

omit [AddCommGroup G] [Finite α] in
theorem row_two {M : Matroid α} (w : α → G)
    (dense : ∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))) (e : α) (h : e ∈ M.E) :
    2 ≤ {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard := by
  obtain ⟨g,ne,t⟩ := dense e h
  exact (one_lt_ncard (toFinite _)).mpr
    ⟨w e,M.subset_closure _ inter_subset_left ⟨h,rfl⟩,g,t,ne⟩

omit [AddCommGroup G] in
/-- Count how far each row and each column are from their
respective bounds. -/
theorem count_excess {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (dense : ∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))) {B : Set α} (b : M.IsBase B) :
    (∑ e ∈ (toFinite B).toFinset, ({g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard - 2)) +
    (∑ᶠ g : G, ((M.E ∩ {a | w a = g}).ncard - (B ∩ M.closure (M.E ∩ {a | w a = g})).ncard)) +
      2 * M.eRank.toNat = M.E.ncard := by
  let _ := Fintype.ofFinite G
  have rank : B.ncard = M.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
  have inc := incidence M w B
  have total := fibre_total M w
  have low := Finset.sum_congr (s₁ := (toFinite B).toFinset) rfl fun e he =>
    Nat.sub_add_cancel (row_two w dense e (b.subset_ground ((toFinite B).mem_toFinset.mp he)))
  have high := Finset.sum_congr (s₁ := (Finset.univ : Finset G)) rfl fun g _ =>
    Nat.sub_add_cancel (column_le b (hi g))
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card,rank] at low
  rw [Finset.sum_add_distrib] at high
  rw [finsum_eq_sum_of_fintype] at inc total ⊢
  omega

/-!
## Changing several summands

This section uses the decreasing stabilizers of DeVos, Goddyn and
Mohar, A generalization of Kneser's Addition Theorem, Section 2.
Source https://www.sfu.ca/~mohar/Reprints/2009/BM09_AM220_DeVos_KneserAdditionTh.pdf

We allow several rows to change at once. A partial sumset with
period H must pay for all d deletions at the scale |H|. A new
translate of the unchanged rows outside it gains enough to pay
the same bill at the smaller stabilizer. The case d = 2 below
also constructs the initial partial sumset.
-/

section Boxes
variable {ι : Type}

omit [Finite G] in
theorem move {P : AddSubgroup G} {S : Set G}
    (h : P ≤ AddAction.stabilizer G S) {x t : G} (hx : x ∈ S) (ht : t ∈ P) :
    x + t ∈ S := by
  have eq := AddAction.mem_stabilizer_iff.mp (h ht)
  have m : t + x ∈ t +ᵥ S := mem_vadd_set.mpr ⟨x,hx,rfl⟩
  rw [eq,add_comm] at m
  exact m

theorem fix_set {S : Set G} {t : G} (h : ∀ x ∈ S, x + t ∈ S) :
    t ∈ AddAction.stabilizer G S := by
  apply AddAction.mem_stabilizer_iff.mpr
  refine eq_of_subset_of_ncard_le (vadd_set_subset_iff.mpr fun x hx => ?_) ?_
  · rw [vadd_eq_add,add_comm]
    exact h x hx
  rw [ncard_vadd_set]

omit [Finite G] in
theorem plus_stab {S : Set G} {H : AddSubgroup G} (h : H ≤ AddAction.stabilizer G S) :
    S + (H : Set G) = S :=
  subset_antisymm (add_subset_iff.mpr fun _ m _ n => move h m n)
    fun x m => mem_add.mpr ⟨x,m,0,H.zero_mem,add_zero _⟩

theorem sum_period (U V : Set G) (hu : U.Nonempty) (hv : V.Nonempty)
    {H : AddSubgroup G} (hp : AddAction.stabilizer G (U + V) = H) :
    (U + (H : Set G)).ncard + (V + (H : Set G)).ncard ≤
      (U + V).ncard + (H : Set G).ncard := by
  let _ := Fintype.ofFinite G
  have hk := kneser_two U.toFinset V.toFinset (toFinset_nonempty.mpr hu)
    (toFinset_nonempty.mpr hv)
  have hs : AddAction.stabilizer G (U.toFinset + V.toFinset) = H := by
    rw [← hp]
    ext g
    rw [AddAction.mem_stabilizer_iff,AddAction.mem_stabilizer_iff,← Finset.coe_inj]
    simp only [Finset.coe_vadd_finset,Finset.coe_add,coe_toFinset]
  rw [hs] at hk
  simp only [ncard_eq_toFinset_card',Set.toFinset_add]
  exact hk

theorem sum_count (I : Finset ι) (C : ι → Set G) (ne : ∀ i ∈ I, (C i).Nonempty)
    {H : AddSubgroup G} (stab : AddAction.stabilizer G (∑ i ∈ I, C i) = H) :
    (∑ i ∈ I, (C i + (H : Set G)).ncard) + (H : Set G).ncard ≤
      (∑ i ∈ I, C i).ncard + I.card * (H : Set G).ncard := by
  suffices aux : ∀ (J : Finset ι), (∀ i ∈ J, (C i).Nonempty) →
      AddAction.stabilizer G ((∑ i ∈ J, C i) + (H : Set G)) = H →
      (∑ i ∈ J, (C i + (H : Set G)).ncard) + (H : Set G).ncard ≤
        ((∑ i ∈ J, C i) + (H : Set G)).ncard + J.card * (H : Set G).ncard by
    have h := plus_stab (S := ∑ i ∈ I, C i) stab.ge
    simpa only [h] using aux I ne (by rw [h,stab])
  intro J
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J out ih =>
    intro nj st
    rw [Finset.sum_insert out] at st
    let V := (∑ j ∈ J, C j) + (H : Set G)
    rw [add_assoc] at st
    have hv : AddAction.stabilizer G V = H := by
      refine le_antisymm ?_ ?_
      · intro t ht
        rw [← st]
        apply fix_set
        intro x hx
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
        rw [add_assoc]
        exact mem_add.mpr ⟨_,ha,_,move (P := AddAction.stabilizer G V) le_rfl hb ht,rfl⟩
      intro t ht
      apply fix_set
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      rw [add_assoc]
      exact mem_add.mpr ⟨_,ha,_,H.add_mem hb ht,rfl⟩
    have q : ∀ j ∈ J, (C j).Nonempty := fun j u => nj j (Finset.mem_insert_of_mem u)
    have n : V.Nonempty := by
      have x : ∀ j : ι, ∃ v : G, j ∈ J → v ∈ C j := by
        intro j
        by_cases hj : j ∈ J
        · obtain ⟨v,m⟩ := q j hj
          exact ⟨v,fun _ => m⟩
        exact ⟨0,fun h => (hj h).elim⟩
      choose f hf using x
      exact ⟨_,mem_add.mpr ⟨_,finsetSum_mem_finsetSum J C f hf,_,H.zero_mem,rfl⟩⟩
    have l := ih q hv
    have k := sum_period (C i) V (nj i (Finset.mem_insert_self _ _)) n st
    rw [plus_stab hv.ge] at k
    rw [Finset.sum_insert out,Finset.sum_insert out,Finset.card_insert_of_notMem out,
      Nat.succ_mul,add_assoc (C i)]
    unfold V at k
    omega

/-- Adding a nonempty part of one incomplete H-coset leaves
exactly the stabilizer of the new part. -/
theorem add_section {U D : Set G} {H : AddSubgroup G} (hu : H ≤ AddAction.stabilizer G U)
    {x t : G} (hx : x ∈ D) (ht : t ∈ H) (out : x+t ∉ U ∪ D)
    (hd : ∀ z ∈ D, z-x ∈ H) :
    Disjoint U D ∧ AddAction.stabilizer G D < H ∧
      AddAction.stabilizer G (U ∪ D) = AddAction.stabilizer G D := by
  have no (z : G) (diff : z-x ∈ H) (m : z ∈ U) : False := by
    have q := move hu m (H.sub_mem ht diff)
    rw [show z + (t - (z-x)) = x+t by abel] at q
    exact out (Or.inl q)
  have sub : AddAction.stabilizer G D ≤ H := by
    intro g hg
    simpa only [add_sub_cancel_left] using hd _ (move le_rfl hx hg)
  refine ⟨disjoint_left.mpr fun z m k => no z (hd z k) m,
    ⟨sub,fun back => out (Or.inr (move le_rfl hx (back ht)))⟩,?_⟩
  apply le_antisymm
  · intro g hg
    have m := move le_rfl (show x ∈ U ∪ D from Or.inr hx) hg
    have h : x+g ∈ D := by
      rcases m with m|m
      · have k := move hu m ht
        have r := move le_rfl (show x+g+t ∈ U ∪ D from Or.inl k)
          ((AddAction.stabilizer G (U ∪ D)).neg_mem hg)
        rw [show x+g+t + -g = x+t by abel] at r
        exact (out r).elim
      exact m
    have gH : g ∈ H := by simpa using hd _ h
    apply fix_set
    intro a ha
    have k := move le_rfl (show a ∈ U ∪ D from Or.inr ha) hg
    exact k.resolve_left (no _ (by rw [add_sub_right_comm]; exact H.add_mem (hd a ha) gH))
  intro g hg
  apply fix_set
  rintro a (m|m)
  · exact Or.inl (move hu m (sub hg))
  · exact Or.inr (move le_rfl m hg)

theorem slice_bound {C : Set G} {x : G} (cx : x ∈ C)
    {H J : AddSubgroup G} (sub : J ≤ H) :
    (C + (J : Set G)).ncard + (H : Set G).ncard ≤
    (C + (H : Set G)).ncard +
      ((C ∩ {y | y-x ∈ H}) + (J : Set G)).ncard := by
  let P := x +ᵥ (H : Set G)
  let A := C + (J : Set G)
  have a : A ⊆ C + (H : Set G) := add_subset_add_left sub
  have b : P ⊆ C + (H : Set G) := by
    intro y m
    obtain ⟨t,ht,rfl⟩ := mem_vadd_set.mp m
    exact mem_add.mpr ⟨x,cx,t,ht,rfl⟩
  have d : A ∩ P ⊆ (C ∩ {y | y-x ∈ H}) + (J : Set G) := by
    rintro y ⟨m,k⟩
    obtain ⟨z,hz,t,ht,rfl⟩ := mem_add.mp m
    obtain ⟨u,hu,eq⟩ := mem_vadd_set.mp k
    refine mem_add.mpr ⟨z,⟨hz,?_⟩,t,ht,rfl⟩
    change z-x ∈ H
    rw [vadd_eq_add] at eq
    rw [show z-x = u-t by rw [sub_eq_sub_iff_add_eq_add]; exact eq.symm.trans (add_comm _ _)]
    exact H.sub_mem hu (sub ht)
  have e := ncard_union_add_ncard_inter A P
  have l := ncard_le_ncard (union_subset a b)
  have k := ncard_le_ncard d
  have n : P.ncard = (H : Set G).ncard := ncard_vadd_set _ _
  change A.ncard + _ ≤ _
  omega

/-- Compare two products on equal-sized index sets. For a row
that disappears we only charge the difference between subgroup
sizes. For a common row use the stronger slice inequality. -/
theorem compare_indices {I L : Finset ι} (C : ι → Set G)
    [DecidableEq ι] (size : L.card = I.card) {d : ℕ} (few : (I \ L).card ≤ d)
    {H J : AddSubgroup G} (sub : J ≤ H)
    (f : ι → G) (hf : ∀ i ∈ L, f i ∈ C i) :
    (∑ i ∈ I, (C i + (J : Set G)).ncard) + I.card * (H : Set G).ncard + d * (J : Set G).ncard ≤
    (∑ i ∈ I, (C i + (H : Set G)).ncard) +
      (∑ i ∈ L, ((C i ∩ {z | z-f i ∈ H}) + (J : Set G)).ncard) + d * (H : Set G).ncard := by
  let A i := (C i + (J : Set G)).ncard
  let B i := (C i + (H : Set G)).ncard
  let D i := ((C i ∩ {z | z-f i ∈ H}) + (J : Set G)).ncard
  have p : (∑ i ∈ I \ L, A i) ≤ (∑ i ∈ I \ L, B i) :=
    Finset.sum_le_sum fun i _ => ncard_le_ncard (add_subset_add_left sub)
  have q : (∑ i ∈ I ∩ L, (A i + (H : Set G).ncard)) ≤ ∑ i ∈ I ∩ L, (B i + D i) :=
    Finset.sum_le_sum fun i m => slice_bound (hf i (Finset.mem_inter.mp m).2) sub
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at q
  have r : (∑ _i ∈ L \ I, (J : Set G).ncard) ≤ ∑ i ∈ L \ I, D i := by
    apply Finset.sum_le_sum
    intro i m
    have u : f i +ᵥ (J : Set G) ⊆ (C i ∩ {z | z-f i ∈ H}) + (J : Set G) := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_vadd_set.mp hz
      exact mem_add.mpr ⟨f i,⟨hf i (Finset.mem_sdiff.mp m).1,by simp⟩,a,ha,rfl⟩
    have k := ncard_le_ncard u
    rwa [ncard_vadd_set] at k
  rw [Finset.sum_const,smul_eq_mul] at r
  have part (P Q : Finset ι) (g : ι → ℕ) :
      (∑ i ∈ P \ Q, g i) + (∑ i ∈ P ∩ Q, g i) = ∑ i ∈ P, g i := by
    have dj : Disjoint (P \ Q) (P ∩ Q) := Finset.disjoint_left.mpr fun _ a b =>
      (Finset.mem_sdiff.mp a).2 (Finset.mem_inter.mp b).2
    rw [← Finset.sum_union dj,Finset.sdiff_union_inter]
  have x := part I L A
  have y := part I L B
  have z := part L I D
  rw [Finset.inter_comm] at z
  have c : (I \ L).card + (I ∩ L).card = I.card := Finset.card_sdiff_add_card_inter I L
  have m := Finset.card_sdiff_add_card_inter L I
  rw [Finset.inter_comm] at m
  rw [show (L \ I).card = (I \ L).card by omega] at r
  have w := congrArg (· * (H : Set G).ncard) c
  simp only [Nat.add_mul] at w
  have ord : (J : Set G).ncard ≤ (H : Set G).ncard := ncard_le_ncard sub
  have a := Nat.mul_le_mul_left (d - (I \ L).card) ord
  rw [Nat.sub_mul,Nat.sub_mul] at a
  have a₁ := Nat.mul_le_mul_right (J : Set G).ncard few
  have a₂ := Nat.mul_le_mul_right (H : Set G).ncard few
  change (∑ i ∈ I, A i) + _ + _ ≤ (∑ i ∈ I, B i) + (∑ i ∈ L, D i) + _
  omega

variable [DecidableEq ι]

theorem extend_rows {I L : Finset ι} (C : ι → Set G) {U : Set G} {H : AddSubgroup G}
    (size : L.card = I.card) {d : ℕ} (few : (I \ L).card ≤ d)
    (stab : AddAction.stabilizer G U = H)
    (price : (∑ i ∈ I, (C i + (H : Set G)).ncard) + d * (H : Set G).ncard ≤
      U.ncard + I.card * (H : Set G).ncard)
    {x t : G} (hx : x ∈ ∑ i ∈ L, C i) (ht : t ∈ H) (out : x+t ∉ U ∪ (∑ i ∈ L, C i)) :
    ∃ V : Set G, ∃ J : AddSubgroup G, V ⊆ U ∪ (∑ i ∈ L, C i) ∧ J < H ∧
      AddAction.stabilizer G V = J ∧
      (∑ i ∈ I, (C i + (J : Set G)).ncard) + (d+1) * (J : Set G).ncard ≤
        V.ncard + I.card * (J : Set G).ncard := by
  obtain ⟨f,hf,rfl⟩ := (mem_finsetSum L C x).mp hx
  let D (i : ι) := C i ∩ {z | z-f i ∈ H}
  let Y := ∑ i ∈ L, D i
  have inner (i : ι) (u : i ∈ L) : f i ∈ D i := ⟨hf u,by simp⟩
  have y : (∑ i ∈ L, f i) ∈ Y := finsetSum_mem_finsetSum L D f inner
  have low : Y ⊆ ∑ i ∈ L, C i := finsetSum_subset_finsetSum L D C fun _ _ => inter_subset_left
  have diff : ∀ z ∈ Y, z - (∑ i ∈ L, f i) ∈ H := by
    intro z hz
    obtain ⟨g,hg,rfl⟩ := (mem_finsetSum L D z).mp hz
    rw [← Finset.sum_sub_distrib]
    exact H.sum_mem fun _ u => (hg u).2
  have sub : U ∪ Y ⊆ U ∪ (∑ i ∈ L, C i) := union_subset_union Subset.rfl low
  obtain ⟨dis,lt,eq⟩ := add_section stab.ge y ht (fun h => out (sub h)) diff
  let J := AddAction.stabilizer G Y
  have cnt := sum_count L D (fun i u => ⟨_,inner i u⟩)
    (show AddAction.stabilizer G (∑ i ∈ L, D i) = J from rfl)
  have cmp := compare_indices C size few lt.le f (fun _ u => hf u)
  refine ⟨_,J,sub,lt,eq,?_⟩
  rw [ncard_union_eq dis,Nat.succ_mul]
  rw [size] at cnt
  unfold J Y D at *
  omega

/-- A starting subset with a sufficient size relative to its own
stabilizer and a cover by products at distance at most d suffice.
Within an incomplete coset, the contribution from that product
gains at least one copy of the new stabilizer. -/
theorem finish_from {I : Finset ι} (C : ι → Set G) {S : Set G} {d : ℕ}
    (cover : ∀ x ∈ S, ∃ L : Finset ι, L.card = I.card ∧ (I \ L).card ≤ d ∧
      x ∈ (∑ i ∈ L, C i) ∧ (∑ i ∈ L, C i) ⊆ S)
    (ap : AddAction.stabilizer G S = ⊥)
    {T : Set G} (sub : T ⊂ S) {K : AddSubgroup G} (stab : AddAction.stabilizer G T = K)
    (price : (∑ i ∈ I, (C i + (K : Set G)).ncard) + d * (K : Set G).ncard ≤
      T.ncard + I.card * (K : Set G).ncard) :
    (∑ i ∈ I, (C i).ncard) + (d+1) ≤ S.ncard + I.card := by
  let Good (H : AddSubgroup G) := ∃ U : Set G,
    U ⊆ S ∧ AddAction.stabilizer G U = H ∧
    (∑ i ∈ I, (C i + (H : Set G)).ncard) + d * (H : Set G).ncard ≤
      U.ncard + I.card * (H : Set G).ncard ∧
    (U = S → (∑ i ∈ I, (C i + (H : Set G)).ncard) + d * (H : Set G).ncard <
      U.ncard + I.card * (H : Set G).ncard)
  have ex : {H | Good H}.Nonempty := ⟨K,T,sub.1,stab,price,fun e => (sub.ne e).elim⟩
  obtain ⟨H,⟨U,v,hp,cnt,strict⟩,min⟩ := Set.exists_min_image {H | Good H}
    (fun H => (H : Set G).ncard) (Set.toFinite _) ex
  have eq : H = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    rw [← ap]
    apply fix_set
    intro x hx
    by_contra out
    obtain ⟨L,size,few,m,k⟩ := cover x hx
    have u := union_subset v k
    obtain ⟨V,J,w,lt,hj,l⟩ := extend_rows C size few hp cnt m ht (fun h => out (u h))
    have pos : 0 < (J : Set G).ncard := (ncard_pos (toFinite _)).mpr ⟨0,J.zero_mem⟩
    rw [Nat.succ_mul] at l
    have g : Good J := ⟨V,w.trans u,hj,by omega,fun _ => by omega⟩
    exact (not_le_of_gt (ncard_lt_ncard (show (J : Set G) ⊂ H from lt))) (min J g)
  rw [eq] at cnt strict
  have small : ((⊥ : AddSubgroup G) : Set G) = {0} := rfl
  have h (A : Set G) : A + ({0} : Set G) = A := add_zero A
  simp only [small,h,ncard_singleton,mul_one] at cnt strict
  by_cases eq : U = S
  · have l := strict eq
    rw [eq] at l
    omega
  have l := ncard_lt_ncard (show U ⊂ S from ⟨v,fun s => eq (subset_antisymm v s)⟩)
  omega

omit [Finite G] in
theorem widen (A : Set G) (H : AddSubgroup G) : H ≤ AddAction.stabilizer G (A + (H : Set G)) := by
  intro t ht
  apply AddAction.mem_stabilizer_iff.mpr
  ext x
  constructor
  · intro m
    obtain ⟨_,k,rfl⟩ := mem_vadd_set.mp m
    obtain ⟨a,h,b,p,rfl⟩ := mem_add.mp k
    exact mem_add.mpr ⟨a,h,t+b,H.add_mem ht p,by rw [vadd_eq_add]; abel⟩
  intro m
  obtain ⟨a,h,b,p,rfl⟩ := mem_add.mp m
  exact mem_vadd_set.mpr ⟨_,mem_add.mpr ⟨a,h,b-t,H.sub_mem p ht,rfl⟩,by rw [vadd_eq_add]; abel⟩

omit [Finite G] in
theorem wide_sum (C : ι → Set G) (H : AddSubgroup G) (I : Finset ι) (non : I.Nonempty) :
    (∑ i ∈ I, (C i + (H : Set G))) = (∑ i ∈ I, C i) + (H : Set G) := by
  rw [Finset.sum_add_distrib]
  congr 1
  induction I using Finset.induction_on with
  | empty => simp at non
  | @insert i I out ih =>
    rw [Finset.sum_insert out]
    rcases I.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty,add_zero]
    rw [ih h]
    exact plus_stab (by
      intro t ht
      apply AddAction.mem_stabilizer_iff.mpr
      ext x
      simp only [mem_vadd_set,vadd_eq_add]
      constructor
      · rintro ⟨y,m,rfl⟩
        exact H.add_mem ht m
      intro m
      exact ⟨x-t,H.sub_mem m ht,by abel⟩)

theorem wide_count {I : Finset ι} (C : ι → Set G) (H : AddSubgroup G) (non : I.Nonempty)
    (ne : ∀ i ∈ I, (C i).Nonempty) {K : AddSubgroup G}
    (eq : AddAction.stabilizer G ((∑ i ∈ I, C i) + (H : Set G)) = K) :
    (∑ i ∈ I, (C i + (K : Set G)).ncard) + (K : Set G).ncard ≤
      ((∑ i ∈ I, C i) + (H : Set G)).ncard + I.card * (K : Set G).ncard := by
  let D i := C i + (H : Set G)
  have n (i : ι) (m : i ∈ I) : (D i).Nonempty := by
    obtain ⟨a,h⟩ := ne i m
    exact ⟨_,mem_add.mpr ⟨a,h,0,H.zero_mem,rfl⟩⟩
  have s : (∑ i ∈ I, D i) = _ := wide_sum C H I non
  have e := sum_count I D n (show AddAction.stabilizer G (∑ i ∈ I, D i) = K by rw [s,eq])
  rw [s] at e
  apply le_trans _ e
  refine Nat.add_le_add_right (Finset.sum_le_sum fun i m => ncard_le_ncard (add_subset_add_right ?_)) _
  exact fun a h => mem_add.mpr ⟨a,h,0,H.zero_mem,add_zero _⟩

theorem wide_extra {I : Finset ι} (C : ι → Set G) (H : AddSubgroup G)
    (ne : ∀ i ∈ I, (C i).Nonempty) {U : Set G} (stab : AddAction.stabilizer G U = H)
    (eq : (∑ i ∈ I, C i) + (H : Set G) = U)
    {e : ι} (he : e ∈ I) {z : G} (out : z ∉ C e + (H : Set G))
    (sub : ({z} : Set G) + (∑ i ∈ I.erase e, C i) ⊆ U) :
    (∑ i ∈ I, (C i + (H : Set G)).ncard) + 2 * (H : Set G).ncard ≤
      U.ncard + I.card * (H : Set G).ncard := by
  let L i := if i = e then insert z (C e) else C i
  have l : ∀ i, C i ⊆ L i := by
    intro i
    by_cases h : i = e
    · subst i
      simp [L]
    simp [L,h]
  have ext : (∑ i ∈ I, L i) + (H : Set G) = U := by
    refine subset_antisymm ?_ (eq.symm.subset.trans
      (add_subset_add_right (finsetSum_subset_finsetSum I C L fun i _ => l i)))
    suffices m : (∑ i ∈ I, L i) ⊆ U from
      (add_subset_add_right m).trans (plus_stab stab.ge).subset
    have m : (∑ i ∈ I.erase e, L i) = ∑ i ∈ I.erase e, C i :=
      Finset.sum_congr rfl fun _ h => if_neg (Finset.mem_erase.mp h).1
    have t : (∑ i ∈ I, C i) ⊆ U :=
      fun a h => eq.subset (mem_add.mpr ⟨a,h,0,H.zero_mem,add_zero a⟩)
    rw [← Finset.add_sum_erase I L he,m,show L e = insert z (C e) by simp [L]]
    rw [← Finset.add_sum_erase I C he] at t
    intro a h
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp h
    rcases hb with rfl|v
    · exact sub (mem_add.mpr ⟨_,mem_singleton _,_,hc,rfl⟩)
    exact t (mem_add.mpr ⟨_,v,_,hc,rfl⟩)
  have k := wide_count L H ⟨e,he⟩ (fun i m => (ne i m).mono (l i))
    (show AddAction.stabilizer G ((∑ i ∈ I, L i) + (H : Set G)) = H by rw [ext,stab])
  rw [ext] at k
  have dj : Disjoint (C e + (H : Set G)) (z +ᵥ (H : Set G)) := by
    apply disjoint_left.mpr
    intro x hx h
    obtain ⟨t,m,rfl⟩ := mem_vadd_set.mp h
    apply out
    have l := move (widen (C e) H) hx (H.neg_mem m)
    simpa [vadd_eq_add] using l
  have inner : (C e + (H : Set G)) ∪ (z +ᵥ (H : Set G)) ⊆ L e + (H : Set G) := by
    refine union_subset (add_subset_add_right (l e)) ?_
    intro x m
    obtain ⟨t,u,rfl⟩ := mem_vadd_set.mp m
    exact mem_add.mpr ⟨z,by simp [L],t,u,rfl⟩
  have c := ncard_le_ncard inner
  rw [ncard_union_eq dj,ncard_vadd_set] at c
  have m : (∑ i ∈ I.erase e, (C i + (H : Set G)).ncard) ≤
      ∑ i ∈ I.erase e, (L i + (H : Set G)).ncard :=
    Finset.sum_le_sum fun i _ => ncard_le_ncard (add_subset_add_right (l i))
  rw [← Finset.add_sum_erase I (fun i => (C i + (H : Set G)).ncard) he]
  rw [← Finset.add_sum_erase I (fun i => (L i + (H : Set G)).ncard) he] at k
  omega

theorem start_two {I : Finset ι} (C : ι → Set G) {S U : Set G} (non : I.Nonempty)
    (ne : ∀ i ∈ I, (C i).Nonempty)
    (ap : AddAction.stabilizer G S = ⊥) (sub : U ⊆ S)
    (st : (∑ i ∈ I, C i) ⊂ S) (inc : (∑ i ∈ I, C i) ⊆ U)
    (covered : ∀ x ∈ U, x ∉ (∑ i ∈ I, C i) → ∃ L : Finset ι, L.card = I.card ∧
      (I \ L).card ≤ 1 ∧ x ∈ (∑ i ∈ L, C i) ∧ (∑ i ∈ L, C i) ⊆ U ∧
      (∑ i ∈ I, C i) ∪ (∑ i ∈ L, C i) ⊂ S)
    (bad : S.ncard + I.card ≤ (∑ i ∈ I, (C i).ncard) + 2)
    (extra : ∀ H : AddSubgroup G, (∑ i ∈ I, C i) + (H : Set G) = U →
      ∃ e ∈ I, ∃ z : G, z ∉ C e + (H : Set G) ∧
        ({z} : Set G) + (∑ i ∈ I.erase e, C i) ⊆ U) :
    ∃ V : Set G, ∃ J : AddSubgroup G, V ⊂ S ∧ AddAction.stabilizer G V = J ∧
      (∑ i ∈ I, (C i + (J : Set G)).ncard) + 2 * (J : Set G).ncard ≤
        V.ncard + I.card * (J : Set G).ncard := by
  let H := AddAction.stabilizer G U
  let T := ∑ i ∈ I, C i
  let A := T + (H : Set G)
  let K := AddAction.stabilizer G A
  have low : T ⊆ A := fun t m => mem_add.mpr ⟨_,m,0,H.zero_mem,add_zero t⟩
  have high : A ⊆ U := (add_subset_add_right inc).trans (plus_stab (H := H) le_rfl).subset
  have clear : U = S → A = T := by
    intro eq
    have z : H = ⊥ := by unfold H; rw [eq,ap]
    rw [show A = T + (H : Set G) from rfl,z]
    exact add_zero T
  by_cases eq : A = U
  · obtain ⟨e,m,z,out,l⟩ := extra H eq
    exact ⟨U,H,⟨sub,fun back => st.2 (by
      have c := subset_antisymm sub back
      exact (c.symm.trans (eq.symm.trans (clear c))).subset)⟩,rfl,
      wide_extra C H ne rfl eq m out l⟩
  have cost := wide_count C H non ne (show AddAction.stabilizer G A = K from rfl)
  by_cases free : K ≤ H
  · have same : K = H := le_antisymm free (widen T H)
    rw [same] at cost
    obtain ⟨x,m,k⟩ := not_subset.mp (show ¬ U ⊆ A from fun h => eq (subset_antisymm high h))
    obtain ⟨L,size,few,hx,ls,ss⟩ := covered x m (fun h => k (low h))
    by_cases full : U = S
    · have c := clear full
      have add : A ⊂ T ∪ (∑ i ∈ L, C i) :=
        ⟨c.subset.trans subset_union_left,fun h => k (h (Or.inr hx))⟩
      have l := ncard_lt_ncard add
      change (∑ i ∈ I, (C i + (H : Set G)).ncard) + (H : Set G).ncard ≤
        A.ncard + I.card * (H : Set G).ncard at cost
      have h : H = ⊥ := by unfold H; rw [full,ap]
      have u := ncard_lt_ncard ss
      change (T ∪ (∑ i ∈ L, C i)).ncard < S.ncard at u
      have zero : (H : Set G) = {0} := by rw [h]; rfl
      have stay (A : Set G) : A + ({0} : Set G) = A := add_zero A
      simp only [zero,stay,ncard_singleton,mul_one] at cost
      omega
    have dis : Disjoint A (x +ᵥ (H : Set G)) := by
      apply disjoint_left.mpr
      intro y a r
      obtain ⟨t,ht,rfl⟩ := mem_vadd_set.mp r
      exact k (by simpa [vadd_eq_add] using move (widen T H) a (H.neg_mem ht))
    have su : x +ᵥ (H : Set G) ⊆ U :=
      vadd_set_subset_iff.mpr fun _ ht => move (P := H) le_rfl m ht
    have c := ncard_le_ncard (union_subset high su)
    rw [ncard_union_eq dis,ncard_vadd_set] at c
    refine ⟨U,H,⟨sub,fun h => full (subset_antisymm sub h)⟩,rfl,?_⟩
    unfold A T at c
    omega
  obtain ⟨t,ht,n⟩ := Set.not_subset.mp (show ¬ (K : Set G) ⊆ H from free)
  obtain ⟨x,nx⟩ := not_forall.mp (show ¬ ∀ x ∈ U, x+t ∈ U from fun f => n (fix_set f))
  obtain ⟨hx,out⟩ := Classical.not_imp.mp nx
  obtain ⟨L,size,few,h,l,s⟩ := covered x hx (fun a => out (high (move (P := K) le_rfl (low a) ht)))
  obtain ⟨V,J,w,_,stab,score⟩ := extend_rows (U := A) (H := K) C size few rfl (by simpa only [one_mul] using cost) h ht
    (fun m => out ((union_subset high l) m))
  refine ⟨V,J,⟨w.trans ((union_subset high l).trans sub),?_⟩,stab,score⟩
  intro back
  have c := clear (subset_antisymm sub ((back.trans w).trans (union_subset high l)))
  exact s.2 (by rw [c] at w; exact back.trans w)

end Boxes

omit [Finite G] in
/-- Move each assigned label onto a representative in its
prescribed set, preserving the total assigned weight. The basis
exchange is always available because the current point is spanned
by the prescribed representatives of its assigned label. -/
theorem representatives (M : Matroid α) (P : G → Set α) (sub : ∀ g, P g ⊆ M.E)
    {B : Set α} (b : M.IsBase B) (v : α → G)
    (fit : ∀ i ∈ B, i ∈ M.closure (P (v i))) :
    ∃ Z, M.IsBase Z ∧ ∃ u : α → G, (∀ i ∈ Z, i ∈ P (u i)) ∧
      (∑ᶠ i ∈ B, v i) = ∑ᶠ i ∈ Z, u i := by
  induction hn : {i ∈ B | i ∉ P (v i)}.ncard using Nat.strong_induction_on generalizing B v with
  | h n ih =>
    by_cases h : ∀ i ∈ B, i ∈ P (v i)
    · exact ⟨B,b,v,h,rfl⟩
    push Not at h
    obtain ⟨i,ib,out⟩ := h
    have no := b.indep.notMem_closure_sdiff_of_mem ib
    obtain ⟨j,m,k⟩ := not_subset.mp (show ¬ P (v i) ⊆ M.closure (B \ {i}) from
      fun l => no (M.closure_subset_closure_of_subset_closure l (fit i ib)))
    have nd : j ∉ B \ {i} := fun l =>
      k (M.subset_closure _ (sdiff_subset.trans b.subset_ground) l)
    have c := b.exchange_base_of_notMem_closure ib k (sub _ m)
    let u := Function.update v j (v i)
    have agree (x : α) (hx : x ∈ B \ {i}) : u x = v x :=
      Function.update_of_ne (show x ≠ j from fun t => nd (t ▸ hx)) _ _
    have ok : j ∈ P (u j) := by simpa [u] using m
    have fits : ∀ x ∈ insert j (B \ {i}), x ∈ M.closure (P (u x)) := by
      rintro x (rfl|l)
      · exact M.subset_closure _ (sub _) ok
      rw [agree x l]
      exact fit x l.1
    have less : {x ∈ insert j (B \ {i}) | x ∉ P (u x)} ⊂ {x ∈ B | x ∉ P (v x)} := by
      constructor
      · rintro x ⟨rfl|l,a⟩
        · exact (a ok).elim
        exact ⟨l.1,by rwa [agree x l] at a⟩
      intro l
      have a := l ⟨ib,out⟩
      rcases a.1 with t|t
      · exact a.2 (t.symm ▸ ok)
      exact t.2 rfl
    obtain ⟨Z,z,w,hw,e⟩ := ih _ ((ncard_lt_ncard less).trans_eq hn) c u fits rfl
    refine ⟨Z,z,w,hw,Eq.trans ?_ e⟩
    rw [finsum_mem_insert _ nd (toFinite _),finsum_mem_congr rfl agree,
      show u j = v i from Function.update_self _ _ _]
    rw [← finsum_mem_insert _ (by simp : i ∉ B \ {i}) (toFinite _),
      insert_sdiff_singleton,insert_eq_of_mem ib]

omit [Finite G] in
theorem weights_of_assignment {M : Matroid α} (w : α → G) {B : Set α} (b : M.IsBase B)
    (v : α → G) (fit : ∀ i ∈ B, i ∈ M.closure (M.E ∩ {a | w a = v i})) :
    (∑ᶠ i ∈ B, v i) ∈ baseWeights M w := by
  obtain ⟨Z,z,u,h,e⟩ :=
    representatives M (fun g => M.E ∩ {a | w a = g}) (fun _ => inter_subset_left) b v fit
  exact ⟨Z,z,e.trans (finsum_mem_congr rfl fun i hi => (show w i = u i from (h i hi).2).symm)⟩

omit [Finite G] in
theorem full_box {M : Matroid α} (w : α → G) {B : Set α} (b : M.IsBase B) :
    (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) ⊆ baseWeights M w := by
  intro x hx
  obtain ⟨v,fit,rfl⟩ := (mem_finsetSum _ _ _).mp hx
  rw [← finsum_mem_eq_finite_toFinset_sum]
  exact weights_of_assignment w b v fun i hi => fit ((toFinite B).mem_toFinset.mpr hi)


omit [AddCommGroup G] in
theorem missing_total {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) {B : Set α} (b : M.IsBase B) :
    (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + (∑ᶠ g : G, ((M.E ∩ {a | w a = g}).ncard - (B ∩ M.closure (M.E ∩ {a | w a = g})).ncard)) =
      M.E.ncard := by
  let _ := Fintype.ofFinite G
  rw [incidence,← fibre_total M w]
  simp only [finsum_eq_sum_of_fintype,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => Nat.add_sub_of_le (column_le b (hi g))

omit [AddCommGroup G] in
/-- Extend each intersection with the reference basis to a basis
of the whole fibre closure. All weights now have representatives
in a common pool with at most d extra points, where d is the
sum of the column deficiencies. -/
theorem pool {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) {B : Set α} (b : M.IsBase B)
    {d : ℕ} (bound : M.E.ncard ≤ (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + d) :
    ∃ (W : Set α) (P : G → Set α), (W \ B).ncard ≤ d ∧ B ⊆ W ∧ W ⊆ M.E ∧
      (∀ g, M.IsBasis (P g) (M.closure (M.E ∩ {a | w a = g}))) ∧
      (∀ g, B ∩ M.closure (M.E ∩ {a | w a = g}) ⊆ P g) ∧
      (∀ g, P g ⊆ W) ∧ (∀ i ∈ W, ∃ g, i ∈ P g) := by
  let F (g : G) := M.E ∩ {a | w a = g}
  let Y (g : G) := B ∩ M.closure (F g)
  choose P hP inc using fun g : G =>
    (b.indep.inter_right (M.closure (F g))).subset_isBasis_of_subset inter_subset_right
      (M.closure_subset_ground (F g))
  have card (g : G) : (P g).ncard = (F g).ncard := by
    have t := (hP g).encard_eq_eRk
    rw [M.eRk_closure_eq,show M.eRk (F g) = (F g).encard from (hi g).eRk_eq_encard] at t
    exact congrArg ENat.toNat t
  let W := B ∪ ⋃ g, (P g \ Y g)
  have rep (g : G) : P g ⊆ W := by
    intro i m
    by_cases h : i ∈ Y g
    · exact Or.inl h.1
    exact Or.inr (mem_iUnion.mpr ⟨g,m,h⟩)
  have cost : (W \ B).ncard ≤ d := by
    have s : W \ B ⊆ ⋃ g, (P g \ Y g) := fun _ h => h.1.resolve_left h.2
    refine (ncard_le_ncard s).trans ((ncard_iUnion_le_of_finite _).trans ?_)
    have k (g : G) : (P g \ Y g).ncard = (F g).ncard - (Y g).ncard :=
      (ncard_sdiff (inc g)).trans (by rw [card])
    simp_rw [k]
    have t : (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) +
        (∑ᶠ g, ((F g).ncard - (Y g).ncard)) = M.E.ncard := missing_total w hi b
    omega
  refine ⟨W,P,cost,subset_union_left,?_,hP,inc,rep,?_⟩
  · rintro i (k|k)
    · exact b.subset_ground k
    obtain ⟨g,m⟩ := mem_iUnion.mp k
    exact (hP g).indep.subset_ground m.1
  rintro i (k|k)
  · exact ⟨w i,inc _ ⟨k,M.subset_closure _ inter_subset_left ⟨b.subset_ground k,rfl⟩⟩⟩
  obtain ⟨g,m⟩ := mem_iUnion.mp k
  exact ⟨g,m.1⟩

theorem nearby {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) {B : Set α} (b : M.IsBase B)
    {d : ℕ} (bound : M.E.ncard ≤ (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + d) :
    ∃ W : Set α, (W \ B).ncard ≤ d ∧
      ∀ x ∈ baseWeights M w, ∃ Z, M.IsBase Z ∧ Z ⊆ W ∧ x ∈
        ∑ e ∈ (toFinite Z).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})} := by
  obtain ⟨W,P,cost,_,_,hP,_,rep,_⟩ := pool w hi b bound
  refine ⟨W,cost,?_⟩
  rintro x ⟨A,a,rfl⟩
  have fit (i : α) (m : i ∈ A) : i ∈ M.closure (P (w i)) :=
    (hP (w i)).subset_closure
      (M.subset_closure _ (hi (w i)).subset_ground ⟨a.subset_ground m,rfl⟩)
  obtain ⟨Z,z,u,h,e⟩ := representatives M P (fun g => (hP g).indep.subset_ground) a w fit
  refine ⟨Z,z,fun i m => rep _ (h i m),?_⟩
  rw [e,finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
  exact finsetSum_mem_finsetSum _ _ _ fun i m =>
    (hP (u i)).subset (h i ((toFinite Z).mem_toFinset.mp m))

omit [Finite G] [AddCommGroup G] in
theorem index_size {M : Matroid α} {B : Set α} (b : M.IsBase B) :
    (toFinite B).toFinset.card = M.eRank.toNat := by
  rw [← b.encard_eq_eRank,← ncard_eq_toFinset_card]
  rfl

omit [Finite G] [AddCommGroup G] in
theorem distance {M : Matroid α} {B Z W : Set α} (b : M.IsBase B) (z : M.IsBase Z)
    (sub : Z ⊆ W) {d : ℕ} (few : (W \ B).ncard ≤ d) :
    ((toFinite B).toFinset \ (toFinite Z).toFinset).card ≤ d := by
  rw [← ncard_coe_finset,Finset.coe_sdiff,Set.Finite.coe_toFinset,Set.Finite.coe_toFinset]
  have e : B.ncard = Z.ncard := by
    rw [ncard_eq_toFinset_card B (toFinite B),ncard_eq_toFinset_card Z (toFinite Z),
      index_size b,index_size z]
  rw [(ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (toFinite _) (toFinite _)).mp e]
  exact (ncard_le_ncard (sdiff_subset_sdiff sub Subset.rfl)).trans few

omit [Finite G] in
theorem through {M : Matroid α} (w : α → G) {B : Set α} (b : M.IsBase B)
    {e : α} (eb : e ∈ B) :
    (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) ⊆ baseWeights (M ／ {e}) w + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})} := by
  intro y hy
  obtain ⟨v,m,rfl⟩ := (mem_finsetSum _ _ _).mp hy
  have h : M.Indep {e} := b.indep.subset (singleton_subset_iff.mpr eb)
  have t : (M ／ {e}).IsBase (B \ {e}) := h.contract_isBase_iff.mpr
    ⟨by rw [union_singleton,insert_sdiff_singleton,insert_eq_of_mem eb]; exact b,disjoint_sdiff_left⟩
  have f : ∀ i ∈ B, i ∈ M.closure (M.E ∩ {a | w a = v i}) :=
    fun i hi => m ((toFinite B).mem_toFinset.mpr hi)
  have u : (∑ᶠ i ∈ B \ {e}, v i) ∈ baseWeights (M ／ {e}) w := by
    apply weights_of_assignment w t
    intro i hi
    rw [contract_closure_eq,contract_ground]
    refine ⟨M.closure_subset_closure ?_ (f i hi.1),hi.2⟩
    rintro a ⟨p,q⟩
    by_cases eq : a = e
    · exact Or.inr eq
    exact Or.inl ⟨⟨p,eq⟩,q⟩
  refine mem_add.mpr ⟨_,u,v e,f e eb,?_⟩
  rw [add_comm,← finsum_mem_insert _ (by simp : e ∉ B \ {e}) (toFinite _),
    insert_sdiff_singleton,insert_eq_of_mem eb,finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]

omit [Finite G] in
/-- If every exchange into B brings a label already available at
the departing position modulo H, every sum is in the enlarged
product. Move the labels along fundamental circuits. -/
theorem absorb {M : Matroid α} (w : α → G) {B : Set α} (b : M.IsBase B)
    (non : B.Nonempty) (H : AddSubgroup G)
    (all : ∀ e ∈ B, ∀ z ∈ M.E \ B, M.IsBase (insert z (B \ {e})) →
      w z ∈ {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})} + (H : Set G)) :
    baseWeights M w ⊆ (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) + (H : Set G) := by
  let I := (toFinite B).toFinset
  let C (e : α) := {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}
  let P (g : G) := {i ∈ B | g ∈ C i + (H : Set G)}
  have fit (z : α) (ze : z ∈ M.E) : z ∈ M.closure (P (w z)) := by
    by_cases zb : z ∈ B
    · exact M.subset_closure (P (w z)) (fun i m => b.subset_ground m.1)
        ⟨zb,mem_add.mpr ⟨w z,M.subset_closure _ inter_subset_left ⟨ze,rfl⟩,
          0,H.zero_mem,add_zero _⟩⟩
    have m : z ∈ M.closure B := by rw [b.closure_eq]; exact ze
    have k := b.indep.fundCircuit_isCircuit m zb
    apply M.closure_subset_closure _ (k.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit _ _))
    rintro e ⟨h,n⟩
    have ne : e ≠ z := n
    have eb : e ∈ B := (mem_insert_iff.mp (M.fundCircuit_subset_insert z B h)).resolve_left ne
    have v := b.exchange_isBase_of_indep' eb zb ((b.indep.mem_fundCircuit_iff m zb).mp h)
    rw [← Set.insert_sdiff_singleton_comm ne.symm] at v
    exact ⟨eb,all e eb z ⟨ze,zb⟩ v⟩
  rintro _ ⟨Z,t,rfl⟩
  have ss : ∀ g, P g ⊆ M.E := fun g i m => b.subset_ground m.1
  obtain ⟨A,a,u,h,e⟩ := representatives M P ss t w (fun i m => fit i (t.subset_ground m))
  have ab := a.eq_of_subset_isBase b (fun i m => (h i m).1)
  subst A
  have ni : I.Nonempty := (toFinite B).toFinset_nonempty.mpr non
  rw [e,finsum_mem_eq_finite_toFinset_sum _ (toFinite _),← wide_sum C H I ni]
  exact finsetSum_mem_finsetSum _ _ u (fun i m => (h i ((toFinite B).mem_toFinset.mp m)).2)

omit [Finite G] in
theorem exchange_included {M : Matroid α} (w : α → G) {B : Set α}
    {e z : α} (nz : z ∉ B) (v : M.IsBase (insert z (B \ {e}))) :
    ({w z} : Set G) + (∑ i ∈ (toFinite B).toFinset.erase e,
      {g | i ∈ M.closure (M.E ∩ {a | w a = g})}) ⊆
      {x : G | ∃ Z : Set α, M.IsBase Z ∧ (B \ Z).ncard ≤ 1 ∧
      x ∈ ∑ i ∈ (toFinite Z).toFinset, {g | i ∈ M.closure (M.E ∩ {a | w a = g})}} := by
  let C (i : α) := {g | i ∈ M.closure (M.E ∩ {a | w a = g})}
  have u : B \ insert z (B \ {e}) ⊆ {e} := by
    rintro a ⟨m,n⟩
    exact Classical.byContradiction fun d => n (Or.inr ⟨m,d⟩)
  have k : (toFinite B).toFinset.erase e = (toFinite (B \ {e})).toFinset := by
    ext i
    simp [and_comm]
  intro x hx
  refine ⟨_,v,(ncard_le_ncard u).trans (ncard_singleton _).le,?_⟩
  rw [Set.Finite.toFinset_insert,Finset.sum_insert (by simp [nz])]
  rw [k] at hx
  have m : w z ∈ C z := M.subset_closure _ inter_subset_left ⟨v.subset_ground (mem_insert _ _),rfl⟩
  exact add_subset_add_right (singleton_subset_iff.mpr m) hx

theorem box_core {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (ap : AddAction.stabilizer G (baseWeights M w) = ⊥)
    {B : Set α} (b : M.IsBase B)
    (bound : M.E.ncard ≤ (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + 2)
    (hp : ∀ e ∈ B, AddAction.stabilizer G (baseWeights (M ／ {e}) w + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) ≠ ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) : False := by
  let I := (toFinite B).toFinset
  let C (e : α) := {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}
  let S := baseWeights M w
  let T := ∑ i ∈ I, C i
  let U := {x : G | ∃ Z : Set α, M.IsBase Z ∧ (B \ Z).ncard ≤ 1 ∧
      x ∈ ∑ i ∈ (toFinite Z).toFinset, {g | i ∈ M.closure (M.E ∩ {a | w a = g})}}
  have r : I.card = M.eRank.toNat := index_size b
  have n : 2 ≤ B.ncard := by
    rw [ncard_eq_toFinset_card B (toFinite _),index_size b]
    exact rank_two M w hi bad
  have nb : B.Nonempty := (ncard_pos (toFinite _)).mp (by omega)
  have non : I.Nonempty := (toFinite B).toFinset_nonempty.mpr nb
  have ne : ∀ i ∈ I, (C i).Nonempty := fun i m => ⟨w i,
    M.subset_closure _ inter_subset_left ⟨b.subset_ground ((toFinite B).mem_toFinset.mp m),rfl⟩⟩
  have proper {Z : Set α} (z : M.IsBase Z) (few : (B \ Z).ncard ≤ 1) :
      T ∪ (∑ i ∈ (toFinite Z).toFinset, C i) ⊂ S := by
    have k := ncard_inter_add_ncard_sdiff_eq_ncard B Z (toFinite _)
    obtain ⟨e,eb,ez⟩ := (ncard_pos (toFinite (B ∩ Z))).mp (by omega)
    have m := union_subset (through w b eb) (through w z ez)
    refine ⟨union_subset (full_box w b) (full_box w z),fun h => hp e eb ?_⟩
    have eq := subset_antisymm
      (fan_subset w (b.indep.subset (singleton_subset_iff.mpr eb))) (h.trans m)
    rw [eq]
    exact ap
  have st : T ⊂ S := by simpa only [T,I,union_self] using proper b (by simp)
  have inc : T ⊆ U := fun x h => ⟨B,b,by simp,h⟩
  have sub : U ⊆ S := by
    rintro x ⟨Z,z,_,m⟩
    exact full_box w z m
  have stage : ∀ x ∈ U, x ∉ (∑ i ∈ I, C i) → ∃ L : Finset α, L.card = I.card ∧
      (I \ L).card ≤ 1 ∧ x ∈ (∑ i ∈ L, C i) ∧ (∑ i ∈ L, C i) ⊆ U ∧
      (∑ i ∈ I, C i) ∪ (∑ i ∈ L, C i) ⊂ S := by
    rintro x ⟨Z,z,few,m⟩ _
    refine ⟨(toFinite Z).toFinset,(index_size z).trans r.symm,?_,m,
      fun y h => ⟨Z,z,few,h⟩,proper z few⟩
    unfold I
    rw [← ncard_coe_finset,Finset.coe_sdiff,Set.Finite.coe_toFinset,Set.Finite.coe_toFinset]
    exact few
  have extra : ∀ H : AddSubgroup G, (∑ i ∈ I, C i) + (H : Set G) = U →
      ∃ e ∈ I, ∃ z : G, z ∉ C e + (H : Set G) ∧
        ({z} : Set G) + (∑ i ∈ I.erase e, C i) ⊆ U := by
    intro H eq
    by_contra! no
    have a : ∀ e ∈ B, ∀ z ∈ M.E \ B, M.IsBase (insert z (B \ {e})) →
        w z ∈ C e + (H : Set G) := by
      rintro e eb z ⟨_,zb⟩ v
      by_contra m
      exact no e ((toFinite B).mem_toFinset.mpr eb) (w z) m (exchange_included w zb v)
    have full : S ⊆ U := (absorb w b nb H a).trans eq.subset
    have zero : H = ⊥ := by
      apply eq_bot_iff.mpr
      rw [← ap]; change H ≤ AddAction.stabilizer G S; rw [subset_antisymm full sub,← eq]
      exact widen _ _
    rw [zero] at eq
    have q : T = U := (add_zero T).symm.trans eq
    exact st.2 (full.trans q.symm.subset)
  change M.E.ncard ≤ (∑ i ∈ I, (C i).ncard) + 2 at bound
  obtain ⟨V,J,vs,hj,price⟩ := start_two C non ne ap sub st inc stage
    (by rw [r]; exact bad.trans bound) extra
  obtain ⟨W,k,rep⟩ := nearby w hi b bound
  have cover : ∀ x ∈ S, ∃ L : Finset α, L.card = I.card ∧ (I \ L).card ≤ 2 ∧
      x ∈ (∑ i ∈ L, C i) ∧ (∑ i ∈ L, C i) ⊆ S := by
    intro x hx
    obtain ⟨Z,z,l,m⟩ := rep x hx
    exact ⟨(toFinite Z).toFinset,(index_size z).trans r.symm,distance b z l k,m,full_box w z⟩
  have size := finish_from C cover ap vs hj price
  rw [r] at size
  unfold S at size
  omega

/-- A single reference basis detects all but at most two units
of the ground size. No density or minor minimality is required. -/
theorem two_deficits {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (ap : AddAction.stabilizer G (baseWeights M w) = ⊥)
    {B : Set α} (b : M.IsBase B)
    (bound : M.E.ncard ≤ (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + 2) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  induction hn : M.E.ncard using Nat.strong_induction_on generalizing M B with
  | h n ih =>
    rw [← hn]
    by_contra! bad
    refine box_core w hi ap b bound ?_ (by omega)
    intro e eb free
    have h := b.subset_ground eb
    obtain ⟨eq,lower⟩ := fan_free w hi e h free
    have i : M.Indep {e} := b.indep.subset (singleton_subset_iff.mpr eb)
    let V := B \ {e}
    have v : (M ／ {e}).IsBase V := i.contract_isBase_iff.mpr
      ⟨by unfold V; rw [union_singleton,insert_sdiff_singleton,insert_eq_of_mem eb]; exact b,
       disjoint_sdiff_left⟩
    obtain ⟨N,vn,defN,keep,sub,hj,hw,hr,hc⟩ := contract_data M w i hi v.indep
    have c : N.IsBase V := by
      have u : N.E ⊆ (M ／ {e}).E := by
        intro x hx
        have j : ((M ／ {e}) ↾ N.E).Indep (N.E ∩ {i | w i = w x}) := defN ▸ hj (w x)
        exact (restrict_indep_iff.mp j).1.subset_ground ⟨hx,rfl⟩
      rw [defN]
      exact (isBase_restrict_iff u).mpr (v.isBasis_of_subset u vn)
    let C (L : Matroid α) (x : α) := {g : G | x ∈ L.closure (L.E ∩ {a | w a = g})}
    have step : (∑ x ∈ (toFinite V).toFinset, (C M x).ncard) ≤
        (∑ x ∈ (toFinite V).toFinset, (C N x).ncard) := by
      apply Finset.sum_le_sum
      intro x m
      exact ncard_le_ncard (fun g h => keep x (vn ((toFinite V).mem_toFinset.mp m)) g h)
    have split : (∑ x ∈ (toFinite B).toFinset, (C M x).ncard) =
        (C M e).ncard + ∑ x ∈ (toFinite V).toFinset, (C M x).ncard := by
      have k : (toFinite B).toFinset = insert e (toFinite V).toFinset := by
        ext x
        by_cases ex : x = e
        · simp [ex,eb]
        simp [ex,V]
      rw [k,Finset.sum_insert (by simp [V])]
    change M.E.ncard ≤ (∑ x ∈ (toFinite B).toFinset, (C M x).ncard) + 2 at bound
    change N.E.ncard + (C M e).ncard = M.E.ncard at hc
    have next : N.E.ncard ≤ (∑ x ∈ (toFinite V).toFinset, (C N x).ncard) + 2 := by omega
    have t := ih _ ((ncard_lt_ncard sub).trans_eq hn) hj (by rw [hw]; exact eq) c next rfl
    rw [hw] at t
    change (baseWeights (M ／ {e}) w).ncard + (C M e).ncard ≤ _ at lower
    omega


omit [AddCommGroup G] in
theorem double_count {M : Matroid α} (w : α → G)
    (dense : ∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g})))
    {B : Set α} (b : M.IsBase B) :
    2 * M.eRank.toNat ≤ (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) := by
  have t := Finset.sum_le_sum (s := (toFinite B).toFinset) (f := fun _ => 2)
    (g := fun e => {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard)
    (fun e m => row_two w dense e (b.subset_ground ((toFinite B).mem_toFinset.mp m)))
  rw [Finset.sum_const,smul_eq_mul,index_size b,mul_comm] at t
  exact t

/-- The full bound through two elements beyond twice the rank
when each element lies in two fibre closures. -/
theorem near_double {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (ap : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (dense : ∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g})))
    (tight : M.E.ncard ≤ 2 * M.eRank.toNat + 2) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  obtain ⟨B,b⟩ := M.exists_isBase
  have t := double_count w dense b
  exact two_deficits w hi ap b (by omega)

/-- Three incidences outside a reference basis. Each label has an
independent support, and each basis point admits at least two labels.
The supports can overlap. -/
def H1 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (N : Matroid α)
    (P : G → Set α) (S : Set G),
    ¬ IsAddCyclic G → (∀ g, N.Indep (P g)) → (∀ i ∈ N.E, ∃ g, i ∈ P g) →
    N.E.ncard ≤ N.eRank.toNat + 3 →
    (∃ B, N.IsBase B ∧ (∀ e ∈ B, ∃ g, e ∈ P g ∧ ∃ h, e ∈ P h ∧ g ≠ h) ∧
      (∑ᶠ g, (P g ∩ B).ncard) + 3 = (∑ᶠ g, (P g).ncard)) →
    S = {x | ∃ Z, N.IsBase Z ∧ ∃ u : α → G,
      (∀ i ∈ Z, i ∈ P (u i)) ∧ x = ∑ᶠ i ∈ Z, u i} →
    AddAction.stabilizer G S = ⊥ →
    (∑ᶠ g, (P g).ncard) + 1 ≤ S.ncard + N.eRank.toNat

/-- All bases have at least four missing incidences. For every
affordable contraction, even the union over all possible labels
at the contracted point has a nontrivial period. -/
def H2 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    (∀ R I : Set α, M.Spanning R → I ⊆ R →
        (∀ g : G, M.Indep ((R ∩ {a | w a = g}) ∪ I)) →
        2 * (M.E \ R).ncard ≤ M.E.ncard - M.eRank.toNat →
        (R \ I).ncard < M.E.ncard →
        AddAction.stabilizer G (baseWeights ((M ↾ R) ／ I) w) = ⊥ →
        (baseWeights M w).ncard <
          (baseWeights ((M ↾ R) ／ I) w).ncard + (M.E \ R).ncard) →
    (∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g}))) →
    2 ≤ M.eRank.toNat → M.eRank.toNat + 7 ≤ M.E.ncard → 7 ≤ (baseWeights M w).ncard →
    2 * M.eRank.toNat + 4 ≤ M.E.ncard →
    (∀ B, M.IsBase B → (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + 4 ≤ M.E.ncard) →
    (∀ e ∈ M.E, 2 * ({g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard - 1) ≤ M.E.ncard - M.eRank.toNat →
      AddAction.stabilizer G (baseWeights (M ／ {e}) w + {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}) ≠ ⊥) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

theorem three (h1 : H1) {M : Matroid α} (w : α → G) (cy : ¬ IsAddCyclic G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (ap : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (dense : ∀ e ∈ M.E, (∃ g : G, w e ≠ g ∧ e ∈ M.closure (M.E ∩ {a | w a = g})))
    {B : Set α} (b : M.IsBase B) (bound : M.E.ncard = (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + 3) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  obtain ⟨W,P,cost,bw,we,hP,inc,rep,ne⟩ := pool w hi b bound.le
  let N := M ↾ W
  have span : M.Spanning W := (spanning_iff_exists_isBase_subset we).mpr ⟨_,b,bw⟩
  have lift {Z} (z : N.IsBase Z) : M.IsBase Z :=
    ((isBase_restrict_iff we).mp z).isBase_of_spanning span
  have bn : N.IsBase B := (isBase_restrict_iff we).mpr (b.isBasis_of_subset we bw)
  have rank : N.eRank = M.eRank := by rw [← bn.encard_eq_eRank,← b.encard_eq_eRank]
  have size : N.E.ncard ≤ N.eRank.toNat + 3 := by
    change W.ncard ≤ _
    have cb : B.ncard = M.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
    rw [ncard_sdiff bw] at cost
    rw [rank]
    omega
  have hj (g : G) : N.Indep (P g) := restrict_indep_iff.mpr ⟨(hP g).indep,rep g⟩
  have spec : baseWeights M w = {x | ∃ Z, N.IsBase Z ∧ ∃ u : α → G,
      (∀ i ∈ Z, i ∈ P (u i)) ∧ x = ∑ᶠ i ∈ Z, u i} := by
    apply Subset.antisymm
    · rintro x ⟨A,a,rfl⟩
      have fit (i : α) (m : i ∈ A) : i ∈ M.closure (P (w i)) :=
        (hP (w i)).subset_closure
          (M.subset_closure _ (hi (w i)).subset_ground ⟨a.subset_ground m,rfl⟩)
      obtain ⟨Z,z,u,h,e⟩ := representatives M P (fun g => (hP g).indep.subset_ground) a w fit
      have zw : Z ⊆ W := fun i m => rep _ (h i m)
      exact ⟨Z,(isBase_restrict_iff we).mpr (z.isBasis_of_subset we zw),u,h,e⟩
    rintro x ⟨Z,z,u,h,rfl⟩
    exact weights_of_assignment w (lift z) u fun i m => (hP (u i)).subset (h i m)
  have card (g : G) : (P g).ncard = (M.E ∩ {a | w a = g}).ncard := by
    have t := (hP g).encard_eq_eRk
    rw [M.eRk_closure_eq,(hi g).eRk_eq_encard] at t
    exact congrArg ENat.toNat t
  have same (g : G) : P g ∩ B = B ∩ M.closure (M.E ∩ {a | w a = g}) :=
    Subset.antisymm (fun _ m => ⟨m.2,(hP g).subset m.1⟩) (fun _ m => ⟨inc g m,m.1⟩)
  have two (e : α) (m : e ∈ B) : ∃ g, e ∈ P g ∧ ∃ h, e ∈ P h ∧ g ≠ h := by
    have he := b.subset_ground m
    obtain ⟨g,t,h⟩ := dense e he
    exact ⟨w e,inc _ ⟨m,M.subset_closure _ inter_subset_left ⟨he,rfl⟩⟩,g,inc _ ⟨m,h⟩,t⟩
  have bill : (∑ᶠ g, (P g ∩ B).ncard) + 3 = (∑ᶠ g, (P g).ncard) := by
    simp_rw [same,card]
    rw [fibre_total M w,← incidence M w B]
    exact bound.symm
  have t := h1 α G N P (baseWeights M w) cy hj ne size ⟨B,bn,two,bill⟩ spec ap
  simp_rw [card] at t
  rw [fibre_total M w,rank] at t
  exact t

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1_H2_R1.H1 := by
  intro h1 h2 α G _ _ _ M w cy hi ap hd dense
  by_contra fail
  have bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard := by omega
  have big := SmallNullity.seven_sums M w hi ap bad
  have r := rank_two M w hi bad
  have gap (B : Set α) (b : M.IsBase B) : (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + 4 ≤ M.E.ncard := by
    have lo : (∑ e ∈ (toFinite B).toFinset, {g : G | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard) + 3 ≤ M.E.ncard := by
      by_contra! l
      have := two_deficits w hi ap b (by omega)
      omega
    by_contra! l
    have := three h1 w cy hi ap dense b (by omega)
    omega
  obtain ⟨B,b⟩ := M.exists_isBase
  have s := double_count w dense b
  have g := gap B b
  exact fail (h2 α G M w cy hi ap hd dense r (by omega) big (by omega) gap (fan_period w hi hd))

end OMA.R_opg_bases_of_many_weights_R1_H2_R1_H1_R1
