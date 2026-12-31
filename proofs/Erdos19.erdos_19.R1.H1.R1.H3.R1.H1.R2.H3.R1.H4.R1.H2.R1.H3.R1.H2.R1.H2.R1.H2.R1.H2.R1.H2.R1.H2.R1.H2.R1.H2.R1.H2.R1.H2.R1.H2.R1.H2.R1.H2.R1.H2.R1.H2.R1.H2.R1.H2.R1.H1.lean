import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Full unconditional all-`n` proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R2.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`6 ≤ D_b`, `n ≤ q_CL` corner Wave `k_inf`)
via `E19H3PeelV5.color_LU_qCL_best`, Mendelsohn-Dulmage Slack-Hall `konig_direct_r0_md`,
and unbounded-`k` `close_branchB_db` (non-vacuous even when `#D < 2K - 2`). -/


/- Part 1: Galvin kernel engine, two-tier rank list-edge-coloring, and Hall matching helpers. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def adjacent {α β : Type*} (e f : α × β) : Prop :=
  e.1 = f.1 ∨ e.2 = f.2


private def row {α β : Type*} [DecidableEq α] (E : Finset (α × β)) (x : α) :=
  E.filter (fun e => e.1 = x)

private def col {α β : Type*} [DecidableEq β] (E : Finset (α × β)) (y : β) :=
  E.filter (fun e => e.2 = y)

private def isMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ adjacent e f

private theorem card_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β)
    (hinj : Set.InjOn f (S : Set α)) (hmap : ∀ a ∈ S, f a ∈ T) :
    S.card ≤ T.card ∧ (S.card = T.card → ∀ b ∈ T, ∃ a ∈ S, f a = b) := by
  classical
  have hsub : S.image f ⊆ T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hmap a ha
  have hc := Finset.card_image_of_injOn hinj
  refine ⟨hc ▸ Finset.card_le_card hsub, ?_⟩
  intro he b hb
  have heq : S.image f = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Finset.mem_image.mp (heq.symm ▸ hb)

private theorem row_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (x : α) :
    (row E x).card ≤ Y.card ∧
      ((row E x).card = Y.card → ∀ y ∈ Y, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (row E x) Y Prod.snd
    (fun a ha b hb h => Prod.ext
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).2)
  refine ⟨hle, fun hc y hy => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hw⟩ := hall hc y hy
  obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp

private theorem col_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : Finset α} {Y : Finset β} {E : Finset (α × β)} (hE : E ⊆ X ×ˢ Y) (y : β) :
    (col E y).card ≤ X.card ∧
      ((col E y).card = X.card → ∀ x ∈ X, (x, y) ∈ E) := by
  obtain ⟨hle, hall⟩ := card_fiber (col E y) X Prod.fst
    (fun a ha b hb h => Prod.ext h
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    (fun a ha => (Finset.mem_product.mp (hE (Finset.mem_filter.mp ha).1)).1)
  refine ⟨hle, fun hc x hx => ?_⟩
  obtain ⟨⟨v, w⟩, hp, hv⟩ := hall hc x hx
  obtain ⟨hp, hw⟩ := Finset.mem_filter.mp hp
  change v = x at hv; change w = y at hw
  simpa [hv, hw] using hp


/-- Hall matching from `S` into `T` where every `s ∈ S` has neighborhood `N s ⊆ T`. -/
private theorem hall_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (N : α → Finset β)
    (hhall : ∀ A ⊆ S, A.card ≤ (A.biUnion N).card) :
    ∃ f : S → β, (∀ x : S, f x ∈ N x.1) ∧ Function.Injective f := by
  classical
  have hcond : ∀ A : Finset S, A.card ≤ (A.biUnion fun x : S => N x.1).card := by
    intro A
    have himg : A.image Subtype.val ⊆ S := fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2
    have hcard : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective A Subtype.val_injective
    have hbi : (A.image Subtype.val).biUnion N = A.biUnion (fun x : S => N x.1) := by
      ext b; simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨x, hxA, rfl⟩, hb⟩; exact ⟨x, hxA, hb⟩
      · rintro ⟨x, hxA, hb⟩; exact ⟨x.1, ⟨x, hxA, rfl⟩, hb⟩
    rw [← hcard, ← hbi]
    exact hhall (A.image Subtype.val) himg
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : S => N x.1)).mp hcond
  exact ⟨f, hfmem, hfinj⟩

end E19PairwiseBCollision


/- Part 3A: Linear-space setup, assembly bridge, grid helpers, and reserved matching lemmas. -/

open Finset
open scoped Classical

namespace E19PairwiseBCollision

private def pairOf {n : ℕ} (e : Fin n × Fin n) : Finset (Fin n) := {e.1, e.2}

private def U_of {n : ℕ} (B : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ B

private def LU_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (L.erase B).filter (fun e => 2 ≤ (e ∩ U_of B).card)

private def crossG {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (B ×ˢ U_of B).filter (fun e => pairOf e ∈ L)

private def H2_of {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (LU_of L B).filter (fun a => a.card = 2)

private def T_of {n : ℕ} (F : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (fun a => v ∈ a)

private def Fhit_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  F.filter (fun a => (a ∩ B).Nonempty)

private def hitB_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) (y : Fin n) : ℕ :=
  (F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)).card

private def B0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 0)

private def B1_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 1)

private def B2_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter (fun x => (T_of F x).card = 2)

private def D0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0)

private def C0_of {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Finset (Fin n) :=
  (U_of B).filter (fun y => hitB_of F B y = 0 ∧ (T_of F y).card = (U_of B).card - 1)

private lemma mem_U_iff {n : ℕ} {B : Finset (Fin n)} {y : Fin n} : y ∈ U_of B ↔ y ∉ B := by
  simp [U_of]

private lemma card_U_add_card_B {n : ℕ} (B : Finset (Fin n)) : (U_of B).card + B.card = n := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

private lemma unique_block_of_two {n : ℕ} {L : Finset (Finset (Fin n))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a c : Finset (Fin n)} (ha : a ∈ L) (hc : c ∈ L)
    {x y : Fin n} (hxy : x ≠ y) (hxa : x ∈ a) (hya : y ∈ a) (hxc : x ∈ c) (hyc : y ∈ c) :
    a = c := by
  by_contra hne
  have hsub : ({x, y} : Finset (Fin n)) ⊆ a ∩ c := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_inter.mpr (by constructor <;> assumption)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at h1
  have h2 := hlin a ha c hc hne
  omega

private lemma pair_mem_H2_disjoint {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (ha : a ∈ H2_of L B) : Disjoint a B := by
  obtain ⟨haLU, hacard⟩ := Finset.mem_filter.mp ha
  have h2 := (Finset.mem_filter.mp haLU).2
  have hsub : a ∩ U_of B ⊆ a := Finset.inter_subset_left
  have heq : a ∩ U_of B = a := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine Finset.disjoint_left.mpr fun x hxa hxB => ?_
  have := Finset.mem_inter.mp (heq.symm ▸ hxa)
  exact mem_U_iff.mp this.2 hxB

private lemma block_inter_B_add_inter_U {n : ℕ} (B a : Finset (Fin n)) :
    (a ∩ B).card + (a ∩ U_of B).card = a.card := by
  have hun : (a ∩ B) ∪ (a ∩ U_of B) = a := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, mem_U_iff]; tauto
  have hdisj : Disjoint (a ∩ B) (a ∩ U_of B) := Finset.disjoint_left.mpr fun x h1 h2 =>
    mem_U_iff.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hun]

private lemma LU_inter_B_le_one {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (ha : a ∈ LU_of L B) : (a ∩ B).card ≤ 1 := by
  have haE := (Finset.mem_filter.mp ha).1
  exact hlin a (Finset.mem_erase.mp haE).2 B hB (Finset.mem_erase.mp haE).1

private lemma H2_mem_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z) :
    ({y, z} : Finset (Fin n)) ∈ H2_of L B ↔ ({y, z} : Finset (Fin n)) ∈ L := by
  constructor
  · intro h
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  · intro hL
    have hne : ({y, z} : Finset (Fin n)) ≠ B := fun h => mem_U_iff.mp hy (h ▸ Finset.mem_insert_self y {z})
    have hinter : ({y, z} : Finset (Fin n)) ∩ U_of B = {y, z} := by
      ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact And.left
      · rintro (rfl | rfl); exact ⟨Or.inl rfl, hy⟩; exact ⟨Or.inr rfl, hz⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hL⟩, ?_⟩, Finset.card_pair hyz⟩
    rw [hinter, Finset.card_pair hyz]

private lemma mem_LU_of_two_in_U {n : ℕ} {L : Finset (Finset (Fin n))} {B a : Finset (Fin n)}
    (haL : a ∈ L) {y z : Fin n} (hy : y ∈ U_of B) (hz : z ∈ U_of B) (hyz : y ≠ z)
    (hya : y ∈ a) (hza : z ∈ a) : a ∈ LU_of L B := by
  have hne : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ hya)
  have hsub : ({y, z} : Finset (Fin n)) ⊆ a ∩ U_of B := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hya, hy⟩
    · exact Finset.mem_inter.mpr ⟨hza, hz⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hyz] at hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, haL⟩, hc⟩

/-- Partition identity: for every `y ∈ U`, `∑_{a ∈ T(y)} (|a ∩ U| - 1) = |U| - 1`. -/
private lemma sum_T_card_sub_one {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := by
  let F := LU_of L B
  let T := T_of F y
  have hdisj : (T : Set (Finset (Fin n))).PairwiseDisjoint (fun a => (a ∩ U_of B).erase y) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun w hwa hwc => ?_
    obtain ⟨hwy, hwai⟩ := Finset.mem_erase.mp hwa
    obtain ⟨_, hwci⟩ := Finset.mem_erase.mp hwc
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hwy (Finset.mem_inter.mp hwai).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_inter.mp hwci).1 (Finset.mem_filter.mp hc).2)
  have hbiu : T.biUnion (fun a => (a ∩ U_of B).erase y) = (U_of B).erase y := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_inter]
    constructor
    · rintro ⟨a, _, hwy, _, hwU⟩; exact ⟨hwy, hwU⟩
    · rintro ⟨hwy, hwU⟩
      obtain ⟨a, haL, hwa, hya⟩ := hcov w y hwy
      have haF : a ∈ F := mem_LU_of_two_in_U haL hwU hy hwy hwa hya
      exact ⟨a, Finset.mem_filter.mpr ⟨haF, hya⟩, hwy, hwa, hwU⟩
  have hcard := Finset.card_biUnion hdisj
  rw [hbiu, Finset.card_erase_of_mem hy] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hya : y ∈ a ∩ U_of B := Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, hy⟩
  exact (Finset.card_erase_of_mem hya).symm

private lemma deg_LU_u_le {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card ≤ (U_of B).card - 1 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  have hle : (T_of (LU_of L B) y).sum (fun _ => 1) ≤ (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) :=
    Finset.sum_le_sum fun a ha => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      omega
  rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at hle
  exact hle

private lemma T_card_eq_u_sub_one_iff {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (T_of (LU_of L B) y).card = (U_of B).card - 1 ↔
      ∀ a ∈ T_of (LU_of L B) y, (a ∩ U_of B).card = 2 := by
  have hsum := sum_T_card_sub_one hlin hcov hy
  constructor
  · intro heq a ha
    have hge : ∀ c ∈ T_of (LU_of L B) y, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
    have hlt : ¬ (2 ≤ (a ∩ U_of B).card - 1) := by
      intro h2
      have hsum_er : (T_of (LU_of L B) y).card - 1 ≤
          ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
        calc (T_of (LU_of L B) y).card - 1
            = ((T_of (LU_of L B) y).erase a).card := (Finset.card_erase_of_mem ha).symm
          _ = ((T_of (LU_of L B) y).erase a).sum (fun _ => 1) := by simp
          _ ≤ ((T_of (LU_of L B) y).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
              Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
      have hadd := Finset.add_sum_erase (T_of (LU_of L B) y) (fun c => (c ∩ U_of B).card - 1) ha
      omega
    have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    omega
  · intro hall
    have h1 : (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1) = (T_of (LU_of L B) y).card := by
      calc (T_of (LU_of L B) y).sum (fun a => (a ∩ U_of B).card - 1)
          = (T_of (LU_of L B) y).sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by rw [hall a ha]
        _ = (T_of (LU_of L B) y).card := by simp
    omega

/-- When `|T(y)| = u - 2`, there is a unique `a₀ ∈ T(y)` with `|a₀ ∩ U| = 3` and all other `a ∈ T(y)` have `|a ∩ U| = 2`. -/
private lemma T_card_eq_u_sub_two_structure {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) (hu2 : 2 ≤ (U_of B).card) (hT : (T_of (LU_of L B) y).card = (U_of B).card - 2) :
    ∃ a₀ ∈ T_of (LU_of L B) y, (a₀ ∩ U_of B).card = 3 ∧
      ∀ a ∈ T_of (LU_of L B) y, a ≠ a₀ → (a ∩ U_of B).card = 2 := by
  let T := T_of (LU_of L B) y
  have hsum : T.sum (fun a => (a ∩ U_of B).card - 1) = (U_of B).card - 1 := sum_T_card_sub_one hlin hcov hy
  have hT' : T.card = (U_of B).card - 2 := hT
  have hge : ∀ c ∈ T, 1 ≤ (c ∩ U_of B).card - 1 := fun c hc => by
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2; omega
  have hex : ∃ a₀ ∈ T, 3 ≤ (a₀ ∩ U_of B).card := by
    by_contra hall
    push Not at hall
    have h1 : T.sum (fun a => (a ∩ U_of B).card - 1) = T.card := by
      calc T.sum (fun a => (a ∩ U_of B).card - 1)
          = T.sum (fun _ => 1) := Finset.sum_congr rfl fun a ha => by
            have := hall a ha; have := hge a ha; omega
        _ = T.card := by simp
    omega
  obtain ⟨a₀, ha₀, h3⟩ := hex
  have hadd := Finset.add_sum_erase T (fun c => (c ∩ U_of B).card - 1) ha₀
  have hsum_er : T.card - 1 ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc T.card - 1 = (T.erase a₀).card := (Finset.card_erase_of_mem ha₀).symm
      _ = (T.erase a₀).sum (fun _ => 1) := by simp
      _ ≤ (T.erase a₀).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase hc)
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have h3eq : (a₀ ∩ U_of B).card = 3 := by omega
  refine ⟨a₀, ha₀, h3eq, fun a ha hne => ?_⟩
  have ha_er : a ∈ T.erase a₀ := Finset.mem_erase.mpr ⟨hne, ha⟩
  have hadd2 := Finset.add_sum_erase (T.erase a₀) (fun c => (c ∩ U_of B).card - 1) ha_er
  have hsum_er2 : (T.erase a₀).card - 1 ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) := by
    calc (T.erase a₀).card - 1 = ((T.erase a₀).erase a).card := (Finset.card_erase_of_mem ha_er).symm
      _ = ((T.erase a₀).erase a).sum (fun _ => 1) := by simp
      _ ≤ ((T.erase a₀).erase a).sum (fun c => (c ∩ U_of B).card - 1) :=
          Finset.sum_le_sum fun c hc => hge c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
  have hce : (T.erase a₀).card = T.card - 1 := Finset.card_erase_of_mem ha₀
  have h2a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hce_pos : 1 ≤ (T.erase a₀).card := Finset.card_pos.mpr ⟨a, ha_er⟩
  omega

/-- Exact column degree in `G`: `|col G y| + hitB y = |B|`. -/
private lemma col_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ U_of B) :
    (col (crossG L B) y).card + hitB_of (LU_of L B) B y = B.card := by
  let F := LU_of L B
  let G := crossG L B
  let B_miss := B.filter (fun x => (x, y) ∉ G)
  let B_hit := B.filter (fun x => (x, y) ∈ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := B) (fun x => (x, y) ∈ G)
  have hcol_eq : (col G y).card = B_hit.card := by
    have himg : B_hit.image (fun x => (x, y)) = col G y := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, B_hit, col]
      constructor
      · rintro ⟨x, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hey⟩
        have hxB := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).1
        exact ⟨e.1, ⟨hxB, hey ▸ hG⟩, Prod.ext rfl hey.symm⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  have hmiss_eq : B_miss.card = hitB_of F B y := by
    let Fhit_y := F.filter (fun a => y ∈ a ∧ (a ∩ B).Nonempty)
    refine Finset.card_bij (fun x hx => (hcov x y (fun h => mem_U_iff.mp hy (h ▸ (Finset.mem_filter.mp hx).1))).choose)
      ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxB, hnG⟩ := Finset.mem_filter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have ha := (hcov x y hxy).choose_spec
      set a := (hcov x y hxy).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ ha.2.2)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a ha.1 B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨ha.2.2, hy⟩⟩
        by_contra hlt
        have hcB : (a ∩ B).card = 1 := by omega
        have hcU : (a ∩ U_of B).card = 1 := by omega
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact ha.2.1; exact ha.2.2
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hy⟩, hpair ▸ ha.1⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, ha.1⟩, h2U⟩,
        ha.2.2, ⟨x, Finset.mem_inter.mpr ⟨ha.2.1, hxB⟩⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁B := (Finset.mem_filter.mp hx₁).1
      have hx₂B := (Finset.mem_filter.mp hx₂).1
      have h1 := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose_spec
      have h2 := (hcov x₂ y (fun h => mem_U_iff.mp hy (h ▸ hx₂B))).choose_spec
      set a := (hcov x₁ y (fun h => mem_U_iff.mp hy (h ▸ hx₁B))).choose
      have haB : a ≠ B := fun h => mem_U_iff.mp hy (h ▸ h1.2.2)
      have hle1 := hlin a h1.1 B hB haB
      have h1m : x₁ ∈ a ∩ B := Finset.mem_inter.mpr ⟨h1.2.1, hx₁B⟩
      have h2m : x₂ ∈ a ∩ B := Finset.mem_inter.mpr ⟨heq ▸ h2.2.1, hx₂B⟩
      exact Finset.card_le_one.mp hle1 _ h1m _ h2m
    · intro a ha
      obtain ⟨haF, hya, ⟨x, hx⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hxa, hxB⟩ := Finset.mem_inter.mp hx
      have hxy : x ≠ y := fun h => mem_U_iff.mp hy (h ▸ hxB)
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      have hnG : (x, y) ∉ G := by
        intro hG
        have hpL := (Finset.mem_filter.mp hG).2
        have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
          (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩
        have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
        omega
      refine ⟨x, Finset.mem_filter.mpr ⟨hxB, hnG⟩, ?_⟩
      have hsp := (hcov x y hxy).choose_spec
      exact unique_block_of_two hlin hsp.1 haL hxy hsp.2.1 hsp.2.2 hxa hya
  rw [hcol_eq, ← hmiss_eq]
  exact hpart

/-- Exact row degree in `G`: `|row G x| + ∑_{a ∈ T(x)} |a ∩ U| = |U|`. -/
private lemma row_crossG_card {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) = (U_of B).card := by
  let F := LU_of L B
  let G := crossG L B
  let U_hit := (U_of B).filter (fun y => (x, y) ∈ G)
  let U_miss := (U_of B).filter (fun y => (x, y) ∉ G)
  have hpart := Finset.card_filter_add_card_filter_not (s := U_of B) (fun y => (x, y) ∈ G)
  have hrow_eq : (row G x).card = U_hit.card := by
    have himg : U_hit.image (fun y => (x, y)) = row G x := by
      ext e; simp only [Finset.mem_image, Finset.mem_filter, U_hit, row]
      constructor
      · rintro ⟨y, ⟨_, hG⟩, rfl⟩; exact ⟨hG, rfl⟩
      · rintro ⟨hG, hex⟩
        have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp hG).1).2
        exact ⟨e.2, ⟨hyU, hex ▸ hG⟩, Prod.ext hex.symm rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  have hdisj : (T_of F x : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a ∩ U_of B) := by
    intro a ha c hc hne
    refine Finset.disjoint_left.mpr fun y hya hyc => ?_
    have hyU := (Finset.mem_inter.mp hya).2
    have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hcL := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
    exact hne (unique_block_of_two hlin haL hcL hxy (Finset.mem_filter.mp ha).2 (Finset.mem_inter.mp hya).1
      (Finset.mem_filter.mp hc).2 (Finset.mem_inter.mp hyc).1)
  have hbiu : (T_of F x).biUnion (fun a => a ∩ U_of B) = U_miss := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, U_miss]
    constructor
    · rintro ⟨a, haT, hya, hyU⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      have haF := (Finset.mem_filter.mp haT).1
      have hxa := (Finset.mem_filter.mp haT).2
      have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
      have h2U := (Finset.mem_filter.mp haF).2
      refine ⟨hyU, fun hG => ?_⟩
      have hpL := (Finset.mem_filter.mp hG).2
      have hpeq := unique_block_of_two hlin haL hpL hxy hxa hya
        (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      have hadd := block_inter_B_add_inter_U B a
      have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
      have hacard : a.card = 2 := by rw [hpeq, pairOf, Finset.card_pair hxy]
      omega
    · rintro ⟨hyU, hnG⟩
      have hxy : x ≠ y := fun h => mem_U_iff.mp hyU (h ▸ hx)
      obtain ⟨a, haL, hxa, hya⟩ := hcov x y hxy
      have haB : a ≠ B := fun h => mem_U_iff.mp hyU (h ▸ hya)
      have h2U : 2 ≤ (a ∩ U_of B).card := by
        have hleB := hlin a haL B hB haB
        have hadd := block_inter_B_add_inter_U B a
        have h1B : 1 ≤ (a ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx⟩⟩
        have h1U : 1 ≤ (a ∩ U_of B).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hya, hyU⟩⟩
        by_contra hlt
        have hpair : a = pairOf (x, y) := by
          have hs : pairOf (x, y) ⊆ a := by
            intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl; exact hxa; exact hya
          exact (Finset.eq_of_subset_of_card_le hs (by rw [pairOf, Finset.card_pair hxy]; omega)).symm
        exact hnG (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyU⟩, hpair ▸ haL⟩)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, hxa⟩, hya, hyU⟩
  have hsum_eq : (T_of F x).sum (fun a => (a ∩ U_of B).card) = U_miss.card := by
    rw [← hbiu, Finset.card_biUnion hdisj]
  rw [hrow_eq, hsum_eq]
  exact hpart

private lemma row_crossG_le_sub_two_mul {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B) :
    (row (crossG L B) x).card + 2 * (T_of (LU_of L B) x).card ≤ (U_of B).card := by
  have h := row_crossG_card hB hlin hcov hx
  have hle : 2 * (T_of (LU_of L B) x).card ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) := by
    calc 2 * (T_of (LU_of L B) x).card
        = (T_of (LU_of L B) x).sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ (T_of (LU_of L B) x).sum (fun a => (a ∩ U_of B).card) :=
          Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  omega

private lemma B0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x : Fin n} (hx : x ∈ B0_of (LU_of L B) B) {y : Fin n} (hy : y ∈ U_of B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hxB, hx0⟩ := Finset.mem_filter.mp hx
  have h := row_crossG_card hB hlin hcov hxB
  have hTempty : T_of (LU_of L B) x = ∅ := Finset.card_eq_zero.mp hx0
  rw [hTempty, Finset.sum_empty, add_zero] at h
  exact (row_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) x).2 h y hy

private lemma D0_complete_crossG {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {y : Fin n} (hy : y ∈ D0_of (LU_of L B) B) {x : Fin n} (hx : x ∈ B) :
    (x, y) ∈ crossG L B := by
  obtain ⟨hyU, hy0⟩ := Finset.mem_filter.mp hy
  have h := col_crossG_card hB hsize hlin hcov hyU
  rw [hy0, add_zero] at h
  exact (col_bound (Finset.filter_subset _ _ : crossG L B ⊆ B ×ˢ U_of B) y).2 h x hx

/-- Double counting `hitB` on `U \ D0`: `2 * |F_hit| ≤ ∑_{y ∈ U \ D0} hitB y`. -/
private lemma two_mul_Fhit_le_sum_hitB {n : ℕ} {L : Finset (Finset (Fin n))} {B : Finset (Fin n)} :
    2 * (Fhit_of (LU_of L B) B).card ≤ (U_of B \ D0_of (LU_of L B) B).sum (hitB_of (LU_of L B) B) := by
  let F := LU_of L B
  let Fh := Fhit_of F B
  let U1 := U_of B \ D0_of F B
  have h1 : 2 * Fh.card ≤ Fh.sum (fun a => (a ∩ U1).card) := by
    calc 2 * Fh.card = Fh.sum (fun _ => 2) := by simp [mul_comm]
      _ ≤ Fh.sum (fun a => (a ∩ U1).card) := Finset.sum_le_sum fun a ha => by
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        have hsub : a ∩ U_of B ⊆ a ∩ U1 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          refine Finset.mem_inter.mpr ⟨hya, Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩⟩
          have h0 := (Finset.mem_filter.mp hyD).2
          have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          omega
        exact (Finset.mem_filter.mp haF).2.trans (Finset.card_le_card hsub)
  have h2 : Fh.sum (fun a => (a ∩ U1).card) = U1.sum (hitB_of F B) := by
    have lhs : Fh.sum (fun a => (a ∩ U1).card) = ((Fh ×ˢ U1).filter (fun p => p.2 ∈ p.1)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp [Finset.mem_inter, and_comm]
    have rhs : U1.sum (hitB_of F B) = ((U1 ×ˢ Fh).filter (fun p => p.1 ∈ p.2)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      unfold hitB_of; congr 1; ext a; simp only [Fh, Fhit_of, Finset.mem_filter]; tauto
    rw [lhs, rhs]
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        obtain ⟨hpP, hmem⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpP
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩)
      (fun p1 _ p2 _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq => by
        obtain ⟨hqP, hmem⟩ := Finset.mem_filter.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqP
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hmem⟩, rfl⟩)
  exact h1.trans (le_of_eq h2)

/-- Assembly bridge: given pairwise-disjoint `M ⊆ LU` disjoint from `B`, proper `d` on `LU \ M`,
and proper `cG` on `crossG` avoiding `d(R(x)) ∪ d(R(y))`, produces a proper `n`-coloring of `L`. -/
private theorem extend_from_coloring {n : ℕ} (hn : 1 ≤ n)
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n)) (hB : B ∈ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (M : Finset (Finset (Fin n))) (hMF : M ⊆ LU_of L B)
    (hMd : ∀ a ∈ M, Disjoint a B)
    (hMM : ∀ a ∈ M, ∀ c ∈ M, a ≠ c → Disjoint a c)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd : ∀ a ∈ LU_of L B \ M, ∀ c ∈ LU_of L B \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (cG : Fin n × Fin n → Fin (n - 1))
    (hcGlist : ∀ e ∈ crossG L B,
      cG e ∉ ((LU_of L B \ M).filter (fun a => e.1 ∈ a)).image d ∪
             ((LU_of L B \ M).filter (fun a => e.2 ∈ a)).image d)
    (hcG : ∀ e ∈ crossG L B, ∀ f ∈ crossG L B, e ≠ f → adjacent e f → cG e ≠ cG f) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.val ∩ C.val).Nonempty → c A ≠ c C := by
  let U := U_of B
  let F := LU_of L B
  let G := crossG L B
  have hxy : ∀ {x y : Fin n}, x ∈ B → y ∈ U → x ≠ y := fun hx hy h => mem_U_iff.mp hy (h ▸ hx)
  have hpairF : ∀ x ∈ B, ∀ y ∈ U, pairOf (x, y) ∉ F := by
    intro x hx y hy h
    have h2 : 2 ≤ (pairOf (x, y) ∩ U).card := (Finset.mem_filter.mp h).2
    have hsub : pairOf (x, y) ∩ U ⊆ {y} := by
      intro w hw
      obtain ⟨hwp, hwU⟩ := Finset.mem_inter.mp hw
      simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with rfl | rfl
      · exact (mem_U_iff.mp hwU hx).elim
      · exact Finset.mem_singleton_self _
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  have hpairB : ∀ e ∈ G, pairOf e ≠ B := by
    intro e he h
    have hyU := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    exact mem_U_iff.mp hyU (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e.2))
  have hpairInj : ∀ e ∈ G, ∀ f ∈ G, pairOf e = pairOf f → e = f := by
    intro e he f hf h
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hf' := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have h₁ : e.1 ∈ pairOf f := h ▸ Finset.mem_insert_self _ _
    have h₂ : e.2 ∈ pairOf f := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (hxy he'.1 hf'.2)) (h₂.resolve_left (hxy hf'.1 he'.2).symm)
  have hclass : ∀ a ∈ L, a ≠ B → a ∉ F → ∃ e ∈ G, a = pairOf e := by
    intro a ha hab haF
    have hcB := hlin a ha B hB hab
    have hcU : (a ∩ U).card ≤ 1 := by
      by_contra h
      exact haF (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab, ha⟩, by change 2 ≤ (a ∩ U).card; omega⟩)
    have hadd : (a ∩ B).card + (a ∩ U).card = a.card := block_inter_B_add_inter_U B a
    have hs := hsize a ha
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (a ∩ B).card = 1 by omega)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (a ∩ U).card = 1 by omega)
    have hxB := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    have hyU := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hxa := (Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
    have hya := (Finset.mem_inter.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
    have hPair : a = pairOf (x, y) := by
      have hsub : pairOf (x, y) ⊆ a := by
        intro w hw; simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exact hxa; exact hya
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [pairOf, Finset.card_pair (hxy hxB hyU)]; omega)).symm
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxB, hyU⟩, hPair ▸ ha⟩, hPair⟩
  let zero : Fin n := ⟨0, hn⟩
  let lift (a : Fin (n - 1)) : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
  have hLift : Function.Injective lift := fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; change a.val + 1 = b.val + 1 at hv; omega)
  have hLiftZero : ∀ a, lift a ≠ zero := fun a h => by
    have hv := congrArg Fin.val h; change a.val + 1 = 0 at hv; omega
  let color (a : Finset (Fin n)) : Fin n :=
    if a = B ∨ a ∈ M then zero
    else if a ∈ F then lift (d a)
    else if h : ∃ e ∈ G, a = pairOf e then lift (cG h.choose)
    else zero
  have hcolor0 : ∀ a, a = B ∨ a ∈ M → color a = zero := fun a h => by simp [color, h]
  have hcolorF : ∀ a ∈ F \ M, color a = lift (d a) := by
    intro a ha
    obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp ha
    have haB : a ≠ B := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
    simp [color, haB, haM, haF]
  have hcolorG : ∀ e ∈ G, color (pairOf e) = lift (cG e) := by
    intro e he
    have he' := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have hnF := hpairF e.1 he'.1 e.2 he'.2
    have hn0 : ¬ (pairOf e = B ∨ pairOf e ∈ M) := fun h => h.elim (hpairB e he) (fun h => hnF (hMF h))
    have hex : ∃ f ∈ G, pairOf e = pairOf f := ⟨e, he, rfl⟩
    have hh := hpairInj e he hex.choose hex.choose_spec.1 hex.choose_spec.2
    unfold color
    rw [if_neg hn0, if_neg hnF, dif_pos hex, ← hh]
  have hkind : ∀ a ∈ L, (a = B ∨ a ∈ M) ∨ a ∈ F \ M ∨ ∃ e ∈ G, a = pairOf e := by
    intro a ha
    by_cases h : a = B ∨ a ∈ M
    · exact Or.inl h
    · by_cases hf : a ∈ F
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hf, fun hm => h (Or.inr hm)⟩))
      · exact Or.inr (Or.inr (hclass a ha (fun hb => h (Or.inl hb)) hf))
  have hmix : ∀ a ∈ F \ M, ∀ e ∈ G, (a ∩ pairOf e).Nonempty → color a ≠ color (pairOf e) := by
    intro a ha e he hmeet h
    rw [hcolorF a ha, hcolorG e he] at h
    have hh := hLift h
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hwa, hwe⟩ := Finset.mem_inter.mp hw
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hwe
    have hu' : d a ∈ ((F \ M).filter (fun c => e.1 ∈ c)).image d ∪
        ((F \ M).filter (fun c => e.2 ∈ c)).image d := by
      rcases hwe with hwe | hwe
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hwe ▸ hwa⟩, rfl⟩)
    exact hcGlist e he (hh ▸ hu')
  refine ⟨fun a => color a.1, ?_⟩
  intro a c hac hmeet hcol
  have hne : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
  change color a.1 = color c.1 at hcol
  rcases hkind a.1 a.2 with ha | ha | ⟨e, he, hae⟩ <;>
    rcases hkind c.1 c.2 with hc | hc | ⟨f, hf, hcf⟩
  · have hdisj : Disjoint a.1 c.1 := by
      rcases ha with ha | ha <;> rcases hc with hc | hc
      · exact (hne (ha.trans hc.symm)).elim
      · exact ha.symm ▸ (hMd c.1 hc).symm
      · exact hc.symm ▸ hMd a.1 ha
      · exact hMM a.1 ha c.1 hc hne
    exact Finset.not_disjoint_iff_nonempty_inter.mpr hmeet hdisj
  · rw [hcolor0 _ ha, hcolorF _ hc] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolor0 _ ha, hcf, hcolorG _ hf] at hcol; exact hLiftZero _ hcol.symm
  · rw [hcolorF _ ha, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · rw [hcolorF _ ha, hcolorF _ hc] at hcol; exact hd _ ha _ hc hne hmeet (hLift hcol)
  · exact hmix _ ha f hf (hcf ▸ hmeet) (hcf ▸ hcol)
  · rw [hae, hcolorG _ he, hcolor0 _ hc] at hcol; exact hLiftZero _ hcol
  · exact hmix _ hc e he (by rw [Finset.inter_comm, ← hae]; exact hmeet) (by rw [← hae]; exact hcol.symm)
  · rw [hae, hcf, hcolorG _ he, hcolorG _ hf] at hcol
    have hpne : e ≠ f := fun h => hne (hae.trans ((congrArg pairOf h).trans hcf.symm))
    obtain ⟨w, hw⟩ := hmeet
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_inter.mp hw
    rw [hae] at hw₁; rw [hcf] at hw₂
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    have h₁ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    have h₂ := Finset.mem_product.mp (Finset.mem_filter.mp hf).1
    have hadj : adjacent e f := by
      rcases hw₁ with h | h <;> rcases hw₂ with h' | h'
      · exact Or.inl (h.symm.trans h')
      · exact (hxy h₁.1 h₂.2 (h.symm.trans h')).elim
      · exact (hxy h₂.1 h₁.2 (h'.symm.trans h)).elim
      · exact Or.inr (h.symm.trans h')
    exact hcG e he f hf hpne hadj (hLift hcol)

/-- Helper: vertex set covered by a matching `M ⊆ H₂`. -/
private def Vcov {n : ℕ} (M : Finset (Finset (Fin n))) : Finset (Fin n) := M.biUnion id

private lemma mem_Vcov_iff {n : ℕ} {M : Finset (Finset (Fin n))} {v : Fin n} :
    v ∈ Vcov M ↔ ∃ a ∈ M, v ∈ a := by
  simp [Vcov]

private lemma card_Vcov_two {n : ℕ} {M : Finset (Finset (Fin n))}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (h2 : ∀ e ∈ M, e.card = 2) :
    (Vcov M).card = 2 * M.card := by
  rw [Vcov, Finset.card_biUnion hpd]
  calc M.sum (fun e => e.card) = M.sum (fun _ => 2) := Finset.sum_congr rfl h2
    _ = 2 * M.card := by simp [mul_comm]

private lemma matching_insert_pair {n : ℕ} {M : Finset (Finset (Fin n))} {u v : Fin n}
    (hpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hu : u ∉ Vcov M) (hv : v ∉ Vcov M) :
    ((insert ({u, v} : Finset (Fin n)) M : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro a ha b hb hne
  have hdisj_new : ∀ c ∈ M, Disjoint ({u, v} : Finset (Fin n)) c := fun c hc =>
    Finset.disjoint_left.mpr fun w hw hwc => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hu (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
      · exact hv (mem_Vcov_iff.mpr ⟨c, hc, hwc⟩)
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact (hne rfl).elim
  · exact hdisj_new b hb'
  · exact (hdisj_new a ha').symm
  · exact hpd ha' hb' hne

/-- Given a pair `e ∈ M` with `e.card = 2`, extract its two distinct endpoints. -/
private lemma pair_eq_of_card_two {n : ℕ} {e : Finset (Fin n)} (h2 : e.card = 2) :
    ∃ a b : Fin n, a ≠ b ∧ e = {a, b} := Finset.card_eq_two.mp h2

/-- Short 25-line Dirac perfect matching lemma: if `V` has even cardinality and every `v ∈ V`
has `≥ |V| / 2` neighbors in `H` inside `V`, then `H` has a perfect matching on `V`. -/
private theorem dirac_perfect_matching {n : ℕ} (V : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (heven : Even V.card)
    (hdeg : ∀ v ∈ V, V.card ≤ 2 * (V.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ V ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands Finset.card hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ V := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv
    exact (hH2 e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2 e (hMH he)).1)
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  have hrem_add : (V \ Vcov M).card + (Vcov M).card = V.card := Finset.card_sdiff_add_card_eq_card hVcov_sub
  have hrem_pos : 0 < (V \ Vcov M).card := by
    have hlt : (Vcov M).card < V.card := by
      by_contra hge
      exact hnot (Finset.eq_of_subset_of_card_le hVcov_sub (by omega)).symm.subset
    omega
  have hrem_ge2 : 2 ≤ (V \ Vcov M).card := by
    obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (V \ Vcov M).card)
  obtain ⟨haV, haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbV, hbM⟩ := Finset.mem_sdiff.mp hb
  -- Every H-neighbor of a or b in V lies in Vcov M!
  have hna : ∀ w ∈ V, w ≠ a → ({a, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwa haw
    by_contra hwM
    let M' := insert ({a, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset haw hMH), matching_insert_pair hMpd haM hwM⟩
    have hnot_in : ({a, w} : Finset (Fin n)) ∉ M := fun hm => haM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  have hnb : ∀ w ∈ V, w ≠ b → ({b, w} : Finset (Fin n)) ∈ H → w ∈ Vcov M := by
    intro w _ hwb hbw
    by_contra hwM
    let M' := insert ({b, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbw hMH), matching_insert_pair hMpd hbM hwM⟩
    have hnot_in : ({b, w} : Finset (Fin n)) ∉ M := fun hm => hbM (mem_Vcov_iff.mpr ⟨_, hm, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    rw [Finset.card_insert_of_notMem hnot_in] at hle; omega
  -- For every edge e ∈ M, |N(a) ∩ e| + |N(b) ∩ e| ≤ 2!
  let Na := V.filter (fun w => w ≠ a ∧ ({a, w} : Finset (Fin n)) ∈ H)
  let Nb := V.filter (fun w => w ≠ b ∧ ({b, w} : Finset (Fin n)) ∈ H)
  have hNa_sub : Na ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hna w hwV hne hmem
  have hNb_sub : Nb ⊆ Vcov M := fun w hw => by
    obtain ⟨hwV, hne, hmem⟩ := Finset.mem_filter.mp hw; exact hnb w hwV hne hmem
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card ≤ 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    by_contra hgt
    have hno_aug : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Na → y ∈ Nb → False := by
      intro x y hxy hxNa hyNb
      have hax : ({a, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNa).2.2
      have hby : ({b, y} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hyNb).2.2
      have hxne : x ≠ y := by
        intro h; subst h; rw [Finset.pair_eq_singleton] at hxy
        have := congrArg Finset.card hxy; rw [Finset.card_singleton, Finset.card_pair huv] at this; omega
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hnotV : ∀ z : Fin n, z = a ∨ z = b ∨ z = x ∨ z = y → z ∉ Vcov (M.erase {u, v}) := by
        intro z hz hzin
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp hzin
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        rcases hz with hza | hzb | hzx | hzy
        · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hza ▸ hzf⟩)
        · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hzb ▸ hzf⟩)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) (hzx ▸ hzf)
        · exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) (hzy ▸ hzf)
      let M1 := insert ({a, x} : Finset (Fin n)) (M.erase {u, v})
      have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
        matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV x (Or.inr (Or.inr (Or.inl rfl))))
      have hxb : x ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_self x {y}⟩)
      have hya : y ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, he, h ▸ hxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
      have hb_not1 : b ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
          rcases hbf with rfl | rfl; exact hab rfl; exact hxb rfl
        · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
      have hy_not1 : y ∉ Vcov M1 := by
        intro h; obtain ⟨f, hf, hyf⟩ := mem_Vcov_iff.mp h
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hyf
          rcases hyf with rfl | rfl; exact hya rfl; exact hxne rfl
        · exact hnotV y (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hyf⟩)
      let M2 := insert ({b, y} : Finset (Fin n)) M1
      have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hby (Finset.insert_subset hax ((Finset.erase_subset _ _).trans hMH))),
         matching_insert_pair hM1pd hb_not1 hy_not1⟩
      have h1not : ({a, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have h2not : ({b, y} : Finset (Fin n)) ∉ M1 := fun h =>
        hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hle := hMmax M2 hM2c
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem he] at hle
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      omega
    have hcard_pair_le : ∀ P : Fin n → Prop, [DecidablePred P] →
        (∀ w ∈ ({u, v} : Finset (Fin n)), ¬ P w) → (({u, v} : Finset (Fin n)).filter P).card = 0 :=
      fun P _ h => Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr h)
    have hcard_pair_le1 : ∀ P : Fin n → Prop, [DecidablePred P] → ∀ w₀ ∈ ({u, v} : Finset (Fin n)),
        ¬ P w₀ → (({u, v} : Finset (Fin n)).filter P).card ≤ 1 := by
      intro P _ w₀ hw₀ hnot
      have hsub : ({u, v} : Finset (Fin n)).filter P ⊆ ({u, v} : Finset (Fin n)).erase w₀ := fun w hw =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ (Finset.mem_filter.mp hw).2), (Finset.mem_filter.mp hw).1⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw₀, Finset.card_pair huv])
    have hcard_le2 : ∀ P : Fin n → Prop, [DecidablePred P] → (({u, v} : Finset (Fin n)).filter P).card ≤ 2 :=
      fun P _ => (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair huv])
    by_cases hua : u ∈ Na <;> by_cases hva : v ∈ Na
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Nb)).card = 0 := hcard_pair_le _ (fun w hw hwb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv
        · exact hno_aug v u (Finset.pair_comm v u) hva (hwu ▸ hwb)
        · exact hno_aug u v rfl hua (hwv ▸ hwb))
      have := hcard_le2 (· ∈ Na); omega
    · have h1 := hcard_pair_le1 (· ∈ Na) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) hva
      have h2 := hcard_pair_le1 (· ∈ Nb) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (fun hvb => hno_aug u v rfl hua hvb)
      omega
    · have h1 := hcard_pair_le1 (· ∈ Na) u (Finset.mem_insert_self u {v}) hua
      have h2 := hcard_pair_le1 (· ∈ Nb) u (Finset.mem_insert_self u {v}) (fun hub => hno_aug v u (Finset.pair_comm v u) hva hub)
      omega
    · have h0 : (({u, v} : Finset (Fin n)).filter (· ∈ Na)).card = 0 := hcard_pair_le _ (fun w hw hwa => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hwu | hwv; exact hua (hwu ▸ hwa); exact hva (hwv ▸ hwa))
      have := hcard_le2 (· ∈ Nb); omega
  have hsum_Na : Na.card = M.sum (fun e => (e.filter (· ∈ Na)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Na)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Na)) = Na := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNa_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Na.card = (M.biUnion (fun e => e.filter (· ∈ Na))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Na)).card) := Finset.card_biUnion hdisj
  have hsum_Nb : Nb.card = M.sum (fun e => (e.filter (· ∈ Nb)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nb)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nb)) = Nb := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNb_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nb.card = (M.biUnion (fun e => e.filter (· ∈ Nb))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nb)).card) := Finset.card_biUnion hdisj
  have hsum_le : Na.card + Nb.card ≤ 2 * M.card := by
    rw [hsum_Na, hsum_Nb, ← Finset.sum_add_distrib]
    calc M.sum (fun e => (e.filter (· ∈ Na)).card + (e.filter (· ∈ Nb)).card)
        ≤ M.sum (fun _ => 2) := Finset.sum_le_sum hedge
      _ = 2 * M.card := by simp [mul_comm]
  have hda : V.card ≤ 2 * Na.card := hdeg a haV
  have hdb : V.card ≤ 2 * Nb.card := hdeg b hbV
  omega

/-- Clean 5-line-idea lemma: if `S ⊆ V` and every `z ∈ S` has at least `|S|` neighbors in `H` inside `V`,
then `H` has a matching covering ALL of `S`! -/
private theorem exists_matching_covering_small_S {n : ℕ} (V S : Finset (Fin n)) (H : Finset (Finset (Fin n)))
    (hSV : S ⊆ V) (hH2 : ∀ e ∈ H, e.card = 2 ∧ e ⊆ V)
    (hdeg : ∀ z ∈ S, S.card ≤ (V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)).card) :
    ∃ M ⊆ H, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ S ⊆ Vcov M := by
  let cands : Finset (Finset (Finset (Fin n))) :=
    H.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H := Finset.mem_powerset.mp hMHp
  refine ⟨M, hMH, hMpd, ?_⟩
  by_contra hnot
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hnot hall
  let Nz := V.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H)
  have hNz_sub : Nz ⊆ Vcov M := by
    intro w hw
    obtain ⟨_, hwz, hzw⟩ := Finset.mem_filter.mp hw
    by_contra hwM
    let M' := insert ({z, w} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzw hMH), matching_insert_pair hMpd hzM hwM⟩
    have hnot_in : ({z, w} : Finset (Fin n)) ∉ M := fun h => hzM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- For every e ∈ M, |e ∩ Nz| ≤ |e ∩ S|!
  have hedge : ∀ e ∈ M, (e.filter (· ∈ Nz)).card ≤ (e.filter (· ∈ S)).card := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2 e (hMH he)).1
    have hswap : ∀ x y : Fin n, ({x, y} : Finset (Fin n)) = {u, v} → x ∈ Nz → y ∈ S := by
      intro x y hxy hxNz
      by_contra hyS
      have hzx : ({z, x} : Finset (Fin n)) ∈ H := (Finset.mem_filter.mp hxNz).2.2
      have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
        hMpd.subset (Finset.erase_subset _ _)
      have hz_not : z ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
        exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
      have hx_not : x ∉ Vcov (M.erase {u, v}) := fun h => by
        obtain ⟨f, hf, hxf⟩ := mem_Vcov_iff.mp h
        obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
        exact Finset.disjoint_left.mp (hMpd he hfM hfne.symm) (hxy ▸ Finset.mem_insert_self x {y}) hxf
      let M' := insert ({z, x} : Finset (Fin n)) (M.erase {u, v})
      have hM'c : M' ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzx ((Finset.erase_subset _ _).trans hMH)),
         matching_insert_pair hMe_pd hz_not hx_not⟩
      have hnot_in : ({z, x} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
        hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
      have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, he⟩
      have hc1 : M'.card = M.card := by
        rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem he]; omega
      have hsubS : insert z (Vcov M ∩ S) ⊆ Vcov M' ∩ S := by
        intro w hw
        rcases Finset.mem_insert.mp hw with hwz | hw'
        · rw [hwz]
          exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
        · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
          obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
          by_cases hfe : f = {u, v}
          · rw [hfe, ← hxy] at hwf
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
            rcases hwf with hwx | hwy
            · rw [hwx]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, x}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self x)⟩, hwx ▸ hwS⟩
            · exact (hyS (hwy ▸ hwS)).elim
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
      have hz_not_in : z ∉ Vcov M ∩ S := fun h => hzM (Finset.mem_inter.mp h).1
      have hsc := Finset.card_le_card hsubS
      rw [Finset.card_insert_of_notMem hz_not_in] at hsc
      have hle := hMmax M' hM'c
      dsimp only [score] at hle; rw [hc1] at hle; omega
    -- Map u ↦ v, v ↦ u on {u, v} injects {u, v} ∩ Nz into {u, v} ∩ S!
    refine Finset.card_le_card_of_injOn (fun w => if w = u then v else u) ?_ ?_
    · intro w hw
      obtain ⟨hwp, hwNz⟩ := Finset.mem_filter.mp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
      rcases hwp with hwu | hwv
      · dsimp only; rw [hwu, if_pos rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hswap u v rfl (hwu ▸ hwNz)⟩
      · dsimp only; rw [hwv, if_neg huv.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hswap v u (Finset.pair_comm v u) (hwv ▸ hwNz)⟩
    · intro w₁ h₁ w₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).1
      have h₂' := (Finset.mem_filter.mp h₂).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h₁' h₂'
      dsimp only at heq
      rcases h₁' with h1u | h1v <;> rcases h₂' with h2u | h2v
      · exact h1u.trans h2u.symm
      · rw [h1u, h2v, if_pos rfl, if_neg huv.symm] at heq; exact (huv heq.symm).elim
      · rw [h1v, h2u, if_neg huv.symm, if_pos rfl] at heq; exact (huv heq).elim
      · exact h1v.trans h2v.symm
  have hsum_Nz : Nz.card = M.sum (fun e => (e.filter (· ∈ Nz)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ Nz)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ Nz)) = Nz := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, _, hw⟩; exact hw
      · intro hw; obtain ⟨e, he, hwe⟩ := mem_Vcov_iff.mp (hNz_sub hw); exact ⟨e, he, hwe, hw⟩
    calc Nz.card = (M.biUnion (fun e => e.filter (· ∈ Nz))).card := by rw [hbiu]
      _ = M.sum (fun e => (e.filter (· ∈ Nz)).card) := Finset.card_biUnion hdisj
  have hsum_S : (Vcov M ∩ S).card = M.sum (fun e => (e.filter (· ∈ S)).card) := by
    have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (· ∈ S)) :=
      fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbiu : M.biUnion (fun e => e.filter (· ∈ S)) = Vcov M ∩ S := by
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter, mem_Vcov_iff]
      exact ⟨fun ⟨e, he, hwe, hwS⟩ => ⟨⟨e, he, hwe⟩, hwS⟩, fun ⟨⟨e, he, hwe⟩, hwS⟩ => ⟨e, he, hwe, hwS⟩⟩
    rw [← hbiu, Finset.card_biUnion hdisj]
  have hle1 : Nz.card ≤ (Vcov M ∩ S).card := by
    rw [hsum_Nz, hsum_S]; exact Finset.sum_le_sum hedge
  have hle2 : (Vcov M ∩ S).card ≤ S.card - 1 := by
    have hsub : Vcov M ∩ S ⊆ S.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨fun heq => hzM (heq ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hzS])
  have hd : S.card ≤ Nz.card := hdeg z hzS
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨z, hzS⟩
  omega

set_option maxHeartbeats 1600000 in
/-- Unified reserved-matching theorem for `R2.H2` (`7 ≤ u`, `∃ x ∈ B, 2 ≤ deg_F(x)`):
Let `S_all = {y ∈ U : (hitB y = 0 ∧ |T(y)| ≥ u - 2) ∨ (hitB y = 1 ∧ |T(y)| = u - 1)}`.
Then EITHER:
(1) `∃ M ⊆ LU(B)` pairwise disjoint, disjoint from `B`, covering ALL of `S_all`, OR
(2) `U = C0 ∪ D1`, `|D1| ≥ 4`, `|B0| ≥ |D0| + 2`, and `∃ z* ∈ D1, ∃ M ⊆ H2` pairwise disjoint covering `U \ {z*}`! -/
private theorem exists_reserved_matching {n : ℕ} (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hx2_ex : ∃ x ∈ B, 2 ≤ (T_of (LU_of L B) x).card)
    (hu7 : 7 ≤ (U_of B).card) (hub : (U_of B).card ≤ B.card) :
    let U := U_of B
    let F := LU_of L B
    let S_all := U.filter (fun y =>
      (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
      (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1))
    (∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧ S_all ⊆ Vcov M) ∨
    (∃ z_star ∈ U, hitB_of F B z_star = 1 ∧ (D0_of F B).card + 2 ≤ (B0_of F B).card ∧
      ∃ M ⊆ H2_of L B, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ a ∈ M, Disjoint a B) ∧ U.erase z_star ⊆ Vcov M) := by
  intro U F S_all
  let H2 := H2_of L B
  have hH2_sub_F : H2 ⊆ F := Finset.filter_subset _ _
  have hH2_props : ∀ e ∈ H2, e.card = 2 ∧ e ⊆ U := by
    intro e he
    have hc2 := (Finset.mem_filter.mp he).2
    have hdisj := pair_mem_H2_disjoint he
    exact ⟨hc2, fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp hdisj hw)⟩
  -- Helper: non-neighbors of y ∈ S_all in H2 inside U \ {y}
  have hH2_nonnb_D1 : ∀ y ∈ U, hitB_of F B y = 1 → (T_of F y).card = U.card - 1 →
      ∃ a ∈ Fhit_of F B, y ∈ a ∧ (a ∩ U).card = 2 ∧
        ∀ w ∈ U, w ≠ y → w ∉ a → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < hitB_of F B y by omega)
    obtain ⟨haF, hya, haB⟩ := Finset.mem_filter.mp ha
    have ha2 : (a ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT a (Finset.mem_filter.mpr ⟨haF, hya⟩)
    refine ⟨a, Finset.mem_filter.mpr ⟨haF, haB⟩, hya, ha2, fun w hwU hwy hwa => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c hcT
    have hca : c ≠ a := fun h => hwa (h ▸ hwc)
    have hc_disjB : Disjoint c B := by
      refine Finset.disjoint_left.mpr fun x hxc hxB => ?_
      have hc_in : c ∈ F.filter (fun e => y ∈ e ∧ (e ∩ B).Nonempty) :=
        Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩
      exact hca (Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _ hc_in _ ha)
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_C0 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 1 →
      ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT w hwU hwy
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hH2_nonnb_D0_3 : ∀ y ∈ U, hitB_of F B y = 0 → (T_of F y).card = U.card - 2 →
      ∃ t ∈ F, y ∈ t ∧ t.card = 3 ∧ Disjoint t B ∧
        ∀ w ∈ U, w ≠ y → w ∉ t → ({y, w} : Finset (Fin n)) ∈ H2 := by
    intro y hyU hyhit hyT
    obtain ⟨t, htT, ht3U, htrest⟩ := T_card_eq_u_sub_two_structure hlin hcov hyU (by omega) hyT
    obtain ⟨htF, hyt⟩ := Finset.mem_filter.mp htT
    have ht_disjB : Disjoint t B := Finset.disjoint_left.mpr fun x hxt hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, hyt, ⟨x, Finset.mem_inter.mpr ⟨hxt, hxB⟩⟩⟩⟩
      omega
    have htcard : t.card = 3 := by
      have hadd : (t ∩ B).card + (t ∩ U).card = t.card := block_inter_B_add_inter_U B t
      have ht3U' : (t ∩ U).card = 3 := ht3U
      have h0 : (t ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp ht_disjB)
      omega
    refine ⟨t, htF, hyt, htcard, ht_disjB, fun w hwU hwy hwt => ?_⟩
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hcT : c ∈ T_of F y := Finset.mem_filter.mpr ⟨hcF, hyc⟩
    have hct : c ≠ t := fun h => hwt (h ▸ hwc)
    have hc2U : (c ∩ U).card = 2 := htrest c hcT hct
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hccard : c.card = 2 := by
      have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
      have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
      omega
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  -- Every y ∈ S_all has at most 2 non-neighbors in U \ {y}!
  have hnonnb_le2 : ∀ y ∈ S_all, ((U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 := by
    intro y hyS
    obtain ⟨hyU, hcase⟩ := Finset.mem_filter.mp hyS
    have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
    · by_cases hTeq : (T_of F y).card = U.card - 1
      · have h0 : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun w hw => by
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            exact not_not.mpr (hH2_nonnb_C0 y hyU hy0 hTeq w hwU hwy)
        rw [h0, Finset.card_empty]; omega
      · have hT2 : (T_of F y).card = U.card - 2 := by omega
        obtain ⟨t, _, hyt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 y hyU hy0 hT2
        have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ t.erase y := by
          intro w hw
          obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
          obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
          refine Finset.mem_erase.mpr ⟨hwy, ?_⟩
          by_contra hwt; exact hnotH (htmiss w hwU hwy hwt)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hyt, ht3])
    · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
      have hsub : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase y := by
        intro w hw
        obtain ⟨hwUer, hnotH⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hwUer
        refine Finset.mem_erase.mpr ⟨hwy, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
        by_contra hwa; exact hnotH (hamiss w hwU hwy hwa)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hya, hyU⟩), ha2U]; omega)
  have hdegH2_ge : ∀ y ∈ S_all, U.card - 3 ≤ (U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2)).card := by
    intro y hyS
    have hyU := (Finset.mem_filter.mp hyS).1
    have hpart := Finset.card_filter_add_card_filter_not (s := U.erase y) (fun w => ({y, w} : Finset (Fin n)) ∈ H2)
    have h1 := hnonnb_le2 y hyS
    have heq : (U.erase y).filter (fun w => ({y, w} : Finset (Fin n)) ∈ H2) =
        U.filter (fun w => w ≠ y ∧ ({y, w} : Finset (Fin n)) ∈ H2) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq, Finset.card_erase_of_mem hyU] at hpart
    omega
  -- Take M ⊆ H2 maximizing (n + 1) * |M| + |Vcov M ∩ S_all|
  let cands : Finset (Finset (Finset (Fin n))) :=
    H2.powerset.filter (fun M => (M : Set (Finset (Fin n))).PairwiseDisjoint id)
  let score (M : Finset (Finset (Fin n))) : ℕ := (n + 1) * M.card + (Vcov M ∩ S_all).card
  have hne_c : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨M, hMc, hMmax⟩ := Finset.exists_max_image cands score hne_c
  obtain ⟨hMHp, hMpd⟩ := Finset.mem_filter.mp hMc
  have hMH : M ⊆ H2 := Finset.mem_powerset.mp hMHp
  have hVcov_sub : Vcov M ⊆ U := fun v hv => by
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hv; exact (hH2_props e (hMH heM)).2 hve
  have hVcov_card : (Vcov M).card = 2 * M.card := card_Vcov_two hMpd (fun e he => (hH2_props e (hMH he)).1)
  by_cases hcov_all : S_all ⊆ Vcov M
  · exact Or.inl ⟨M, hMH.trans hH2_sub_F, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), hcov_all⟩
  obtain ⟨z, hzS, hzM⟩ : ∃ z ∈ S_all, z ∉ Vcov M := by
    by_contra hall; push Not at hall; exact hcov_all hall
  have hzU : z ∈ U := (Finset.mem_filter.mp hzS).1
  -- Helper: any H2-edge between two vertices outside Vcov M contradicts maximality!
  have hno_unc_edge : ∀ a b : Fin n, a ∉ Vcov M → b ∉ Vcov M → ({a, b} : Finset (Fin n)) ∉ H2 := by
    intro a b haM hbM hab
    let M' := insert ({a, b} : Finset (Fin n)) M
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hab hMH), matching_insert_pair hMpd haM hbM⟩
    have hnot_in : ({a, b} : Finset (Fin n)) ∉ M := fun h => haM (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M' hM'c
    have hc1 : M'.card = M.card + 1 := Finset.card_insert_of_notMem hnot_in
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc1, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no augmenting 3-edge path a — u — v — b with a ≠ b outside Vcov M and {u, v} ∈ M!
  have hno_aug : ∀ a b u v : Fin n, a ≠ b → a ∉ Vcov M → b ∉ Vcov M →
      ({u, v} : Finset (Fin n)) ∈ M → ({a, u} : Finset (Fin n)) ∈ H2 → ({b, v} : Finset (Fin n)) ∈ H2 → False := by
    intro a b u v hab haM hbM huv hau hbv
    have huv_ne : u ≠ v := by
      have hc := (hH2_props {u, v} (hMH huv)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    have hMe_pd : ((M.erase {u, v} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hnotV : ∀ w : Fin n, w = a ∨ w = b ∨ w = u ∨ w = v → w ∉ Vcov (M.erase {u, v}) := by
      intro w hw hwin
      obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      rcases hw with hwa | hwb | hwu | hwv
      · exact haM (mem_Vcov_iff.mpr ⟨f, hfM, hwa ▸ hwf⟩)
      · exact hbM (mem_Vcov_iff.mpr ⟨f, hfM, hwb ▸ hwf⟩)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_self u {v}) (hwu ▸ hwf)
      · exact Finset.disjoint_left.mp (hMpd huv hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) (hwv ▸ hwf)
    let M1 := insert ({a, u} : Finset (Fin n)) (M.erase {u, v})
    have hM1pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hMe_pd (hnotV a (Or.inl rfl)) (hnotV u (Or.inr (Or.inr (Or.inl rfl))))
    have hub : u ≠ b := fun h => hbM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_self u {v}⟩)
    have hva : v ≠ a := fun h => haM (mem_Vcov_iff.mpr ⟨{u, v}, huv, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
    have hb_not1 : b ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hbf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hbf
        rcases hbf with rfl | rfl; exact hab rfl; exact hub rfl
      · exact hnotV b (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨f, hf', hbf⟩)
    have hv_not1 : v ∉ Vcov M1 := by
      intro h; obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hf with rfl | hf'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
        rcases hvf with rfl | rfl; exact hva rfl; exact huv_ne rfl
      · exact hnotV v (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨f, hf', hvf⟩)
    let M2 := insert ({b, v} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hbv (Finset.insert_subset hau ((Finset.erase_subset _ _).trans hMH))),
       matching_insert_pair hM1pd hb_not1 hv_not1⟩
    have h1not : ({a, u} : Finset (Fin n)) ∉ M.erase {u, v} := fun h =>
      hnotV a (Or.inl rfl) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({b, v} : Finset (Fin n)) ∉ M1 := fun h =>
      hb_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hle := hMmax M2 hM2c
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{u, v}, huv⟩
    have hc2 : M2.card = M.card + 1 := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not, Finset.card_erase_of_mem huv]; omega
    have hcap : (Vcov M ∩ S_all).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_univ, Fintype.card_fin])
    dsimp only [score] at hle; rw [hc2, Nat.mul_add, mul_one] at hle; omega
  -- Helper: no 1-edge swap replacing {v, v'} ∈ M (with v ∉ S_all) by {z, v'}!
  have hno_swap1 : ∀ v v' : Fin n, ({v, v'} : Finset (Fin n)) ∈ M → v ∉ S_all → ({z, v'} : Finset (Fin n)) ∉ H2 := by
    intro v v' hvv' hvS hzv'
    have hMe_pd : ((M.erase {v, v'} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
      hMpd.subset (Finset.erase_subset _ _)
    have hz_not : z ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
      exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
    have hv'_not : v' ∉ Vcov (M.erase {v, v'}) := fun h => by
      obtain ⟨f, hf, hvf⟩ := mem_Vcov_iff.mp h
      obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
      exact Finset.disjoint_left.mp (hMpd hvv' hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) hvf
    let M' := insert ({z, v'} : Finset (Fin n)) (M.erase {v, v'})
    have hM'c : M' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzv' ((Finset.erase_subset _ _).trans hMH)),
       matching_insert_pair hMe_pd hz_not hv'_not⟩
    have hnot_in : ({z, v'} : Finset (Fin n)) ∉ M.erase {v, v'} := fun h =>
      hz_not (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hMpos : 1 ≤ M.card := Finset.card_pos.mpr ⟨{v, v'}, hvv'⟩
    have hc1 : M'.card = M.card := by
      rw [Finset.card_insert_of_notMem hnot_in, Finset.card_erase_of_mem hvv']; omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M' ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
        by_cases hfe : f = {v, v'}
        · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, v'}, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩, hwv' ▸ hwS⟩
        · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M' hM'c
    dsimp only [score] at hle; rw [hc1] at hle; omega
  -- Helper: no 2-edge swap replacing {v, v'} ∈ M (v ∉ S_all) and {a₁, a₂} ∈ M by {v', a₁} and {z, a₂}!
  have hno_swap2 : ∀ v v' a₁ a₂ : Fin n,
      ({v, v'} : Finset (Fin n)) ∈ M → ({a₁, a₂} : Finset (Fin n)) ∈ M →
      ({v, v'} : Finset (Fin n)) ≠ {a₁, a₂} → v ∉ S_all →
      ({v', a₁} : Finset (Fin n)) ∈ H2 → ({z, a₂} : Finset (Fin n)) ∈ H2 → False := by
    intro v v' a₁ a₂ he hf hef hvS hv'a1 hza2
    have hdisj_ef : Disjoint ({v, v'} : Finset (Fin n)) {a₁, a₂} := hMpd he hf hef
    have ha12 : a₁ ≠ a₂ := by
      have hc := (hH2_props {a₁, a₂} (hMH hf)).1
      intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
    let M0 := (M.erase {v, v'}).erase {a₁, a₂}
    have hM0_sub : M0 ⊆ M := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hM0_pd : (M0 : Set (Finset (Fin n))).PairwiseDisjoint id := hMpd.subset hM0_sub
    have hnot0 : ∀ w : Fin n, w = z ∨ w = v' ∨ w = a₁ ∨ w = a₂ → w ∉ Vcov M0 := by
      intro w hw hwin
      obtain ⟨g, hg, hwg⟩ := mem_Vcov_iff.mp hwin
      obtain ⟨hgf, hg1⟩ := Finset.mem_erase.mp hg
      obtain ⟨hge, hgM⟩ := Finset.mem_erase.mp hg1
      rcases hw with hwz | hwv' | hwa1 | hwa2
      · exact hzM (mem_Vcov_iff.mpr ⟨g, hgM, hwz ▸ hwg⟩)
      · exact Finset.disjoint_left.mp (hMpd he hgM hge.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_self a₁ {a₂}) (hwa1 ▸ hwg)
      · exact Finset.disjoint_left.mp (hMpd hf hgM hgf.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)) (hwa2 ▸ hwg)
    let M1 := insert ({v', a₁} : Finset (Fin n)) M0
    have hM1_pd : (M1 : Set (Finset (Fin n))).PairwiseDisjoint id :=
      matching_insert_pair hM0_pd (hnot0 v' (Or.inr (Or.inl rfl))) (hnot0 a₁ (Or.inr (Or.inr (Or.inl rfl))))
    have hzv' : z ≠ v' := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, he, h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
    have hza1 : z ≠ a₁ := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hf, h.symm ▸ Finset.mem_insert_self a₁ {a₂}⟩)
    have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp hdisj_ef (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    have hz_not1 : z ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, hzg⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzg
        rcases hzg with h1 | h2; exact hzv' h1; exact hza1 h2
      · exact hnot0 z (Or.inl rfl) (mem_Vcov_iff.mpr ⟨g, hg0, hzg⟩)
    have ha2_not1 : a₂ ∉ Vcov M1 := by
      intro h; obtain ⟨g, hg, ha2g⟩ := mem_Vcov_iff.mp h
      rcases Finset.mem_insert.mp hg with rfl | hg0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha2g
        rcases ha2g with h1 | h2; exact ha2v' h1; exact ha12 h2.symm
      · exact hnot0 a₂ (Or.inr (Or.inr (Or.inr rfl))) (mem_Vcov_iff.mpr ⟨g, hg0, ha2g⟩)
    let M2 := insert ({z, a₂} : Finset (Fin n)) M1
    have hM2c : M2 ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hza2 (Finset.insert_subset hv'a1 (hM0_sub.trans hMH))),
       matching_insert_pair hM1_pd hz_not1 ha2_not1⟩
    have h1not : ({v', a₁} : Finset (Fin n)) ∉ M0 := fun h =>
      hnot0 v' (Or.inr (Or.inl rfl)) (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have h2not : ({z, a₂} : Finset (Fin n)) ∉ M1 := fun h =>
      hz_not1 (mem_Vcov_iff.mpr ⟨_, h, Finset.mem_insert_self _ _⟩)
    have hf_in_er : ({a₁, a₂} : Finset (Fin n)) ∈ M.erase {v, v'} := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
    have hc2 : M2.card = M.card := by
      rw [Finset.card_insert_of_notMem h2not, Finset.card_insert_of_notMem h1not,
        Finset.card_erase_of_mem hf_in_er, Finset.card_erase_of_mem he]
      have hMge2 : 2 ≤ M.card := by
        have hsub : ({({v, v'} : Finset (Fin n)), {a₁, a₂}} : Finset (Finset (Fin n))) ⊆ M := by
          intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl; exact he; exact hf
        exact (by rw [Finset.card_pair hef] : 2 = _).trans_le (Finset.card_le_card hsub)
      omega
    have hsubS : insert z (Vcov M ∩ S_all) ⊆ Vcov M2 ∩ S_all := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hwz | hw'
      · rw [hwz]
        exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, hzS⟩
      · obtain ⟨hwM, hwS⟩ := Finset.mem_inter.mp hw'
        obtain ⟨g, hgM, hwg⟩ := mem_Vcov_iff.mp hwM
        by_cases hge : g = {v, v'}
        · rw [hge] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
          rcases hwg with hwv | hwv'
          · exact (hvS (hwv ▸ hwS)).elim
          · rw [hwv']
            exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_insert_self _ _⟩, hwv' ▸ hwS⟩
        · by_cases hgf : g = {a₁, a₂}
          · rw [hgf] at hwg; simp only [Finset.mem_insert, Finset.mem_singleton] at hwg
            rcases hwg with hwa1 | hwa2
            · rw [hwa1]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{v', a₁}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)⟩, hwa1 ▸ hwS⟩
            · rw [hwa2]
              exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨{z, a₂}, Finset.mem_insert_self _ _,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩, hwa2 ▸ hwS⟩
          · exact Finset.mem_inter.mpr ⟨mem_Vcov_iff.mpr ⟨g,
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hgf, Finset.mem_erase.mpr ⟨hge, hgM⟩⟩)), hwg⟩, hwS⟩
    have hsc := Finset.card_le_card hsubS
    rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_inter.mp h).1)] at hsc
    have hle := hMmax M2 hM2c
    dsimp only [score] at hle; rw [hc2] at hle; omega
  -- Size lower bound: every H2-neighbor of z lies in Vcov M, so |Vcov M| ≥ u - 3 ≥ 4, |M| ≥ 2!
  have hNz_sub_Vcov : U.filter (fun w => w ≠ z ∧ ({z, w} : Finset (Fin n)) ∈ H2) ⊆ Vcov M := by
    intro w hw
    by_contra hwM
    exact hno_unc_edge z w hzM hwM (Finset.mem_filter.mp hw).2.2
  have hVcov_ge : U.card - 3 ≤ (Vcov M).card := (hdegH2_ge z hzS).trans (Finset.card_le_card hNz_sub_Vcov)
  have hu7' : 7 ≤ U.card := hu7
  have hM_ge2 : 2 ≤ M.card := by omega
  -- CLAIM 1: z is the UNIQUE vertex of S_all outside Vcov M!
  have hS_unique : ∀ w ∈ S_all, w ≠ z → w ∈ Vcov M := by
    intro w hwS hwz
    by_contra hwM
    have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
    have hzw_not : ({z, w} : Finset (Fin n)) ∉ H2 := hno_unc_edge z w hzM hwM
    have hwz_not : ({w, z} : Finset (Fin n)) ∉ H2 := by rwa [Finset.pair_comm]
    -- Count misses of z and w on Vcov M: each edge e ∈ M has ≥ 2 misses combined!
    have hmiss_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert w ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hzw_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hwM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 z hzS; omega
    have hmiss_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
      have hsub : insert z ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) ⊆
          (U.erase w).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz.symm, hzU⟩, hwz_not⟩
        · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hwM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hzM (Finset.mem_filter.mp h).1)] at hc
      have hle2 := hnonnb_le2 w hwS; omega
    have hedge_m : ∀ e ∈ M, 2 ≤ (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      intro e he
      obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH he)).1
      have hcard_eq2 : ∀ P : Fin n → Prop, [DecidablePred P] →
          (∀ x ∈ ({u, v} : Finset (Fin n)), P x) → (({u, v} : Finset (Fin n)).filter P).card = 2 := by
        intro P _ hall
        have heq : ({u, v} : Finset (Fin n)).filter P = {u, v} := Finset.filter_true_of_mem hall
        rw [heq, Finset.card_pair huv]
      by_cases hzu : ({z, u} : Finset (Fin n)) ∈ H2 <;> by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · have h2 : (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hwx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxu | hxv
            · exact hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv (hxu ▸ hwx)
            · exact hno_aug z w u v hwz.symm hzM hwM he hzu (hxv ▸ hwx))
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hzv⟩⟩
        have hwv : ({w, v} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w u v hwz.symm hzM hwM he hzu h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self v), hwv⟩⟩
        omega
      · have h1 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hzu⟩⟩
        have hwu : ({w, u} : Finset (Fin n)) ∉ H2 := fun h => hno_aug z w v u hwz.symm hzM hwM (by rwa [Finset.pair_comm]) hzv h
        have h2 : 1 ≤ (({u, v} : Finset (Fin n)).filter (fun x => ({w, x} : Finset (Fin n)) ∉ H2)).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u {v}, hwu⟩⟩
        omega
      · have h1 : (({u, v} : Finset (Fin n)).filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2)).card = 2 :=
          hcard_eq2 _ (fun x hx hzx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hzu hzx; exact hzv hzx)
        omega
    have hsum_z : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hsum_w : ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card =
        M.sum (fun e => (e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card) := by
      have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) :=
        fun e₁ h₁ e₂ h₂ hne => (hMpd h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hbiu : M.biUnion (fun e => e.filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)) =
          (Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_Vcov_iff]
        exact ⟨fun ⟨e, he, hve, hnot⟩ => ⟨⟨e, he, hve⟩, hnot⟩, fun ⟨⟨e, he, hve⟩, hnot⟩ => ⟨e, he, hve, hnot⟩⟩
      rw [← hbiu, Finset.card_biUnion hdisj]
    have hge : 2 * M.card ≤ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card +
        ((Vcov M).filter (fun v => ({w, v} : Finset (Fin n)) ∉ H2)).card := by
      rw [hsum_z, hsum_w, ← Finset.sum_add_distrib]
      calc 2 * M.card = M.sum (fun _ => 2) := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum hedge_m
    omega
  -- CLAIM 2: Either we cover S_all immediately with a 3-block t*, OR Vcov M ⊆ S_all!
  by_cases hV_sub_S : Vcov M ⊆ S_all
  · -- Now S_all = Vcov M ∪ {z} (since z is the unique vertex of S_all outside Vcov M)!
    let W_unc := U \ insert z (Vcov M)
    by_cases hW_ne : W_unc.Nonempty
    · -- Subcase 3A: W_unc ≠ ∅! Derive a contradiction!
      exfalso
      -- Every w ∈ W_unc is NOT adjacent to z in H2!
      have hW_miss : W_unc ⊆ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
        intro w hw
        obtain ⟨hwU, hwnot⟩ := Finset.mem_sdiff.mp hw
        have hwz : w ≠ z := fun h => hwnot (h ▸ Finset.mem_insert_self _ _)
        have hwM : w ∉ Vcov M := fun h => hwnot (Finset.mem_insert_of_mem h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwz, hwU⟩, hno_unc_edge z w hzM hwM⟩
      have hW_le2 : W_unc.card ≤ 2 := (Finset.card_le_card hW_miss).trans (hnonnb_le2 z hzS)
      by_cases hW2 : W_unc.card = 2
      · -- |W_unc| = 2: z misses BOTH w1, w2 ∈ W_unc, so z is H2-adjacent to EVERY v ∈ Vcov M!
        -- Therefore NO v ∈ Vcov M is H2-adjacent to w1 or w2!
        -- Pick ANY y ∈ Vcov M ⊆ S_all: y misses BOTH w1, w2, so y ∈ D0 \ C0 and {y, w1, w2} ∈ F,
        -- while z ∈ D0 \ C0 also has {z, w1, w2} ∈ F, violating hlin!
        obtain ⟨w₁, w₂, hw12, hWeq⟩ := Finset.card_eq_two.mp hW2
        have hw1W : w₁ ∈ W_unc := hWeq ▸ Finset.mem_insert_self _ _
        have hw2W : w₂ ∈ W_unc := hWeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hmiss_eq : (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) = W_unc :=
          (Finset.eq_of_subset_of_card_le hW_miss (by have := hnonnb_le2 z hzS; omega)).symm
        have hz_all_V : ∀ v ∈ Vcov M, ({z, v} : Finset (Fin n)) ∈ H2 := by
          intro v hvM
          by_contra hnot
          have hv_in : v ∈ (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          rw [hmiss_eq] at hv_in
          exact (Finset.mem_sdiff.mp hv_in).2 (Finset.mem_insert_of_mem hvM)
        have hno_V_W : ∀ v ∈ Vcov M, ∀ w ∈ W_unc, ({v, w} : Finset (Fin n)) ∉ H2 := by
          intro v hvM w hwW hvw
          obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
          obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hwz : w ≠ z := fun h => (Finset.mem_sdiff.mp hwW).2 (h ▸ Finset.mem_insert_self _ _)
          have hwM : w ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hwW).2 (Finset.mem_insert_of_mem h)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hve
          rcases hve with hva | hvb
          · exact hno_aug w z a b hwz hwM hzM heM (by rw [Finset.pair_comm, ← hva]; exact hvw)
              (hz_all_V b (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩))
          · exact hno_aug w z b a hwz hwM hzM (by rwa [Finset.pair_comm]) (by rw [Finset.pair_comm, ← hvb]; exact hvw)
              (hz_all_V a (mem_Vcov_iff.mpr ⟨{a, b}, heM, Finset.mem_insert_self a {b}⟩))
        -- Now z has 2 non-neighbors w1, w2, so z ∈ D0 \ C0 and {z, w1, w2} ∈ F!
        have hz_t : ∃ t ∈ F, z ∈ t ∧ t.card = 3 ∧ w₁ ∈ t ∧ w₂ ∈ t := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact ((Finset.mem_filter.mp (hW_miss hw1W)).2 (hH2_nonnb_C0 z hzU hz0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1)).elim
            · obtain ⟨t, htF, hzt, ht3, _, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hw1t : w₁ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (htmiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
              have hw2t : w₂ ∈ t := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (htmiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
              exact ⟨t, htF, hzt, ht3, hw1t, hw2t⟩
          · obtain ⟨a, _, hza, ha2U, hamiss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hw1a : w₁ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw1W)).2 (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1 hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact (Finset.mem_filter.mp (hW_miss hw2W)).2 (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1 hn)
            have hsub3 : ({z, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza, hzU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
            have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
            rw [Finset.card_insert_of_notMem (by simp [hzw1, hzw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨tz, htzF, hztz, htz3, hw1tz, hw2tz⟩ := hz_t
        -- Pick ANY y ∈ Vcov M: y ∈ S_all, y misses BOTH w1 and w2, so y also has a 3-block ty containing {y, w1, w2}!
        obtain ⟨y, hyM⟩ := Finset.card_pos.mp (show 0 < (Vcov M).card by omega)
        have hyS : y ∈ S_all := hV_sub_S hyM
        have hyU : y ∈ U := hVcov_sub hyM
        have hyw1 : y ≠ w₁ := fun h => (Finset.mem_sdiff.mp hw1W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hyw2 : y ≠ w₂ := fun h => (Finset.mem_sdiff.mp hw2W).2 (Finset.mem_insert_of_mem (h ▸ hyM))
        have hy_t : ∃ ty ∈ F, y ∈ ty ∧ ty.card = 3 ∧ w₁ ∈ ty ∧ w₂ ∈ ty := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact (hno_V_W y hyM w₁ hw1W (hH2_nonnb_C0 y hyU hy0 hTeq w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm)).elim
            · obtain ⟨ty, htyF, hyty, hty3, _, htymiss⟩ := hH2_nonnb_D0_3 y hyU hy0 (by omega)
              have hw1t : w₁ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (htymiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
              have hw2t : w₂ ∈ ty := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (htymiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
              exact ⟨ty, htyF, hyty, hty3, hw1t, hw2t⟩
          · obtain ⟨a, _, hya, ha2U, hamiss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have hw1a : w₁ ∈ a := by by_contra hn; exact hno_V_W y hyM w₁ hw1W (hamiss w₁ (Finset.mem_sdiff.mp hw1W).1 hyw1.symm hn)
            have hw2a : w₂ ∈ a := by by_contra hn; exact hno_V_W y hyM w₂ hw2W (hamiss w₂ (Finset.mem_sdiff.mp hw2W).1 hyw2.symm hn)
            have hsub3 : ({y, w₁, w₂} : Finset (Fin n)) ⊆ a ∩ U := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hya, hyU⟩
              · exact Finset.mem_inter.mpr ⟨hw1a, (Finset.mem_sdiff.mp hw1W).1⟩
              · exact Finset.mem_inter.mpr ⟨hw2a, (Finset.mem_sdiff.mp hw2W).1⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc3; omega
        obtain ⟨ty, htyF, hyty, hty3, hw1ty, hw2ty⟩ := hy_t
        have htzL := (Finset.mem_erase.mp (Finset.mem_filter.mp htzF).1).2
        have htyL := (Finset.mem_erase.mp (Finset.mem_filter.mp htyF).1).2
        have heq_t : tz = ty := unique_block_of_two hlin htzL htyL hw12 hw1tz hw2tz hw1ty hw2ty
        have hy_in_tz : y ∈ tz := heq_t ▸ hyty
        have hsub4 : ({z, y, w₁, w₂} : Finset (Fin n)) ⊆ tz := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hzy : z ≠ y := fun h => hzM (h ▸ hyM)
        have hzw1 : z ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw1W)).1).1.symm
        have hzw2 : z ≠ w₂ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hW_miss hw2W)).1).1.symm
        have hc4 := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem (by simp [hzy, hzw1, hzw2]),
            Finset.card_insert_of_notMem (by simp [hyw1, hyw2]), Finset.card_pair hw12] at hc4
        omega
      · -- |W_unc| = 1, say W_unc = {w0}!
        have hW1 : W_unc.card = 1 := by have := Finset.card_pos.mpr hW_ne; omega
        obtain ⟨w₀, hWeq⟩ := Finset.card_eq_one.mp hW1
        have hw₀W : w₀ ∈ W_unc := hWeq ▸ Finset.mem_singleton_self w₀
        have hw₀U : w₀ ∈ U := (Finset.mem_sdiff.mp hw₀W).1
        have hw₀z : w₀ ≠ z := fun h => (Finset.mem_sdiff.mp hw₀W).2 (h ▸ Finset.mem_insert_self _ _)
        have hw₀M : w₀ ∉ Vcov M := fun h => (Finset.mem_sdiff.mp hw₀W).2 (Finset.mem_insert_of_mem h)
        -- Use x ∈ B₂: two distinct blocks a₁, a₂ ∈ T(x) are disjoint on U, so at least one avoids w₀!
        obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
        have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
        obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
        have hdisj_U : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
          have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
          have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
          exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
            (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
            (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
        obtain ⟨a, haT, hw₀_not_a⟩ : ∃ a ∈ T_of F x₀, w₀ ∉ a := by
          by_cases h1 : w₀ ∈ a₁
          · exact ⟨a₂, ha₂T, fun h2 => Finset.disjoint_left.mp hdisj_U (Finset.mem_inter.mpr ⟨h1, hw₀U⟩) (Finset.mem_inter.mpr ⟨h2, hw₀U⟩)⟩
          · exact ⟨a₁, ha₁T, h1⟩
        have haF := (Finset.mem_filter.mp haT).1
        have hx₀a := (Finset.mem_filter.mp haT).2
        have haB : (a ∩ B).Nonempty := ⟨x₀, Finset.mem_inter.mpr ⟨hx₀a, hx₀B⟩⟩
        have ha2U : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haF).2
        -- First: z ∉ a! (If z ∈ a, then hitB(z) ≥ 1 ⇒ z ∈ D₁ ⇒ a is unique Fhit at z ⇒ {z, w₀} ∈ H2, contradiction!)
        have hz_not_a : z ∉ a := by
          intro hza
          have hz_hit_pos : 0 < hitB_of F B z := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hza, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          rcases hcase with ⟨hz0, _⟩ | ⟨hz1, hzT⟩
          · omega
          · obtain ⟨a', ha'Fh, hza', _, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B z ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hza', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hza, haB⟩)
            exact hno_unc_edge z w₀ hzM hw₀M (ha'miss w₀ hw₀U hw₀z (ha'_eq ▸ hw₀_not_a))
        -- Therefore a ∩ U ⊆ Vcov M (size ≥ 2), and EVERY y ∈ a ∩ U is in D₁ and H2-adjacent to w₀!
        have haU_sub_M : a ∩ U ⊆ Vcov M := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyz : y ≠ z := fun h => hz_not_a (h ▸ hya)
          have hyw : y ≠ w₀ := fun h => hw₀_not_a (h ▸ hya)
          by_contra hyM
          have hyW : y ∈ W_unc := Finset.mem_sdiff.mpr ⟨hyU, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'; exact hyz rfl; exact hyM h'⟩
          rw [hWeq] at hyW; exact hyw (Finset.mem_singleton.mp hyW)
        have haU_adj_w0 : ∀ y ∈ a ∩ U, ({w₀, y} : Finset (Fin n)) ∈ H2 := by
          intro y hy
          obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy
          have hyS : y ∈ S_all := hV_sub_S (haU_sub_M hy)
          have hy_hit_pos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haF, hya, haB⟩⟩
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨hy1, hyT⟩
          · omega
          · obtain ⟨a', ha'Fh, hya', _, ha'miss⟩ := hH2_nonnb_D1 y hyU hy1 hyT
            have ha'_eq : a' = a := Finset.card_le_one.mp (by omega : hitB_of F B y ≤ 1) _
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha'Fh).1, hya', (Finset.mem_filter.mp ha'Fh).2⟩) _
              (Finset.mem_filter.mpr ⟨haF, hya, haB⟩)
            rw [Finset.pair_comm]
            exact ha'miss w₀ hw₀U (fun h => hw₀_not_a (h ▸ hya)) (ha'_eq ▸ hw₀_not_a)
        -- Every y ∈ a ∩ U has its M-partner NOT H2-adjacent to z (else aug path w₀ — y — y' — z)!
        -- But z has AT MOST ONE non-neighbor in Vcov M (since w₀ is already a non-neighbor of z)!
        -- Contradiction since |a ∩ U| ≥ 2 ⇒ ≥ 2 distinct M-partners!
        have hz_miss_le1 : ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert w₀ ((Vcov M).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun v => ({z, v} : Finset (Fin n)) ∉ H2) := by
            intro v hv
            rcases Finset.mem_insert.mp hv with hvw | hv'
            · rw [hvw]; exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀z, hw₀U⟩, hno_unc_edge z w₀ hzM hw₀M⟩
            · obtain ⟨hvM, hnot⟩ := Finset.mem_filter.mp hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hzM (h ▸ hvM), hVcov_sub hvM⟩, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => hw₀M (Finset.mem_filter.mp h).1)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (a ∩ U).card)
        have hpartner : ∀ y ∈ a ∩ U, ∃ p ∈ Vcov M, ({y, p} : Finset (Fin n)) ∈ M ∧ ({z, p} : Finset (Fin n)) ∉ H2 := by
          intro y hy
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp (haU_sub_M hy)
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · refine ⟨v, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩, hyu.symm ▸ heM, fun hzv => ?_⟩
            exact hno_aug w₀ z u v hw₀z hw₀M hzM heM (haU_adj_w0 u (hyu ▸ hy)) hzv
          · refine ⟨u, mem_Vcov_iff.mpr ⟨{u, v}, heM, Finset.mem_insert_self u {v}⟩, by rw [hyv, Finset.pair_comm]; exact heM, fun hzu => ?_⟩
            exact hno_aug w₀ z v u hw₀z hw₀M hzM (by rwa [Finset.pair_comm]) (haU_adj_w0 v (hyv ▸ hy)) hzu
        obtain ⟨p₁, hp₁M, he₁M, hp₁not⟩ := hpartner y₁ hy₁
        obtain ⟨p₂, hp₂M, he₂M, hp₂not⟩ := hpartner y₂ hy₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_le1 _
          (Finset.mem_filter.mpr ⟨hp₁M, hp₁not⟩) _ (Finset.mem_filter.mpr ⟨hp₂M, hp₂not⟩)
        subst hp12
        -- Since p₁ ∈ {y₁, p₁} ∈ M and p₁ ∈ {y₂, p₁} ∈ M, by pairwise-disjointness of M, {y₁, p₁} = {y₂, p₁} ⇒ y₁ = y₂!
        have heqM : ({y₁, p₁} : Finset (Fin n)) = {y₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd he₁M he₂M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hy₁_in : y₁ ∈ ({y₂, p₁} : Finset (Fin n)) := heqM ▸ Finset.mem_insert_self _ _
        have hy₁_ne_p₁ : y₁ ≠ p₁ := by
          have hc := (hH2_props {y₁, p₁} (hMH he₁M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_in
        exact hy12 (hy₁_in.resolve_right hy₁_ne_p₁)
    · -- Subcase 3B: W_unc = ∅, so U = insert z (Vcov M), u = 2|M| + 1 (odd), S_all = U!
      have hU_eq : U = insert z (Vcov M) := by
        ext w; constructor
        · intro hwU; by_contra hn; exact hW_ne ⟨w, Finset.mem_sdiff.mpr ⟨hwU, hn⟩⟩
        · intro hw; rcases Finset.mem_insert.mp hw with rfl | hwM; exact hzU; exact hVcov_sub hwM
      have hS_eq_U : S_all = U := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [hU_eq, Finset.card_insert_of_notMem hzM]
        have hsub : insert z (Vcov M) ⊆ S_all := Finset.insert_subset hzS hV_sub_S
        have hc := Finset.card_le_card hsub; rwa [Finset.card_insert_of_notMem hzM] at hc)
      -- Count D₁ = U \ D₀: from x₀ ∈ B₂, |D₁| ≥ 4!
      obtain ⟨x₀, hx₀B, hx₀2⟩ := hx2_ex
      have hx₀2' : 2 ≤ (T_of F x₀).card := hx₀2
      obtain ⟨a₁, ha₁T, a₂, ha₂T, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T_of F x₀).card)
      have hdisj_a12 : Disjoint (a₁ ∩ U) (a₂ ∩ U) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
        have ha₁L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).1).2
        have ha₂L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).1).2
        exact ha12 (unique_block_of_two hlin ha₁L ha₂L (fun h : x₀ = y => mem_U_iff.mp (Finset.mem_inter.mp hy1).2 (h ▸ hx₀B))
          (Finset.mem_filter.mp ha₁T).2 (Finset.mem_inter.mp hy1).1
          (Finset.mem_filter.mp ha₂T).2 (Finset.mem_inter.mp hy2).1)
      have hU1_ge4 : 4 ≤ (U \ D0_of F B).card := by
        have hsub : (a₁ ∩ U) ∪ (a₂ ∩ U) ⊆ U \ D0_of F B := by
          intro y hy
          rcases Finset.mem_union.mp hy with hy1 | hy2
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy1
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₁T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₁T).2, hx₀B⟩⟩⟩⟩
            omega
          · obtain ⟨hya, hyU⟩ := Finset.mem_inter.mp hy2
            refine Finset.mem_sdiff.mpr ⟨hyU, fun hyD => ?_⟩
            have h0 := (Finset.mem_filter.mp hyD).2
            have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp ha₂T).1, hya, ⟨x₀, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha₂T).2, hx₀B⟩⟩⟩⟩
            omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_a12] at hc
        have h1 : 2 ≤ (a₁ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁T).1).2
        have h2 : 2 ≤ (a₂ ∩ U).card := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂T).1).2
        omega
      by_cases hD03 : ∃ y₀ ∈ D0_of F B, (T_of F y₀).card = U.card - 2
      · -- Case 3B-i: Some y₀ ∈ D0 \ C0 has a 3-block t₀ ∈ F disjoint from B!
        -- Take U' = U \ t₀ (even size u - 3 ≥ 4), apply dirac_perfect_matching to H2[U'], and add t₀!
        obtain ⟨y₀, hy₀D, hy₀T⟩ := hD03
        obtain ⟨hy₀U, hy₀0⟩ := Finset.mem_filter.mp hy₀D
        obtain ⟨t₀, ht₀F, hy₀t₀, ht₀3, ht₀_disjB, _⟩ := hH2_nonnb_D0_3 y₀ hy₀U hy₀0 hy₀T
        have ht₀_sub_U : t₀ ⊆ U := fun w hw => mem_U_iff.mpr (Finset.disjoint_left.mp ht₀_disjB hw)
        let U' := U \ t₀
        have hU'_card : U'.card = U.card - 3 := by
          have h := Finset.card_sdiff_add_card_eq_card ht₀_sub_U
          change U'.card + t₀.card = U.card at h; omega
        have hU'_even : Even U'.card := by
          have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
          refine ⟨M.card - 1, ?_⟩; omega
        -- Every y ∈ t₀ has |T(y)| ≤ u - 2 (since t₀ has 3 points in U), so y ∈ D0 (since S_all = U)!
        -- Therefore U \ D0 ⊆ U'!
        have hU1_sub_U' : U \ D0_of F B ⊆ U' := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          refine Finset.mem_sdiff.mpr ⟨hyU, fun hyt₀ => ?_⟩
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          have hyT_le : (T_of F y).card ≤ U.card - 2 := by
            by_contra hgt
            have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
            have hTeq : (T_of F y).card = U.card - 1 := by omega
            have h2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hTeq t₀ (Finset.mem_filter.mpr ⟨ht₀F, hyt₀⟩)
            have ht₀inter : t₀ ∩ U = t₀ := Finset.inter_eq_left.mpr ht₀_sub_U
            rw [ht₀inter, ht₀3] at h2; omega
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          rcases hcase with ⟨hy0, _⟩ | ⟨_, hyT1⟩
          · exact hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)
          · omega
        let H2' := H2.filter (fun e => e ⊆ U')
        have hdirac : ∀ v ∈ U', U'.card ≤ 2 * (U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2')).card := by
          intro v hvU'
          have hvU : v ∈ U := (Finset.mem_sdiff.mp hvU').1
          have hvS : v ∈ S_all := hS_eq_U ▸ hvU
          have heq_f : U'.filter (fun w => w ≠ v ∧ ({v, w} : Finset (Fin n)) ∈ H2') =
              (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∈ H2) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_erase, H2']
            constructor
            · rintro ⟨hwU', hwv, hwH, _⟩; exact ⟨⟨hwv, hwU'⟩, hwH⟩
            · rintro ⟨⟨hwv, hwU'⟩, hwH⟩
              refine ⟨hwU', hwv, hwH, fun x hx => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact hvU'; exact hwU'
          rw [heq_f]
          have hpart := Finset.card_filter_add_card_filter_not (s := U'.erase v) (fun w => ({v, w} : Finset (Fin n)) ∈ H2)
          rw [Finset.card_erase_of_mem hvU'] at hpart
          by_cases hu9 : 9 ≤ U.card
          · have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 2 :=
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset_erase v Finset.sdiff_subset))).trans (hnonnb_le2 v hvS)
            omega
          · -- U.card = 7 (since odd and ≥ 7 and < 9), so U'.card = 4!
            -- Since |U \ D0| ≥ 4 and U \ D0 ⊆ U', U' = U \ D0, so v ∈ U \ D0 ⇒ hitB v = 1 ⇒ misses ≤ 1 vertex!
            have hU7 : U.card = 7 := by
              have hUodd : U.card = 2 * M.card + 1 := by rw [hU_eq, Finset.card_insert_of_notMem hzM, hVcov_card]
              have hu7' : 7 ≤ U.card := hu7
              omega
            have hU'4 : U'.card = 4 := by omega
            have hU'_eq : U \ D0_of F B = U' := Finset.eq_of_subset_of_card_le hU1_sub_U' (by omega)
            have hvU1 : v ∈ U \ D0_of F B := hU'_eq.symm ▸ hvU'
            have hv_hit : hitB_of F B v ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hvU1).2 (Finset.mem_filter.mpr ⟨hvU, h0⟩)
            obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hvS
            rcases hcase with ⟨hv0, _⟩ | ⟨hv1, hvT⟩
            · exact (hv_hit hv0).elim
            · obtain ⟨a, _, hva, ha2U, hamiss⟩ := hH2_nonnb_D1 v hvU hv1 hvT
              have hsub : (U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2) ⊆ (a ∩ U).erase v := by
                intro w hw
                obtain ⟨hwer, hnotH⟩ := Finset.mem_filter.mp hw
                obtain ⟨hwv, hwU'⟩ := Finset.mem_erase.mp hwer
                have hwU := (Finset.mem_sdiff.mp hwU').1
                refine Finset.mem_erase.mpr ⟨hwv, Finset.mem_inter.mpr ⟨?_, hwU⟩⟩
                by_contra hwa; exact hnotH (hamiss w hwU hwv hwa)
              have hmiss : ((U'.erase v).filter (fun w => ({v, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 :=
                (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hva, hvU⟩), ha2U])
              omega
        obtain ⟨M', hM'H, hM'pd, hM'cov⟩ := dirac_perfect_matching U' H2'
          (fun e he => ⟨(hH2_props e (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩) hU'_even hdirac
        have hM'H2 : M' ⊆ H2 := hM'H.trans (Finset.filter_subset _ _)
        refine Or.inl ⟨insert t₀ M', Finset.insert_subset ht₀F (hM'H2.trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro a ha b hb hne
          have hdisj_t0 : ∀ c ∈ M', Disjoint t₀ c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => (Finset.mem_sdiff.mp ((Finset.mem_filter.mp (hM'H hc)).2 hwc)).2 hwt
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hne rfl).elim
          · exact hdisj_t0 b hb'
          · exact (hdisj_t0 a ha').symm
          · exact hM'pd ha' hb' hne
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact ht₀_disjB
          · exact pair_mem_H2_disjoint (hM'H2 ha')
        · intro w hwS
          have hwU : w ∈ U := (Finset.mem_filter.mp hwS).1
          by_cases hwt : w ∈ t₀
          · exact mem_Vcov_iff.mpr ⟨t₀, Finset.mem_insert_self _ _, hwt⟩
          · obtain ⟨e, heM', hwe⟩ := mem_Vcov_iff.mp (hM'cov (Finset.mem_sdiff.mpr ⟨hwU, hwt⟩))
            exact mem_Vcov_iff.mpr ⟨e, Finset.mem_insert_of_mem heM', hwe⟩
      · -- Case 3B-ii: NO y₀ ∈ D0 has |T(y₀)| = u - 2! So U = C0 ⊔ D1!
        -- Every y ∈ U \ D0 has hitB(y) = 1 and |T(y)| = u - 1, so every a ∈ F_hit has |a ∩ U| = 2 and a ∩ U ⊆ U \ D0!
        -- Therefore 2 * |F_hit| = |U \ D0| = u - |D0| ≥ 4, so |B0| ≥ b - |F_hit| ≥ |D0| + 2!
        have hU_C0_D1 : ∀ y ∈ U, (hitB_of F B y = 0 ∧ (T_of F y).card = U.card - 1) ∨
            (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1) := by
          intro y hyU
          have hyS : y ∈ S_all := hS_eq_U ▸ hyU
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hyS
          have hle : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
          rcases hcase with ⟨hy0, hyT⟩ | ⟨hy1, hyT⟩
          · by_cases hTeq : (T_of F y).card = U.card - 1
            · exact Or.inl ⟨hy0, hTeq⟩
            · exact (hD03 ⟨y, Finset.mem_filter.mpr ⟨hyU, hy0⟩, by omega⟩).elim
          · exact Or.inr ⟨hy1, hyT⟩
        -- Sum of hitB on U \ D0 is EXACTLY |U \ D0| (since every y ∈ U \ D0 has hitB = 1)!
        have hhit_D1 : ∀ y ∈ U \ D0_of F B, hitB_of F B y = 1 := by
          intro y hy
          obtain ⟨hyU, hyD⟩ := Finset.mem_sdiff.mp hy
          rcases hU_C0_D1 y hyU with ⟨hy0, _⟩ | ⟨hy1, _⟩
          · exact (hyD (Finset.mem_filter.mpr ⟨hyU, hy0⟩)).elim
          · exact hy1
        have hFhit_le : 2 * (Fhit_of F B).card ≤ (U \ D0_of F B).card := by
          have h2 := two_mul_Fhit_le_sum_hitB (L := L) (B := B)
          have hsum : (U \ D0_of F B).sum (hitB_of F B) = (U \ D0_of F B).card := by
            calc (U \ D0_of F B).sum (hitB_of F B)
                = (U \ D0_of F B).sum (fun _ => 1) := Finset.sum_congr rfl hhit_D1
              _ = (U \ D0_of F B).card := by simp
          exact h2.trans (le_of_eq hsum)
        have hB0_ge : (D0_of F B).card + 2 ≤ (B0_of F B).card := by
          have hB_sdiff : (B \ B0_of F B).card ≤ (Fhit_of F B).card := by
            have hbi : (B \ B0_of F B).biUnion (T_of F) ⊆ Fhit_of F B := fun a ha => by
              obtain ⟨x, hx, haT⟩ := Finset.mem_biUnion.mp ha
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haT).1,
                ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp haT).2, (Finset.mem_sdiff.mp hx).1⟩⟩⟩
            have hdisj : ((B \ B0_of F B : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (T_of F) := by
              intro x₁ hx₁ x₂ hx₂ hne
              refine Finset.disjoint_left.mpr fun a ha1 ha2 => ?_
              have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ B := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1).2, (Finset.mem_sdiff.mp hx₁).1⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha2).2, (Finset.mem_sdiff.mp hx₂).1⟩
              have h2 : 2 ≤ (a ∩ B).card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
              have h1 := LU_inter_B_le_one hB hlin (Finset.mem_filter.mp ha1).1; omega
            calc (B \ B0_of F B).card = (B \ B0_of F B).sum (fun _ => 1) := by simp
              _ ≤ (B \ B0_of F B).sum (fun x => (T_of F x).card) := Finset.sum_le_sum fun x hx => by
                by_contra h0; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, by omega⟩)
              _ = ((B \ B0_of F B).biUnion (T_of F)).card := (Finset.card_biUnion hdisj).symm
              _ ≤ (Fhit_of F B).card := Finset.card_le_card hbi
          have hBpart : (B \ B0_of F B).card + (B0_of F B).card = B.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hUpart : (U \ D0_of F B).card + (D0_of F B).card = U.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hub' : U.card ≤ B.card := hub
          omega
        -- Ensure the uncovered vertex z_star is in D1 (if z ∈ C0, swap with any y ∈ U \ D0)!
        by_cases hz1 : hitB_of F B z = 1
        · refine Or.inr ⟨z, hzU, hz1, hB0_ge, M, hMH, hMpd, fun a ha => pair_mem_H2_disjoint (hMH ha), ?_⟩
          intro w hw
          obtain ⟨hwz, hwU⟩ := Finset.mem_erase.mp hw
          rw [hU_eq] at hwU
          exact (Finset.mem_insert.mp hwU).resolve_left hwz
        · -- z ∈ C0! Pick any y ∈ U \ D0 (nonempty since |U \ D0| ≥ 4); y ∈ Vcov M, say {y, y'} ∈ M.
          -- Since z ∈ C0, {z, y'} ∈ H2, so M' = insert {z, y'} (M.erase {y, y'}) leaves y ∈ D1 uncovered!
          have hz0 : hitB_of F B z = 0 := by rcases hU_C0_D1 z hzU with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact (hz1 h).elim
          have hzT : (T_of F z).card = U.card - 1 := by rcases hU_C0_D1 z hzU with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          obtain ⟨y, hyU1⟩ := Finset.card_pos.mp (show 0 < (U \ D0_of F B).card by omega)
          have hyU : y ∈ U := (Finset.mem_sdiff.mp hyU1).1
          have hy1 : hitB_of F B y = 1 := hhit_D1 y hyU1
          have hyz : y ≠ z := fun h => by rw [h] at hy1; omega
          have hyM : y ∈ Vcov M := by rw [hU_eq] at hyU; exact (Finset.mem_insert.mp hyU).resolve_left hyz
          obtain ⟨e, heM, hye⟩ := mem_Vcov_iff.mp hyM
          obtain ⟨u, v, huv, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
          have hswap_C0 : ∀ p : Fin n, ({y, p} : Finset (Fin n)) ∈ M →
              ∃ M' ⊆ H2, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                (∀ a ∈ M', Disjoint a B) ∧ U.erase y ⊆ Vcov M' := by
            intro p hypM
            have hpU : p ∈ U := (hH2_props {y, p} (hMH hypM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
            have hpz : p ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{y, p}, hypM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩)
            have hzpH2 : ({z, p} : Finset (Fin n)) ∈ H2 := hH2_nonnb_C0 z hzU hz0 hzT p hpU hpz
            have hMe_pd : ((M.erase {y, p} : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id :=
              hMpd.subset (Finset.erase_subset _ _)
            have hz_not : z ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hzf⟩ := mem_Vcov_iff.mp h
              exact hzM (mem_Vcov_iff.mpr ⟨f, Finset.mem_of_mem_erase hf, hzf⟩)
            have hp_not : p ∉ Vcov (M.erase {y, p}) := fun h => by
              obtain ⟨f, hf, hpf⟩ := mem_Vcov_iff.mp h
              obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
              exact Finset.disjoint_left.mp (hMpd hypM hfM hfne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self p)) hpf
            let M' := insert ({z, p} : Finset (Fin n)) (M.erase {y, p})
            refine ⟨M', Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH),
              matching_insert_pair hMe_pd hz_not hp_not, fun a ha => pair_mem_H2_disjoint (Finset.insert_subset hzpH2 ((Finset.erase_subset _ _).trans hMH) ha), ?_⟩
            intro w hw
            obtain ⟨hwy, hwU⟩ := Finset.mem_erase.mp hw
            by_cases hwz : w = z
            · exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, hwz ▸ Finset.mem_insert_self _ _⟩
            · have hwM : w ∈ Vcov M := by rw [hU_eq] at hwU; exact (Finset.mem_insert.mp hwU).resolve_left hwz
              obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp hwM
              by_cases hfe : f = {y, p}
              · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
                rcases hwf with hwy' | hwp'
                · exact (hwy hwy').elim
                · rw [hwp']
                  exact mem_Vcov_iff.mpr ⟨{z, p}, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self p)⟩
              · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with hyu | hyv
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 v (hyu ▸ heM)
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
          · obtain ⟨M', h1, h2, h3, h4⟩ := hswap_C0 u (hyv ▸ (by rwa [Finset.pair_comm] : ({v, u} : Finset (Fin n)) ∈ M))
            exact Or.inr ⟨y, hyU, hy1, hB0_ge, M', h1, h2, h3, h4⟩
  · -- CLAIM 2 NEGATIVE: ∃ v ∈ Vcov M with v ∉ S_all!
    -- Show this forces z ∈ D0 \ C0 with 3-block t* = {z, v, v'} where {v, v'} ∈ M, giving Case 1 immediately!
    obtain ⟨v, hvM, hvS⟩ : ∃ v ∈ Vcov M, v ∉ S_all := by
      by_contra hall; push Not at hall; exact hV_sub_S hall
    obtain ⟨e, heM, hve⟩ := mem_Vcov_iff.mp hvM
    obtain ⟨a, b, hab, rfl⟩ := pair_eq_of_card_two (hH2_props e (hMH heM)).1
    have hkill : ∀ v' : Fin n, v ≠ v' → ({v, v'} : Finset (Fin n)) ∈ M →
        ∃ M' ⊆ F, (M' : Set (Finset (Fin n))).PairwiseDisjoint id ∧
          (∀ c ∈ M', Disjoint c B) ∧ S_all ⊆ Vcov M' := by
      intro v' hvv' hvv'M
      have hv'U : v' ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
      have hvU : v ∈ U := (hH2_props {v, v'} (hMH hvv'M)).2 (Finset.mem_insert_self v {v'})
      have hzv'_not : ({z, v'} : Finset (Fin n)) ∉ H2 := hno_swap1 v v' hvv'M hvS
      have hzv'_ne : v' ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')⟩)
      have hzv_ne : v ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{v, v'}, hvv'M, h ▸ Finset.mem_insert_self v {v'}⟩)
      -- If z is NOT H2-adjacent to v either, then z has 2 non-neighbors v, v', so z ∈ D0 \ C0 has 3-block t* = {z, v, v'}!
      by_cases hzv : ({z, v} : Finset (Fin n)) ∈ H2
      · -- z IS H2-adjacent to v!
        exfalso
        -- First: v' ∈ S_all (else swap {v, v'} for {z, v}!)
        have hv'S : v' ∈ S_all := by
          by_contra hv'not
          exact hno_swap1 v' v (by rwa [Finset.pair_comm]) hv'not hzv
        -- Every H2-neighbor of v' in U \ {v'} must be:
        -- - NOT outside Vcov M (else aug path z — v — v' — w! Wait: for w = z, {v', z} ∉ H2 already!)
        -- - NOT in any edge f = {a₁, a₂} ∈ M \ {{v, v'}} where z is H2-adjacent to the partner of w in f (by hno_swap2)!
        -- How many vertices in Vcov M \ {v, v'} can z MISS? At most ONE (since v' is already a non-neighbor of z)!
        -- So at most ONE edge f_bad ∈ M \ {{v, v'}} contains a non-neighbor of z!
        -- Therefore every H2-neighbor of v' in U \ {v'} lies in {v} ∪ (at most 1 vertex from f_bad, namely the partner of z's non-neighbor, OR if z misses BOTH? No, z misses ≤ 1 vertex outside {v'}!)
        -- Wait: z misses at most 1 vertex p in U \ {z, v'}.
        -- So AT MOST 1 vertex in Vcov M \ {v, v'} has its M-partner NOT H2-adjacent to z (namely the M-partner of p)!
        -- Hence v' has AT MOST 2 H2-neighbors in U \ {v'} (v and the M-partner of p), contradicting deg_{H2}(v') ≥ u - 3 ≥ 4!
        have hz_miss_other : ((U.erase z).erase v' |>.filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)).card ≤ 1 := by
          have hsub : insert v' (((U.erase z).erase v').filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2)) ⊆
              (U.erase z).filter (fun w => ({z, w} : Finset (Fin n)) ∉ H2) := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzv'_ne, hv'U⟩, hzv'_not⟩
            · obtain ⟨hwer, hnot⟩ := Finset.mem_filter.mp hw'
              exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hwer, hnot⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl)] at hc
          have hle2 := hnonnb_le2 z hzS; omega
        let Nv' := U.filter (fun w => w ≠ v' ∧ ({v', w} : Finset (Fin n)) ∈ H2)
        have hNv'_ge4 : 4 ≤ Nv'.card := by
          have h1 : U.card - 3 ≤ Nv'.card := hdegH2_ge v' hv'S
          have hu7' : 7 ≤ U.card := hu7
          omega
        -- Every w ∈ Nv' \ {v} lies in Vcov (M.erase {v, v'}) AND its M-partner misses z!
        have hNv'_sub_Vcov : Nv'.erase v ⊆ Vcov (M.erase {v, v'}) := by
          intro w hw
          obtain ⟨hwv, hwNv'⟩ := Finset.mem_erase.mp hw
          obtain ⟨hwU, hwv', hv'w⟩ := Finset.mem_filter.mp hwNv'
          have hwz : w ≠ z := fun h => hzv'_not (by rw [Finset.pair_comm]; exact h ▸ hv'w)
          by_contra hnot
          have hwM : w ∉ Vcov M := by
            intro h; obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp h
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl; exact hwv rfl; exact hwv' rfl
            · exact hnot (mem_Vcov_iff.mpr ⟨f, Finset.mem_erase.mpr ⟨hfe, hfM⟩, hwf⟩)
          exact hno_aug z w v v' hwz.symm hzM hwM hvv'M hzv (by rwa [Finset.pair_comm])
        have hNv'_er_ge3 : 3 ≤ (Nv'.erase v).card := by
          have := Finset.card_erase_le (a := v) (s := Nv')
          by_cases h : v ∈ Nv'
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega
        obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nv'.erase v).card)
        have hpartner_miss : ∀ w ∈ Nv'.erase v, ∃ p ∈ ((U.erase z).erase v').filter (fun x => ({z, x} : Finset (Fin n)) ∉ H2),
            ({w, p} : Finset (Fin n)) ∈ M.erase {v, v'} := by
          intro w hw
          obtain ⟨f, hf, hwf⟩ := mem_Vcov_iff.mp (hNv'_sub_Vcov hw)
          obtain ⟨hfne, hfM⟩ := Finset.mem_erase.mp hf
          obtain ⟨a₁, a₂, ha12, rfl⟩ := pair_eq_of_card_two (hH2_props f (hMH hfM)).1
          have hv'w : ({v', w} : Finset (Fin n)) ∈ H2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
          rcases hwf with hwa1 | hwa2
          · have ha2U : a₂ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            have ha2z : a₂ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)⟩)
            have ha2v' : a₂ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
            refine ⟨a₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha2v', Finset.mem_erase.mpr ⟨ha2z, ha2U⟩⟩,
              fun hza2 => hno_swap2 v v' a₁ a₂ hvv'M hfM hfne.symm hvS (hwa1 ▸ hv'w) hza2⟩, hwa1.symm ▸ hf⟩
          · have ha1U : a₁ ∈ U := (hH2_props {a₁, a₂} (hMH hfM)).2 (Finset.mem_insert_self a₁ {a₂})
            have ha1z : a₁ ≠ z := fun h => hzM (mem_Vcov_iff.mpr ⟨{a₁, a₂}, hfM, h ▸ Finset.mem_insert_self a₁ {a₂}⟩)
            have ha1v' : a₁ ≠ v' := fun h => Finset.disjoint_left.mp (hMpd hvv'M hfM hfne.symm)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (h ▸ Finset.mem_insert_self a₁ {a₂})
            have hfne' : ({v, v'} : Finset (Fin n)) ≠ {a₂, a₁} := by rw [Finset.pair_comm a₂ a₁]; exact hfne.symm
            have hf' : ({w, a₁} : Finset (Fin n)) ∈ M.erase {v, v'} := by rw [hwa2, Finset.pair_comm a₂ a₁]; exact hf
            refine ⟨a₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha1v', Finset.mem_erase.mpr ⟨ha1z, ha1U⟩⟩,
              fun hza1 => hno_swap2 v v' a₂ a₁ hvv'M (by rwa [Finset.pair_comm]) hfne' hvS (hwa2 ▸ hv'w) hza1⟩, hf'⟩
        obtain ⟨p₁, hp₁, hf₁⟩ := hpartner_miss w₁ hw₁
        obtain ⟨p₂, hp₂, hf₂⟩ := hpartner_miss w₂ hw₂
        have hp12 : p₁ = p₂ := Finset.card_le_one.mp hz_miss_other _ hp₁ _ hp₂
        subst hp12
        have hf1M := Finset.mem_of_mem_erase hf₁
        have hf2M := Finset.mem_of_mem_erase hf₂
        have heqf : ({w₁, p₁} : Finset (Fin n)) = {w₂, p₁} := by
          by_contra hne
          exact Finset.disjoint_left.mp (hMpd hf1M hf2M hne)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁))
        have hw1_in : w₁ ∈ ({w₂, p₁} : Finset (Fin n)) := heqf ▸ Finset.mem_insert_self _ _
        have hw1_ne_p1 : w₁ ≠ p₁ := by
          have hc := (hH2_props {w₁, p₁} (hMH hf1M)).1
          intro h; subst h; rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1_in
        exact hw12 (hw1_in.resolve_right hw1_ne_p1)
      · -- z misses BOTH v and v'! So z ∈ D0 \ C0 and t* = {z, v, v'} ∈ F disjoint from B!
        have ht_ex : ∃ t ∈ F, t = {z, v, v'} ∧ Disjoint t B := by
          obtain ⟨_, hcase⟩ := Finset.mem_filter.mp hzS
          have hle : (T_of F z).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hzU
          rcases hcase with ⟨hz0, hzT⟩ | ⟨hz1, hzT⟩
          · by_cases hTeq : (T_of F z).card = U.card - 1
            · exact (hzv (hH2_nonnb_C0 z hzU hz0 hTeq v hvU hzv_ne)).elim
            · obtain ⟨t, htF, hzt, ht3, ht_disjB, htmiss⟩ := hH2_nonnb_D0_3 z hzU hz0 (by omega)
              have hvt : v ∈ t := by by_contra hn; exact hzv (htmiss v hvU hzv_ne hn)
              have hv't : v' ∈ t := by by_contra hn; exact hzv'_not (htmiss v' hv'U hzv'_ne hn)
              have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ t := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl <;> assumption
              have hteq : t = {z, v, v'} := (Finset.eq_of_subset_of_card_le hsub3 (by
                rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv']; omega)).symm
              exact ⟨t, htF, hteq, ht_disjB⟩
          · obtain ⟨a', _, hza', ha'2U, ha'miss⟩ := hH2_nonnb_D1 z hzU hz1 hzT
            have hva' : v ∈ a' := by by_contra hn; exact hzv (ha'miss v hvU hzv_ne hn)
            have hv'a' : v' ∈ a' := by by_contra hn; exact hzv'_not (ha'miss v' hv'U hzv'_ne hn)
            have hsub3 : ({z, v, v'} : Finset (Fin n)) ⊆ a' ∩ U := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hza', hzU⟩
              · exact Finset.mem_inter.mpr ⟨hva', hvU⟩
              · exact Finset.mem_inter.mpr ⟨hv'a', hv'U⟩
            have hc3 := Finset.card_le_card hsub3
            rw [Finset.card_insert_of_notMem (by simp [hzv_ne.symm, hzv'_ne.symm]), Finset.card_pair hvv'] at hc3
            omega
        obtain ⟨t, htF, hteq, ht_disjB⟩ := ht_ex
        let M' := insert t (M.erase {v, v'})
        refine ⟨M', Finset.insert_subset htF (((Finset.erase_subset _ _).trans hMH).trans hH2_sub_F), ?_, ?_, ?_⟩
        · intro c₁ hc₁ c₂ hc₂ hne
          have hdisj_t : ∀ c ∈ M.erase {v, v'}, Disjoint t c := fun c hc =>
            Finset.disjoint_left.mpr fun w hwt hwc => by
              rw [hteq] at hwt; simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
              obtain ⟨hcne, hcM⟩ := Finset.mem_erase.mp hc
              rcases hwt with hwz | hwv | hwv'
              · exact hzM (mem_Vcov_iff.mpr ⟨c, hcM, hwz ▸ hwc⟩)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_self v {v'}) (hwv ▸ hwc)
              · exact Finset.disjoint_left.mp (hMpd hvv'M hcM hcne.symm) (Finset.mem_insert_of_mem (Finset.mem_singleton_self v')) (hwv' ▸ hwc)
          rcases Finset.mem_insert.mp hc₁ with rfl | h1' <;> rcases Finset.mem_insert.mp hc₂ with rfl | h2'
          · exact (hne rfl).elim
          · exact hdisj_t c₂ h2'
          · exact (hdisj_t c₁ h1').symm
          · exact hMpd (Finset.mem_of_mem_erase h1') (Finset.mem_of_mem_erase h2') hne
        · intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact ht_disjB
          · exact pair_mem_H2_disjoint (hMH (Finset.mem_of_mem_erase hc'))
        · intro w hwS
          by_cases hwz : w = z
          · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ hwz ▸ Finset.mem_insert_self _ _⟩
          · obtain ⟨f, hfM, hwf⟩ := mem_Vcov_iff.mp (hS_unique w hwS hwz)
            by_cases hfe : f = {v, v'}
            · rw [hfe] at hwf; simp only [Finset.mem_insert, Finset.mem_singleton] at hwf
              rcases hwf with rfl | rfl
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · exact mem_Vcov_iff.mpr ⟨t, Finset.mem_insert_self _ _, hteq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
            · exact mem_Vcov_iff.mpr ⟨f, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe, hfM⟩), hwf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with hva | hvb
    · exact Or.inl (hkill b (hva.trans_ne hab) (hva ▸ heM))
    · exact Or.inl (hkill a (hvb.trans_ne hab.symm) (hvb ▸ (by rwa [Finset.pair_comm] : ({b, a} : Finset (Fin n)) ∈ M)))

end E19PairwiseBCollision



/- Part A of the unconditional all-`n` proof of `R2.H2.R1.H2.R1.H1`:
1. `directs₂`, `kernel₂`, `color_from_two_ranks` (independent row/column preference Galvin kernel)
2. `greedy_match_into` (universal greedy bipartite matching)
3. `exists_derangement` (cyclic shift on `D₀` for `2 ≤ |D₀|`)
4. `exists_top_matching_phi` (`φ : D₀ → B` covering `B₀ ∪ B₁` and separating `C₀`)
5. `exists_push_low_inj` (relabeling `Fin m` so a vertex misses `m - 1`)
6. `greedy_color_pair_edges` and `k_shared_color_extension` (`k`-shared-color extension for arbitrary `k ≤ |C₀|`). -/

open Finset
open scoped Classical

namespace E19H2R1H1

open E19PairwiseBCollision

/-- Orientation of `L(E)` from independent row preference `r₁` and column preference `r₂`
(smaller rank = more preferred). -/
private def directs₂ {α β : Type*} (r₁ r₂ : α × β → ℕ) (e f : α × β) : Prop :=
  (e.1 = f.1 ∧ r₁ f < r₁ e) ∨ (e.2 = f.2 ∧ r₂ f < r₂ e)

/-- Gale-Shapley kernel existence for arbitrary independent row/column ranks `r₁, r₂`. -/
private theorem kernel₂ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f) :
    ∀ T ⊆ E, ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∃ K ⊆ T,
      (∀ e ∈ K, ∀ f ∈ K, e ≠ f → ¬ adjacent e f) ∧
      (∀ e ∈ T, e ∉ K → ∃ f ∈ K, directs₂ r₁ r₂ e f) := by
    intro m
    induction m with
    | zero =>
      intro T _ hT
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact ⟨∅, by simp, by simp, by simp⟩
    | succ m ih =>
      intro T hTE hT
      let A := T.filter (fun e => ∀ f ∈ T, f.1 = e.1 → r₁ e ≤ r₁ f)
      have hA : A ⊆ T := Finset.filter_subset _ _
      by_cases hbad : ∃ e ∈ A, ∃ f ∈ T, f.2 = e.2 ∧ r₂ e < r₂ f
      · obtain ⟨e, he, f, hf, hfe, hlt⟩ := hbad
        have hef : e ≠ f := fun h => by rw [h] at hlt; omega
        have hcard : (T.erase f).card ≤ m := by
          have := Finset.card_erase_add_one hf
          omega
        obtain ⟨K, hK, hki, hkd⟩ :=
          ih (T.erase f) ((Finset.erase_subset _ _).trans hTE) hcard
        refine ⟨K, hK.trans (Finset.erase_subset _ _), hki, ?_⟩
        intro g hg hgK
        by_cases hgf : g = f
        · subst g
          by_cases heK : e ∈ K
          · exact ⟨e, heK, Or.inr ⟨hfe, hlt⟩⟩
          · obtain ⟨u, hu, hd⟩ := hkd e (Finset.mem_erase.mpr ⟨hef, hA he⟩) heK
            rcases hd with ⟨h, h'⟩ | ⟨h, h'⟩
            · have hh := (Finset.mem_filter.mp he).2 u
                (Finset.erase_subset _ _ (hK hu)) h.symm
              omega
            · exact ⟨u, hu, Or.inr ⟨hfe.trans h, h'.trans hlt⟩⟩
        · exact hkd g (Finset.mem_erase.mpr ⟨hgf, hg⟩) hgK
      · refine ⟨A, hA, ?_, ?_⟩
        · intro e he f hf hne hadj
          rcases hadj with h | h
          · have hdiff := hr₁ e (hTE (hA he)) f (hTE (hA hf)) hne h
            have h₁ := (Finset.mem_filter.mp he).2 f (hA hf) h.symm
            have h₂ := (Finset.mem_filter.mp hf).2 e (hA he) h
            omega
          · have hdiff := hr₂ e (hTE (hA he)) f (hTE (hA hf)) hne h
            rcases lt_or_gt_of_ne hdiff with hlt | hlt
            · exact hbad ⟨e, he, f, hA hf, h.symm, hlt⟩
            · exact hbad ⟨f, hf, e, hA he, h, hlt⟩
        · intro e he heA
          let S := T.filter (fun f => f.1 = e.1)
          have heS : e ∈ S := Finset.mem_filter.mpr ⟨he, rfl⟩
          obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image S r₁ ⟨e, heS⟩
          obtain ⟨hfT, hfe⟩ := Finset.mem_filter.mp hf
          have hfA : f ∈ A := Finset.mem_filter.mpr ⟨hfT, fun g hg hgf =>
            hmin g (Finset.mem_filter.mpr ⟨hg, hgf.trans hfe⟩)⟩
          have hne : e ≠ f := fun h => heA (h.symm ▸ hfA)
          have hdiff := hr₁ e (hTE he) f (hTE hfT) hne hfe.symm
          exact ⟨f, hfA, Or.inl ⟨hfe.symm, lt_of_le_of_ne (hmin e heS) hdiff.symm⟩⟩
  intro T hT
  exact aux T.card T hT le_rfl

/-- Bondy-Boppana-Siegel / Galvin list edge-coloring from two independent row/column ranks `r₁, r₂`. -/
private theorem color_from_two_ranks {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (E : Finset (α × β)) (r₁ r₂ : α × β → ℕ) (defaultColor : γ)
    (hr₁ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f)
    (hr₂ : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f)
    (lists : α × β → Finset γ)
    (hl : ∀ e ∈ E, (E.filter (directs₂ r₁ r₂ e)).card < (lists e).card) :
    ∃ c : α × β → γ, (∀ e ∈ E, c e ∈ lists e) ∧
      ∀ e ∈ E, ∀ f ∈ E, e ≠ f → adjacent e f → c e ≠ c f := by
  classical
  have aux : ∀ m : ℕ, ∀ T ⊆ E, T.card ≤ m → ∀ ls : α × β → Finset γ,
      (∀ e ∈ T, (T.filter (directs₂ r₁ r₂ e)).card < (ls e).card) →
      ∃ c : α × β → γ, (∀ e ∈ T, c e ∈ ls e) ∧
        ∀ e ∈ T, ∀ f ∈ T, e ≠ f → adjacent e f → c e ≠ c f := by
    intro m
    induction m with
    | zero =>
      intro T _ hT ls _
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
    | succ m ih =>
      intro T hTE hT ls hs
      by_cases ht : T.Nonempty
      · obtain ⟨e, he⟩ := ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp
          (show 0 < (ls e).card from Nat.zero_lt_of_lt (hs e he))
        let W := T.filter (fun f => a ∈ ls f)
        have heW : e ∈ W := Finset.mem_filter.mpr ⟨he, ha⟩
        obtain ⟨K, hKW, hki, hkd⟩ := kernel₂ E r₁ r₂ hr₁ hr₂ W
          ((Finset.filter_subset _ _).trans hTE)
        have hKT : K ⊆ T := hKW.trans (Finset.filter_subset _ _)
        have hKpos : 0 < K.card := by
          by_cases heK : e ∈ K
          · exact Finset.card_pos.mpr ⟨e, heK⟩
          · obtain ⟨f, hf, _⟩ := hkd e heW heK
            exact Finset.card_pos.mpr ⟨f, hf⟩
        let R := T \ K
        have hR : R ⊆ T := Finset.sdiff_subset
        have hRc : R.card ≤ m := by
          have hh : R.card + K.card = T.card := Finset.card_sdiff_add_card_eq_card hKT
          omega
        let ls' : α × β → Finset γ := fun f => (ls f).erase a
        have hRls : ∀ f ∈ R, (R.filter (directs₂ r₁ r₂ f)).card < (ls' f).card := by
          intro f hfR
          have hfT : f ∈ T := hR hfR
          have hfK : f ∉ K := (Finset.mem_sdiff.mp hfR).2
          have hfbound := hs f hfT
          by_cases ha_in : a ∈ ls f
          · have hfW : f ∈ W := Finset.mem_filter.mpr ⟨hfT, ha_in⟩
            obtain ⟨g, hgK, hdir⟩ := hkd f hfW hfK
            have hgT : g ∈ T := hKT hgK
            have hg_in_Tfilt : g ∈ T.filter (directs₂ r₁ r₂ f) := Finset.mem_filter.mpr ⟨hgT, hdir⟩
            have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ (T.filter (directs₂ r₁ r₂ f)).erase g := by
              intro u hu
              obtain ⟨huR, hud⟩ := Finset.mem_filter.mp hu
              refine Finset.mem_erase.mpr ⟨fun hug => (Finset.mem_sdiff.mp huR).2 (hug ▸ hgK),
                Finset.mem_filter.mpr ⟨hR huR, hud⟩⟩
            have hc1 : (R.filter (directs₂ r₁ r₂ f)).card ≤ ((T.filter (directs₂ r₁ r₂ f)).erase g).card :=
              Finset.card_le_card hsub
            have hc2 := Finset.card_erase_add_one hg_in_Tfilt
            have hc3 := Finset.card_erase_add_one ha_in
            dsimp only [ls']; omega
          · have hsub : R.filter (directs₂ r₁ r₂ f) ⊆ T.filter (directs₂ r₁ r₂ f) :=
              Finset.filter_subset_filter _ hR
            have hc1 := Finset.card_le_card hsub
            have hc2 : (ls' f).card = (ls f).card := by
              dsimp only [ls']; rw [Finset.erase_eq_of_notMem ha_in]
            omega
        obtain ⟨cR, hcR_mem, hcR_prop⟩ := ih R (hR.trans hTE) hRc ls' hRls
        let c : α × β → γ := fun f => if f ∈ K then a else cR f
        refine ⟨c, ?_, ?_⟩
        · intro f hfT
          by_cases hfK : f ∈ K
          · dsimp only [c]; rw [if_pos hfK]; exact (Finset.mem_filter.mp (hKW hfK)).2
          · dsimp only [c]; rw [if_neg hfK]
            exact Finset.mem_of_mem_erase (hcR_mem f (Finset.mem_sdiff.mpr ⟨hfT, hfK⟩))
        · intro f₁ hf₁ f₂ hf₂ hne hadj
          by_cases h1 : f₁ ∈ K <;> by_cases h2 : f₂ ∈ K
          · exact (hki f₁ h1 f₂ h2 hne hadj).elim
          · dsimp only [c]; rw [if_pos h1, if_neg h2]
            have hmem := hcR_mem f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩)
            exact (Finset.mem_erase.mp hmem).1.symm
          · dsimp only [c]; rw [if_neg h1, if_pos h2]
            have hmem := hcR_mem f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩)
            exact (Finset.mem_erase.mp hmem).1
          · dsimp only [c]; rw [if_neg h1, if_neg h2]
            exact hcR_prop f₁ (Finset.mem_sdiff.mpr ⟨hf₁, h1⟩) f₂ (Finset.mem_sdiff.mpr ⟨hf₂, h2⟩) hne hadj
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        exact ⟨fun _ => defaultColor, by simp [ht], by simp [ht]⟩
  exact aux E.card E Subset.rfl le_rfl lists hl

/-- Universal greedy bipartite matching: if every `p ∈ P` has `≥ P.card` neighbors in `Q`,
there is an injective map `f : P → Q` picking a neighbor for each `p ∈ P`. -/
private lemma greedy_match_into {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (P : Finset α) (Q : Finset β) (adj : α → β → Prop)
    (hdeg : ∀ p ∈ P, P.card ≤ (Q.filter (fun q => adj p q)).card) :
    ∃ f : α → β, (∀ p ∈ P, f p ∈ Q ∧ adj p (f p)) ∧ Set.InjOn f P := by
  classical
  have aux : ∀ (S : Finset α), S ⊆ P →
      ∃ f : α → β, (∀ p ∈ S, f p ∈ Q ∧ adj p (f p)) ∧ Set.InjOn f S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      by_cases hQ : Q.Nonempty
      · obtain ⟨q0, _⟩ := hQ
        exact ⟨fun _ => q0, by simp, by simp⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hQ
        by_cases hP : P.Nonempty
        · obtain ⟨p0, hp0⟩ := hP
          have h := hdeg p0 hp0
          rw [hQ, Finset.filter_empty, Finset.card_empty] at h
          have : 0 < P.card := Finset.card_pos.mpr ⟨p0, hp0⟩
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hP
          exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
    | @insert x s hx ih =>
      intro hsub
      have hsP : s ⊆ P := (Finset.subset_insert x s).trans hsub
      obtain ⟨f, hf_mem, hf_inj⟩ := ih hsP
      have hxP : x ∈ P := hsub (Finset.mem_insert_self x s)
      let used := s.image f
      have hused_lt : used.card < (Q.filter (fun q => adj x q)).card := by
        have h1 : used.card ≤ s.card := Finset.card_image_le
        have h2 : s.card + 1 = (insert x s).card := (Finset.card_insert_of_notMem hx).symm
        have h3 : (insert x s).card ≤ P.card := Finset.card_le_card hsub
        have h4 := hdeg x hxP
        omega
      have hpos : 0 < ((Q.filter (fun q => adj x q)) \ used).card := by
        have h := Finset.card_sdiff_add_card_inter (Q.filter (fun q => adj x q)) used
        have hi : ((Q.filter (fun q => adj x q)) ∩ used).card ≤ used.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      obtain ⟨hqF, hq_not⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqQ, hq_adj⟩ := Finset.mem_filter.mp hqF
      refine ⟨fun p => if p = x then q else f p, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hps
        · simp [hqQ, hq_adj]
        · have hne : p ≠ x := fun h => hx (h ▸ hps)
          simp [hne, hf_mem p hps]
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hp1 : p₁ ∈ insert x s := Finset.mem_coe.mp hp₁
        have hp2 : p₂ ∈ insert x s := Finset.mem_coe.mp hp₂
        rcases Finset.mem_insert.mp hp1 with h1eq | h1 <;>
        rcases Finset.mem_insert.mp hp2 with h2eq | h2
        · exact h1eq.trans h2eq.symm
        · have hne : p₂ ≠ x := fun h => hx (h ▸ h2)
          rw [if_pos h1eq, if_neg hne] at heq
          exact (hq_not (Finset.mem_image.mpr ⟨p₂, h2, heq.symm⟩)).elim
        · have hne : p₁ ≠ x := fun h => hx (h ▸ h1)
          rw [if_neg hne, if_pos h2eq] at heq
          exact (hq_not (Finset.mem_image.mpr ⟨p₁, h1, heq⟩)).elim
        · have hne1 : p₁ ≠ x := fun h => hx (h ▸ h1)
          have hne2 : p₂ ≠ x := fun h => hx (h ▸ h2)
          rw [if_neg hne1, if_neg hne2] at heq
          exact hf_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) heq
  exact aux P Subset.rfl

/-- Fixed-point-free permutation (cyclic shift) on any finite set `D` with `2 ≤ D.card`. -/
private lemma exists_derangement {α : Type*} [DecidableEq α] (D : Finset α) (hD : 2 ≤ D.card) :
    ∃ σ : α → α, (∀ y ∈ D, σ y ∈ D ∧ σ y ≠ y) ∧ Set.InjOn σ D := by
  classical
  let m := D.card
  let e : {y : α // y ∈ D} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  have hm : 2 ≤ m := hD
  let shift (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hshift_inj : Function.Injective shift := by
    intro i j heq
    have hv := congrArg Fin.val heq
    dsimp only [shift] at hv
    have hi := i.isLt; have hj := j.isLt
    by_cases h1 : i.val + 1 < m <;> by_cases h2 : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · have hj' : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt h1, hj', Nat.mod_self] at hv; omega
    · have hi' : i.val + 1 = m := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
    · exact Fin.ext (by omega)
  have hshift_ne : ∀ i : Fin m, shift i ≠ i := by
    intro i heq
    have hv := congrArg Fin.val heq
    dsimp only [shift] at hv
    have hi := i.isLt
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hi' : i.val + 1 = m := by omega
      rw [hi', Nat.mod_self] at hv; omega
  let σ (y : α) : α := if h : y ∈ D then (e.symm (shift (e ⟨y, h⟩))).1 else y
  refine ⟨σ, ?_, ?_⟩
  · intro y hy
    dsimp only [σ]; rw [dif_pos hy]
    refine ⟨(e.symm (shift (e ⟨y, hy⟩))).2, fun heq => ?_⟩
    have hsub : e.symm (shift (e ⟨y, hy⟩)) = ⟨y, hy⟩ := Subtype.ext heq
    have hfin : shift (e ⟨y, hy⟩) = e ⟨y, hy⟩ := by
      have := congrArg e hsub; simpa using this
    exact hshift_ne _ hfin
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy1 : y₁ ∈ D := Finset.mem_coe.mp hy₁
    have hy2 : y₂ ∈ D := Finset.mem_coe.mp hy₂
    dsimp only [σ] at heq; rw [dif_pos hy1, dif_pos hy2] at heq
    have hsub : e.symm (shift (e ⟨y₁, hy1⟩)) = e.symm (shift (e ⟨y₂, hy2⟩)) := Subtype.ext heq
    have hfin := hshift_inj (e.symm.injective hsub)
    exact congrArg Subtype.val (e.injective hfin)

/-- Greedy coloring of a list of extra blocks `es` extending a proper coloring `d₀` of `F₀`,
provided each `e ∈ es` intersects strictly fewer than `n - 1` other blocks in `F₀ ∪ es.toFinset`. -/
private lemma greedy_color_extra_blocks {n : ℕ}
    (F₀ : Finset (Finset (Fin n))) (d₀ : Finset (Fin n) → Fin (n - 1))
    (hd₀ : ∀ a ∈ F₀, ∀ c ∈ F₀, a ≠ c → (a ∩ c).Nonempty → d₀ a ≠ d₀ c)
    (es : List (Finset (Fin n))) (hnd : es.Nodup) (hdisj : ∀ e ∈ es, e ∉ F₀)
    (hdeg : ∀ e ∈ es, (((F₀ ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1) :
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F₀, d a = d₀ a) ∧
      (∀ a ∈ F₀ ∪ es.toFinset, ∀ c ∈ F₀ ∪ es.toFinset, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) := by
  classical
  induction es with
  | nil =>
    exact ⟨d₀, fun _ _ => rfl, by simpa using hd₀⟩
  | cons e rest ih =>
    have hnd_r : rest.Nodup := (List.nodup_cons.mp hnd).2
    have he_not_r : e ∉ rest := (List.nodup_cons.mp hnd).1
    have hdisj_r : ∀ a ∈ rest, a ∉ F₀ := fun a ha => hdisj a (List.mem_cons_of_mem e ha)
    have hsub_tot : F₀ ∪ rest.toFinset ⊆ F₀ ∪ (e :: rest).toFinset :=
      Finset.union_subset_union_right (fun a ha => List.mem_toFinset.mpr
        (List.mem_cons_of_mem e (List.mem_toFinset.mp ha)))
    have hdeg_r : ∀ a ∈ rest,
        (((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty)).card < n - 1 := by
      intro a ha
      have h1 := hdeg a (List.mem_cons_of_mem e ha)
      have hsub : ((F₀ ∪ rest.toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) ⊆
          ((F₀ ∪ (e :: rest).toFinset).erase a).filter (fun c => (c ∩ a).Nonempty) :=
        Finset.filter_subset_filter _ (Finset.erase_subset_erase a hsub_tot)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) h1
    obtain ⟨d, hd_F0, hd_prop⟩ := ih hnd_r hdisj_r hdeg_r
    let neigh := (F₀ ∪ rest.toFinset).filter (fun a => (a ∩ e).Nonempty)
    have hneigh_sub : neigh ⊆ ((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty) := by
      intro a ha
      obtain ⟨haU, hmeet⟩ := Finset.mem_filter.mp ha
      have hae : a ≠ e := fun h => by
        rw [h] at haU
        rcases Finset.mem_union.mp haU with h1 | h2
        · exact hdisj e List.mem_cons_self h1
        · exact he_not_r (List.mem_toFinset.mp h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hae, hsub_tot haU⟩, hmeet⟩
    have hforb_lt : (neigh.image d).card < (Finset.univ : Finset (Fin (n - 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc (neigh.image d).card ≤ neigh.card := Finset.card_image_le
        _ ≤ (((F₀ ∪ (e :: rest).toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card :=
            Finset.card_le_card hneigh_sub
        _ < n - 1 := hdeg e List.mem_cons_self
    obtain ⟨col, hcol_mem⟩ := Finset.card_pos.mp (by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (neigh.image d))
      omega : 0 < ((Finset.univ : Finset (Fin (n - 1))) \ neigh.image d).card)
    have hcol_not : col ∉ neigh.image d := (Finset.mem_sdiff.mp hcol_mem).2
    let d' (a : Finset (Fin n)) : Fin (n - 1) := if a = e then col else d a
    have he_not_F0 : e ∉ F₀ := hdisj e List.mem_cons_self
    refine ⟨d', ?_, ?_⟩
    · intro a ha
      have hae : a ≠ e := fun h => he_not_F0 (h ▸ ha)
      dsimp only [d']; rw [if_neg hae]; exact hd_F0 a ha
    · intro a ha c hc hne hmeet
      have hunion_eq : F₀ ∪ (e :: rest).toFinset = insert e (F₀ ∪ rest.toFinset) := by
        ext z; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        tauto
      rw [hunion_eq] at ha hc
      rcases Finset.mem_insert.mp ha with rfl | har <;>
      rcases Finset.mem_insert.mp hc with rfl | hcr
      · exact (hne rfl).elim
      · have hce : c ≠ a := hne.symm
        dsimp only [d']; rw [if_pos rfl, if_neg hce]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨hcr, by rwa [Finset.inter_comm]⟩, h.symm⟩)
      · have hae : a ≠ c := hne
        dsimp only [d']; rw [if_neg hae, if_pos rfl]
        exact fun h => hcol_not (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨har, hmeet⟩, h⟩)
      · have hae : a ≠ e := fun h => by
          rw [h] at har
          rcases Finset.mem_union.mp har with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        have hce : c ≠ e := fun h => by
          rw [h] at hcr
          rcases Finset.mem_union.mp hcr with h1 | h2
          · exact he_not_F0 h1
          · exact he_not_r (List.mem_toFinset.mp h2)
        dsimp only [d']; rw [if_neg hae, if_neg hce]
        exact hd_prop a har c hcr hne hmeet


end E19H2R1H1


open Finset
open scoped Classical

namespace E19H3PeelV5

open E19PairwiseBCollision E19H2R1H1

/-- Venn inequality for 3 subsets covering `Fin q` with surplus `s = |A3 ∩ (A1 ∪ A2)|`. -/
private lemma venn_three_cover_surplus {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q + (A3 ∩ (A1 ∪ A2)).card ≤ A1.card + A2.card + 2 * A3.card +
      (A1 \ (A2 ∪ A3)).card + (A2 \ (A1 ∪ A3)).card := by
  have hsum : ∑ c : Fin q, (2 + (if c ∈ A3 ∩ (A1 ∪ A2) then 1 else 0)) ≤
      ∑ c : Fin q, ((if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) +
        2 * (if c ∈ A3 then 1 else 0) +
        (if c ∈ A1 \ (A2 ∪ A3) then 1 else 0) +
        (if c ∈ A2 \ (A1 ∪ A3) then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  have h0 : (Finset.univ.filter (· ∈ A3 ∩ (A1 ∪ A2))).card = (A3 ∩ (A1 ∪ A2)).card := by congr 1; ext x; simp
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  have h4 : (Finset.univ.filter (· ∈ A1 \ (A2 ∪ A3))).card = (A1 \ (A2 ∪ A3)).card := by congr 1; ext x; simp
  have h5 : (Finset.univ.filter (· ∈ A2 \ (A1 ∪ A3))).card = (A2 \ (A1 ∪ A3)).card := by congr 1; ext x; simp
  rw [h0, h1, h2, h3, h4, h5] at hsum
  omega

/-- Venn inequality for Case 2 with surplus `s = |A3 ∩ (A1 ∪ A2)|`. -/
private lemma venn_missing_union_surplus {q : ℕ} (A1 A2 A3 : Finset (Fin q))
    (hcov : A1 ∪ A2 ∪ A3 = Finset.univ) :
    2 * q + (A3 ∩ (A1 ∪ A2)).card ≤
      ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card + A1.card + A2.card + A3.card := by
  have hsum : ∑ c : Fin q, (2 + (if c ∈ A3 ∩ (A1 ∪ A2) then 1 else 0)) ≤
      ∑ c : Fin q, ((if c ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2) then 1 else 0) +
        (if c ∈ A1 then 1 else 0) + (if c ∈ A2 then 1 else 0) + (if c ∈ A3 then 1 else 0)) := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hc : c ∈ A1 ∪ A2 ∪ A3 := hcov ▸ Finset.mem_univ c
    simp only [Finset.mem_union] at hc
    by_cases h1 : c ∈ A1 <;> by_cases h2 : c ∈ A2 <;> by_cases h3 : c ∈ A3 <;>
      simp [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, h1, h2, h3] at hc ⊢
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
  have hs : (Finset.univ.filter (· ∈ A3 ∩ (A1 ∪ A2))).card = (A3 ∩ (A1 ∪ A2)).card := by congr 1; ext x; simp
  have h0 : (Finset.univ.filter (· ∈ (Finset.univ \ A1) ∪ (Finset.univ \ A2))).card =
      ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card := by congr 1; ext x; simp
  have h1 : (Finset.univ.filter (· ∈ A1)).card = A1.card := by congr 1; ext x; simp
  have h2 : (Finset.univ.filter (· ∈ A2)).card = A2.card := by congr 1; ext x; simp
  have h3 : (Finset.univ.filter (· ∈ A3)).card = A3.card := by congr 1; ext x; simp
  rw [hs, h0, h1, h2, h3] at hsum
  omega

set_option maxHeartbeats 1600000 in
/-- **Chang-Lawler++ (`color_LU_chang_lawler_plus`)**:
Strengthens `color_LU_chang_lawler` by also permitting 1-step recoloring of any `e_z ∈ S` through
`x ∈ a ∩ b` and `z ∈ S1 ∩ S2` with `c e_z ∈ A3 \ (A1 ∪ A2)`. -/
private theorem color_LU_chang_lawler_plus {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (_hu3 : 3 ≤ (Finset.univ \ b).card)
    (hq_big : 3 * (((Finset.univ \ b).card - 3) / 2) +
      min db (((Finset.univ \ b).card - 3) / 3) + 1 ≤ q)
    (hq_A0 : 3 * (Finset.univ \ b).card - 6 +
      2 * min db (((Finset.univ \ b).card - 2) / 2) < 2 * q)
    (hq_A1 : 7 * (Finset.univ \ b).card - 13 +
      3 * min db (((Finset.univ \ b).card - 2) / 2) < 4 * q)
    (hq_B1 : 3 * (Finset.univ \ b).card - 6 +
      2 * min db (((Finset.univ \ b).card - 2) / 2) +
      min db (((Finset.univ \ b).card - 3) / 2) < 2 * q)
    (hq_B2 : 5 * (Finset.univ \ b).card - 8 +
      3 * min db (((Finset.univ \ b).card - 2) / 2) < 3 * q) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro U LU
  let LU3 := (L.erase b).filter (fun e => 3 ≤ (e ∩ U).card)
  let LU2 := (L.erase b).filter (fun e => (e ∩ U).card = 2)
  have hLU_eq : LU = LU3 ∪ LU2 := by
    ext e
    simp only [LU, LU3, LU2, Finset.mem_union, Finset.mem_filter]
    by_cases h : e ∈ L.erase b
    · simp only [h, true_and]; omega
    · simp only [h, false_and, or_self]
  have hdisj32 : Disjoint LU3 LU2 := Finset.disjoint_left.mpr fun e h3 h2 => by
    have := (Finset.mem_filter.mp h3).2
    have := (Finset.mem_filter.mp h2).2
    omega
  -- Helper: number of blocks in S ⊆ LU containing z ∈ U
  have hdeg_z : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 1 := by
    intro S hS z hz
    have hcard_er : (U.erase z).card = U.card - 1 := Finset.card_erase_of_mem hz
    rw [← hcard_er]
    have hdiv := E19ChangLawler.card_le_div_of_pairwiseDisjoint_subset
      (S := S.filter (fun e => z ∈ e)) (T := U.erase z) (f := fun e => (e ∩ U).erase z) (k := 1)
      (by omega)
      (fun e he => by
        have heLU := hS (Finset.mem_filter.mp he).1
        have hze := (Finset.mem_filter.mp he).2
        have h2 := (Finset.mem_filter.mp heLU).2
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega)
      (fun e _ w hw => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1,
        (Finset.mem_inter.mp (Finset.mem_erase.mp hw).2).2⟩)
      (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega)
    simpa only [Nat.div_one] using hdiv
  -- Helper: if S contains a block e_z with z ∈ e_z and 3 ≤ |e_z ∩ U|, then deg_S(z) ≤ U.card - 2
  have hdeg_z_big : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU → ∀ z ∈ U,
      ∀ ez ∈ S, z ∈ ez → 3 ≤ (ez ∩ U).card →
      (S.filter (fun e => z ∈ e)).card ≤ U.card - 2 := by
    intro S hS z hz ez hez hzez hez3
    let Sz := S.filter (fun e => z ∈ e)
    have hezSz : ez ∈ Sz := Finset.mem_filter.mpr ⟨hez, hzez⟩
    have hpw : (Sz : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase z) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwz : w ≠ z := (Finset.mem_erase.mp hw₁).1
        have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
        have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
        have hsub : ({w, z} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwz).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ he1L e₂ he2L hne; omega
    have hsubU : Sz.biUnion (fun e => (e ∩ U).erase z) ⊆ U.erase z := by
      intro w hw
      obtain ⟨e, _, hw'⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw').1,
        (Finset.mem_inter.mp (Finset.mem_erase.mp hw').2).2⟩
    have hsum : Sz.card + 1 ≤ ∑ e ∈ Sz, ((e ∩ U).erase z).card := by
      rw [← Finset.add_sum_erase _ _ hezSz]
      have h1 : 2 ≤ ((ez ∩ U).erase z).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hzez, hz⟩)]; omega
      have h2 : (Sz.erase ez).card ≤ ∑ e ∈ Sz.erase ez, ((e ∩ U).erase z).card := by
        calc (Sz.erase ez).card = ∑ _e ∈ Sz.erase ez, 1 := by simp
          _ ≤ ∑ e ∈ Sz.erase ez, ((e ∩ U).erase z).card := Finset.sum_le_sum fun e he => by
            have heSz := (Finset.mem_erase.mp he).2
            have heLU := hS (Finset.mem_filter.mp heSz).1
            have hze := (Finset.mem_filter.mp heSz).2
            have hge2 := (Finset.mem_filter.mp heLU).2
            rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hze, hz⟩)]; omega
      have her := Finset.card_erase_add_one hezSz
      omega
    have hbi := (Finset.card_biUnion hpw).symm.trans_le (Finset.card_le_card hsubU)
    rw [Finset.card_erase_of_mem hz] at hbi
    change Sz.card ≤ U.card - 2
    omega
  -- Helper: number of blocks in S ⊆ LU containing x ∈ a ∩ b (where a ∉ S, |a ∩ U| = 2)
  have hdeg_x_erase : ∀ (S : Finset (Finset (Fin n))), S ⊆ LU →
      ∀ a ∈ LU, ∀ x ∈ a ∩ b, a ∉ S →
      (S.filter (fun e => x ∈ e)).card ≤ min db ((U.card - 2) / 2) := by
    intro S hS a haLU x hxab ha_nS
    have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
    have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU).1).2
    have haU : 2 ≤ (a ∩ U).card := (Finset.mem_filter.mp haLU).2
    refine le_min ?_ ?_
    · have hsub : S.filter (fun e => x ∈ e) ⊆ (LU.filter (fun e => x ∈ e)).erase a := by
        intro e he
        obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp he
        exact Finset.mem_erase.mpr ⟨fun h => ha_nS (h ▸ heS), Finset.mem_filter.mpr ⟨hS heS, hxe⟩⟩
      have ha_in : a ∈ LU.filter (fun e => x ∈ e) := Finset.mem_filter.mpr ⟨haLU, hxa⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_erase_add_one ha_in
      have h3 := hdb x hxb
      change (LU.filter (fun e => x ∈ e)).card ≤ db + 1 at h3
      omega
    · have hUdiff : (U \ a).card ≤ U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]; omega
      have h1 := E19ChangLawler.card_le_div_of_pairwiseDisjoint_subset
        (S := S.filter (fun e => x ∈ e)) (T := U \ a) (f := fun e => e ∩ U) (k := 2) (by omega)
        (fun e he => (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).2)
        (fun e he w hw => by
          obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw
          refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
          have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp he).1)).1).2
          have hea : e ≠ a := fun h => ha_nS (h ▸ (Finset.mem_filter.mp he).1)
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hxa⟩
          have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e heL a haL hea; omega)
        (fun e₁ h₁ e₂ h₂ hne => Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
          have hwx : w ≠ x := fun h =>
            Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp h₂).1)).1).2
          have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
          have := hlin e₁ he1L e₂ he2L hne; omega)
      exact h1.trans (Nat.div_le_div_right hUdiff)
  -- Helper: weighted degree at y ∈ a ∩ U (where |a ∩ U| = 2) inside S = LU3 ∪ F
  have hdeg_y_weighted : ∀ (F : Finset (Finset (Fin n))), F ⊆ LU2 →
      ∀ a ∈ LU2, a ∉ F → ∀ y ∈ a ∩ U,
      ((LU3 ∪ F).filter (fun e => y ∈ e)).card + (LU3.filter (fun e => y ∈ e)).card ≤ U.card - 2 := by
    intro F hF a haLU2 ha_nF y hy
    have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
    have haU : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
    have hyU : y ∈ U := (Finset.mem_inter.mp hy).2
    have hya : y ∈ a := (Finset.mem_inter.mp hy).1
    let S := (LU3 ∪ F).filter (fun e => y ∈ e)
    let S3 := LU3.filter (fun e => y ∈ e)
    let S2 := F.filter (fun e => y ∈ e)
    have hSunion : S = S3 ∪ S2 := by
      ext e; simp only [S, S3, S2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h, h2⟩),
             fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
    have hSdisj : Disjoint S3 S2 := Finset.disjoint_left.mpr fun e h1 h2 =>
      Finset.disjoint_left.mp hdisj32 (Finset.mem_filter.mp h1).1 (hF (Finset.mem_filter.mp h2).1)
    have hScard : S.card = S3.card + S2.card := by rw [hSunion, Finset.card_union_of_disjoint hSdisj]
    have hUdiff : (U \ a).card = U.card - 2 := by
      have : U \ a = U \ (a ∩ U) := by ext w; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU]
    have hSL : S ⊆ L := fun e he => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp he).1 with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hF h)).1).2
    have ha_nS : a ∉ S := fun haS => by
      rcases Finset.mem_union.mp (Finset.mem_filter.mp haS).1 with h | h
      · exact Finset.disjoint_left.mp hdisj32 h haLU2
      · exact ha_nF h
    have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun e => (e ∩ U).erase y) := by
      intro e₁ h₁ e₂ h₂ hne
      exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
        have hwy : w ≠ y := (Finset.mem_erase.mp hw₁).1
        have hsub : ({w, y} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_erase.mp hw₁).2).1,
              (Finset.mem_inter.mp (Finset.mem_erase.mp hw₂).2).1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
        have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
        have := hlin e₁ (hSL h₁) e₂ (hSL h₂) hne; omega
    have hsubU : S.biUnion (fun e => (e ∩ U).erase y) ⊆ U \ a := by
      intro w hw
      obtain ⟨e, heS, hw'⟩ := Finset.mem_biUnion.mp hw
      have hwy : w ≠ y := (Finset.mem_erase.mp hw').1
      obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw').2
      refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
      have hea : e ≠ a := fun h => ha_nS (h ▸ heS)
      have hsub : ({w, y} : Finset (Fin n)) ⊆ e ∩ a := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heS).2, hya⟩
      have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwy).symm ▸ Finset.card_le_card hsub
      have := hlin e (hSL heS) a haL hea; omega
    have hsum_le : 2 * S3.card + S2.card ≤ (U \ a).card := by
      calc 2 * S3.card + S2.card
          = ∑ _e ∈ S3, 2 + ∑ _e ∈ S2, 1 := by simp [mul_comm]
        _ ≤ ∑ e ∈ S3, ((e ∩ U).erase y).card + ∑ e ∈ S2, ((e ∩ U).erase y).card := by
            apply Nat.add_le_add
            · refine Finset.sum_le_sum fun e he => ?_
              have h3 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
            · refine Finset.sum_le_sum fun e he => ?_
              have h2 := (Finset.mem_filter.mp (hF (Finset.mem_filter.mp he).1)).2
              rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2, hyU⟩)]; omega
        _ = ∑ e ∈ S, ((e ∩ U).erase y).card := by rw [hSunion, Finset.sum_union hSdisj]
        _ = (S.biUnion (fun e => (e ∩ U).erase y)).card := (Finset.card_biUnion hpw).symm
        _ ≤ (U \ a).card := Finset.card_le_card hsubU
    change S.card + S3.card ≤ U.card - 2
    omega
  -- Inductive coloring of LU3 ∪ F for all F ⊆ LU2
  have hex_F : ∀ F : Finset (Finset (Fin n)), F ⊆ LU2 →
      ∃ c : Finset (Fin n) → Fin q,
        ∀ e₁ ∈ LU3 ∪ F, ∀ e₂ ∈ LU3 ∪ F, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → c e₁ ≠ c e₂ := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨c, hc⟩ := E19ChangLawler.color_LU_ge3 L b hb hlin hdb hq_big
      refine ⟨c, fun e₁ h₁ e₂ h₂ => ?_⟩
      rw [Finset.union_empty] at h₁ h₂
      exact hc e₁ h₁ e₂ h₂
    | @insert a F ha_nF ih =>
      intro hsub
      have haLU2 : a ∈ LU2 := hsub (Finset.mem_insert_self a F)
      have hFsub : F ⊆ LU2 := (Finset.subset_insert a F).trans hsub
      obtain ⟨c, hc⟩ := ih hFsub
      let S := LU3 ∪ F
      have hS_LU : S ⊆ LU := fun e he => by
        rw [hLU_eq]; rcases Finset.mem_union.mp he with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (hFsub h)
      have haLU : a ∈ LU := hLU_eq ▸ Finset.mem_union_right _ haLU2
      have ha_nS : a ∉ S := fun haS => by
        rcases Finset.mem_union.mp haS with h | h
        · exact Finset.disjoint_left.mp hdisj32 h haLU2
        · exact ha_nF h
      have haL : a ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).2
      have hab : a ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp haLU2).1).1
      have haU_card : (a ∩ U).card = 2 := (Finset.mem_filter.mp haLU2).2
      -- Try direct free color for a
      by_cases hfree : ∃ γ : Fin q, ∀ e ∈ S, (a ∩ e).Nonempty → c e ≠ γ
      · obtain ⟨γ, hγ⟩ := hfree
        refine ⟨fun e => if e = a then γ else c e, fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₁ ⊢
          rcases h₁ with h | rfl | h; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        have h2' : e₂ = a ∨ e₂ ∈ S := by
          simp only [S, Finset.mem_union, Finset.mem_insert] at h₂ ⊢
          rcases h₂ with h | rfl | h; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)
        rcases h1' with rfl | h1S <;> rcases h2' with rfl | h2S
        · exact (hne rfl).elim
        · simp only [↓reduceIte, show e₂ ≠ e₁ from hne.symm]
          exact fun h => hγ e₂ h2S hmeet h.symm
        · simp only [show e₁ ≠ e₂ from hne, ↓reduceIte]
          exact fun h => hγ e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1 : e₁ ≠ a := fun h => ha_nS (h ▸ h1S)
          have hne2 : e₂ ≠ a := fun h => ha_nS (h ▸ h2S)
          simp only [hne1, hne2, ↓reduceIte]
          exact hc e₁ h1S e₂ h2S hne hmeet
      -- Try 1-step recoloring of ANY f ∈ S meeting a (including f ∈ LU3!)
      by_cases hrec : ∃ f ∈ S, ∃ δ : Fin q,
          (∀ e ∈ S.erase f, (f ∩ e).Nonempty → c e ≠ δ) ∧
          (∀ e ∈ S.erase f, (a ∩ e).Nonempty → c e ≠ c f) ∧
          (δ ≠ c f)
      · obtain ⟨f, hfS, δ, hδ_free, hcf_free, hδne⟩ := hrec
        have hfa : f ≠ a := fun h => ha_nS (h ▸ hfS)
        let c' : Finset (Fin n) → Fin q := fun e =>
          if e = a then c f else if e = f then δ else c e
        refine ⟨c', fun e₁ h₁ e₂ h₂ hne hmeet => ?_⟩
        have h1' : e₁ = a ∨ e₁ = f ∨ e₁ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₁ ⊢
          by_cases h : e₁ = f
          · exact Or.inr (Or.inl h)
          · rcases h₁ with h1 | rfl | h1
            · exact Or.inr (Or.inr ⟨h, Or.inl h1⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨h, Or.inr h1⟩)
        have h2' : e₂ = a ∨ e₂ = f ∨ e₂ ∈ S.erase f := by
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_erase] at h₂ ⊢
          by_cases h : e₂ = f
          · exact Or.inr (Or.inl h)
          · rcases h₂ with h2 | rfl | h2
            · exact Or.inr (Or.inr ⟨h, Or.inl h2⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨h, Or.inr h2⟩)
        rcases h1' with h1a | h1f | h1S <;> rcases h2' with h2a | h2f | h2S
        · exact (hne (h1a.trans h2a.symm)).elim
        · rw [h1a, h2f]; simp [c', hfa, hδne.symm]
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1a] at hmeet ⊢
          simp only [c', ↓reduceIte, hne2a, hne2f]
          exact fun h => hcf_free e₂ h2S hmeet h.symm
        · rw [h1f, h2a]; simp [c', hfa, hδne]
        · exact (hne (h1f.trans h2f.symm)).elim
        · have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          rw [h1f] at hmeet ⊢
          simp only [c', hfa, ↓reduceIte, hne2a, hne2f]
          exact fun h => hδ_free e₂ h2S hmeet h.symm
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2a] at hmeet ⊢
          simp only [c', hne1a, hne1f, ↓reduceIte]
          exact fun h => hcf_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          rw [h2f] at hmeet ⊢
          simp only [c', hne1a, hne1f, hfa, ↓reduceIte]
          exact fun h => hδ_free e₁ h1S (by rwa [Finset.inter_comm]) h
        · have hne1a : e₁ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h1S).2)
          have hne1f : e₁ ≠ f := (Finset.mem_erase.mp h1S).1
          have hne2a : e₂ ≠ a := fun h => ha_nS (h ▸ (Finset.mem_erase.mp h2S).2)
          have hne2f : e₂ ≠ f := (Finset.mem_erase.mp h2S).1
          simp only [c', hne1a, hne1f, hne2a, hne2f, ↓reduceIte]
          exact hc e₁ (Finset.mem_erase.mp h1S).2 e₂ (Finset.mem_erase.mp h2S).2 hne hmeet
      -- Contradiction from ¬hfree and ¬hrec!
      exfalso
      obtain ⟨y1, y2, hy12, haU_eq⟩ := Finset.card_eq_two.mp haU_card
      have hy1_aU : y1 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_self y1 {y2}
      have hy2_aU : y2 ∈ a ∩ U := haU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y2)
      have hy1a : y1 ∈ a := (Finset.mem_inter.mp hy1_aU).1
      have hy2a : y2 ∈ a := (Finset.mem_inter.mp hy2_aU).1
      have hy1U : y1 ∈ U := (Finset.mem_inter.mp hy1_aU).2
      have hy2U : y2 ∈ U := (Finset.mem_inter.mp hy2_aU).2
      let Used (v : Fin n) : Finset (Fin q) := (S.filter (fun e => v ∈ e)).image c
      let A1 : Finset (Fin q) := Used y1
      let A2 : Finset (Fin q) := Used y2
      let A3 : Finset (Fin q) := (S.filter (fun e => (a ∩ b ∩ e).Nonempty)).image c
      have hcov : A1 ∪ A2 ∪ A3 = Finset.univ := by
        ext γ
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_contra hnot
        apply hfree
        refine ⟨γ, fun e heS hmeet hce => hnot ?_⟩
        obtain ⟨v, hv⟩ := hmeet
        obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
        by_cases hvb : v ∈ b
        · right
          exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩
        · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
          rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
          rcases hvU with rfl | rfl
          · left; left; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
          · left; right; exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩
      let g1 := (LU3.filter (fun e => y1 ∈ e)).card
      let g2 := (LU3.filter (fun e => y2 ∈ e)).card
      have hA1_le : A1.card + g1 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g1).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y1 hy1_aU)
      have hA2_le : A2.card + g2 ≤ U.card - 2 :=
        (Nat.add_le_add_right Finset.card_image_le g2).trans
          (hdeg_y_weighted F hFsub a haLU2 ha_nF y2 hy2_aU)
      have hA3_le : A3.card ≤ min db ((U.card - 2) / 2) := by
        by_cases hab_ne : (a ∩ b).Nonempty
        · obtain ⟨x, hxab⟩ := hab_ne
          have hsub3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ S.filter (fun e => x ∈ e) := by
            intro e he
            obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
            obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
            have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
            exact Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩
          exact Finset.card_image_le.trans
            ((Finset.card_le_card hsub3).trans (hdeg_x_erase S hS_LU a haLU x hxab ha_nS))
        · have hemp3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ ⟨x, hx⟩; exact hab_ne ⟨x, (Finset.mem_inter.mp hx).1⟩
          change (Finset.image c (S.filter (fun e => (a ∩ b ∩ e).Nonempty))).card ≤ _
          rw [hemp3]; simp
      let C11 := A1 \ (A2 ∪ A3)
      let C12 := A2 \ (A1 ∪ A3)
      let S1 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y1 ∈ f ∧ z ∈ f ∧ c f ∈ C11)
      let S2 : Finset (Fin n) := (U \ a).filter (fun z => ∃ f ∈ F, y2 ∈ f ∧ z ∈ f ∧ c f ∈ C12)
      let W := S1 ∩ S2
      let A3_pure := A3 \ (A1 ∪ A2)
      have hA3_split : A3_pure.card + (A3 ∩ (A1 ∪ A2)).card = A3.card := by
        have h := Finset.card_sdiff_add_card_inter A3 (A1 ∪ A2)
        omega
      have hC11_le : C11.card ≤ S1.card + g1 := by
        have hC11_sub : C11 ⊆ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y1 ∈ e)).image c := by
          intro γ hγ
          have hγA1 : γ ∈ A1 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA1
          obtain ⟨heS, hy1e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy1e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy1_eU : y1 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy1e, hy1U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy1_eU]; omega : 0 < ((e ∩ U).erase y1).card)
            have hzy1 : z ≠ y1 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy1e, hy1a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS1 : z ∈ S1 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy1e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS1, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy1e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S1, (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y1} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy1).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C11.card
            ≤ (S1.biUnion (fun z => (F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y1 ∈ e)).image c).card :=
              (Finset.card_le_card hC11_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S1, ((F.filter (fun f => y1 ∈ f ∧ z ∈ f)).image c).card) + g1 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S1, 1) + g1 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S1.card + g1 := by simp
      have hC12_le : C12.card ≤ S2.card + g2 := by
        have hC12_sub : C12 ⊆ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)) ∪
            (LU3.filter (fun e => y2 ∈ e)).image c := by
          intro γ hγ
          have hγA2 : γ ∈ A2 := (Finset.mem_sdiff.mp hγ).1
          obtain ⟨e, he, hce⟩ := Finset.mem_image.mp hγA2
          obtain ⟨heS, hy2e⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heS with he3 | heF
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he3, hy2e⟩, hce⟩)
          · have heLU2 : e ∈ LU2 := hFsub heF
            have heU2 : (e ∩ U).card = 2 := (Finset.mem_filter.mp heLU2).2
            have hy2_eU : y2 ∈ e ∩ U := Finset.mem_inter.mpr ⟨hy2e, hy2U⟩
            obtain ⟨z, hz⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hy2_eU]; omega : 0 < ((e ∩ U).erase y2).card)
            have hzy2 : z ≠ y2 := (Finset.mem_erase.mp hz).1
            obtain ⟨hze, hzU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hz).2
            have hzna : z ∉ a := fun hza => by
              have hea : e ≠ a := fun h => ha_nF (h ▸ heF)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp heLU2).1).2
              have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hze, hza⟩
                · exact Finset.mem_inter.mpr ⟨hy2e, hy2a⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
              have := hlin e heL a haL hea; omega
            have hzS2 : z ∈ S2 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hzU, hzna⟩, ⟨e, heF, hy2e, hze, hce ▸ hγ⟩⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
              ⟨z, hzS2, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hy2e, hze⟩, hce⟩⟩)
        have hF_uniq : ∀ z ∈ S2, (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).card ≤ 1 := by
          intro z hz
          have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
          refine Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ => ?_
          by_contra hne
          have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₁).1)).1).2
          have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp h₂).1)).1).2
          have hsub2 : ({z, y2} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.2, (Finset.mem_filter.mp h₂).2.2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1⟩
          have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hzy2).symm ▸ Finset.card_le_card hsub2
          have := hlin e₁ he1L e₂ he2L hne; omega
        calc C12.card
            ≤ (S2.biUnion (fun z => (F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c)).card +
                ((LU3.filter (fun e => y2 ∈ e)).image c).card :=
              (Finset.card_le_card hC12_sub).trans (Finset.card_union_le _ _)
          _ ≤ (∑ z ∈ S2, ((F.filter (fun f => y2 ∈ f ∧ z ∈ f)).image c).card) + g2 :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
          _ ≤ (∑ _z ∈ S2, 1) + g2 :=
              Nat.add_le_add_right (Finset.sum_le_sum fun z hz => Finset.card_image_le.trans (hF_uniq z hz)) _
          _ = S2.card + g2 := by simp
      have hUdiff : (U \ a).card = U.card - 2 := by
        have : U \ a = U \ (a ∩ U) := by ext w; simp
        rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, haU_card]
      -- Helper for any z ∈ W = S1 ∩ S2: produces B1, B2 with M1 ⊆ Used z ∪ B1, M2 ⊆ Used z ∪ B2
      have hW_covers : ∀ z ∈ W, ∃ B1 B2 : Finset (Fin q),
          B1.card ≤ min db ((U.card - 2) / 2) ∧ B2.card ≤ min db ((U.card - 2) / 2) ∧
          Finset.univ \ A1 ⊆ Used z ∪ B1 ∧ Finset.univ \ A2 ⊆ Used z ∪ B2 := by
        intro z hzW
        have hz1 : z ∈ S1 := (Finset.mem_inter.mp hzW).1
        have hz2 : z ∈ S2 := (Finset.mem_inter.mp hzW).2
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).1
        have hzna : z ∉ a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1).1).2
        obtain ⟨f1, hf1F, hy1f1, hzf1, hcf1⟩ := (Finset.mem_filter.mp hz1).2
        obtain ⟨f2, hf2F, hy2f2, hzf2, hcf2⟩ := (Finset.mem_filter.mp hz2).2
        have hf1LU : f1 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf1F)
        have hf2LU : f2 ∈ LU := hLU_eq ▸ Finset.mem_union_right _ (hFsub hf2F)
        have hf1L : f1 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).2
        have hf2L : f2 ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).2
        have hf1b : f1 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf1F)).1).1
        have hf2b : f2 ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp (hFsub hf2F)).1).1
        have hzy1 : z ≠ y1 := fun h => hzna (h ▸ hy1a)
        have hzy2 : z ≠ y2 := fun h => hzna (h ▸ hy2a)
        have hf1U_eq : f1 ∩ U = {y1, z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy1f1, hy1U⟩
            · exact Finset.mem_inter.mpr ⟨hzf1, hzU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf1F)).2, Finset.card_pair hzy1.symm]
        have hf2U_eq : f2 ∩ U = {y2, z} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy2f2, hy2U⟩
            · exact Finset.mem_inter.mpr ⟨hzf2, hzU⟩
          · rw [(Finset.mem_filter.mp (hFsub hf2F)).2, Finset.card_pair hzy2.symm]
        have hcf1_free : ∀ e ∈ S.erase f1, (a ∩ e).Nonempty → c e ≠ c f1 := by
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact hc e heS f1 (Finset.mem_union_right _ hf1F) hef1
                ⟨y1, Finset.mem_inter.mpr ⟨hvy1 ▸ hve, hy1f1⟩⟩ hce
            · exact (Finset.mem_sdiff.mp hcf1).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy2 ▸ hve⟩, hce⟩))
        have hcf2_free : ∀ e ∈ S.erase f2, (a ∩ e).Nonempty → c e ≠ c f2 := by
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
          by_cases hvb : v ∈ b
          · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                ⟨heS, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hva, hvb⟩, hve⟩⟩⟩, hce⟩))
          · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with hvy1 | hvy2
            · exact (Finset.mem_sdiff.mp hcf2).2 (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hvy1 ▸ hve⟩, hce⟩))
            · exact hc e heS f2 (Finset.mem_union_right _ hf2F) hef2
                ⟨y2, Finset.mem_inter.mpr ⟨hvy2 ▸ hve, hy2f2⟩⟩ hce
        let B1 : Finset (Fin q) := ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty)).image c
        let B2 : Finset (Fin q) := ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty)).image c
        refine ⟨B1, B2, ?_, ?_, ?_, ?_⟩
        · by_cases hne1 : (f1 ∩ b).Nonempty
          · obtain ⟨x', hx'⟩ := hne1
            have hsub1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f1).filter (fun e => x' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x'', hx''⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx''b, hx''e⟩ := Finset.mem_inter.mp hx''
              have hxx : x'' = x' := Finset.card_le_one.mp (hlin f1 hf1L b hb hf1b) x'' hx''b x' hx'
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx''e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub1).trans
              (hdeg_x_erase (S.erase f1) ((Finset.erase_subset _ _).trans hS_LU) f1 hf1LU x' hx'
                (Finset.notMem_erase f1 S)))
          · have hemp1 : (S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x', hx'⟩; exact hne1 ⟨x', (Finset.mem_inter.mp hx').1⟩
            change (Finset.image c ((S.erase f1).filter (fun e => (f1 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp1]; simp
        · by_cases hne2 : (f2 ∩ b).Nonempty
          · obtain ⟨x'', hx''⟩ := hne2
            have hsub2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) ⊆
                (S.erase f2).filter (fun e => x'' ∈ e) := by
              intro e he
              obtain ⟨he', ⟨x0, hx0⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx0b, hx0e⟩ := Finset.mem_inter.mp hx0
              have hxx : x0 = x'' := Finset.card_le_one.mp (hlin f2 hf2L b hb hf2b) x0 hx0b x'' hx''
              exact Finset.mem_filter.mpr ⟨he', hxx ▸ hx0e⟩
            exact Finset.card_image_le.trans ((Finset.card_le_card hsub2).trans
              (hdeg_x_erase (S.erase f2) ((Finset.erase_subset _ _).trans hS_LU) f2 hf2LU x'' hx''
                (Finset.notMem_erase f2 S)))
          · have hemp2 : (S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ ⟨x'', hx''⟩; exact hne2 ⟨x'', (Finset.mem_inter.mp hx'').1⟩
            change (Finset.image c ((S.erase f2).filter (fun e => (f2 ∩ b ∩ e).Nonempty))).card ≤ _
            rw [hemp2]; simp
        · intro δ hδ
          have hδ_nA1 : δ ∉ A1 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f1 := fun h => hδ_nA1 (h ▸ (Finset.mem_sdiff.mp hcf1).1)
          by_contra hnot
          apply hrec
          refine ⟨f1, Finset.mem_union_right _ hf1F, δ, ?_, hcf1_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨hef1, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hvf1, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf1, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f1 ∩ U := Finset.mem_inter.mpr ⟨hvf1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf1U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA1 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
        · intro δ hδ
          have hδ_nA2 : δ ∉ A2 := (Finset.mem_sdiff.mp hδ).2
          have hδ_ne : δ ≠ c f2 := fun h => hδ_nA2 (h ▸ (Finset.mem_sdiff.mp hcf2).1)
          by_contra hnot
          apply hrec
          refine ⟨f2, Finset.mem_union_right _ hf2F, δ, ?_, hcf2_free, hδ_ne⟩
          intro e he hmeet hce
          obtain ⟨hef2, heS⟩ := Finset.mem_erase.mp he
          obtain ⟨v, hv⟩ := hmeet; obtain ⟨hvf2, hve⟩ := Finset.mem_inter.mp hv
          apply hnot
          by_cases hvb : v ∈ b
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
              ⟨he, ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvf2, hvb⟩, hve⟩⟩⟩, hce⟩)
          · have hvU : v ∈ f2 ∩ U := Finset.mem_inter.mpr ⟨hvf2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
            rw [hf2U_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with rfl | rfl
            · exact (hδ_nA2 (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)).elim
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩)
      -- Split: does some pure-A3 block ez ∈ S through a ∩ b hit some z ∈ W?
      by_cases hhitW : ∃ z ∈ W, ∃ ez ∈ S, (a ∩ b ∩ ez).Nonempty ∧ z ∈ ez ∧ c ez ∈ A3_pure
      · -- Case B: ∃ z ∈ W and ez ∈ S through x ∈ a ∩ b and z with c ez ∈ A3_pure!
        obtain ⟨z, hzW, ez, hezS, ⟨x, hx⟩, hzez, hcez_pure⟩ := hhitW
        have hxab : x ∈ a ∩ b := (Finset.mem_inter.mp hx).1
        have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
        have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
        have hxez : x ∈ ez := (Finset.mem_inter.mp hx).2
        have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hzW).1).1).1
        obtain ⟨B1, B2, hB1_le, hB2_le, hM1_sub, hM2_sub⟩ := hW_covers z hzW
        have hezLU : ez ∈ LU := hS_LU hezS
        have hezU_ge2 : 2 ≤ (ez ∩ U).card := (Finset.mem_filter.mp hezLU).2
        by_cases hez_big : 3 ≤ (ez ∩ U).card
        · -- Subcase B1: |ez ∩ U| ≥ 3 ⇒ |Used z| ≤ U.card - 2 AND |A3| ≤ min db ((U.card - 3) / 2)
          have hUz_le : (Used z).card ≤ U.card - 2 :=
            Finset.card_image_le.trans (hdeg_z_big S hS_LU z hzU ez hezS hzez hez_big)
          have hA3_tight : A3.card ≤ min db ((U.card - 3) / 2) := by
            refine le_min (hA3_le.trans (min_le_left _ _)) ?_
            let Sx := S.filter (fun e => x ∈ e)
            have hsub3 : S.filter (fun e => (a ∩ b ∩ e).Nonempty) ⊆ Sx := by
              intro e he
              obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
              obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
              have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
              exact Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩
            have hezSx : ez ∈ Sx := Finset.mem_filter.mpr ⟨hezS, hxez⟩
            have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
              intro e₁ h₁ e₂ h₂ hne
              exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
                have hwx : w ≠ x := fun h =>
                  Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
                have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp h₁).1)).1).2
                have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp h₂).1)).1).2
                have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
                  intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
                have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
                have := hlin e₁ he1L e₂ he2L hne; omega
            have hsubUa : Sx.biUnion (fun e => e ∩ U) ⊆ U \ a := by
              intro w hw
              obtain ⟨e, heSx, hw'⟩ := Finset.mem_biUnion.mp hw
              obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw'
              refine Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩
              have hwx : w ≠ x := fun h =>
                Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
              have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp heSx).1)).1).2
              have hea : e ≠ a := fun h => ha_nS (h ▸ (Finset.mem_filter.mp heSx).1)
              have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
                intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heSx).2, hxa⟩
              have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
              have := hlin e heL a haL hea; omega
            have hsum : 2 * Sx.card + 1 ≤ ∑ e ∈ Sx, (e ∩ U).card := by
              rw [← Finset.add_sum_erase _ _ hezSx]
              have hrest : 2 * (Sx.erase ez).card ≤ ∑ e ∈ Sx.erase ez, (e ∩ U).card := by
                calc 2 * (Sx.erase ez).card = ∑ _e ∈ Sx.erase ez, 2 := by simp [mul_comm]
                  _ ≤ ∑ e ∈ Sx.erase ez, (e ∩ U).card := Finset.sum_le_sum fun e he =>
                    (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1)).2
              have her := Finset.card_erase_add_one hezSx
              omega
            have hbi := (Finset.card_biUnion hpw).symm.trans_le (Finset.card_le_card hsubUa)
            have hA3_Sx : A3.card ≤ Sx.card := Finset.card_image_le.trans (Finset.card_le_card hsub3)
            omega
          have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ B1 ∪ B2 := by
            intro δ hδ
            rcases Finset.mem_union.mp hδ with h | h
            · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
            · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_right _ hb'
          have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
              (Used z).card + B1.card + B2.card :=
            (Finset.card_le_card hunion_sub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hv := E19ChangLawler.venn_missing_union A1 A2 A3 hcov
          have hB1q := hB1_le; have hB2q := hB2_le
          change 3 * U.card - 6 + 2 * min db ((U.card - 2) / 2) + min db ((U.card - 3) / 2) < 2 * q at hq_B1
          omega
        · -- Subcase B2: |ez ∩ U| = 2! Use 1-step recoloring obstruction on ez!
          have hezU_eq2 : (ez ∩ U).card = 2 := by omega
          have hz_ezU : z ∈ ez ∩ U := Finset.mem_inter.mpr ⟨hzez, hzU⟩
          obtain ⟨w, hw_er⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hz_ezU, hezU_eq2]; omega : 0 < ((ez ∩ U).erase z).card)
          have hwz : w ≠ z := (Finset.mem_erase.mp hw_er).1
          obtain ⟨hwez, hwU⟩ := Finset.mem_inter.mp (Finset.mem_erase.mp hw_er).2
          have hezU_eq : ez ∩ U = {z, w} := by
            symm; apply Finset.eq_of_subset_of_card_le
            · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact hz_ezU
              · exact Finset.mem_inter.mpr ⟨hwez, hwU⟩
            · rw [hezU_eq2, Finset.card_pair hwz.symm]
          have hezL : ez ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp hezLU).1).2
          have hezb : ez ≠ b := (Finset.mem_erase.mp (Finset.mem_filter.mp hezLU).1).1
          -- ez is a valid 1-step recoloring candidate for a!
          have hcez_free : ∀ e ∈ S.erase ez, (a ∩ e).Nonempty → c e ≠ c ez := by
            intro e he hmeet hce
            obtain ⟨heez, heS⟩ := Finset.mem_erase.mp he
            obtain ⟨v, hv⟩ := hmeet; obtain ⟨hva, hve⟩ := Finset.mem_inter.mp hv
            by_cases hvb : v ∈ b
            · have hvx : v = x := Finset.card_le_one.mp (hlin a haL b hb hab)
                v (Finset.mem_inter.mpr ⟨hva, hvb⟩) x hxab
              exact hc e heS ez hezS heez ⟨x, Finset.mem_inter.mpr ⟨hvx ▸ hve, hxez⟩⟩ hce
            · have hvU : v ∈ a ∩ U := Finset.mem_inter.mpr ⟨hva, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
              rw [haU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
              rcases hvU with rfl | rfl
              · exact (Finset.mem_sdiff.mp hcez_pure).2 (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
              · exact (Finset.mem_sdiff.mp hcez_pure).2 (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
          -- By ¬hrec, every δ : Fin q lies in Used z ∪ Used w ∪ A3!
          have hcov_ez : Finset.univ ⊆ Used z ∪ Used w ∪ A3 := by
            intro δ _
            by_cases hdeq : δ = c ez
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨ez, Finset.mem_filter.mpr ⟨hezS, hzez⟩, hdeq.symm⟩))
            · by_contra hnot
              apply hrec
              refine ⟨ez, hezS, δ, ?_, hcez_free, hdeq⟩
              intro e he hmeet hce
              obtain ⟨heez, heS⟩ := Finset.mem_erase.mp he
              obtain ⟨v, hv⟩ := hmeet; obtain ⟨hvez, hve⟩ := Finset.mem_inter.mp hv
              apply hnot
              by_cases hvb : v ∈ b
              · have hvx : v = x := Finset.card_le_one.mp (hlin ez hezL b hb hezb)
                  v (Finset.mem_inter.mpr ⟨hvez, hvb⟩) x (Finset.mem_inter.mpr ⟨hxez, hxb⟩)
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                  ⟨heS, ⟨x, Finset.mem_inter.mpr ⟨hxab, hvx ▸ hve⟩⟩⟩, hce⟩)
              · have hvU : v ∈ ez ∩ U := Finset.mem_inter.mpr ⟨hvez, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvb⟩⟩
                rw [hezU_eq, Finset.mem_insert, Finset.mem_singleton] at hvU
                rcases hvU with rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hve⟩, hce⟩))
          let T := A3_pure \ Used z
          have hT_sub_B12 : T ⊆ B1 ∩ B2 := by
            intro γ hγ
            obtain ⟨hγp, hγnz⟩ := Finset.mem_sdiff.mp hγ
            have hγn12 : γ ∉ A1 ∪ A2 := (Finset.mem_sdiff.mp hγp).2
            have hγn1 : γ ∉ A1 := fun h => hγn12 (Finset.mem_union_left _ h)
            have hγn2 : γ ∉ A2 := fun h => hγn12 (Finset.mem_union_right _ h)
            have h1 : γ ∈ B1 := by
              rcases Finset.mem_union.mp (hM1_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hγn1⟩)) with hz' | hb'
              · exact (hγnz hz').elim
              · exact hb'
            have h2 : γ ∈ B2 := by
              rcases Finset.mem_union.mp (hM2_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hγn2⟩)) with hz' | hb'
              · exact (hγnz hz').elim
              · exact hb'
            exact Finset.mem_inter.mpr ⟨h1, h2⟩
          have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ (B1 ∪ B2) := by
            intro δ hδ
            rcases Finset.mem_union.mp hδ with h | h
            · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ hz'
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb')
            · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ hz'
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb')
          have hB12_union : (B1 ∪ B2).card + T.card ≤ B1.card + B2.card := by
            have h := Finset.card_union_add_card_inter B1 B2
            have hT := Finset.card_le_card hT_sub_B12
            omega
          have hUz_le : (Used z).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU z hzU)
          have hUw_le : (Used w).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU w hwU)
          have hcez_in_zw : c ez ∈ Used z ∩ Used w := Finset.mem_inter.mpr
            ⟨Finset.mem_image.mpr ⟨ez, Finset.mem_filter.mpr ⟨hezS, hzez⟩, rfl⟩,
             Finset.mem_image.mpr ⟨ez, Finset.mem_filter.mpr ⟨hezS, hwez⟩, rfl⟩⟩
          have hzw_le : (Used z ∪ Used w).card + 1 ≤ (Used z).card + (Used w).card := by
            have h1 := Finset.card_union_add_card_inter (Used z) (Used w)
            have h2 : 1 ≤ (Used z ∩ Used w).card := Finset.card_pos.mpr ⟨c ez, hcez_in_zw⟩
            omega
          have hq_ez : q ≤ (Used z ∪ Used w).card + (A3 \ Used z).card := by
            have hsub : Finset.univ ⊆ (Used z ∪ Used w) ∪ (A3 \ Used z) := by
              intro δ hδ
              rcases Finset.mem_union.mp (hcov_ez hδ) with hzw | h3
              · exact Finset.mem_union_left _ hzw
              · by_cases hz' : δ ∈ Used z
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h3, hz'⟩)
            have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [Finset.card_univ, Fintype.card_fin] at hc1
            exact hc1
          have hA3diff_le : (A3 \ Used z).card ≤ (A3 ∩ (A1 ∪ A2)).card + T.card := by
            have hsub : A3 \ Used z ⊆ (A3 ∩ (A1 ∪ A2)) ∪ T := by
              intro δ hδ
              obtain ⟨h3, hnz⟩ := Finset.mem_sdiff.mp hδ
              by_cases h12 : δ ∈ A1 ∪ A2
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h3, h12⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h3, h12⟩, hnz⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
              (Used z).card + (B1 ∪ B2).card :=
            (Finset.card_le_card hunion_sub).trans (Finset.card_union_le _ _)
          have hv := venn_missing_union_surplus A1 A2 A3 hcov
          change 5 * U.card - 8 + 3 * min db ((U.card - 2) / 2) < 3 * q at hq_B2
          omega
      · -- Case A: NO pure-A3 block in S through a ∩ b hits W = S1 ∩ S2!
        by_cases hW_emp : W = ∅
        · -- W = ∅ (Disjoint S1 S2): use venn_three_cover + hq_A0
          have hS12 : S1.card + S2.card ≤ U.card - 2 := by
            have h := Finset.card_union_add_card_inter S1 S2
            have hsub : S1 ∪ S2 ⊆ U \ a := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := Finset.card_le_card hsub
            change (S1 ∪ S2).card + W.card = S1.card + S2.card at h
            rw [hW_emp, Finset.card_empty] at h
            omega
          have hv := E19ChangLawler.venn_three_cover A1 A2 A3 hcov
          change 2 * q ≤ A1.card + A2.card + 2 * A3.card + C11.card + C12.card at hv
          change 3 * U.card - 6 + 2 * min db ((U.card - 2) / 2) < 2 * q at hq_A0
          omega
        · -- W ≠ ∅: 2 * |A3_pure| ≤ U.card - 2 - W.card AND pick z ∈ W for venn_missing_union_surplus!
          have hA3_pure_bound : 2 * A3_pure.card ≤ U.card - 2 - W.card := by
            by_cases hab_ne : (a ∩ b).Nonempty
            · obtain ⟨x, hxab⟩ := hab_ne
              have hxa : x ∈ a := (Finset.mem_inter.mp hxab).1
              have hxb : x ∈ b := (Finset.mem_inter.mp hxab).2
              let Sp := (S.filter (fun e => x ∈ e)).filter (fun e => c e ∈ A3_pure)
              have hA3p_le : A3_pure.card ≤ Sp.card := by
                have hsub : A3_pure ⊆ Sp.image c := by
                  intro γ hγ
                  obtain ⟨e, he, hce⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hγ).1
                  obtain ⟨heS, ⟨x', hx'⟩⟩ := Finset.mem_filter.mp he
                  obtain ⟨hx'ab, hx'e⟩ := Finset.mem_inter.mp hx'
                  have hxx' : x' = x := Finset.card_le_one.mp (hlin a haL b hb hab) x' hx'ab x hxab
                  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨heS, hxx' ▸ hx'e⟩, hce ▸ hγ⟩, hce⟩
                exact (Finset.card_le_card hsub).trans Finset.card_image_le
              have hpw : (Sp : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e ∩ U) := by
                intro e₁ h₁ e₂ h₂ hne
                exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => by
                  have hwx : w ≠ x := fun h =>
                    Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ (Finset.mem_inter.mp hw₁).2)
                  have he1S := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
                  have he2S := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
                  have he1L : e₁ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU he1S)).1).2
                  have he2L : e₂ ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU he2S)).1).2
                  have hsub : ({w, x} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw₁).1, (Finset.mem_inter.mp hw₂).1⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2,
                        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2⟩
                  have h2 : 2 ≤ (e₁ ∩ e₂).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
                  have := hlin e₁ he1L e₂ he2L hne; omega
              have hsubUaW : Sp.biUnion (fun e => e ∩ U) ⊆ (U \ a) \ W := by
                intro w hw
                obtain ⟨e, heSp, hw'⟩ := Finset.mem_biUnion.mp hw
                obtain ⟨hwe, hwU⟩ := Finset.mem_inter.mp hw'
                obtain ⟨heSx, hceP⟩ := Finset.mem_filter.mp heSp
                obtain ⟨heS, hxe⟩ := Finset.mem_filter.mp heSx
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwU, fun hwa => ?_⟩, fun hwW => ?_⟩
                · have hwx : w ≠ x := fun h =>
                    Finset.disjoint_left.mp (Finset.disjoint_sdiff : Disjoint b U) hxb (h ▸ hwU)
                  have heL : e ∈ L := (Finset.mem_erase.mp (Finset.mem_filter.mp (hS_LU heS)).1).2
                  have hea : e ≠ a := fun h => ha_nS (h ▸ heS)
                  have hsub : ({w, x} : Finset (Fin n)) ⊆ e ∩ a := by
                    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                    rcases hv with rfl | rfl
                    · exact Finset.mem_inter.mpr ⟨hwe, hwa⟩
                    · exact Finset.mem_inter.mpr ⟨hxe, hxa⟩
                  have h2 : 2 ≤ (e ∩ a).card := (Finset.card_pair hwx).symm ▸ Finset.card_le_card hsub
                  have := hlin e heL a haL hea; omega
                · exact hhitW ⟨w, hwW, e, heS, ⟨x, Finset.mem_inter.mpr ⟨hxab, hxe⟩⟩, hwe, hceP⟩
              have hW_sub_Ua : W ⊆ U \ a := Finset.inter_subset_left.trans (Finset.filter_subset _ _)
              have hsum : 2 * Sp.card ≤ ((U \ a) \ W).card := by
                calc 2 * Sp.card = ∑ _e ∈ Sp, 2 := by simp [mul_comm]
                  _ ≤ ∑ e ∈ Sp, (e ∩ U).card := Finset.sum_le_sum fun e he =>
                      (Finset.mem_filter.mp (hS_LU (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1)).2
                  _ = (Sp.biUnion (fun e => e ∩ U)).card := (Finset.card_biUnion hpw).symm
                  _ ≤ ((U \ a) \ W).card := Finset.card_le_card hsubUaW
              rw [Finset.card_sdiff_of_subset hW_sub_Ua, hUdiff] at hsum
              omega
            · have hemp3 : A3 = ∅ := by
                ext γ; simp only [A3, Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, ⟨_, ⟨x, hx⟩⟩, _⟩; exact hab_ne ⟨x, (Finset.mem_inter.mp hx).1⟩
              have hempP : A3_pure = ∅ := by simp [A3_pure, hemp3]
              rw [hempP, Finset.card_empty]; omega
          have hS12 : S1.card + S2.card ≤ U.card - 2 + W.card := by
            have h := Finset.card_union_add_card_inter S1 S2
            have hsub : S1 ∪ S2 ⊆ U \ a := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hle := Finset.card_le_card hsub
            change (S1 ∪ S2).card + W.card = S1.card + S2.card at h
            omega
          have hv1 := venn_three_cover_surplus A1 A2 A3 hcov
          obtain ⟨z, hzW⟩ := Finset.nonempty_iff_ne_empty.mpr hW_emp
          have hzU : z ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hzW).1).1).1
          obtain ⟨B1, B2, hB1_le, hB2_le, hM1_sub, hM2_sub⟩ := hW_covers z hzW
          have hUz_le : (Used z).card ≤ U.card - 1 := Finset.card_image_le.trans (hdeg_z S hS_LU z hzU)
          have hunion_sub : (Finset.univ \ A1) ∪ (Finset.univ \ A2) ⊆ Used z ∪ B1 ∪ B2 := by
            intro δ hδ
            rcases Finset.mem_union.mp hδ with h | h
            · rcases Finset.mem_union.mp (hM1_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb')
            · rcases Finset.mem_union.mp (hM2_sub h) with hz' | hb'
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz')
              · exact Finset.mem_union_right _ hb'
          have hunion_le : ((Finset.univ \ A1) ∪ (Finset.univ \ A2)).card ≤
              (Used z).card + B1.card + B2.card :=
            (Finset.card_le_card hunion_sub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hv2 := venn_missing_union_surplus A1 A2 A3 hcov
          change 2 * q + (A3 ∩ (A1 ∪ A2)).card ≤ A1.card + A2.card + 2 * A3.card + C11.card + C12.card at hv1
          change 7 * U.card - 13 + 3 * min db ((U.card - 2) / 2) < 4 * q at hq_A1
          omega
  obtain ⟨c, hc⟩ := hex_F LU2 (Finset.Subset.refl _)
  refine ⟨fun e => c e.1, fun A B hne hmeet => hc A.1 ?_ B.1 ?_ (fun h => hne (Subtype.ext h)) hmeet⟩
  · exact hLU_eq ▸ A.2
  · exact hLU_eq ▸ B.2

/-- Best combined Chang-Lawler / Chang-Lawler++ chromatic bound on `LU(b)` given `u = |U|` and `db = Db - 1`. -/
private def qCL_best (u db : ℕ) : ℕ :=
  let d := min db ((u - 2) / 2)
  let d3 := min db ((u - 3) / 2)
  let q_old := (3 * u - 5 + 3 * d) / 2 + 1
  let q_plus := max (3 * ((u - 3) / 2) + min db ((u - 3) / 3) + 1)
    (max ((7 * u - 13 + 3 * d) / 4 + 1)
      (max ((3 * u - 6 + 2 * d + d3) / 2 + 1) ((5 * u - 8 + 3 * d) / 3 + 1)))
  min q_old q_plus

/-- Unconditional `q`-coloring of `LU(b)` whenever `4 ≤ |U|` and `qCL_best |U| db ≤ q`. -/
private theorem color_LU_qCL_best {n db q : ℕ} (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hb : b ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hdb : ∀ x ∈ b, (((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).filter
      (fun e => x ∈ e)).card ≤ db + 1)
    (hu4 : 4 ≤ (Finset.univ \ b).card)
    (hq : qCL_best (Finset.univ \ b).card db ≤ q) :
    let U := Finset.univ \ b
    let LU := (L.erase b).filter (fun e => 2 ≤ (e ∩ U).card)
    ∃ c : LU → Fin q, ∀ A B : LU, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  dsimp only [qCL_best] at hq
  rcases min_le_iff.mp hq with h_old | h_plus
  · exact E19ChangLawler.color_LU_chang_lawler L b hb hlin hdb (by omega) (by omega) (by omega)
  · exact color_LU_chang_lawler_plus L b hb hlin hdb (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)


end E19H3PeelV5

namespace E19H2R1H1

open Finset E19PairwiseBCollision
open scoped Classical

/-- Self-contained Finset Mendelsohn-Dulmage theorem: if a bipartite edge set `E ⊆ L ×ˢ R` has a
matching `f₁` covering `A ⊆ L` and a matching `g₂` covering `C ⊆ R`, then `E` has a single
matching `N ⊆ E` simultaneously covering both `A` and `C`. -/
private lemma mendelsohn_dulmage {n : ℕ} (L R A C : Finset (Fin n)) (E : Finset (Fin n × Fin n))
    (hA_sub : A ⊆ L) (hC_sub : C ⊆ R)
    (f₁ : Fin n → Fin n) (hf₁_mem : ∀ x ∈ A, f₁ x ∈ R ∧ (x, f₁ x) ∈ E) (hf₁_inj : Set.InjOn f₁ A)
    (g₂ : Fin n → Fin n) (hg₂_mem : ∀ y ∈ C, g₂ y ∈ L ∧ (g₂ y, y) ∈ E) (hg₂_inj : Set.InjOn g₂ C) :
    ∃ N ⊆ E,
      (∀ e ∈ N, e.1 ∈ L ∧ e.2 ∈ R) ∧
      (∀ e ∈ N, ∀ f ∈ N, e ≠ f → ¬ adjacent e f) ∧
      (∀ x ∈ A, ∃ e ∈ N, e.1 = x) ∧
      (∀ y ∈ C, ∃ e ∈ N, e.2 = y) := by
  classical
  let step : Finset (Fin n) → Finset (Fin n) := fun S =>
    S ∪ (((S ∩ A).image f₁) ∩ C).image g₂
  have hstep_sub : ∀ S : Finset (Fin n), S ⊆ step S := fun _ => Finset.subset_union_left
  have hstep_L : ∀ S : Finset (Fin n), S ⊆ L → step S ⊆ L := fun S hSL =>
    Finset.union_subset hSL fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact (hg₂_mem y (Finset.mem_inter.mp hy).2).1
  let S₀ : Finset (Fin n) := A \ C.image g₂
  have hS0_sub_L : S₀ ⊆ L := Finset.sdiff_subset.trans hA_sub
  have hiter_L : ∀ k, (step^[k] S₀) ⊆ L := by
    intro k; induction k with
    | zero => exact hS0_sub_L
    | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_L _ ih
  have hiter_mono : ∀ k, (step^[k] S₀) ⊆ (step^[k + 1] S₀) := fun k => by
    rw [Function.iterate_succ_apply']; exact hstep_sub _
  have hiter_fix : ∀ k, step (step^[k] S₀) = step^[k] S₀ → ∀ j, step^[k + j] S₀ = step^[k] S₀ := by
    intro k hk j; induction j with
    | zero => simp
    | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by omega, Function.iterate_succ_apply', ih, hk]
  have hfix : step (step^[L.card] S₀) = step^[L.card] S₀ := by
    by_contra hne
    have hstrict : ∀ k ≤ L.card, (step^[k] S₀).card + 1 ≤ (step^[k + 1] S₀).card := by
      intro k hk
      have hne_k : step^[k] S₀ ≠ step^[k + 1] S₀ := fun heq => by
        have hfk : step (step^[k] S₀) = step^[k] S₀ := (Function.iterate_succ_apply' step k S₀).symm.trans heq.symm
        have := hiter_fix k hfk (L.card - k)
        rw [Nat.add_sub_cancel' hk] at this
        exact hne (by rw [this, hfk])
      have hss : step^[k] S₀ ⊂ step^[k + 1] S₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hiter_mono k, hne_k⟩
      exact Finset.card_lt_card hss
    have hgrow : ∀ k ≤ L.card + 1, k ≤ (step^[k] S₀).card := by
      intro k; induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega); omega
    have hcard : L.card + 1 ≤ (step^[L.card + 1] S₀).card := hgrow (L.card + 1) (le_refl _)
    have hle : (step^[L.card + 1] S₀).card ≤ L.card := Finset.card_le_card (hiter_L (L.card + 1))
    omega
  let RL := step^[L.card] S₀
  let RR := (RL ∩ A).image f₁
  have hS0_sub_RL : S₀ ⊆ RL := by
    have h : ∀ k, S₀ ⊆ step^[k] S₀ := by
      intro k; induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (hiter_mono k)
    exact h L.card
  have hRL_closed : ∀ y ∈ RR ∩ C, g₂ y ∈ RL := fun y hy => by
    have hmem : g₂ y ∈ step RL := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    rwa [hfix] at hmem
  have hRL_char : ∀ x ∈ RL, x ∈ S₀ ∨ ∃ y ∈ RR ∩ C, g₂ y = x := by
    have hgen : ∀ k, ∀ x ∈ step^[k] S₀, x ∈ S₀ ∨ ∃ y ∈ (((step^[k] S₀) ∩ A).image f₁) ∩ C, g₂ y = x := by
      intro k; induction k with
      | zero => intro x hx; exact Or.inl hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply'] at hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases ih x h1 with h0 | ⟨y, hy, hyx⟩
          · exact Or.inl h0
          · refine Or.inr ⟨y, Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hy).2⟩, hyx⟩
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
            exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hiter_mono k (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
          refine Or.inr ⟨y, Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hy).2⟩, rfl⟩
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).1
          exact Finset.mem_image.mpr ⟨z, Finset.mem_inter.mpr ⟨hiter_mono k (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩, rfl⟩
    exact hgen L.card
  let N₁ := (RL ∩ A).image (fun x => (x, f₁ x))
  let N₂ := (C \ RR).image (fun y => (g₂ y, y))
  let N := N₁ ∪ N₂
  have hN_sub : N ⊆ E := Finset.union_subset
    (fun e he => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he; exact (hf₁_mem x (Finset.mem_inter.mp hx).2).2)
    (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hg₂_mem y (Finset.mem_sdiff.mp hy).1).2)
  have hN_ends : ∀ e ∈ N, e.1 ∈ L ∧ e.2 ∈ R := fun e he => by
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1; exact ⟨hA_sub (Finset.mem_inter.mp hx).2, (hf₁_mem x (Finset.mem_inter.mp hx).2).1⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2; exact ⟨(hg₂_mem y (Finset.mem_sdiff.mp hy).1).1, hC_sub (Finset.mem_sdiff.mp hy).1⟩
  refine ⟨N, hN_sub, hN_ends, ?_, ?_, ?_⟩
  · intro e he f hf hne hadj
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hf1
      rcases hadj with h1 | h2
      · exact hne (by dsimp only at h1; subst h1; rfl)
      · exact hne (by have := hf₁_inj (Finset.mem_inter.mp hx₁).2 (Finset.mem_inter.mp hx₂).2 h2; subst this; rfl)
    · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      rcases hadj with h1 | h2
      · dsimp only at h1
        have hy2C : y₂ ∈ C := (Finset.mem_sdiff.mp hy₂).1
        rcases hRL_char x₁ (Finset.mem_inter.mp hx₁).1 with h0 | ⟨y', hy', hgy'⟩
        · exact (Finset.mem_sdiff.mp h0).2 (Finset.mem_image.mpr ⟨y₂, hy2C, h1.symm⟩)
        · have hy_eq : y' = y₂ := hg₂_inj (Finset.mem_inter.mp hy').2 hy2C (hgy'.trans h1)
          exact (Finset.mem_sdiff.mp hy₂).2 (hy_eq ▸ (Finset.mem_inter.mp hy').1)
      · dsimp only at h2
        exact (Finset.mem_sdiff.mp hy₂).2 (h2 ▸ Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩)
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hf1
      rcases hadj with h1 | h2
      · dsimp only at h1
        have hy1C : y₁ ∈ C := (Finset.mem_sdiff.mp hy₁).1
        rcases hRL_char x₂ (Finset.mem_inter.mp hx₂).1 with h0 | ⟨y', hy', hgy'⟩
        · exact (Finset.mem_sdiff.mp h0).2 (Finset.mem_image.mpr ⟨y₁, hy1C, h1⟩)
        · have hy_eq : y' = y₁ := hg₂_inj (Finset.mem_inter.mp hy').2 hy1C (hgy'.trans h1.symm)
          exact (Finset.mem_sdiff.mp hy₁).2 (hy_eq ▸ (Finset.mem_inter.mp hy').1)
      · dsimp only at h2
        exact (Finset.mem_sdiff.mp hy₁).2 (h2.symm ▸ Finset.mem_image.mpr ⟨x₂, hx₂, rfl⟩)
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      rcases hadj with h1 | h2
      · exact hne (by have := hg₂_inj (Finset.mem_sdiff.mp hy₁).1 (Finset.mem_sdiff.mp hy₂).1 h1; subst this; rfl)
      · exact hne (by dsimp only at h2; subst h2; rfl)
  · intro x hxA
    by_cases hxRL : x ∈ RL
    · exact ⟨(x, f₁ x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hxRL, hxA⟩, rfl⟩), rfl⟩
    · have hximg : x ∈ C.image g₂ := by
        by_contra hnot; exact hxRL (hS0_sub_RL (Finset.mem_sdiff.mpr ⟨hxA, hnot⟩))
      obtain ⟨y, hyC, hgy⟩ := Finset.mem_image.mp hximg
      have hy_notRR : y ∉ RR := fun hyRR => hxRL (hgy ▸ hRL_closed y (Finset.mem_inter.mpr ⟨hyRR, hyC⟩))
      exact ⟨(g₂ y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyC, hy_notRR⟩, rfl⟩), hgy⟩
  · intro y hyC
    by_cases hyRR : y ∈ RR
    · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hyRR
      exact ⟨(x, f₁ x), Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩), hfx⟩
    · exact ⟨(g₂ y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyC, hyRR⟩, rfl⟩), rfl⟩


/-- Partition a Finset `S` into `m` pairwise-disjoint buckets `X 0, ..., X (m - 1)` where the first
`m - 1` buckets have exact sizes `cap 0, ..., cap (m - 2)` and the last bucket gets the remainder. -/
private lemma partition_finset_by_caps {α : Type*} [DecidableEq α] (S : Finset α) (cap : ℕ → ℕ) (m : ℕ)
    (hm1 : 1 ≤ m)
    (hprev : (Finset.range (m - 1)).sum cap < S.card)
    (hfull : S.card ≤ (Finset.range m).sum cap) :
    ∃ X : ℕ → Finset α,
      (∀ r < m, X r ⊆ S) ∧
      (∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂)) ∧
      (Finset.range m).biUnion X = S ∧
      (∀ r < m - 1, (X r).card = cap r) ∧
      (∀ r ≥ m, X r = ∅) ∧
      (X (m - 1)).card ≤ cap (m - 1) := by
  classical
  have hrec : ∀ k ≤ m - 1,
      ∃ X : ℕ → Finset α,
        (∀ r < k, X r ⊆ S) ∧
        (∀ r₁ < k, ∀ r₂ < k, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂)) ∧
        (∀ r < k, (X r).card = cap r) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    | succ k ih =>
      intro hkm
      obtain ⟨X, hXsub, hXdisj, hXcard⟩ := ih (by omega)
      let U := (Finset.range k).biUnion X
      have hU_sub : U ⊆ S := Finset.biUnion_subset.mpr fun r hr => hXsub r (Finset.mem_range.mp hr)
      have hU_card : U.card = (Finset.range k).sum cap := by
        rw [Finset.card_biUnion (fun a ha b hb hne => hXdisj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne)]
        exact Finset.sum_congr rfl fun r hr => hXcard r (Finset.mem_range.mp hr)
      have hsum_le : (Finset.range (k + 1)).sum cap ≤ (Finset.range (m - 1)).sum cap :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hkm)
      rw [Finset.sum_range_succ] at hsum_le
      change (Finset.range k).sum cap + cap k ≤ (Finset.range (m - 1)).sum cap at hsum_le
      have hsd := Finset.card_sdiff_add_card_eq_card hU_sub
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq (show cap k ≤ (S \ U).card by omega)
      refine ⟨fun r => if r = k then A else X r, ?_, ?_, ?_⟩
      · intro r hr; dsimp only; split_ifs with h
        · exact hA_sub.trans Finset.sdiff_subset
        · exact hXsub r (by omega)
      · intro r₁ h1 r₂ h2 hne; dsimp only; split_ifs with ha hb
        · omega
        · exact Finset.disjoint_left.mpr fun x hxA hx2 =>
            (Finset.mem_sdiff.mp (hA_sub hxA)).2 (Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_range.mpr (by omega), hx2⟩)
        · exact Finset.disjoint_right.mpr fun x hxA hx1 =>
            (Finset.mem_sdiff.mp (hA_sub hxA)).2 (Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_range.mpr (by omega), hx1⟩)
        · exact hXdisj r₁ (by omega) r₂ (by omega) hne
      · intro r hr; dsimp only; split_ifs with h
        · subst h; exact hA_card
        · exact hXcard r (by omega)
  obtain ⟨X, hXsub, hXdisj, hXcard⟩ := hrec (m - 1) (le_refl _)
  let U := (Finset.range (m - 1)).biUnion X
  have hU_sub : U ⊆ S := Finset.biUnion_subset.mpr fun r hr => hXsub r (Finset.mem_range.mp hr)
  have hU_card : U.card = (Finset.range (m - 1)).sum cap := by
    rw [Finset.card_biUnion (fun a ha b hb hne => hXdisj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne)]
    exact Finset.sum_congr rfl fun r hr => hXcard r (Finset.mem_range.mp hr)
  have hsd := Finset.card_sdiff_add_card_eq_card hU_sub
  have hfull' : (Finset.range m).sum cap = (Finset.range (m - 1)).sum cap + cap (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.sum_range_succ]
  let X' (r : ℕ) : Finset α := if r < m - 1 then X r else if r = m - 1 then S \ U else ∅
  refine ⟨X', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; dsimp only [X']; split_ifs with h1 h2
    · exact hXsub r h1
    · exact Finset.sdiff_subset
    · omega
  · intro r₁ h1 r₂ h2 hne; dsimp only [X']
    by_cases a1 : r₁ < m - 1 <;> by_cases a2 : r₂ < m - 1
    · rw [if_pos a1, if_pos a2]; exact hXdisj r₁ a1 r₂ a2 hne
    · rw [if_pos a1, if_neg a2, if_pos (by omega)]
      exact Finset.disjoint_right.mpr fun x hx2 hx1 =>
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_range.mpr a1, hx1⟩)
    · rw [if_neg a1, if_pos (by omega), if_pos a2]
      exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_range.mpr a2, hx2⟩)
    · omega
  · ext x; simp only [Finset.mem_biUnion, Finset.mem_range, X']
    constructor
    · rintro ⟨r, hr, hxr⟩; split_ifs at hxr with h1 h2
      · exact hXsub r h1 hxr
      · exact (Finset.mem_sdiff.mp hxr).1
      · omega
    · intro hxS
      by_cases hxU : x ∈ U
      · obtain ⟨r, hr, hxr⟩ := Finset.mem_biUnion.mp hxU
        have hrm1 := Finset.mem_range.mp hr
        exact ⟨r, by omega, by rw [if_pos hrm1]; exact hxr⟩
      · exact ⟨m - 1, by omega, by rw [if_neg (by omega), if_pos rfl]; exact Finset.mem_sdiff.mpr ⟨hxS, hxU⟩⟩
  · intro r hr; dsimp only [X']; rw [if_pos hr]; exact hXcard r hr
  · intro r hr; dsimp only [X']; rw [if_neg (by omega), if_neg (by omega)]
  · dsimp only [X']; rw [if_neg (by omega), if_pos rfl]; omega


/-- Top matching `φ : D0 → B` for general `Db`: covers `B01`, avoids `Bhigh` on `C0` (`φ(C0) ⊆ B01 ∪ B2`),
and maps `C0` into `B01` if `C0.card ≤ B01.card`, else covers `B01` by `C0`. -/
private lemma exists_top_matching_phi_db {n : ℕ}
    (B B01 Bhigh D0 C0 : Finset (Fin n))
    (hB01_sub : B01 ⊆ B) (hBh_sub : Bhigh ⊆ B) (hB01_disj_Bh : Disjoint B01 Bhigh)
    (hC0_sub : C0 ⊆ D0) (hB01_le_D0 : B01.card ≤ D0.card) (hD0_le_B : D0.card ≤ B.card)
    (hC0_Bh_le_B : C0.card + Bhigh.card ≤ B.card) :
    ∃ φ : Fin n → Fin n,
      (∀ y ∈ D0, φ y ∈ B) ∧ Set.InjOn φ D0 ∧
      B01 ⊆ D0.image φ ∧
      (∀ y ∈ C0, φ y ∉ Bhigh) ∧
      (C0.card ≤ B01.card → C0.image φ ⊆ B01) ∧
      (B01.card ≤ C0.card → B01 ⊆ C0.image φ) := by
  classical
  let B_lo := B \ Bhigh
  have hB01_sub_Blo : B01 ⊆ B_lo := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hB01_sub hx, Finset.disjoint_left.mp hB01_disj_Bh hx⟩
  have hBlo_card : B_lo.card = B.card - Bhigh.card := by
    have h := Finset.card_sdiff_add_card_eq_card hBh_sub; dsimp only [B_lo]; omega
  by_cases hle : C0.card ≤ B01.card
  · -- Map C0 into B01, then B01 \ img(C0) into D0 \ C0, then rest of D0 into B \ B01
    obtain ⟨S1, hS1_sub, hS1_card⟩ := Finset.exists_subset_card_eq (by omega : C0.card ≤ B01.card)
    have hD0C0 : (D0 \ C0).card = D0.card - C0.card := by
      have h := Finset.card_sdiff_add_card_eq_card hC0_sub; omega
    have hB01S1 : (B01 \ S1).card = B01.card - C0.card := by
      have h := Finset.card_sdiff_add_card_eq_card hS1_sub; omega
    obtain ⟨D1, hD1_sub, hD1_card⟩ := Finset.exists_subset_card_eq (by omega : (B01 \ S1).card ≤ (D0 \ C0).card)
    let D2 := (D0 \ C0) \ D1
    have hD2_card : D2.card = D0.card - B01.card := by
      have h := Finset.card_sdiff_add_card_eq_card hD1_sub; dsimp only [D2]; omega
    have hBrem : (B \ B01).card = B.card - B01.card := by
      have h := Finset.card_sdiff_add_card_eq_card hB01_sub; omega
    obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq (by omega : D2.card ≤ (B \ B01).card)
    let e1 : {y // y ∈ C0} ≃ {x // x ∈ S1} := Fintype.equivOfCardEq (by simp [hS1_card])
    let e2 : {y // y ∈ D1} ≃ {x // x ∈ B01 \ S1} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hD1_card])
    let e3 : {y // y ∈ D2} ≃ {x // x ∈ S2} := Fintype.equivOfCardEq (by simp [hS2_card])
    let φ (y : Fin n) : Fin n :=
      if h1 : y ∈ C0 then (e1 ⟨y, h1⟩).1
      else if h2 : y ∈ D1 then (e2 ⟨y, h2⟩).1
      else if h3 : y ∈ D2 then (e3 ⟨y, h3⟩).1
      else y
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hyD
      by_cases h1 : y ∈ C0
      · dsimp only [φ]; rw [dif_pos h1]; exact hB01_sub (hS1_sub (e1 ⟨y, h1⟩).2)
      · by_cases h2 : y ∈ D1
        · dsimp only [φ]; rw [dif_neg h1, dif_pos h2]; exact hB01_sub (Finset.sdiff_subset (e2 ⟨y, h2⟩).2)
        · have h3 : y ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyD, h1⟩, h2⟩
          dsimp only [φ]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; exact Finset.sdiff_subset (hS2_sub (e3 ⟨y, h3⟩).2)
    · intro y₁ hy₁ y₂ hy₂ heq
      have hD₁ := Finset.mem_coe.mp hy₁; have hD₂ := Finset.mem_coe.mp hy₂
      by_cases a1 : y₁ ∈ C0 <;> by_cases a2 : y₂ ∈ C0
      · dsimp only [φ] at heq; rw [dif_pos a1, dif_pos a2] at heq
        exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
      · dsimp only [φ] at heq; rw [dif_pos a1, dif_neg a2] at heq
        by_cases b2 : y₂ ∈ D1
        · rw [dif_pos b2] at heq
          exact ((Finset.mem_sdiff.mp (e2 ⟨y₂, b2⟩).2).2 (heq ▸ (e1 ⟨y₁, a1⟩).2)).elim
        · have c2 : y₂ ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hD₂, a2⟩, b2⟩
          rw [dif_neg b2, dif_pos c2] at heq
          exact ((Finset.mem_sdiff.mp (hS2_sub (e3 ⟨y₂, c2⟩).2)).2 (heq ▸ hS1_sub (e1 ⟨y₁, a1⟩).2)).elim
      · dsimp only [φ] at heq; rw [dif_neg a1, dif_pos a2] at heq
        by_cases b1 : y₁ ∈ D1
        · rw [dif_pos b1] at heq
          exact ((Finset.mem_sdiff.mp (e2 ⟨y₁, b1⟩).2).2 (heq.symm ▸ (e1 ⟨y₂, a2⟩).2)).elim
        · have c1 : y₁ ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hD₁, a1⟩, b1⟩
          rw [dif_neg b1, dif_pos c1] at heq
          exact ((Finset.mem_sdiff.mp (hS2_sub (e3 ⟨y₁, c1⟩).2)).2 (heq.symm ▸ hS1_sub (e1 ⟨y₂, a2⟩).2)).elim
      · dsimp only [φ] at heq; rw [dif_neg a1, dif_neg a2] at heq
        by_cases b1 : y₁ ∈ D1 <;> by_cases b2 : y₂ ∈ D1
        · rw [dif_pos b1, dif_pos b2] at heq
          exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
        · have c2 : y₂ ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hD₂, a2⟩, b2⟩
          rw [dif_pos b1, dif_neg b2, dif_pos c2] at heq
          exact ((Finset.mem_sdiff.mp (hS2_sub (e3 ⟨y₂, c2⟩).2)).2 (heq ▸ Finset.sdiff_subset (e2 ⟨y₁, b1⟩).2)).elim
        · have c1 : y₁ ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hD₁, a1⟩, b1⟩
          rw [dif_neg b1, dif_pos c1, dif_pos b2] at heq
          exact ((Finset.mem_sdiff.mp (hS2_sub (e3 ⟨y₁, c1⟩).2)).2 (heq.symm ▸ Finset.sdiff_subset (e2 ⟨y₂, b2⟩).2)).elim
        · have c1 : y₁ ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hD₁, a1⟩, b1⟩
          have c2 : y₂ ∈ D2 := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hD₂, a2⟩, b2⟩
          rw [dif_neg b1, dif_pos c1, dif_neg b2, dif_pos c2] at heq
          exact congrArg Subtype.val (e3.injective (Subtype.ext heq))
    · intro x hxB01
      by_cases hxS1 : x ∈ S1
      · let y := e1.symm ⟨x, hxS1⟩
        refine Finset.mem_image.mpr ⟨y.1, hC0_sub y.2, ?_⟩
        dsimp only [φ]; rw [dif_pos y.2]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, hxS1⟩)
      · have hxD : x ∈ B01 \ S1 := Finset.mem_sdiff.mpr ⟨hxB01, hxS1⟩
        let y := e2.symm ⟨x, hxD⟩
        have hy_notC0 : y.1 ∉ C0 := (Finset.mem_sdiff.mp (hD1_sub y.2)).2
        refine Finset.mem_image.mpr ⟨y.1, (Finset.mem_sdiff.mp (hD1_sub y.2)).1, ?_⟩
        dsimp only [φ]; rw [dif_neg hy_notC0, dif_pos y.2]; exact congrArg Subtype.val (e2.apply_symm_apply ⟨x, hxD⟩)
    · intro y hyC
      dsimp only [φ]; rw [dif_pos hyC]
      exact Finset.disjoint_left.mp hB01_disj_Bh (hS1_sub (e1 ⟨y, hyC⟩).2)
    · intro _ x hx; obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [φ]; rw [dif_pos hyC]; exact hS1_sub (e1 ⟨y, hyC⟩).2
    · intro hge
      have heq : S1 = B01 := Finset.eq_of_subset_of_card_le hS1_sub (by omega)
      intro x hxB01
      have hxS1 : x ∈ S1 := heq.symm ▸ hxB01
      let y := e1.symm ⟨x, hxS1⟩
      refine Finset.mem_image.mpr ⟨y.1, y.2, ?_⟩
      dsimp only [φ]; rw [dif_pos y.2]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, hxS1⟩)
  · -- B01.card < C0.card: map C1 ⊆ C0 onto B01, C0 \ C1 into B_lo \ B01, D0 \ C0 into B \ (B01 ∪ S2)
    obtain ⟨C1, hC1_sub, hC1_card⟩ := Finset.exists_subset_card_eq (by omega : B01.card ≤ C0.card)
    let C2 := C0 \ C1
    have hC2_card : C2.card = C0.card - B01.card := by
      have h := Finset.card_sdiff_add_card_eq_card hC1_sub; dsimp only [C2]; omega
    have hBlo_sdiff : (B_lo \ B01).card = B.card - Bhigh.card - B01.card := by
      have h := Finset.card_sdiff_add_card_eq_card hB01_sub_Blo; omega
    obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq (by omega : C2.card ≤ (B_lo \ B01).card)
    have hS2_disj_B01 : Disjoint S2 B01 := Finset.disjoint_of_subset_left hS2_sub Finset.sdiff_disjoint
    have hU12_sub : B01 ∪ S2 ⊆ B := Finset.union_subset hB01_sub (hS2_sub.trans (Finset.sdiff_subset.trans Finset.sdiff_subset))
    have hU12_card : (B01 ∪ S2).card = C0.card := by
      rw [Finset.card_union_of_disjoint hS2_disj_B01.symm]; omega
    have hBrem_card : (B \ (B01 ∪ S2)).card = B.card - C0.card := by
      have h := Finset.card_sdiff_add_card_eq_card hU12_sub; omega
    have hDrem_card : (D0 \ C0).card = D0.card - C0.card := by
      have h := Finset.card_sdiff_add_card_eq_card hC0_sub; omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq (by omega : (D0 \ C0).card ≤ (B \ (B01 ∪ S2)).card)
    let e1 : {y // y ∈ C1} ≃ {x // x ∈ B01} := Fintype.equivOfCardEq (by simp [hC1_card])
    let e2 : {y // y ∈ C2} ≃ {x // x ∈ S2} := Fintype.equivOfCardEq (by simp [hS2_card])
    let e3 : {y // y ∈ D0 \ C0} ≃ {x // x ∈ S3} := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS3_card])
    let φ (y : Fin n) : Fin n :=
      if h1 : y ∈ C1 then (e1 ⟨y, h1⟩).1
      else if h2 : y ∈ C2 then (e2 ⟨y, h2⟩).1
      else if h3 : y ∈ D0 \ C0 then (e3 ⟨y, h3⟩).1
      else y
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hyD
      by_cases h1 : y ∈ C1
      · dsimp only [φ]; rw [dif_pos h1]; exact hB01_sub (e1 ⟨y, h1⟩).2
      · by_cases h2 : y ∈ C2
        · dsimp only [φ]; rw [dif_neg h1, dif_pos h2]
          exact Finset.sdiff_subset (Finset.sdiff_subset (hS2_sub (e2 ⟨y, h2⟩).2))
        · have h3 : y ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hyD, fun hyC => h2 (Finset.mem_sdiff.mpr ⟨hyC, h1⟩)⟩
          dsimp only [φ]; rw [dif_neg h1, dif_neg h2, dif_pos h3]; exact Finset.sdiff_subset (hS3_sub (e3 ⟨y, h3⟩).2)
    · intro y₁ hy₁ y₂ hy₂ heq
      have hD₁ := Finset.mem_coe.mp hy₁; have hD₂ := Finset.mem_coe.mp hy₂
      by_cases a1 : y₁ ∈ C1 <;> by_cases a2 : y₂ ∈ C1
      · dsimp only [φ] at heq; rw [dif_pos a1, dif_pos a2] at heq
        exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
      · dsimp only [φ] at heq; rw [dif_pos a1, dif_neg a2] at heq
        by_cases b2 : y₂ ∈ C2
        · rw [dif_pos b2] at heq
          exact ((Finset.mem_sdiff.mp (hS2_sub (e2 ⟨y₂, b2⟩).2)).2 (heq ▸ (e1 ⟨y₁, a1⟩).2)).elim
        · have c2 : y₂ ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hD₂, fun h => b2 (Finset.mem_sdiff.mpr ⟨h, a2⟩)⟩
          rw [dif_neg b2, dif_pos c2] at heq
          exact ((Finset.mem_sdiff.mp (hS3_sub (e3 ⟨y₂, c2⟩).2)).2 (Finset.mem_union_left _ (heq ▸ (e1 ⟨y₁, a1⟩).2))).elim
      · dsimp only [φ] at heq; rw [dif_neg a1, dif_pos a2] at heq
        by_cases b1 : y₁ ∈ C2
        · rw [dif_pos b1] at heq
          exact ((Finset.mem_sdiff.mp (hS2_sub (e2 ⟨y₁, b1⟩).2)).2 (heq.symm ▸ (e1 ⟨y₂, a2⟩).2)).elim
        · have c1 : y₁ ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hD₁, fun h => b1 (Finset.mem_sdiff.mpr ⟨h, a1⟩)⟩
          rw [dif_neg b1, dif_pos c1] at heq
          exact ((Finset.mem_sdiff.mp (hS3_sub (e3 ⟨y₁, c1⟩).2)).2 (Finset.mem_union_left _ (heq.symm ▸ (e1 ⟨y₂, a2⟩).2))).elim
      · dsimp only [φ] at heq; rw [dif_neg a1, dif_neg a2] at heq
        by_cases b1 : y₁ ∈ C2 <;> by_cases b2 : y₂ ∈ C2
        · rw [dif_pos b1, dif_pos b2] at heq
          exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
        · have c2 : y₂ ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hD₂, fun h => b2 (Finset.mem_sdiff.mpr ⟨h, a2⟩)⟩
          rw [dif_pos b1, dif_neg b2, dif_pos c2] at heq
          exact ((Finset.mem_sdiff.mp (hS3_sub (e3 ⟨y₂, c2⟩).2)).2 (Finset.mem_union_right _ (heq ▸ (e2 ⟨y₁, b1⟩).2))).elim
        · have c1 : y₁ ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hD₁, fun h => b1 (Finset.mem_sdiff.mpr ⟨h, a1⟩)⟩
          rw [dif_neg b1, dif_pos c1, dif_pos b2] at heq
          exact ((Finset.mem_sdiff.mp (hS3_sub (e3 ⟨y₁, c1⟩).2)).2 (Finset.mem_union_right _ (heq.symm ▸ (e2 ⟨y₂, b2⟩).2))).elim
        · have c1 : y₁ ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hD₁, fun h => b1 (Finset.mem_sdiff.mpr ⟨h, a1⟩)⟩
          have c2 : y₂ ∈ D0 \ C0 := Finset.mem_sdiff.mpr ⟨hD₂, fun h => b2 (Finset.mem_sdiff.mpr ⟨h, a2⟩)⟩
          rw [dif_neg b1, dif_pos c1, dif_neg b2, dif_pos c2] at heq
          exact congrArg Subtype.val (e3.injective (Subtype.ext heq))
    · intro x hxB01
      let y := e1.symm ⟨x, hxB01⟩
      refine Finset.mem_image.mpr ⟨y.1, hC0_sub (hC1_sub y.2), ?_⟩
      dsimp only [φ]; rw [dif_pos y.2]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, hxB01⟩)
    · intro y hyC
      by_cases h1 : y ∈ C1
      · dsimp only [φ]; rw [dif_pos h1]; exact Finset.disjoint_left.mp hB01_disj_Bh (e1 ⟨y, h1⟩).2
      · have h2 : y ∈ C2 := Finset.mem_sdiff.mpr ⟨hyC, h1⟩
        dsimp only [φ]; rw [dif_neg h1, dif_pos h2]
        exact (Finset.mem_sdiff.mp (Finset.sdiff_subset (hS2_sub (e2 ⟨y, h2⟩).2))).2
    · intro h; omega
    · intro _ x hxB01
      let y := e1.symm ⟨x, hxB01⟩
      refine Finset.mem_image.mpr ⟨y.1, hC1_sub y.2, ?_⟩
      dsimp only [φ]; rw [dif_pos y.2]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, hxB01⟩)

set_option maxHeartbeats 1200000 in
/-- Branch A (`konig_direct_r0_md`): direct `(b - r)`-coloring of `G` using Mendelsohn-Dulmage + Slack Hall
`k ≤ (b - u + G_k - F_k) + 1` for all `k ∈ Icc (r + 1) K`, given any proper `(n - 1)`-coloring `d` of `F = LU(L, B)`. -/
private lemma konig_direct_r0_md {n : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (K : ℕ) (hK3 : 3 ≤ K) (h2B : n ≤ 2 * B.card) (hKu : 2 * K ≤ (U_of B).card)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ K)
    (d : Finset (Fin n) → Fin (n - 1))
    (hd_prop : ∀ a ∈ LU_of L B, ∀ c ∈ LU_of L B, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c)
    (r : ℕ) (hr1 : 1 ≤ r) (hrK : r ≤ K)
    (hhy : ∀ y ∈ U_of B, r ≤ hitB_of (LU_of L B) B y)
    (hrow_r : ∀ x ∈ B, (U_of B).card + r ≤ B.card + 2 * (T_of (LU_of L B) x).card)
    (hslack : ∀ k ∈ Finset.Icc (r + 1) K,
      k ≤ (B.card - (U_of B).card) + (U_of B |>.filter (fun y => k ≤ hitB_of (LU_of L B) B y)).card -
        (B.filter (fun x => k ≤ (T_of (LU_of L B) x).card)).card + 1) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
  classical
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hub : U.card ≤ B.card := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hG_sub : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ U := fun e he => Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * (T_of F x).card ≤ U.card := by
    intro x hxB
    have hrow := row_crossG_card hB hlin hcov hxB
    have hsum : 2 * (T_of F x).card ≤ (T_of F x).sum (fun a => (a ∩ U).card) := by
      calc 2 * (T_of F x).card = (T_of F x).sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow; omega
  have hcol_G_eq : ∀ y ∈ U, (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card := fun y hy => by
    have h := col_crossG_card hB hsize hlin hcov hy
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at h; exact h
  let Bf (s : ℕ) : Finset (Fin n) := B.filter (fun x => r + 1 + s ≤ (T_of F x).card)
  let Wf (s : ℕ) : Finset (Fin n) := U.filter (fun y => r + 1 + s ≤ hitB_of F B y)
  have hrec : ∀ s ≤ K - r,
      ∃ H : Finset (Fin n × Fin n), ∃ cTop : Fin n × Fin n → Fin (B.card - r),
        H ⊆ G ∧
        (∀ e ∈ G \ H, B.card - r - s ≤ (cTop e).val) ∧
        (∀ e ∈ G \ H, ∀ f ∈ G \ H, e ≠ f → adjacent e f → cTop e ≠ cTop f) ∧
        (∀ j < s, ∀ e ∈ G \ H, e.1 ∈ Bf j → (cTop e).val ≠ B.card - r - 1 - j) ∧
        (∀ x ∈ B, (H.filter (fun e => e.1 = x)).card ≤ B.card - r - s) ∧
        (∀ y ∈ U, (H.filter (fun e => e.2 = y)).card ≤ B.card - r - s) := by
    intro s; induction s with
    | zero =>
      intro _
      refine ⟨G, fun _ => ⟨0, by omega⟩, Subset.rfl, by simp, by simp, fun j hj => by omega, ?_, ?_⟩
      · intro x hxB; have := hrow_G_bound x hxB; have := hrow_r x hxB; omega
      · intro y hyU; have := hcol_G_eq y hyU; have := hhy y hyU; omega
    | succ s ih =>
      intro hsle
      obtain ⟨H, cTop, hH_sub, hcTop_ge, hcTop_prop, hcTop_av, hH_row, hH_col⟩ := ih (by omega)
      have hDelta_pos : 0 < B.card - r - s := by omega
      have hkI : r + 1 + s ∈ Finset.Icc (r + 1) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsl := hslack (r + 1 + s) hkI
      change r + 1 + s ≤ (B.card - U.card) + (Wf s).card - (Bf s).card + 1 at hsl
      have hF_le : (Bf s).card + (r + s) ≤ (B.card - U.card) + (Wf s).card := by omega
      let A := B.filter (fun x => (H.filter (fun e => e.1 = x)).card = B.card - r - s)
      let C := U.filter (fun y => (H.filter (fun e => e.2 = y)).card = B.card - r - s)
      let B' := B \ Bf s
      have hA_sub_B' : A ⊆ B' := fun x hxA => by
        obtain ⟨hxB, hdeg⟩ := Finset.mem_filter.mp hxA
        refine Finset.mem_sdiff.mpr ⟨hxB, fun hxBf => ?_⟩
        have hd := (Finset.mem_filter.mp hxBf).2
        have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hH_sub)
        have h2 := hrow_G_bound x hxB; omega
      have hC_sub_U : C ⊆ U := Finset.filter_subset _ _
      have hC_disj_W : Disjoint C (Wf s) := Finset.disjoint_left.mpr fun y hyC hyW => by
        have hdeg := (Finset.mem_filter.mp hyC).2
        have hge := (Finset.mem_filter.mp hyW).2
        have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.2 = y) hH_sub)
        have h2 := hcol_G_eq y (hC_sub_U hyC); omega
      have hB'_card : B'.card = B.card - (Bf s).card := by
        have h := Finset.card_sdiff_add_card_eq_card (show Bf s ⊆ B from Finset.filter_subset _ _)
        dsimp only [B']; omega
      have hC_card_le : C.card ≤ U.card - (Wf s).card := by
        have hsub : C ⊆ U \ Wf s := fun y hy => Finset.mem_sdiff.mpr ⟨hC_sub_U hy, Finset.disjoint_left.mp hC_disj_W hy⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_sdiff_add_card_eq_card (show Wf s ⊆ U from Finset.filter_subset _ _); omega
      -- Hall for A -> U by König double counting
      have hhall_A : ∀ S ⊆ A, S.card ≤ (S.biUnion fun x => U.filter (fun y => (x, y) ∈ H)).card := by
        intro S hSA
        let NS := S.biUnion fun x => U.filter (fun y => (x, y) ∈ H)
        have h1 : S.card * (B.card - r - s) ≤ (H.filter (fun e => e.1 ∈ S)).card := by
          have hpart : (H.filter (fun e => e.1 ∈ S)).card = S.sum (fun x => (H.filter (fun e => e.1 = x)).card) := by
            rw [← Finset.card_biUnion (fun x₁ _ x₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
            congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]; exact ⟨fun ⟨h1, h2⟩ => ⟨e.1, h2, h1, rfl⟩, fun ⟨x, hx, h1, h2⟩ => ⟨h1, h2 ▸ hx⟩⟩
          rw [hpart]; calc S.card * (B.card - r - s) = S.sum (fun _ => B.card - r - s) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ S.sum (fun x => (H.filter (fun e => e.1 = x)).card) := Finset.sum_le_sum fun x hx => le_of_eq (Finset.mem_filter.mp (hSA hx)).2.symm
        have h2 : (H.filter (fun e => e.1 ∈ S)).card ≤ NS.card * (B.card - r - s) := by
          have hsub : H.filter (fun e => e.1 ∈ S) ⊆ NS.biUnion fun y => H.filter (fun e => e.2 = y) := fun e he => by
            obtain ⟨heH, he1S⟩ := Finset.mem_filter.mp he
            exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_biUnion.mpr ⟨e.1, he1S,
              Finset.mem_filter.mpr ⟨(hG_sub e (hH_sub heH)).2, heH⟩⟩, Finset.mem_filter.mpr ⟨heH, rfl⟩⟩
          calc (H.filter (fun e => e.1 ∈ S)).card ≤ (NS.biUnion fun y => H.filter (fun e => e.2 = y)).card := Finset.card_le_card hsub
            _ ≤ NS.sum (fun y => (H.filter (fun e => e.2 = y)).card) := Finset.card_biUnion_le
            _ ≤ NS.sum (fun _ => B.card - r - s) := Finset.sum_le_sum fun y hy => by
                obtain ⟨_, _, hyF⟩ := Finset.mem_biUnion.mp hy; exact hH_col y (Finset.mem_filter.mp hyF).1
            _ = NS.card * (B.card - r - s) := by rw [Finset.sum_const, smul_eq_mul]
        exact Nat.le_of_mul_le_mul_right (h1.trans h2) hDelta_pos
      obtain ⟨f1_s, hf1_m, hf1_i⟩ := hall_inj A (fun x => U.filter (fun y => (x, y) ∈ H)) hhall_A
      let f1 (x : Fin n) : Fin n := if h : x ∈ A then f1_s ⟨x, h⟩ else x
      -- Hall for C -> B' by Slack Hall (1 vertex suffices!)
      have hhall_C : ∀ S ⊆ C, S.card ≤ (S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H)).card := by
        intro S hSC
        by_cases hS0 : S = ∅
        · simp [hS0]
        obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
        have hyC := hSC hyS
        have htot : (B.filter (fun x => (x, y) ∈ H)).card = (H.filter (fun e => e.2 = y)).card := by
          refine Finset.card_bij (fun x _ => (x, y)) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun e he => by
              obtain ⟨heH, he2⟩ := Finset.mem_filter.mp he
              exact ⟨e.1, Finset.mem_filter.mpr ⟨(hG_sub e (hH_sub heH)).1, by rwa [← he2]⟩, Prod.ext rfl he2.symm⟩)
        have hmissB : (B \ B.filter (fun x => (x, y) ∈ H)).card ≤ r + s := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ H) B)
          have h2 := (Finset.mem_filter.mp hyC).2; omega
        have hmissB' : (B' \ B'.filter (fun x => (x, y) ∈ H)).card ≤ r + s := by
          refine (Finset.card_le_card (fun x hx => ?_)).trans hmissB
          obtain ⟨hxB', hnot⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hxB', fun h => hnot (Finset.mem_filter.mpr ⟨hxB', (Finset.mem_filter.mp h).2⟩)⟩
        have hsp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ H) B')
        have hsub : B'.filter (fun x => (x, y) ∈ H) ⊆ S.biUnion fun z => B'.filter (fun x => (x, z) ∈ H) :=
          Finset.subset_biUnion_of_mem (fun z => B'.filter (fun x => (x, z) ∈ H)) hyS
        have hle := Finset.card_le_card hsub
        have hSC_le := Finset.card_le_card hSC; omega
      obtain ⟨g2_s, hg2_m, hg2_i⟩ := hall_inj C (fun y => B'.filter (fun x => (x, y) ∈ H)) hhall_C
      let g2 (y : Fin n) : Fin n := if h : y ∈ C then g2_s ⟨y, h⟩ else y
      obtain ⟨N, hN_sub, hN_ends, hN_match, hN_covA, hN_covC⟩ := mendelsohn_dulmage B' U A C H hA_sub_B' hC_sub_U
        f1 (fun x hx => by dsimp only [f1]; rw [dif_pos hx]; exact Finset.mem_filter.mp (hf1_m ⟨x, hx⟩))
        (fun x₁ h1 x₂ h2 heq => by
          have a1 := Finset.mem_coe.mp h1; have a2 := Finset.mem_coe.mp h2
          dsimp only [f1] at heq; rw [dif_pos a1, dif_pos a2] at heq; exact congrArg Subtype.val (hf1_i heq))
        g2 (fun y hy => by dsimp only [g2]; rw [dif_pos hy]; exact Finset.mem_filter.mp (hg2_m ⟨y, hy⟩))
        (fun y₁ h1 y₂ h2 heq => by
          have a1 := Finset.mem_coe.mp h1; have a2 := Finset.mem_coe.mp h2
          dsimp only [g2] at heq; rw [dif_pos a1, dif_pos a2] at heq; exact congrArg Subtype.val (hg2_i heq))
      let col_s : Fin (B.card - r) := ⟨B.card - r - 1 - s, by omega⟩
      let cTop' (e : Fin n × Fin n) : Fin (B.card - r) := if e ∈ N then col_s else cTop e
      have hsdiff_eq : G \ (H \ N) = (G \ H) ∪ N := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨heG, hnot⟩; by_cases heH : e ∈ H
          · exact Or.inr (by by_contra hn; exact hnot ⟨heH, hn⟩)
          · exact Or.inl ⟨heG, heH⟩
        · rintro (⟨heG, heH⟩ | heN)
          · exact ⟨heG, fun ⟨h, _⟩ => heH h⟩
          · exact ⟨hH_sub (hN_sub heN), fun ⟨_, hn⟩ => hn heN⟩
      refine ⟨H \ N, cTop', Finset.sdiff_subset.trans hH_sub, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rw [hsdiff_eq] at he; rcases Finset.mem_union.mp he with h1 | h2
        · have hnN : e ∉ N := fun h => (Finset.mem_sdiff.mp h1).2 (hN_sub h)
          dsimp only [cTop']; rw [if_neg hnN]; have := hcTop_ge e h1; omega
        · dsimp only [cTop']; rw [if_pos h2]; dsimp only [col_s]; omega
      · intro e he f hf hne hadj; rw [hsdiff_eq] at he hf
        rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
        · have hn1 : e ∉ N := fun h => (Finset.mem_sdiff.mp he1).2 (hN_sub h)
          have hn2 : f ∉ N := fun h => (Finset.mem_sdiff.mp hf1).2 (hN_sub h)
          dsimp only [cTop']; rw [if_neg hn1, if_neg hn2]; exact hcTop_prop e he1 f hf1 hne hadj
        · have hn1 : e ∉ N := fun h => (Finset.mem_sdiff.mp he1).2 (hN_sub h)
          dsimp only [cTop']; rw [if_neg hn1, if_pos hf2]
          intro h; have := congrArg Fin.val h; dsimp only [col_s] at this; have := hcTop_ge e he1; omega
        · have hn2 : f ∉ N := fun h => (Finset.mem_sdiff.mp hf1).2 (hN_sub h)
          dsimp only [cTop']; rw [if_pos he2, if_neg hn2]
          intro h; have := congrArg Fin.val h; dsimp only [col_s] at this; have := hcTop_ge f hf1; omega
        · exact (hN_match e he2 f hf2 hne hadj).elim
      · intro j hj e he hxBf; rw [hsdiff_eq] at he
        by_cases hjs : j = s
        · subst hjs; rcases Finset.mem_union.mp he with h1 | h2
          · have hnN : e ∉ N := fun h => (Finset.mem_sdiff.mp h1).2 (hN_sub h)
            dsimp only [cTop']; rw [if_neg hnN]; have := hcTop_ge e h1; omega
          · exact ((Finset.mem_sdiff.mp (hN_ends e h2).1).2 hxBf).elim
        · rcases Finset.mem_union.mp he with h1 | h2
          · have hnN : e ∉ N := fun h => (Finset.mem_sdiff.mp h1).2 (hN_sub h)
            dsimp only [cTop']; rw [if_neg hnN]; exact hcTop_av j (by omega) e h1 hxBf
          · dsimp only [cTop']; rw [if_pos h2]; dsimp only [col_s]; omega
      · intro x hxB
        by_cases hxA : x ∈ A
        · obtain ⟨e, heN, he1⟩ := hN_covA x hxA
          have hsub : (H \ N).filter (fun f => f.1 = x) ⊆ (H.filter (fun f => f.1 = x)).erase e := fun f hf => by
            obtain ⟨hfHN, hf1⟩ := Finset.mem_filter.mp hf; obtain ⟨hfH, hfnN⟩ := Finset.mem_sdiff.mp hfHN
            exact Finset.mem_erase.mpr ⟨fun h => hfnN (h ▸ heN), Finset.mem_filter.mpr ⟨hfH, hf1⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hN_sub heN, he1⟩ : e ∈ H.filter (fun f => f.1 = x))
          have h3 := hH_row x hxB; omega
        · have hle := hH_row x hxB
          have hne : (H.filter (fun f => f.1 = x)).card ≠ B.card - r - s := fun h => hxA (Finset.mem_filter.mpr ⟨hxB, h⟩)
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun f => f.1 = x) (Finset.sdiff_subset : H \ N ⊆ H)); omega
      · intro y hyU
        by_cases hyC : y ∈ C
        · obtain ⟨e, heN, he2⟩ := hN_covC y hyC
          have hsub : (H \ N).filter (fun f => f.2 = y) ⊆ (H.filter (fun f => f.2 = y)).erase e := fun f hf => by
            obtain ⟨hfHN, hf2⟩ := Finset.mem_filter.mp hf; obtain ⟨hfH, hfnN⟩ := Finset.mem_sdiff.mp hfHN
            exact Finset.mem_erase.mpr ⟨fun h => hfnN (h ▸ heN), Finset.mem_filter.mpr ⟨hfH, hf2⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hN_sub heN, he2⟩ : e ∈ H.filter (fun f => f.2 = y))
          have h3 := hH_col y hyU; omega
        · have hle := hH_col y hyU
          have hne : (H.filter (fun f => f.2 = y)).card ≠ B.card - r - s := fun h => hyC (Finset.mem_filter.mpr ⟨hyU, h⟩)
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun f => f.2 = y) (Finset.sdiff_subset : H \ N ⊆ H)); omega
  obtain ⟨H_rem, cTop, hH_sub, hcTop_ge, hcTop_prop, hcTop_av, hH_row, hH_col⟩ := hrec (K - r) (le_refl _)
  have hBK_eq : B.card - r - (K - r) = B.card - K := by omega
  obtain ⟨cLo, hcLo_row, hcLo_col⟩ := E19AsympBlock.bipartite_edge_coloring H_rem (B.card - K)
    (fun x => by
      by_cases hxB : x ∈ B
      · have := hH_row x hxB; omega
      · convert Nat.zero_le _
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h1 => hxB (h1 ▸ (hG_sub e (hH_sub he)).1)))
    (fun y => by
      by_cases hyU : y ∈ U
      · have := hH_col y hyU; omega
      · convert Nat.zero_le _
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h2 => hyU (h2 ▸ (hG_sub e (hH_sub he)).2)))
  let cG0 (e : Fin n × Fin n) : Fin (B.card - r) :=
    if h : e ∈ H_rem then ⟨(cLo ⟨e, h⟩).val, by have := (cLo ⟨e, h⟩).isLt; omega⟩ else cTop e
  have hcG0_prop : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → adjacent e f → cG0 e ≠ cG0 f := by
    intro e he f hf hne hadj
    by_cases h1 : e ∈ H_rem <;> by_cases h2 : f ∈ H_rem
    · dsimp only [cG0]; rw [dif_pos h1, dif_pos h2]
      intro heq
      rcases hadj with hrow | hcol
      · exact hcLo_row ⟨e, h1⟩ ⟨f, h2⟩ (fun h => hne (congrArg Subtype.val h)) hrow (Fin.ext (Fin.mk.inj heq))
      · exact hcLo_col ⟨e, h1⟩ ⟨f, h2⟩ (fun h => hne (congrArg Subtype.val h)) hcol (Fin.ext (Fin.mk.inj heq))
    · dsimp only [cG0]; rw [dif_pos h1, dif_neg h2]
      intro heq; have hv : (cLo ⟨e, h1⟩).val = (cTop f).val := congrArg Fin.val heq
      have := (cLo ⟨e, h1⟩).isLt; have := hcTop_ge f (Finset.mem_sdiff.mpr ⟨hf, h2⟩); omega
    · dsimp only [cG0]; rw [dif_neg h1, dif_pos h2]
      intro heq; have hv : (cTop e).val = (cLo ⟨f, h2⟩).val := congrArg Fin.val heq
      have := (cLo ⟨f, h2⟩).isLt; have := hcTop_ge e (Finset.mem_sdiff.mpr ⟨he, h1⟩); omega
    · dsimp only [cG0]; rw [dif_neg h1, dif_neg h2]
      exact hcTop_prop e (Finset.mem_sdiff.mpr ⟨he, h1⟩) f (Finset.mem_sdiff.mpr ⟨hf, h2⟩) hne hadj
  have hcG0_lt : ∀ e ∈ G, (cG0 e).val < B.card - max r (T_of F e.1).card := by
    intro e he
    have hxB := (hG_sub e he).1
    by_cases heH : e ∈ H_rem
    · dsimp only [cG0]; rw [dif_pos heH]; change (cLo ⟨e, heH⟩).val < _; have := (cLo ⟨e, heH⟩).isLt; have := hdb e.1 hxB; omega
    · have hlt := (cG0 e).isLt
      by_cases hgt : r < (T_of F e.1).card
      · by_contra hge
        let j := B.card - r - 1 - (cG0 e).val
        have hj_lt : j < K - r := by have := hdb e.1 hxB; omega
        have hxBf : e.1 ∈ Bf j := Finset.mem_filter.mpr ⟨hxB, by omega⟩
        have hav := hcTop_av j hj_lt e (Finset.mem_sdiff.mpr ⟨he, heH⟩) hxBf
        have hval_eq : (cG0 e).val = (cTop e).val := by dsimp only [cG0]; rw [dif_neg heH]
        dsimp only [j] at hav; omega
      · omega
  let r₁ (e : Fin n × Fin n) : ℕ := (B.card - r) - (cG0 e).val
  let r₂ (e : Fin n × Fin n) : ℕ := (cG0 e).val
  let R (v : Fin n) : Finset (Finset (Fin n)) := (F \ ∅).filter (fun a => v ∈ a)
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) := Finset.univ \ ((R e.1).image d ∪ (R e.2).image d)
  have hout_lt : ∀ e ∈ G, (G.filter (directs₂ r₁ r₂ e)).card < (lists e).card := by
    intro e he
    have hxB := (hG_sub e he).1; have hyU := (hG_sub e he).2
    have hsplit : (G.filter (directs₂ r₁ r₂ e)).card ≤
        (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card + (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card := by
      have hsub : G.filter (directs₂ r₁ r₂ e) ⊆
          G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ∪ G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) := fun f hf => by
        obtain ⟨hfG, hd⟩ := Finset.mem_filter.mp hf
        rcases hd with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ B.card - max r (T_of F e.1).card - 1 - (cG0 e).val := by
      let S := (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).image (fun f => (cG0 f).val)
      have hcard : S.card = (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card :=
        Finset.card_image_of_injOn fun f₁ h1 f₂ h2 heq => by
          have a1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1); have a2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
          by_contra hne; exact hcG0_prop f₁ a1.1 f₂ a2.1 hne (Or.inl (a1.2.1.trans a2.2.1.symm)) (Fin.ext heq)
      rw [← hcard]
      have hI : S ⊆ Finset.Ico ((cG0 e).val + 1) (B.card - max r (T_of F e.1).card) := fun k hk => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
        have hlt_f := hcG0_lt f hfG; rw [hf1] at hlt_f
        have := (cG0 f).isLt; have := (cG0 e).isLt; dsimp only [r₁] at hlt
        exact Finset.mem_Ico.mpr ⟨by omega, hlt_f⟩
      exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; have := hcG0_lt e he; omega)
    have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ (cG0 e).val := by
      let S := (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).image (fun f => (cG0 f).val)
      have hcard : S.card = (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card :=
        Finset.card_image_of_injOn fun f₁ h1 f₂ h2 heq => by
          have a1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1); have a2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
          by_contra hne; exact hcG0_prop f₁ a1.1 f₂ a2.1 hne (Or.inr (a1.2.1.trans a2.2.1.symm)) (Fin.ext heq)
      rw [← hcard]
      have hI : S ⊆ Finset.range (cG0 e).val := fun k hk => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
      exact (Finset.card_le_card hI).trans (by rw [Finset.card_range])
    have hL : (n - 1) - (R e.1).card - (R e.2).card ≤ (lists e).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 := Finset.card_union_le ((R e.1).image d) ((R e.2).image d)
      have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
      have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
      dsimp only [lists]; omega
    have hRx : (R e.1).card = (T_of F e.1).card := by dsimp only [R, T_of]; simp
    have hRy : (R e.2).card ≤ U.card - 1 := by
      have : (R e.2).card = (T_of F e.2).card := by dsimp only [R, T_of]; simp
      rw [this]; exact deg_LU_u_le hlin hcov hyU
    have hlt_e := hcG0_lt e he; have hdbx := hdb e.1 hxB; omega
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨cG, hcG_mem, hcG_prop⟩ := color_from_two_ranks G r₁ r₂ z0
    (fun e he f hf hne h1 heq => by
      dsimp only [r₁] at heq; have := (cG0 e).isLt; have := (cG0 f).isLt
      exact hcG0_prop e he f hf hne (Or.inl h1) (Fin.ext (by omega)))
    (fun e he f hf hne h2 heq => hcG0_prop e he f hf hne (Or.inr h2) (Fin.ext heq))
    lists hout_lt
  exact extend_from_coloring (by omega) L B hB hsize hlin ∅ (Finset.empty_subset _) (by simp)
    (by simp) d (fun a ha c hc hne hmeet => hd_prop a (Finset.mem_sdiff.mp ha).1 c (Finset.mem_sdiff.mp hc).1 hne hmeet)
    cG (fun e he => (Finset.mem_sdiff.mp (hcG_mem e he)).2) hcG_prop

/-- Color `F0 = {a ∈ LU(L, B) : Disjoint a C0}` with `q0` colors via `E19H3PeelV5.color_LU_qCL_best` on `V0 = univ \ C0`. -/
private lemma color_F0_qCL_best {n K q0 : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hK2 : 2 ≤ K) (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ K)
    (hU0_2K : 2 * K ≤ (U_of B \ C0_of (LU_of L B) B).card)
    (hq_best : E19H3PeelV5.qCL_best (U_of B \ C0_of (LU_of L B) B).card (K - 1) ≤ q0)
    (hq0_pos : 0 < q0) :
    ∃ d0 : Finset (Fin n) → Fin q0,
      ∀ a ∈ (LU_of L B).filter (fun a => Disjoint a (C0_of (LU_of L B) B)),
      ∀ c ∈ (LU_of L B).filter (fun a => Disjoint a (C0_of (LU_of L B) B)),
      a ≠ c → (a ∩ c).Nonempty → d0 a ≠ d0 c := by
  classical
  set U := U_of B
  set F := LU_of L B
  set C0 := C0_of F B
  set U0 := U \ C0
  set F0 := F.filter (fun a => Disjoint a C0)
  have hC0_sub_U : C0 ⊆ U := Finset.filter_subset _ _
  let V0 : Finset (Fin n) := Finset.univ \ C0
  let n0 := V0.card
  let eV : {v : Fin n // v ∈ V0} ≃ Fin n0 := Fintype.equivFinOfCardEq (by simp [n0])
  let proj (a : Finset (Fin n)) : Finset (Fin n0) := Finset.univ.filter (fun i => (eV.symm i).1 ∈ a)
  have hproj_mem : ∀ a i, i ∈ proj a ↔ (eV.symm i).1 ∈ a := fun a i => by simp [proj]
  have hproj_inter : ∀ a c, proj (a ∩ c) = proj a ∩ proj c := fun a c => by ext i; simp [hproj_mem]
  have hproj_card : ∀ a : Finset (Fin n), Disjoint a C0 → (proj a).card = a.card := by
    intro a ha
    refine Finset.card_bij (fun i _ => (eV.symm i).1) (fun i hi => (hproj_mem a i).mp hi)
      (fun _ _ _ _ heq => eV.symm.injective (Subtype.ext heq)) (fun x hx => ?_)
    have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp ha hx⟩
    exact ⟨eV ⟨x, hxV⟩, (hproj_mem a _).mpr (by simpa using hx), by simp⟩
  have hproj_inj : ∀ a c : Finset (Fin n), Disjoint a C0 → Disjoint c C0 → proj a = proj c → a = c := by
    intro a c ha hc heq; ext x; constructor
    · intro hxa; have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp ha hxa⟩
      have h1 : eV ⟨x, hxV⟩ ∈ proj a := (hproj_mem a _).mpr (by simpa using hxa)
      rw [heq] at h1; simpa using (hproj_mem c _).mp h1
    · intro hxc; have hxV : x ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hc hxc⟩
      have h1 : eV ⟨x, hxV⟩ ∈ proj c := (hproj_mem c _).mpr (by simpa using hxc)
      rw [← heq] at h1; simpa using (hproj_mem a _).mp h1
  have hB_disjC0 : Disjoint B C0 := Finset.disjoint_left.mpr fun x hxB hxC => (mem_U_iff.mp (hC0_sub_U hxC)) hxB
  let L0 := (L.filter (fun a => Disjoint a C0)).image proj
  let B' := proj B
  have hB'L0 : B' ∈ L0 := Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hB_disjC0⟩, rfl⟩
  have hU'_eq : Finset.univ \ B' = proj U0 := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hproj_mem, B', U0, U, mem_U_iff]
    have hiC : (eV.symm i).1 ∉ C0 := (Finset.mem_sdiff.mp (eV.symm i).2).2; tauto
  have hU'_card : (Finset.univ \ B').card = U0.card := by rw [hU'_eq, hproj_card U0 Finset.sdiff_disjoint]
  have hlin0 : ∀ a' ∈ L0, ∀ c' ∈ L0, a' ≠ c' → (a' ∩ c').card ≤ 1 := by
    intro a' ha' c' hc' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha; obtain ⟨hcL, hcC⟩ := Finset.mem_filter.mp hc
    have hac : a ≠ c := fun h => hne (congrArg proj h)
    rw [← hproj_inter, hproj_card (a ∩ c) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC)]
    exact hlin a haL c hcL hac
  have hLU0_eq : ∀ a ∈ F0, proj a ∈ (L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card) := by
    intro a ha; obtain ⟨haF, haC⟩ := Finset.mem_filter.mp ha
    have haL := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).2
    have haB := (Finset.mem_erase.mp (Finset.mem_filter.mp haF).1).1
    have hne' : proj a ≠ B' := fun h => haB (hproj_inj a B haC hB_disjC0 h)
    have haU_eq : a ∩ U0 = a ∩ U := by
      ext w; simp only [Finset.mem_inter, U0, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp haC h1⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨hne', Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haL, haC⟩, rfl⟩⟩, ?_⟩
    rw [hU'_eq, ← hproj_inter, hproj_card (a ∩ U0) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC), haU_eq]
    exact (Finset.mem_filter.mp haF).2
  have hdb0 : ∀ i ∈ B', (((L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter
      (fun e => i ∈ e)).card ≤ (K - 1) + 1 := by
    intro i hiB'
    have hxB : (eV.symm i).1 ∈ B := (hproj_mem B i).mp hiB'
    have hsub : ((L0.erase B').filter (fun e => 2 ≤ (e ∩ (Finset.univ \ B')).card)).filter (fun e => i ∈ e) ⊆
        (T_of F (eV.symm i).1).image proj := by
      intro a' ha'
      obtain ⟨ha'LU, hia'⟩ := Finset.mem_filter.mp ha'; obtain ⟨ha'er, ha'2⟩ := Finset.mem_filter.mp ha'LU
      obtain ⟨hne', ha'L0⟩ := Finset.mem_erase.mp ha'er; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'L0
      obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
      have haB : a ≠ B := fun h => hne' (congrArg proj h)
      have h2U : 2 ≤ (a ∩ U).card := by
        rw [hU'_eq, ← hproj_inter, hproj_card (a ∩ U0) (Finset.disjoint_of_subset_left Finset.inter_subset_left haC)] at ha'2
        exact ha'2.trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨haB, haL⟩, h2U⟩, (hproj_mem a i).mp hia'⟩, rfl⟩
    have := hdb (eV.symm i).1 hxB
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by omega))
  obtain ⟨c0_col, hc0_col⟩ := E19H3PeelV5.color_LU_qCL_best (db := K - 1) (q := q0) L0 B' hB'L0 hlin0 hdb0
    (by rw [hU'_card]; omega) (by rw [hU'_card]; exact hq_best)
  let zq : Fin q0 := ⟨0, hq0_pos⟩
  refine ⟨fun a => if h : a ∈ F0 then c0_col ⟨proj a, hLU0_eq a h⟩ else zq, ?_⟩
  intro a ha c hc hne hmeet heq
  simp only [dif_pos ha, dif_pos hc] at heq
  have haC := (Finset.mem_filter.mp ha).2; have hcC := (Finset.mem_filter.mp hc).2
  have hne' : proj a ≠ proj c := fun h => hne (hproj_inj a c haC hcC h)
  have hmeet' : (proj a ∩ proj c).Nonempty := by
    obtain ⟨w, hw⟩ := hmeet
    have hwa := (Finset.mem_inter.mp hw).1; have hwc := (Finset.mem_inter.mp hw).2
    have hwV : w ∈ V0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_left.mp haC hwa⟩
    exact ⟨eV ⟨w, hwV⟩, Finset.mem_inter.mpr ⟨(hproj_mem a _).mpr (by simpa using hwa), (hproj_mem c _).mpr (by simpa using hwc)⟩⟩
  exact hc0_col ⟨proj a, hLU0_eq a ha⟩ ⟨proj c, hLU0_eq c hc⟩ (fun h => hne' (congrArg Subtype.val h)) hmeet' heq

private lemma qCL_best_bound_of_corner {z K q0 : ℕ}
    (hK6 : 6 ≤ K) (h2Kz : 2 * K ≤ z) (hz3K : z + 6 ≤ 3 * K)
    (hbound : 3 * z + 3 * K ≤ 2 * q0 + (if z = 2 * K then 9 else 8)) :
    E19H3PeelV5.qCL_best z (K - 1) ≤ q0 := by
  dsimp only [E19H3PeelV5.qCL_best]
  refine min_le_of_right_le ?_
  have hd_eq : min (K - 1) ((z - 2) / 2) = K - 1 := Nat.min_eq_left (by omega)
  rw [hd_eq]
  have hb9 : 3 * z + 3 * K ≤ 2 * q0 + 9 := by split_ifs at hbound <;> omega
  have h1 : 3 * ((z - 3) / 2) + min (K - 1) ((z - 3) / 3) + 1 ≤ q0 := by omega
  have h2 : (7 * z - 13 + 3 * (K - 1)) / 4 + 1 ≤ q0 := by omega
  have h3 : (3 * z - 6 + 2 * (K - 1) + min (K - 1) ((z - 3) / 2)) / 2 + 1 ≤ q0 := by
    by_cases heq : z = 2 * K
    · rw [if_pos heq] at hbound
      have hmin3 : min (K - 1) ((z - 3) / 2) = K - 2 := by omega
      rw [hmin3]; omega
    · rw [if_neg heq] at hbound
      have hmin3 : min (K - 1) ((z - 3) / 2) ≤ K - 1 := Nat.min_le_left _ _
      omega
  have h4 : (5 * z - 8 + 3 * (K - 1)) / 3 + 1 ≤ q0 := by omega
  exact max_le h1 (max_le h2 (max_le h3 h4))

set_option maxHeartbeats 1600000 in
/-- Unbounded-`M` general-`Db` inductive top-color König `(b - 2)`-coloring of `G''`:
handles `m = 0, 1, 2` AND all `m ≥ 3` uniformly with `M = max m (K - 2)`,
avoiding `Bf r ∪ X r` at color `b - 3 - r` for all `r < M`, and matching `Z r` into `X_C` for all `r < m - 2`. -/
private lemma konig_kinf_db {n : ℕ}
    (B U D0 X_C : Finset (Fin n)) (Bf W X Y : ℕ → Finset (Fin n)) (G'' : Finset (Fin n × Fin n)) (m M : ℕ)
    (hn0 : 0 < n) (hM1 : 1 ≤ M) (hmM : m ≤ M) (hM_b : M + 2 ≤ B.card) (hub : U.card ≤ B.card)
    (hG''_sub : ∀ e ∈ G'', e.1 ∈ B ∧ e.2 ∈ U)
    (hD0_sub : D0 ⊆ U) (hXC_sub : X_C ⊆ B)
    (hBf_sub : ∀ r < M, Bf r ⊆ B)
    (hBf_disj_XC : ∀ r < M, Disjoint (Bf r) X_C)
    (hW_sub : ∀ r < M, W r ⊆ U \ D0)
    (hW_anti : ∀ r, r + 1 < M → W (r + 1) ⊆ W r)
    (hX_sub : ∀ r < m, X r ⊆ X_C)
    (hX_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂))
    (hX_emp : ∀ r ≥ m, X r = ∅)
    (hY_sub : ∀ r < m, Y r ⊆ D0)
    (hY_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (Y r₁) (Y r₂))
    (hXY_card : ∀ r < m, (Y r).card = (X r).card)
    (hXC_card_eq : (Finset.range m).sum (fun r => (X r).card) = X_C.card)
    (hXf_eq_cap : ∀ r < m - 1, (Bf r).card + (X r).card = (B.card - U.card) + (W r).card)
    (hXf_le_cap : ∀ r < M, (Bf r).card + (X r).card ≤ (B.card - U.card) + (W r).card)
    (hNpre_ok : ∀ s < m - 2,
      2 * s + 4 ≤ X_C.card - (X s).card ∧
      2 * s + 4 ≤ D0.card - X_C.card + (Finset.range (s + 2)).sum (fun r => (X r).card))
    (hHall_ge : ∀ s < M, m - 2 ≤ s →
      (Bf s).card + (X s).card + (s + 2) ≤ (B.card - U.card) + (W s).card ∨ 2 * s + 4 ≤ D0.card)
    (hrow_le : ∀ x ∈ B, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 2)
    (hcol_le : ∀ y ∈ U, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 2)
    (hrow_XC : ∀ x ∈ X_C, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 6)
    (hrow_Bf : ∀ r < M, ∀ x ∈ Bf r, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 6 - 2 * r)
    (hcol_W : ∀ r < M, ∀ y ∈ W r, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 3 - r)
    (hcol_D0_init : ∀ y ∈ D0, B.card - 2 ≤ (G''.filter (fun e => e.2 = y)).card)
    (hcol_U_miss0 : 2 ≤ m → ∀ y ∈ U \ W 0, B.card - 2 ≤ (G''.filter (fun e => e.2 = y)).card)
    (hcol_W_diff : ∀ r, r + 1 < m - 1 → ∀ y ∈ W r \ W (r + 1), B.card - 3 - r ≤ (G''.filter (fun e => e.2 = y)).card)
    (hrow_D0_miss : ∀ x ∈ B, D0.card - 2 ≤ (D0.filter (fun y => (x, y) ∈ G'')).card) :
    ∃ c'' : Fin n × Fin n → Fin (B.card - 2),
      (∀ e ∈ G'', ∀ f ∈ G'', e ≠ f → adjacent e f → c'' e ≠ c'' f) ∧
      (∀ r < M, ∀ e ∈ G'', e.1 ∈ Bf r ∪ X r → (c'' e).val ≠ B.card - 3 - r) ∧
      (∀ r < m - 2, ∀ y ∈ (Finset.Ico (r + 2) m).biUnion Y,
        ∃ e ∈ G'', e.1 ∈ X_C ∧ e.2 = y ∧ (c'' e).val = B.card - 3 - r) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let Z (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion Y
  have hW_mono : ∀ a b, a ≤ b → b < M → W b ⊆ W a := by
    intro a b hab hbM; induction b with
    | zero => have ha0 : a = 0 := (by omega); subst ha0; exact Subset.rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact Subset.rfl
      · exact (hW_anti b hbM).trans (ih (by omega) (by omega))
  have hZ_sub_D0 : ∀ r, Z r ⊆ D0 := fun r y hy => by
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    exact hY_sub j (Finset.mem_Ico.mp hj).2 hyj
  have hZ_card : ∀ r < m - 2, (Z r).card = X_C.card - (Finset.range (r + 2)).sum (fun j => (X j).card) := by
    intro r hr
    have hbi : (Z r).card = (Finset.Ico (r + 2) m).sum (fun j => (X j).card) := by
      rw [Finset.card_biUnion (fun a ha b hb hne => hY_disj a (Finset.mem_Ico.mp ha).2 b (Finset.mem_Ico.mp hb).2 hne)]
      exact Finset.sum_congr rfl fun j hj => hXY_card j (Finset.mem_Ico.mp hj).2
    have hsplit : (Finset.range (r + 2)).sum (fun j => (X j).card) + (Finset.Ico (r + 2) m).sum (fun j => (X j).card) =
        (Finset.range m).sum (fun j => (X j).card) := by
      have hdisj : Disjoint (Finset.range (r + 2)) (Finset.Ico (r + 2) m) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      have hunion : Finset.range (r + 2) ∪ Finset.Ico (r + 2) m = Finset.range m := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_union hdisj, hunion]
    omega
  have hrec : ∀ s ≤ M,
      ∃ H : Finset (Fin n × Fin n), ∃ cTop : Fin n × Fin n → Fin (B.card - 2),
        H ⊆ G'' ∧
        (∀ e ∈ G'' \ H, B.card - 2 - s ≤ (cTop e).val) ∧
        (∀ e ∈ G'' \ H, ∀ f ∈ G'' \ H, e ≠ f → adjacent e f → cTop e ≠ cTop f) ∧
        (∀ r < s, ∀ e ∈ G'' \ H, e.1 ∈ Bf r ∪ X r → (cTop e).val ≠ B.card - 3 - r) ∧
        (∀ r < s, r < m - 2 → ∀ y ∈ Z r, ∃ e ∈ G'' \ H, e.1 ∈ X_C ∧ e.2 = y ∧ (cTop e).val = B.card - 3 - r) ∧
        (s < m - 1 → ∀ e ∈ G'' \ H, ∀ r < M, s ≤ r → e.2 ∉ W r) ∧
        (∀ x ∈ B, (H.filter (fun e => e.1 = x)).card ≤ B.card - 2 - s) ∧
        (∀ y ∈ U, (H.filter (fun e => e.2 = y)).card ≤ B.card - 2 - s) ∧
        (s < m → ∀ x ∈ X_C, (H.filter (fun e => e.1 = x)).card ≤ B.card - 5 - s - (if ∀ r < s, x ∉ X r then 1 else 0)) ∧
        (s < m - 1 → ∀ y ∈ U \ W s, B.card - 2 - s ≤ (H.filter (fun e => e.2 = y)).card) ∧
        (∀ y ∈ D0, B.card - 2 - s ≤ (H.filter (fun e => e.2 = y)).card) ∧
        (∀ x ∈ B, D0.card - (s + 2) ≤ (D0.filter (fun y => (x, y) ∈ H)).card) := by
    intro s; induction s with
    | zero =>
      intro _
      refine ⟨G'', fun _ => ⟨0, by omega⟩, Subset.rfl, by simp, by simp,
        fun r hr => by omega, fun r hr => by omega, fun _ e he => by simp at he,
        by simpa using hrow_le, by simpa using hcol_le, ?_, ?_, by simpa using hcol_D0_init, by simpa using hrow_D0_miss⟩
      · intro _ x hx; rw [if_pos (fun r hr => by omega)]; have := hrow_XC x hx; omega
      · intro h0 y hy; have h2m : 2 ≤ m := by omega
        simpa using hcol_U_miss0 h2m y hy
    | succ s ih =>
      intro hsM
      obtain ⟨H, cTop, hH_sub, hcTop_ge, hcTop_prop, hcTop_avoid, hcTop_Z, hcTop_notW,
        hH_row, hH_col, hH_Xdeg, hH_colC, hH_D0col, hH_D0⟩ := ih (by omega)
      have hsM_lt : s < M := by omega
      have hDelta_pos : 0 < B.card - 2 - s := by omega
      have hH_colW : ∀ y ∈ W s, (H.filter (fun e => e.2 = y)).card ≤ B.card - 3 - s := fun y hy =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hH_sub)).trans (hcol_W s hsM_lt y hy)
      have hD0_sub_UW : D0 ⊆ U \ W s := fun y hy =>
        Finset.mem_sdiff.mpr ⟨hD0_sub hy, fun hyW => (Finset.mem_sdiff.mp (hW_sub s hsM_lt hyW)).2 hy⟩
      have hcol_B_miss_deg : ∀ y ∈ U, B.card - 2 - s ≤ (H.filter (fun e => e.2 = y)).card →
          ∀ S : Finset (Fin n), S ⊆ B → S.card - (s + 2) ≤ (S.filter (fun x => (x, y) ∈ H)).card := by
        intro y _ hydeg S hSB
        have htot : (B.filter (fun x => (x, y) ∈ H)).card = (H.filter (fun e => e.2 = y)).card := by
          refine Finset.card_bij (fun x _ => (x, y)) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun e he => by
              obtain ⟨heH, he2⟩ := Finset.mem_filter.mp he
              exact ⟨e.1, Finset.mem_filter.mpr ⟨(hG''_sub e (hH_sub heH)).1, by rwa [← he2]⟩, Prod.ext rfl he2.symm⟩)
        have hmissB : (B \ B.filter (fun x => (x, y) ∈ H)).card ≤ s + 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ H) B); omega
        have hmissS : (S \ S.filter (fun x => (x, y) ∈ H)).card ≤ s + 2 := by
          refine (Finset.card_le_card (fun x hx => ?_)).trans hmissB
          obtain ⟨hxS, hnot⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_sdiff.mpr ⟨hSB hxS, fun h => hnot (Finset.mem_filter.mpr ⟨hxS, (Finset.mem_filter.mp h).2⟩)⟩
        have hsp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ H) S); omega
      have hrow_D0_sub_miss : ∀ x ∈ B, ∀ S : Finset (Fin n), S ⊆ D0 →
          S.card - (s + 2) ≤ (S.filter (fun y => (x, y) ∈ H)).card := by
        intro x hxB S hSD
        have hmissD : (D0 \ D0.filter (fun y => (x, y) ∈ H)).card ≤ s + 2 := by
          have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ H) D0)
          have h2 := hH_D0 x hxB; omega
        have hmissS : (S \ S.filter (fun y => (x, y) ∈ H)).card ≤ s + 2 := by
          refine (Finset.card_le_card (fun y hy => ?_)).trans hmissD
          obtain ⟨hyS, hnot⟩ := Finset.mem_sdiff.mp hy
          exact Finset.mem_sdiff.mpr ⟨hSD hyS, fun h => hnot (Finset.mem_filter.mpr ⟨hyS, (Finset.mem_filter.mp h).2⟩)⟩
        have hsp := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ H) S); omega
      have hXf_sub_B : Bf s ∪ X s ⊆ B := Finset.union_subset (hBf_sub s hsM_lt)
        (by by_cases hsm : s < m; exact (hX_sub s hsm).trans hXC_sub; rw [hX_emp s (by omega)]; exact Finset.empty_subset _)
      have hBf_disj_Xs : Disjoint (Bf s) (X s) := by
        by_cases hsm : s < m
        · exact Finset.disjoint_of_subset_right (hX_sub s hsm) (hBf_disj_XC s hsM_lt)
        · rw [hX_emp s (by omega)]; exact Finset.disjoint_empty_right _
      have hXf_card : (Bf s ∪ X s).card = (Bf s).card + (X s).card := Finset.card_union_of_disjoint hBf_disj_Xs
      let A := B.filter (fun x => (H.filter (fun e => e.1 = x)).card = B.card - 2 - s)
      have hA_disj_Xf : Disjoint A (Bf s ∪ X s) := Finset.disjoint_left.mpr fun x hxA hxU => by
        have hdeg := (Finset.mem_filter.mp hxA).2
        rcases Finset.mem_union.mp hxU with hxB | hxX
        · have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hH_sub)
          have h2 := hrow_Bf s hsM_lt x hxB; omega
        · have hsm : s < m := by by_contra hge; rw [hX_emp s (by omega)] at hxX; simp at hxX
          have h1 := hH_Xdeg hsm x (hX_sub s hsm hxX); split_ifs at h1 <;> omega
      -- Step 1: Build matching N_s ⊆ H covering A and max-deg columns (all of U \ W s when s < m - 1,
      -- and C_s := {y ∈ U : deg_H y = b - 2 - s} when m - 1 ≤ s), avoiding Bf s ∪ X s!
      have hNs_ex : ∃ N_s ⊆ H,
          (∀ e ∈ N_s, e.1 ∈ B \ (Bf s ∪ X s) ∧ e.2 ∈ U) ∧
          (∀ e ∈ N_s, ∀ f ∈ N_s, e ≠ f → ¬ adjacent e f) ∧
          (∀ x ∈ A, ∃ e ∈ N_s, e.1 = x) ∧
          (∀ y ∈ U, (H.filter (fun e => e.2 = y)).card = B.card - 2 - s → ∃ e ∈ N_s, e.2 = y) ∧
          (s < m - 1 → ∀ x ∈ B \ (Bf s ∪ X s), ∃ e ∈ N_s, e.1 = x) ∧
          (s < m - 1 → ∀ y ∈ U \ W s, ∃ e ∈ N_s, e.2 = y) ∧
          (s < m - 1 → ∀ e ∈ N_s, e.2 ∉ W s) ∧
          (s < m - 2 → ∀ y ∈ Z s, ∃ e ∈ N_s, e.1 ∈ X_C ∧ e.2 = y) := by
        by_cases hsm1 : s < m - 1
        · -- Exact-capacity stage: |B \ (Bf s ∪ X s)| = |U \ W s|!
          have hsm : s < m := by omega
          have hH_colC_s := hH_colC hsm1
          -- Substep 1a: Optional N_pre matching Z s into T := X_C \ X s when s < m - 2!
          have hNpre_ex : ∃ (Ps : Finset (Fin n)) (Qs : Finset (Fin n)) (N_pre : Finset (Fin n × Fin n)),
              Ps ⊆ X_C \ X s ∧ Qs = (if s < m - 2 then Z s else ∅) ∧
              Ps.card = Qs.card ∧ N_pre ⊆ H ∧
              (∀ e ∈ N_pre, e.1 ∈ Ps ∧ e.2 ∈ Qs) ∧
              (∀ e ∈ N_pre, ∀ f ∈ N_pre, e ≠ f → ¬ adjacent e f) ∧
              (∀ x ∈ Ps, ∃ e ∈ N_pre, e.1 = x) ∧
              (∀ y ∈ Qs, ∃ e ∈ N_pre, e.2 = y) := by
            by_cases hs2 : s < m - 2
            · let T := X_C \ X s
              have hT_sub_B : T ⊆ B := Finset.sdiff_subset.trans hXC_sub
              have hT_card : T.card = X_C.card - (X s).card := by
                have h := Finset.card_sdiff_add_card_eq_card (hX_sub s hsm); dsimp only [T]; omega
              have hNp := hNpre_ok s hs2
              have hZ_c := hZ_card s hs2
              have hXs_le_sum : (X s).card ≤ (Finset.range (s + 2)).sum (fun j => (X j).card) :=
                Finset.single_le_sum (f := fun j => (X j).card) (fun _ _ => Nat.zero_le _)
                  (show s ∈ Finset.range (s + 2) from Finset.mem_range.mpr (by omega))
              have hZ_le_T : (Z s).card ≤ T.card := by omega
              have hhall_pre : ∀ S ⊆ Z s, S.card ≤ (S.biUnion fun y => T.filter (fun x => (x, y) ∈ H)).card := by
                intro S hSZ
                by_cases hS0 : S = ∅
                · simp [hS0]
                by_cases hsmall : S.card ≤ T.card - (s + 2)
                · obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
                  have hsub : T.filter (fun x => (x, y) ∈ H) ⊆ S.biUnion fun z => T.filter (fun x => (x, z) ∈ H) :=
                    Finset.subset_biUnion_of_mem (fun z => T.filter (fun x => (x, z) ∈ H)) hyS
                  have hdeg := hcol_B_miss_deg y (hD0_sub (hZ_sub_D0 s (hSZ hyS)))
                    (hH_D0col y (hZ_sub_D0 s (hSZ hyS))) T hT_sub_B
                  exact hsmall.trans (hdeg.trans (Finset.card_le_card hsub))
                · have hS_le : S.card ≤ T.card := (Finset.card_le_card hSZ).trans hZ_le_T
                  have hS_ge : s + 3 ≤ S.card := by omega
                  have hall : T ⊆ S.biUnion fun y => T.filter (fun x => (x, y) ∈ H) := fun x hxT => by
                    have hdeg := hrow_D0_sub_miss x (hT_sub_B hxT) S (hSZ.trans (hZ_sub_D0 s))
                    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun y => (x, y) ∈ H)).card)
                    obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy
                    exact Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_filter.mpr ⟨hxT, hxy⟩⟩
                  exact hS_le.trans (Finset.card_le_card hall)
              obtain ⟨f_s, hf_m, hf_i⟩ := hall_inj (Z s) (fun y => T.filter (fun x => (x, y) ∈ H)) hhall_pre
              let fP (y : Fin n) : Fin n := if h : y ∈ Z s then f_s ⟨y, h⟩ else y
              have hfP_mem : ∀ y ∈ Z s, fP y ∈ T ∧ (fP y, y) ∈ H := fun y hy => by
                dsimp only [fP]; rw [dif_pos hy]; exact Finset.mem_filter.mp (hf_m ⟨y, hy⟩)
              have hfP_inj : Set.InjOn fP (Z s) := fun y₁ h1 y₂ h2 heq => by
                have a1 := Finset.mem_coe.mp h1; have a2 := Finset.mem_coe.mp h2
                dsimp only [fP] at heq; rw [dif_pos a1, dif_pos a2] at heq; exact congrArg Subtype.val (hf_i heq)
              let Ps := (Z s).image fP
              let Np := (Z s).image (fun y => (fP y, y))
              refine ⟨Ps, Z s, Np, fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (hfP_mem y hy).1,
                (if_pos hs2).symm, Finset.card_image_of_injOn hfP_inj,
                fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hfP_mem y hy).2,
                fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, hy⟩,
                ?_, ?_, ?_⟩
              · intro e he f hf hne hadj
                obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
                rcases hadj with h1 | h2
                · exact hne (by have := hfP_inj hy₁ hy₂ h1; subst this; rfl)
                · exact hne (by dsimp only at h2; subst h2; rfl)
              · intro x hxP; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxP
                exact ⟨(fP y, y), Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩
              · intro y hyZ; exact ⟨(fP y, y), Finset.mem_image.mpr ⟨y, hyZ, rfl⟩, rfl⟩
            · exact ⟨∅, ∅, ∅, Finset.empty_subset _, (if_neg hs2).symm, rfl, Finset.empty_subset _,
                by simp, by simp, by simp, by simp⟩
          obtain ⟨Ps, Qs, N_pre, hPs_sub, hQs_eq, hPs_card, hNpre_sub, hNpre_ends, hNpre_match, hNpre_covP, hNpre_covQ⟩ := hNpre_ex
          have hQs_sub_D0 : Qs ⊆ D0 := by rw [hQs_eq]; split_ifs; exact hZ_sub_D0 s; exact Finset.empty_subset _
          have hPs_disj_Xf : Disjoint Ps (Bf s ∪ X s) := Finset.disjoint_union_right.mpr
            ⟨Finset.disjoint_of_subset_left (hPs_sub.trans Finset.sdiff_subset) (hBf_disj_XC s hsM_lt).symm,
             Finset.disjoint_left.mpr fun x hxP hxX => (Finset.mem_sdiff.mp (hPs_sub hxP)).2 hxX⟩
          let B' := B \ ((Bf s ∪ X s) ∪ Ps)
          let C' := (U \ W s) \ Qs
          have hB'_sub_B : B' ⊆ B := Finset.sdiff_subset
          have hB'_card : B'.card = B.card - ((Bf s).card + (X s).card) - Qs.card := by
            have hsub : (Bf s ∪ X s) ∪ Ps ⊆ B := Finset.union_subset hXf_sub_B (hPs_sub.trans (Finset.sdiff_subset.trans hXC_sub))
            have h1 := Finset.card_sdiff_add_card_eq_card hsub
            have h2 := Finset.card_union_of_disjoint hPs_disj_Xf.symm
            dsimp only [B']; omega
          have hC'_card : C'.card = U.card - (W s).card - Qs.card := by
            have h1 := Finset.card_sdiff_add_card_eq_card ((hW_sub s hsM_lt).trans Finset.sdiff_subset)
            have h2 := Finset.card_sdiff_add_card_eq_card (hQs_sub_D0.trans hD0_sub_UW)
            dsimp only [C']; omega
          have hBC_eq : C'.card = B'.card := by have := hXf_eq_cap s hsm1; omega
          have hD0_sdiff_Qs_ge : 2 * s + 4 ≤ (D0 \ Qs).card := by
            have hsd := Finset.card_sdiff_add_card_eq_card hQs_sub_D0
            by_cases hs2 : s < m - 2
            · have hq : Qs = Z s := by rw [hQs_eq, if_pos hs2]
              have hq_card : Qs.card = (Z s).card := congrArg Finset.card hq
              have hzc := hZ_card s hs2; have hnp := (hNpre_ok s hs2).2
              have hsum_le_XC : (Finset.range (s + 2)).sum (fun r => (X r).card) ≤ X_C.card := by
                rw [← hXC_card_eq]; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
              have hXC_le_D0 : X_C.card ≤ D0.card := by
                rw [← hXC_card_eq]
                have hYeq : (Finset.range m).sum (fun r => (X r).card) = (Finset.range m).sum (fun r => (Y r).card) :=
                  Finset.sum_congr rfl fun r hr => (hXY_card r (Finset.mem_range.mp hr)).symm
                rw [hYeq, ← Finset.card_biUnion (fun a ha b hb hne => hY_disj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne)]
                exact Finset.card_le_card (Finset.biUnion_subset.mpr fun r hr => hY_sub r (Finset.mem_range.mp hr))
              omega
            · have hq : Qs = ∅ := by rw [hQs_eq, if_neg hs2]
              have hge := hHall_ge s hsM_lt (by omega)
              have heq := hXf_eq_cap s hsm1
              rcases hge with hsl | hd0
              · omega
              · rw [hq, Finset.sdiff_empty]; omega
          have hhall_C' : ∀ S ⊆ C', S.card ≤ (S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H)).card := by
            intro S hSC'
            by_cases hS0 : S = ∅
            · simp [hS0]
            by_cases hsmall : S.card ≤ B'.card - (s + 2)
            · obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
              have hsub : B'.filter (fun x => (x, y) ∈ H) ⊆ S.biUnion fun z => B'.filter (fun x => (x, z) ∈ H) :=
                Finset.subset_biUnion_of_mem (fun z => B'.filter (fun x => (x, z) ∈ H)) hyS
              have hdeg := hcol_B_miss_deg y (Finset.sdiff_subset (Finset.sdiff_subset (hSC' hyS)))
                (hH_colC_s y (Finset.sdiff_subset (hSC' hyS))) B' hB'_sub_B
              exact hsmall.trans (hdeg.trans (Finset.card_le_card hsub))
            · have hS_le : S.card ≤ C'.card := Finset.card_le_card hSC'
              have hC'_sdiff : (C' \ S).card ≤ s + 1 := by
                have h := Finset.card_sdiff_add_card_eq_card hSC'; omega
              have hSD0_ge : s + 3 ≤ (S ∩ (D0 \ Qs)).card := by
                have hsub : D0 \ Qs ⊆ (S ∩ (D0 \ Qs)) ∪ (C' \ S) := fun y hy => by
                  by_cases hyS : y ∈ S
                  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyS, hy⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset_sdiff hD0_sub_UW Subset.rfl hy, hyS⟩)
                have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
              have hall : B' ⊆ S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H) := fun x hxB' => by
                have hdeg := hrow_D0_sub_miss x (hB'_sub_B hxB') (S ∩ (D0 \ Qs)) (Finset.inter_subset_right.trans Finset.sdiff_subset)
                obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S ∩ (D0 \ Qs)).filter (fun y => (x, y) ∈ H)).card)
                obtain ⟨hySD, hxy⟩ := Finset.mem_filter.mp hy
                exact Finset.mem_biUnion.mpr ⟨y, (Finset.mem_inter.mp hySD).1, Finset.mem_filter.mpr ⟨hxB', hxy⟩⟩
              exact (hS_le.trans (le_of_eq hBC_eq)).trans (Finset.card_le_card hall)
          obtain ⟨g2_s, hg2_m, hg2_i⟩ := hall_inj C' (fun y => B'.filter (fun x => (x, y) ∈ H)) hhall_C'
          let g2 (y : Fin n) : Fin n := if h : y ∈ C' then g2_s ⟨y, h⟩ else y
          have hg2_mem : ∀ y ∈ C', g2 y ∈ B' ∧ (g2 y, y) ∈ H := fun y hy => by
            dsimp only [g2]; rw [dif_pos hy]; exact Finset.mem_filter.mp (hg2_m ⟨y, hy⟩)
          have hg2_inj : Set.InjOn g2 C' := fun y₁ h1 y₂ h2 heq => by
            have a1 := Finset.mem_coe.mp h1; have a2 := Finset.mem_coe.mp h2
            dsimp only [g2] at heq; rw [dif_pos a1, dif_pos a2] at heq; exact congrArg Subtype.val (hg2_i heq)
          have hg2_surj : C'.image g2 = B' :=
            Finset.eq_of_subset_of_card_le (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (hg2_mem y hy).1)
              (by rw [Finset.card_image_of_injOn hg2_inj, hBC_eq])
          let N' := C'.image (fun y => (g2 y, y))
          let N_s := N_pre ∪ N'
          refine ⟨N_s, Finset.union_subset hNpre_sub (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hg2_mem y hy).2),
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e he; rcases Finset.mem_union.mp he with h1 | h2
            · obtain ⟨heP, heQ⟩ := hNpre_ends e h1
              exact ⟨Finset.mem_sdiff.mpr ⟨hXC_sub (Finset.sdiff_subset (hPs_sub heP)), Finset.disjoint_left.mp hPs_disj_Xf heP⟩, hD0_sub (hQs_sub_D0 heQ)⟩
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
              have hgB' := (hg2_mem y hy).1
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hgB', fun h => (Finset.mem_sdiff.mp hgB').2 (Finset.mem_union_left _ h)⟩,
                Finset.sdiff_subset (Finset.sdiff_subset hy)⟩
          · intro e he f hf hne hadj
            rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
            · exact hNpre_match e he1 f hf1 hne hadj
            · obtain ⟨heP, heQ⟩ := hNpre_ends e he1; obtain ⟨y, hyC', rfl⟩ := Finset.mem_image.mp hf2
              rcases hadj with h1 | h2
              · dsimp only at h1; exact (Finset.mem_sdiff.mp (hg2_mem y hyC').1).2 (Finset.mem_union_right _ (h1 ▸ heP))
              · dsimp only at h2; exact (Finset.mem_sdiff.mp hyC').2 (h2 ▸ heQ)
            · obtain ⟨y, hyC', rfl⟩ := Finset.mem_image.mp he2; obtain ⟨hfP, hfQ⟩ := hNpre_ends f hf1
              rcases hadj with h1 | h2
              · dsimp only at h1; exact (Finset.mem_sdiff.mp (hg2_mem y hyC').1).2 (Finset.mem_union_right _ (h1.symm ▸ hfP))
              · dsimp only at h2; exact (Finset.mem_sdiff.mp hyC').2 (h2.symm ▸ hfQ)
            · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
              rcases hadj with h1 | h2
              · have := hg2_inj hy₁ hy₂ h1; subst this; exact hne rfl
              · dsimp only at h2; subst h2; exact hne rfl
          · intro x hxA
            have hxB_notXf : x ∈ B \ (Bf s ∪ X s) := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hxA).1, Finset.disjoint_left.mp hA_disj_Xf hxA⟩
            by_cases hxP : x ∈ Ps
            · obtain ⟨e, he, h1⟩ := hNpre_covP x hxP; exact ⟨e, Finset.mem_union_left _ he, h1⟩
            · have hxB' : x ∈ B' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxB_notXf).1,
                fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hxB_notXf).2 hxP⟩
              obtain ⟨y, hyC', hgy⟩ := Finset.mem_image.mp (hg2_surj.symm ▸ hxB')
              exact ⟨(g2 y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyC', rfl⟩), hgy⟩
          · intro y hyU hdeg
            have hyUW : y ∈ U \ W s := Finset.mem_sdiff.mpr ⟨hyU, fun hyW => by have := hH_colW y hyW; omega⟩
            by_cases hyQ : y ∈ Qs
            · obtain ⟨e, he, h2⟩ := hNpre_covQ y hyQ; exact ⟨e, Finset.mem_union_left _ he, h2⟩
            · exact ⟨(g2 y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyUW, hyQ⟩, rfl⟩), rfl⟩
          · intro _ x hxB_notXf
            by_cases hxP : x ∈ Ps
            · obtain ⟨e, he, h1⟩ := hNpre_covP x hxP; exact ⟨e, Finset.mem_union_left _ he, h1⟩
            · have hxB' : x ∈ B' := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxB_notXf).1,
                fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hxB_notXf).2 hxP⟩
              obtain ⟨y, hyC', hgy⟩ := Finset.mem_image.mp (hg2_surj.symm ▸ hxB')
              exact ⟨(g2 y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyC', rfl⟩), hgy⟩
          · intro _ y hyUW
            by_cases hyQ : y ∈ Qs
            · obtain ⟨e, he, h2⟩ := hNpre_covQ y hyQ; exact ⟨e, Finset.mem_union_left _ he, h2⟩
            · exact ⟨(g2 y, y), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyUW, hyQ⟩, rfl⟩), rfl⟩
          · intro _ e he; rcases Finset.mem_union.mp he with h1 | h2
            · exact (Finset.mem_sdiff.mp (hD0_sub_UW (hQs_sub_D0 (hNpre_ends e h1).2))).2
            · obtain ⟨y, hyC', rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyC').1).2
          · intro hs2 y hyZ
            have hyQ : y ∈ Qs := by rw [hQs_eq, if_pos hs2]; exact hyZ
            obtain ⟨e, he, he2⟩ := hNpre_covQ y hyQ
            exact ⟨e, Finset.mem_union_left _ he, Finset.sdiff_subset (hPs_sub (hNpre_ends e he).1), he2⟩
        · -- Stage s >= m - 1: Qs = ∅, Ps = ∅, use C_s := max-degree cols + Slack/D0 Hall + Mendelsohn-Dulmage!
          let B' := B \ (Bf s ∪ X s)
          let Cs := U.filter (fun y => (H.filter (fun e => e.2 = y)).card = B.card - 2 - s)
          have hB'_sub_B : B' ⊆ B := Finset.sdiff_subset
          have hA_sub_B' : A ⊆ B' := fun x hxA =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hxA).1, Finset.disjoint_left.mp hA_disj_Xf hxA⟩
          have hCs_sub_U : Cs ⊆ U := Finset.filter_subset _ _
          have hCs_sub_UW : Cs ⊆ U \ W s := fun y hy => Finset.mem_sdiff.mpr ⟨hCs_sub_U hy, fun hyW => by
            have := (Finset.mem_filter.mp hy).2; have := hH_colW y hyW; omega⟩
          have hD0_sub_Cs : D0 ⊆ Cs := fun y hy =>
            Finset.mem_filter.mpr ⟨hD0_sub hy, le_antisymm (hH_col y (hD0_sub hy)) (hH_D0col y hy)⟩
          have hB'_card : B'.card = B.card - ((Bf s).card + (X s).card) := by
            have h := Finset.card_sdiff_add_card_eq_card hXf_sub_B; dsimp only [B']; omega
          have hCs_card_le : Cs.card ≤ U.card - (W s).card := by
            have h1 := Finset.card_le_card hCs_sub_UW
            have h2 := Finset.card_sdiff_add_card_eq_card ((hW_sub s hsM_lt).trans Finset.sdiff_subset); omega
          have hCs_le_B' : Cs.card ≤ B'.card := by have := hXf_le_cap s hsM_lt; omega
          -- Hall for A -> U by König double counting
          have hhall_A : ∀ S ⊆ A, S.card ≤ (S.biUnion fun x => U.filter (fun y => (x, y) ∈ H)).card := by
            intro S hSA
            let NS := S.biUnion fun x => U.filter (fun y => (x, y) ∈ H)
            have h1 : S.card * (B.card - 2 - s) ≤ (H.filter (fun e => e.1 ∈ S)).card := by
              have hpart : (H.filter (fun e => e.1 ∈ S)).card = S.sum (fun x => (H.filter (fun e => e.1 = x)).card) := by
                rw [← Finset.card_biUnion (fun x₁ _ x₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
                congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]; exact ⟨fun ⟨h1, h2⟩ => ⟨e.1, h2, h1, rfl⟩, fun ⟨x, hx, h1, h2⟩ => ⟨h1, h2 ▸ hx⟩⟩
              rw [hpart]; calc S.card * (B.card - 2 - s) = S.sum (fun _ => B.card - 2 - s) := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ S.sum (fun x => (H.filter (fun e => e.1 = x)).card) := Finset.sum_le_sum fun x hx => le_of_eq (Finset.mem_filter.mp (hSA hx)).2.symm
            have h2 : (H.filter (fun e => e.1 ∈ S)).card ≤ NS.card * (B.card - 2 - s) := by
              have hsub : H.filter (fun e => e.1 ∈ S) ⊆ NS.biUnion fun y => H.filter (fun e => e.2 = y) := fun e he => by
                obtain ⟨heH, he1S⟩ := Finset.mem_filter.mp he
                exact Finset.mem_biUnion.mpr ⟨e.2, Finset.mem_biUnion.mpr ⟨e.1, he1S,
                  Finset.mem_filter.mpr ⟨(hG''_sub e (hH_sub heH)).2, heH⟩⟩, Finset.mem_filter.mpr ⟨heH, rfl⟩⟩
              calc (H.filter (fun e => e.1 ∈ S)).card ≤ (NS.biUnion fun y => H.filter (fun e => e.2 = y)).card := Finset.card_le_card hsub
                _ ≤ NS.sum (fun y => (H.filter (fun e => e.2 = y)).card) := Finset.card_biUnion_le
                _ ≤ NS.sum (fun _ => B.card - 2 - s) := Finset.sum_le_sum fun y hy => by
                    obtain ⟨_, _, hyF⟩ := Finset.mem_biUnion.mp hy; exact hH_col y (Finset.mem_filter.mp hyF).1
                _ = NS.card * (B.card - 2 - s) := by rw [Finset.sum_const, smul_eq_mul]
            exact Nat.le_of_mul_le_mul_right (h1.trans h2) hDelta_pos
          obtain ⟨f1_s, hf1_m, hf1_i⟩ := hall_inj A (fun x => U.filter (fun y => (x, y) ∈ H)) hhall_A
          let f1 (x : Fin n) : Fin n := if h : x ∈ A then f1_s ⟨x, h⟩ else x
          -- Hall for Cs -> B' by Slack Hall OR D0-Hall!
          have hhall_Cs : ∀ S ⊆ Cs, S.card ≤ (S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H)).card := by
            intro S hSC
            by_cases hS0 : S = ∅
            · simp [hS0]
            by_cases hsmall : S.card ≤ B'.card - (s + 2)
            · obtain ⟨y, hyS⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
              have hsub : B'.filter (fun x => (x, y) ∈ H) ⊆ S.biUnion fun z => B'.filter (fun x => (x, z) ∈ H) :=
                Finset.subset_biUnion_of_mem (fun z => B'.filter (fun x => (x, z) ∈ H)) hyS
              have hdeg := hcol_B_miss_deg y (hCs_sub_U (hSC hyS)) (le_of_eq (Finset.mem_filter.mp (hSC hyS)).2.symm) B' hB'_sub_B
              exact hsmall.trans (hdeg.trans (Finset.card_le_card hsub))
            · have hS_le : S.card ≤ Cs.card := Finset.card_le_card hSC
              rcases hHall_ge s hsM_lt (by omega) with hsl | hd0
              · omega
              · have hCs_sdiff : (Cs \ S).card ≤ s + 1 := by
                  have h := Finset.card_sdiff_add_card_eq_card hSC; omega
                have hSD0_ge : s + 3 ≤ (S ∩ D0).card := by
                  have hsub : D0 ⊆ (S ∩ D0) ∪ (Cs \ S) := fun y hy => by
                    by_cases hyS : y ∈ S
                    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyS, hy⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD0_sub_Cs hy, hyS⟩)
                  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
                have hall : B' ⊆ S.biUnion fun y => B'.filter (fun x => (x, y) ∈ H) := fun x hxB' => by
                  have hdeg := hrow_D0_sub_miss x (hB'_sub_B hxB') (S ∩ D0) Finset.inter_subset_right
                  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S ∩ D0).filter (fun y => (x, y) ∈ H)).card)
                  obtain ⟨hySD, hxy⟩ := Finset.mem_filter.mp hy
                  exact Finset.mem_biUnion.mpr ⟨y, (Finset.mem_inter.mp hySD).1, Finset.mem_filter.mpr ⟨hxB', hxy⟩⟩
                exact (hS_le.trans hCs_le_B').trans (Finset.card_le_card hall)
          obtain ⟨g2_s, hg2_m, hg2_i⟩ := hall_inj Cs (fun y => B'.filter (fun x => (x, y) ∈ H)) hhall_Cs
          let g2 (y : Fin n) : Fin n := if h : y ∈ Cs then g2_s ⟨y, h⟩ else y
          obtain ⟨N, hN_sub, hN_ends, hN_match, hN_covA, hN_covC⟩ := mendelsohn_dulmage B' U A Cs H hA_sub_B' hCs_sub_U
            f1 (fun x hx => by dsimp only [f1]; rw [dif_pos hx]; exact Finset.mem_filter.mp (hf1_m ⟨x, hx⟩))
            (fun x₁ h1 x₂ h2 heq => by
              have a1 := Finset.mem_coe.mp h1; have a2 := Finset.mem_coe.mp h2
              dsimp only [f1] at heq; rw [dif_pos a1, dif_pos a2] at heq; exact congrArg Subtype.val (hf1_i heq))
            g2 (fun y hy => by dsimp only [g2]; rw [dif_pos hy]; exact Finset.mem_filter.mp (hg2_m ⟨y, hy⟩))
            (fun y₁ h1 y₂ h2 heq => by
              have a1 := Finset.mem_coe.mp h1; have a2 := Finset.mem_coe.mp h2
              dsimp only [g2] at heq; rw [dif_pos a1, dif_pos a2] at heq; exact congrArg Subtype.val (hg2_i heq))
          exact ⟨N, hN_sub, hN_ends, hN_match, hN_covA,
            fun y hyU hdeg => hN_covC y (Finset.mem_filter.mpr ⟨hyU, hdeg⟩),
            fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
      obtain ⟨N_s, hNs_sub, hNs_ends, hNs_match, hNs_covA, hNs_covC, hNs_covBall, hNs_covUW, hNs_notW, hNs_Z⟩ := hNs_ex
      let col_s : Fin (B.card - 2) := ⟨B.card - 3 - s, by omega⟩
      let cTop' (e : Fin n × Fin n) : Fin (B.card - 2) := if e ∈ N_s then col_s else cTop e
      have hsdiff_eq : G'' \ (H \ N_s) = (G'' \ H) ∪ N_s := by
        ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨heG, hnot⟩; by_cases heH : e ∈ H
          · exact Or.inr (by by_contra hn; exact hnot ⟨heH, hn⟩)
          · exact Or.inl ⟨heG, heH⟩
        · rintro (⟨heG, heH⟩ | heN)
          · exact ⟨heG, fun ⟨h, _⟩ => heH h⟩
          · exact ⟨hH_sub (hNs_sub heN), fun ⟨_, hn⟩ => hn heN⟩
      refine ⟨H \ N_s, cTop', Finset.sdiff_subset.trans hH_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rw [hsdiff_eq] at he; rcases Finset.mem_union.mp he with h1 | h2
        · have hn : e ∉ N_s := fun h => (Finset.mem_sdiff.mp h1).2 (hNs_sub h)
          dsimp only [cTop']; rw [if_neg hn]; have := hcTop_ge e h1; omega
        · dsimp only [cTop']; rw [if_pos h2]; dsimp only [col_s]; omega
      · intro e he f hf hne hadj; rw [hsdiff_eq] at he hf
        rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
        · have hn1 : e ∉ N_s := fun h => (Finset.mem_sdiff.mp he1).2 (hNs_sub h)
          have hn2 : f ∉ N_s := fun h => (Finset.mem_sdiff.mp hf1).2 (hNs_sub h)
          dsimp only [cTop']; rw [if_neg hn1, if_neg hn2]; exact hcTop_prop e he1 f hf1 hne hadj
        · have hn1 : e ∉ N_s := fun h => (Finset.mem_sdiff.mp he1).2 (hNs_sub h)
          dsimp only [cTop']; rw [if_neg hn1, if_pos hf2]
          intro h; have := congrArg Fin.val h; dsimp only [col_s] at this; have := hcTop_ge e he1; omega
        · have hn2 : f ∉ N_s := fun h => (Finset.mem_sdiff.mp hf1).2 (hNs_sub h)
          dsimp only [cTop']; rw [if_pos he2, if_neg hn2]
          intro h; have := congrArg Fin.val h; dsimp only [col_s] at this; have := hcTop_ge f hf1; omega
        · exact (hNs_match e he2 f hf2 hne hadj).elim
      · intro r hr e he hxU; rw [hsdiff_eq] at he
        by_cases hrs : r = s
        · subst hrs; rcases Finset.mem_union.mp he with h1 | h2
          · have hn : e ∉ N_s := fun h => (Finset.mem_sdiff.mp h1).2 (hNs_sub h)
            dsimp only [cTop']; rw [if_neg hn]; have := hcTop_ge e h1; omega
          · exact ((Finset.mem_sdiff.mp (hNs_ends e h2).1).2 hxU).elim
        · rcases Finset.mem_union.mp he with h1 | h2
          · have hn : e ∉ N_s := fun h => (Finset.mem_sdiff.mp h1).2 (hNs_sub h)
            dsimp only [cTop']; rw [if_neg hn]; exact hcTop_avoid r (by omega) e h1 hxU
          · dsimp only [cTop']; rw [if_pos h2]; dsimp only [col_s]; omega
      · intro r hr hrm2 y hyZ
        by_cases hrs : r = s
        · subst hrs; obtain ⟨e, heN, he1, he2⟩ := hNs_Z hrm2 y hyZ
          exact ⟨e, hsdiff_eq.symm ▸ Finset.mem_union_right _ heN, he1, he2, by dsimp only [cTop']; rw [if_pos heN]⟩
        · obtain ⟨e, heGH, he1, he2, hv⟩ := hcTop_Z r (by omega) hrm2 y hyZ
          have hn : e ∉ N_s := fun h => (Finset.mem_sdiff.mp heGH).2 (hNs_sub h)
          exact ⟨e, hsdiff_eq.symm ▸ Finset.mem_union_left _ heGH, he1, he2, by dsimp only [cTop']; rw [if_neg hn]; exact hv⟩
      · intro hs1m e he r hrM hsr; rw [hsdiff_eq] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact hcTop_notW (by omega) e h1 r hrM (by omega)
        · exact fun hyW => hNs_notW (by omega) e h2 (hW_mono s r (by omega) hrM hyW)
      · intro x hxB
        by_cases hxA : x ∈ A
        · obtain ⟨e, heN, he1⟩ := hNs_covA x hxA
          have hsub : (H \ N_s).filter (fun f => f.1 = x) ⊆ (H.filter (fun f => f.1 = x)).erase e := fun f hf => by
            obtain ⟨hfHN, hf1⟩ := Finset.mem_filter.mp hf; obtain ⟨hfH, hfnN⟩ := Finset.mem_sdiff.mp hfHN
            exact Finset.mem_erase.mpr ⟨fun h => hfnN (h ▸ heN), Finset.mem_filter.mpr ⟨hfH, hf1⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hNs_sub heN, he1⟩ : e ∈ H.filter (fun f => f.1 = x))
          have h3 := hH_row x hxB; omega
        · have hle := hH_row x hxB
          have hne : (H.filter (fun f => f.1 = x)).card ≠ B.card - 2 - s := fun h => hxA (Finset.mem_filter.mpr ⟨hxB, h⟩)
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun f => f.1 = x) (Finset.sdiff_subset : H \ N_s ⊆ H)); omega
      · intro y hyU
        by_cases hyC : (H.filter (fun e => e.2 = y)).card = B.card - 2 - s
        · obtain ⟨e, heN, he2⟩ := hNs_covC y hyU hyC
          have hsub : (H \ N_s).filter (fun f => f.2 = y) ⊆ (H.filter (fun f => f.2 = y)).erase e := fun f hf => by
            obtain ⟨hfHN, hf2⟩ := Finset.mem_filter.mp hf; obtain ⟨hfH, hfnN⟩ := Finset.mem_sdiff.mp hfHN
            exact Finset.mem_erase.mpr ⟨fun h => hfnN (h ▸ heN), Finset.mem_filter.mpr ⟨hfH, hf2⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hNs_sub heN, he2⟩ : e ∈ H.filter (fun f => f.2 = y))
          have h3 := hH_col y hyU; omega
        · have hle := hH_col y hyU
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun f => f.2 = y) (Finset.sdiff_subset : H \ N_s ⊆ H)); omega
      · intro hs1m x hxXC
        have hsm1 : s < m - 1 := by omega
        have hold := hH_Xdeg (by omega) x hxXC
        by_cases hxXs : x ∈ X s
        · have hprev_all : ∀ r < s, x ∉ X r := fun r hr hxr =>
            Finset.disjoint_left.mp (hX_disj r (by omega) s (by omega) (by omega)) hxr hxXs
          rw [if_pos hprev_all] at hold
          have hnot_all : ¬ ∀ r < s + 1, x ∉ X r := fun h => h s (by omega) hxXs
          rw [if_neg hnot_all]
          have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun f => f.1 = x) (Finset.sdiff_subset : H \ N_s ⊆ H)); omega
        · have hxB_notXf : x ∈ B \ (Bf s ∪ X s) := Finset.mem_sdiff.mpr ⟨hXC_sub hxXC, fun hU =>
            (Finset.mem_union.mp hU).elim (Finset.disjoint_right.mp (hBf_disj_XC s hsM_lt) hxXC) hxXs⟩
          obtain ⟨e, heN, he1⟩ := hNs_covBall hsm1 x hxB_notXf
          have hsub : (H \ N_s).filter (fun f => f.1 = x) ⊆ (H.filter (fun f => f.1 = x)).erase e := fun f hf => by
            obtain ⟨hfHN, hf1⟩ := Finset.mem_filter.mp hf; obtain ⟨hfH, hfnN⟩ := Finset.mem_sdiff.mp hfHN
            exact Finset.mem_erase.mpr ⟨fun h => hfnN (h ▸ heN), Finset.mem_filter.mpr ⟨hfH, hf1⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hNs_sub heN, he1⟩ : e ∈ H.filter (fun f => f.1 = x))
          by_cases hprev : ∀ r < s, x ∉ X r
          · have hall : ∀ r < s + 1, x ∉ X r := fun r hr => by by_cases h : r = s; subst h; exact hxXs; exact hprev r (by omega)
            rw [if_pos hprev] at hold; rw [if_pos hall]; omega
          · have hnot : ¬ ∀ r < s + 1, x ∉ X r := fun h => hprev (fun r hr => h r (by omega))
            rw [if_neg hprev] at hold; rw [if_neg hnot]; omega
      · intro hs1m y hyUW1
        obtain ⟨hyU, hy_notW1⟩ := Finset.mem_sdiff.mp hyUW1
        by_cases hyW : y ∈ W s
        · have hfilt_eq : (H \ N_s).filter (fun e => e.2 = y) = G''.filter (fun e => e.2 = y) := by
            ext e; simp only [Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨heH, _⟩, he2⟩; exact ⟨hH_sub heH, he2⟩
            · rintro ⟨heG, he2⟩
              have heH : e ∈ H := by
                by_contra hnH
                exact hcTop_notW (by omega) e (Finset.mem_sdiff.mpr ⟨heG, hnH⟩) s hsM_lt (le_refl _) (he2.symm ▸ hyW)
              exact ⟨⟨heH, fun heN => hNs_notW (by omega) e heN (he2.symm ▸ hyW)⟩, he2⟩
          rw [hfilt_eq]; have h := hcol_W_diff s hs1m y (Finset.mem_sdiff.mpr ⟨hyW, hy_notW1⟩); omega
        · have hyUW : y ∈ U \ W s := Finset.mem_sdiff.mpr ⟨hyU, hyW⟩
          have hdeg_s := hH_colC (by omega) y hyUW
          have hmiss : (H.filter (fun e => e.2 = y) \ (H \ N_s).filter (fun e => e.2 = y)).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun e he f hf => ?_
            have heN : e ∈ N_s := by
              by_contra hn; exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1, hn⟩,
                 (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2⟩)
            have hfN : f ∈ N_s := by
              by_contra hn; exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1, hn⟩,
                 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2⟩)
            by_contra hne
            exact hNs_match e heN f hfN hne (Or.inr ((Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2.trans
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2.symm))
          have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (fun e => e.2 = y) (Finset.sdiff_subset : H \ N_s ⊆ H)); omega
      · intro y hyD
        have hdeg_s := hH_D0col y hyD
        have hmiss : (H.filter (fun e => e.2 = y) \ (H \ N_s).filter (fun e => e.2 = y)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun e he f hf => ?_
          have heN : e ∈ N_s := by
            by_contra hn; exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1, hn⟩,
               (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2⟩)
          have hfN : f ∈ N_s := by
            by_contra hn; exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1, hn⟩,
               (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2⟩)
          by_contra hne
          exact hNs_match e heN f hfN hne (Or.inr ((Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2.trans
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2.symm))
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter (fun e => e.2 = y) (Finset.sdiff_subset : H \ N_s ⊆ H)); omega
      · intro x hxB
        have hprev := hH_D0 x hxB
        have hmiss : (D0.filter (fun y => (x, y) ∈ H) \ D0.filter (fun y => (x, y) ∈ H \ N_s)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
          have h1N : (x, y₁) ∈ N_s := by
            by_contra hn; exact (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₁).1).1,
               Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₁).1).2, hn⟩⟩)
          have h2N : (x, y₂) ∈ N_s := by
            by_contra hn; exact (Finset.mem_sdiff.mp hy₂).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₂).1).1,
               Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hy₂).1).2, hn⟩⟩)
          by_contra hne
          exact hNs_match (x, y₁) h1N (x, y₂) h2N (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl)
        have hsub : D0.filter (fun y => (x, y) ∈ H \ N_s) ⊆ D0.filter (fun y => (x, y) ∈ H) := fun y hy => by
          obtain ⟨hyD, hHN⟩ := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hyD, (Finset.mem_sdiff.mp hHN).1⟩
        have hsd := Finset.card_sdiff_add_card_eq_card hsub; omega
  obtain ⟨H_rem, cTop, hH_sub, hcTop_ge, hcTop_prop, hcTop_avoid, hcTop_Z, _, hH_row, hH_col, _, _, _, _⟩ := hrec M (le_refl M)
  obtain ⟨cLo, hcLo_row, hcLo_col⟩ := E19AsympBlock.bipartite_edge_coloring H_rem (B.card - 2 - M)
    (fun x => by
      by_cases hxB : x ∈ B
      · exact hH_row x hxB
      · convert Nat.zero_le _
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h1 => hxB (h1 ▸ (hG''_sub e (hH_sub he)).1)))
    (fun y => by
      by_cases hyU : y ∈ U
      · exact hH_col y hyU
      · convert Nat.zero_le _
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e he h2 => hyU (h2 ▸ (hG''_sub e (hH_sub he)).2)))
  let c'' (e : Fin n × Fin n) : Fin (B.card - 2) :=
    if h : e ∈ H_rem then ⟨(cLo ⟨e, h⟩).val, by have := (cLo ⟨e, h⟩).isLt; omega⟩ else cTop e
  refine ⟨c'', ?_, ?_, ?_⟩
  · intro e he f hf hne hadj
    by_cases h1 : e ∈ H_rem <;> by_cases h2 : f ∈ H_rem
    · dsimp only [c'']; rw [dif_pos h1, dif_pos h2]
      intro heq
      rcases hadj with hrow | hcol
      · exact hcLo_row ⟨e, h1⟩ ⟨f, h2⟩ (fun h => hne (congrArg Subtype.val h)) hrow (Fin.ext (Fin.mk.inj heq))
      · exact hcLo_col ⟨e, h1⟩ ⟨f, h2⟩ (fun h => hne (congrArg Subtype.val h)) hcol (Fin.ext (Fin.mk.inj heq))
    · dsimp only [c'']; rw [dif_pos h1, dif_neg h2]
      intro heq; have hv : (cLo ⟨e, h1⟩).val = (cTop f).val := congrArg Fin.val heq
      have := (cLo ⟨e, h1⟩).isLt; have := hcTop_ge f (Finset.mem_sdiff.mpr ⟨hf, h2⟩); omega
    · dsimp only [c'']; rw [dif_neg h1, dif_pos h2]
      intro heq; have hv : (cTop e).val = (cLo ⟨f, h2⟩).val := congrArg Fin.val heq
      have := (cLo ⟨f, h2⟩).isLt; have := hcTop_ge e (Finset.mem_sdiff.mpr ⟨he, h1⟩); omega
    · dsimp only [c'']; rw [dif_neg h1, dif_neg h2]
      exact hcTop_prop e (Finset.mem_sdiff.mpr ⟨he, h1⟩) f (Finset.mem_sdiff.mpr ⟨hf, h2⟩) hne hadj
  · intro r hr e he hxU
    by_cases heH : e ∈ H_rem
    · dsimp only [c'']; rw [dif_pos heH]; change (cLo ⟨e, heH⟩).val ≠ _; have := (cLo ⟨e, heH⟩).isLt; omega
    · dsimp only [c'']; rw [dif_neg heH]; exact hcTop_avoid r hr e (Finset.mem_sdiff.mpr ⟨he, heH⟩) hxU
  · intro r hrm2 y hyZ
    obtain ⟨e, heGH, he1, he2, hv⟩ := hcTop_Z r (by omega) hrm2 y hyZ
    exact ⟨e, (Finset.mem_sdiff.mp heGH).1, he1, he2, by dsimp only [c'']; rw [dif_neg (Finset.mem_sdiff.mp heGH).2]; exact hv⟩

set_option maxHeartbeats 1600000 in
/-- Zero-fresh-color `k_inf` shared-color extension for general `Db`, parameterized by any proper `q0`-coloring `d0`
of `F0 = {a ∈ LU(L, B) : Disjoint a C0}` with `q0 + 2 * Y_C.card ≤ n - 1`!
Works for both `P_req = ∅` (`m_req = 0`, zero room bound needed) and `m_req ≥ 1` (`2 * m_req + 3 ≤ (|U0| + 1) / 2`). -/
private lemma kinf_shared_color_extension_db {n q0 : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hub : (U_of B).card ≤ B.card)
    (hU4 : 4 ≤ (U_of B).card)
    (M : Finset (Finset (Fin n))) (hMF : M ⊆ LU_of L B)
    (hMpd : (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hMd : ∀ a ∈ M, Disjoint a B)
    (hC0_cov : C0_of (LU_of L B) B ⊆ Vcov M)
    (Y_C : Finset (Fin n)) (hYC_sub : Y_C ⊆ C0_of (LU_of L B) B)
    (ψ : Fin n → Fin n)
    (hψ_B2 : ∀ y ∈ Y_C, ψ y ∈ B2_of (LU_of L B) B)
    (hψ_inj : Set.InjOn ψ Y_C)
    (d0 : Finset (Fin n) → Fin q0)
    (hd0 : ∀ a ∈ (LU_of L B).filter (fun a => Disjoint a (C0_of (LU_of L B) B)),
      ∀ c ∈ (LU_of L B).filter (fun a => Disjoint a (C0_of (LU_of L B) B)),
      a ≠ c → (a ∩ c).Nonempty → d0 a ≠ d0 c)
    (hq_bud : q0 + 2 * Y_C.card ≤ n - 1)
    (m_req : ℕ)
    (hroom_req : m_req = 0 ∨ 2 * m_req + 3 ≤ ((U_of B \ C0_of (LU_of L B) B).card + 1) / 2)
    (P_req : Finset (Fin n × Fin n))
    (hP_sub : ∀ p ∈ P_req, p.1 ∈ Y_C ∧ p.2 ∈ Y_C ∧ p.1 ≠ p.2)
    (hP_row : ∀ y ∈ Y_C, (P_req.filter (fun p => p.1 = y)).card ≤ m_req)
    (hP_col : ∀ y' ∈ Y_C, (P_req.filter (fun p => p.2 = y')).card ≤ m_req) :
    let F := LU_of L B
    ∃ d : Finset (Fin n) → Fin (n - 1),
      (∀ a ∈ F \ M, ∀ c ∈ F \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c) ∧
      (∀ y ∈ Y_C, ∃ c₁ c₂, c₁ ≠ c₂ ∧
        c₁ ∈ ((F \ M).filter (fun a => ψ y ∈ a)).image d ∧
        c₁ ∈ ((F \ M).filter (fun a => y ∈ a)).image d ∧
        c₂ ∈ ((F \ M).filter (fun a => ψ y ∈ a)).image d ∧
        c₂ ∈ ((F \ M).filter (fun a => y ∈ a)).image d) ∧
      (∀ p ∈ P_req, ∃ c₁,
        c₁ ∈ ((F \ M).filter (fun a => ψ p.2 ∈ a)).image d ∧
        c₁ ∈ ((F \ M).filter (fun a => p.1 ∈ a)).image d) := by
  classical
  intro F
  set U := U_of B
  set C0 := C0_of F B
  set U0 := U \ C0
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hC0_sub_U : C0 ⊆ U := Finset.filter_subset _ _
  have hU0_card : U0.card + C0.card = U.card := Finset.card_sdiff_add_card_eq_card hC0_sub_U
  have hC0_pair_in_H2 : ∀ y ∈ C0, ∀ w ∈ U, w ≠ y → ({y, w} : Finset (Fin n)) ∈ H2_of L B := by
    intro y hyC w hwU hwy
    have hyU := (Finset.mem_filter.mp hyC).1
    have hyhit := (Finset.mem_filter.mp hyC).2.1
    have hyT := (Finset.mem_filter.mp hyC).2.2
    obtain ⟨c, hcL, hyc, hwc⟩ := hcov y w hwy.symm
    have hcF : c ∈ F := mem_LU_of_two_in_U hcL hyU hwU hwy.symm hyc hwc
    have hc2U : (c ∩ U).card = 2 :=
      (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT c (Finset.mem_filter.mpr ⟨hcF, hyc⟩)
    have hc_disjB : Disjoint c B := Finset.disjoint_left.mpr fun x hxc hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hcF, hyc, ⟨x, Finset.mem_inter.mpr ⟨hxc, hxB⟩⟩⟩⟩
      omega
    have hadd : (c ∩ B).card + (c ∩ U).card = c.card := block_inter_B_add_inter_U B c
    have h0 : (c ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hc_disjB)
    have hceq : c = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ c := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact hyc; exact hwc
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    exact Finset.mem_filter.mpr ⟨hceq ▸ hcF, Finset.card_pair hwy.symm⟩
  have hpickM : ∀ y ∈ C0, ∀ S : Finset (Fin n), S ⊆ U0 → 2 ≤ S.card →
      ∃ w ∈ S, ({y, w} : Finset (Fin n)) ∉ M := by
    intro y hyC S hSU0 hS2
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    by_cases hm1 : ({y, u₁} : Finset (Fin n)) ∉ M
    · exact ⟨u₁, hu₁, hm1⟩
    · push Not at hm1
      refine ⟨u₂, hu₂, fun hm2 => ?_⟩
      have hne : ({y, u₁} : Finset (Fin n)) ≠ {y, u₂} := fun heq => by
        have hmem : u₁ ∈ ({y, u₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | h
        · exact (Finset.mem_sdiff.mp (hSU0 hu₁)).2 hyC
        · exact hu12 h
      exact Finset.disjoint_left.mp (hMpd hm1 hm2 hne) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  let F0 := F.filter (fun a => Disjoint a C0)
  have hTB_F0 : ∀ x ∈ B, ∀ a ∈ T_of F x, a ∈ F0 := by
    intro x hxB a haT
    have haF := (Finset.mem_filter.mp haT).1; have hxa := (Finset.mem_filter.mp haT).2
    refine Finset.mem_filter.mpr ⟨haF, Finset.disjoint_left.mpr fun z hza hzC => ?_⟩
    have h0 := (Finset.mem_filter.mp hzC).2.1
    have hpos : 0 < hitB_of F B z := Finset.card_pos.mpr
      ⟨a, Finset.mem_filter.mpr ⟨haF, hza, ⟨x, Finset.mem_inter.mpr ⟨hxa, hxB⟩⟩⟩⟩
    omega
  have hTB_notM : ∀ x ∈ B, ∀ a ∈ T_of F x, a ∉ M := fun x hxB a haT hM =>
    Finset.disjoint_left.mp (hMd a hM) (Finset.mem_filter.mp haT).2 hxB
  have hTB_unique_x : ∀ x₁ ∈ B, ∀ x₂ ∈ B, ∀ a ∈ T_of F x₁, a ∈ T_of F x₂ → x₁ = x₂ := by
    intro x₁ hx1 x₂ hx2 a h1 h2
    by_contra hne
    have haF := (Finset.mem_filter.mp h1).1
    have hsub : ({x₁, x₂} : Finset (Fin n)) ⊆ a ∩ B := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, hx1⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, hx2⟩
    have h2c : 2 ≤ (a ∩ B).card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have h1c := LU_inter_B_le_one hB hlin haF; omega
  have hchoice2 : ∀ y ∈ Y_C, ∃ a₁ a₂ : Finset (Fin n), ∃ w₁ w₂ : Fin n,
      a₁ ∈ T_of F (ψ y) ∧ a₂ ∈ T_of F (ψ y) ∧ a₁ ≠ a₂ ∧
      (U0.card + 1) / 2 ≤ (U0 \ a₁).card ∧
      w₁ ∈ U0 ∧ w₂ ∈ U0 ∧ w₁ ≠ w₂ ∧ w₁ ∉ a₁ ∧ w₂ ∉ a₂ ∧
      ({y, w₁} : Finset (Fin n)) ∉ M ∧ ({y, w₂} : Finset (Fin n)) ∉ M := by
    intro y hyY
    have hxB2 := hψ_B2 y hyY
    have hxB : ψ y ∈ B := (Finset.mem_filter.mp hxB2).1
    have hxT2 : (T_of F (ψ y)).card = 2 := (Finset.mem_filter.mp hxB2).2
    obtain ⟨b₁, b₂, hb12, hTeq⟩ := Finset.card_eq_two.mp hxT2
    have hb1T : b₁ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_self b₁ {b₂}
    have hb2T : b₂ ∈ T_of F (ψ y) := hTeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    have hord : ∃ a₁ a₂ : Finset (Fin n), a₁ ∈ T_of F (ψ y) ∧ a₂ ∈ T_of F (ψ y) ∧ a₁ ≠ a₂ ∧
        (a₁ ∩ U0).card ≤ (a₂ ∩ U0).card := by
      by_cases hle : (b₁ ∩ U0).card ≤ (b₂ ∩ U0).card
      · exact ⟨b₁, b₂, hb1T, hb2T, hb12, hle⟩
      · exact ⟨b₂, b₁, hb2T, hb1T, hb12.symm, by omega⟩
    obtain ⟨a₁, a₂, ha1T, ha2T, ha12, ha1_le_a2⟩ := hord
    have ha1L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha1T).1).1).2
    have ha2L := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2T).1).1).2
    have ha1_disj_a2_U0 : Disjoint (a₁ ∩ U0) (a₂ ∩ U0) := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      have hwx : w ≠ ψ y := fun h => (mem_U_iff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw1).2).1) (h ▸ hxB)
      have hsub : ({ψ y, w} : Finset (Fin n)) ⊆ a₁ ∩ a₂ := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha1T).2, (Finset.mem_filter.mp ha2T).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw1).1, (Finset.mem_inter.mp hw2).1⟩
      have h2 : 2 ≤ (a₁ ∩ a₂).card := (Finset.card_pair hwx.symm).symm.trans_le (Finset.card_le_card hsub)
      have h1 := hlin a₁ ha1L a₂ ha2L ha12; omega
    have ha1_half : 2 * (a₁ ∩ U0).card ≤ U0.card := by
      have hu : (a₁ ∩ U0 ∪ a₂ ∩ U0).card ≤ U0.card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      rw [Finset.card_union_of_disjoint ha1_disj_a2_U0] at hu; omega
    have hU0_sdiff_a1 : (U0.card + 1) / 2 ≤ (U0 \ a₁).card := by
      have h := Finset.card_sdiff_add_card_inter U0 a₁; rw [Finset.inter_comm] at h; omega
    have ha_U0_ge2 : ∀ a ∈ T_of F (ψ y), 2 ≤ (a ∩ U0).card := fun a haT => by
      have haC0 := (Finset.mem_filter.mp (hTB_F0 (ψ y) hxB a haT)).2
      have haU_eq : a ∩ U0 = a ∩ U := by
        ext w; simp only [Finset.mem_inter, U0, Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, Finset.disjoint_left.mp haC0 h1⟩⟩
      rw [haU_eq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp haT).1).2
    obtain ⟨w₁, hw1_in, hw1_notM⟩ := hpickM y (hYC_sub hyY) (a₂ ∩ U0) Finset.inter_subset_right (ha_U0_ge2 a₂ ha2T)
    obtain ⟨w₂, hw2_in, hw2_notM⟩ := hpickM y (hYC_sub hyY) (a₁ ∩ U0) Finset.inter_subset_right (ha_U0_ge2 a₁ ha1T)
    have hw1U0 : w₁ ∈ U0 := (Finset.mem_inter.mp hw1_in).2
    have hw2U0 : w₂ ∈ U0 := (Finset.mem_inter.mp hw2_in).2
    have hw12 : w₁ ≠ w₂ := fun h => Finset.disjoint_left.mp ha1_disj_a2_U0 (h ▸ hw2_in) hw1_in
    have hw1_not_a1 : w₁ ∉ a₁ := fun h => Finset.disjoint_left.mp ha1_disj_a2_U0 (Finset.mem_inter.mpr ⟨h, hw1U0⟩) hw1_in
    have hw2_not_a2 : w₂ ∉ a₂ := fun h => Finset.disjoint_left.mp ha1_disj_a2_U0 hw2_in (Finset.mem_inter.mpr ⟨h, hw2U0⟩)
    exact ⟨a₁, a₂, w₁, w₂, ha1T, ha2T, ha12, hU0_sdiff_a1, hw1U0, hw2U0, hw12, hw1_not_a1, hw2_not_a2, hw1_notM, hw2_notM⟩
  let eYC : {y : Fin n // y ∈ Y_C} ≃ Fin Y_C.card := Fintype.equivFinOfCardEq (by simp)
  let a1_of (y : Fin n) : Finset (Fin n) := if h : y ∈ Y_C then (hchoice2 y h).choose else ∅
  let a2_of (y : Fin n) : Finset (Fin n) := if h : y ∈ Y_C then (hchoice2 y h).choose_spec.choose else ∅
  let w1_of (y : Fin n) : Fin n := if h : y ∈ Y_C then (hchoice2 y h).choose_spec.choose_spec.choose else y
  let w2_of (y : Fin n) : Fin n := if h : y ∈ Y_C then (hchoice2 y h).choose_spec.choose_spec.choose_spec.choose else y
  let e1_of (y : Fin n) : Finset (Fin n) := {y, w1_of y}
  let e2_of (y : Fin n) : Finset (Fin n) := {y, w2_of y}
  let c1_of (y : Fin n) (hy : y ∈ Y_C) : Fin (n - 1) :=
    ⟨q0 + 2 * (eYC ⟨y, hy⟩).val, by have := (eYC ⟨y, hy⟩).isLt; omega⟩
  let c2_of (y : Fin n) (hy : y ∈ Y_C) : Fin (n - 1) :=
    ⟨q0 + 2 * (eYC ⟨y, hy⟩).val + 1, by have := (eYC ⟨y, hy⟩).isLt; omega⟩
  have hspec : ∀ y (hy : y ∈ Y_C),
      a1_of y ∈ T_of F (ψ y) ∧ a2_of y ∈ T_of F (ψ y) ∧ a1_of y ≠ a2_of y ∧
      (U0.card + 1) / 2 ≤ (U0 \ a1_of y).card ∧
      w1_of y ∈ U0 ∧ w2_of y ∈ U0 ∧ w1_of y ≠ w2_of y ∧ w1_of y ∉ a1_of y ∧ w2_of y ∉ a2_of y ∧
      e1_of y ∉ M ∧ e2_of y ∉ M := fun y hy => by
    dsimp only [a1_of, a2_of, w1_of, w2_of, e1_of, e2_of]; simp only [dif_pos hy]
    exact (hchoice2 y hy).choose_spec.choose_spec.choose_spec.choose_spec
  have hwreq_ex : ∃ w_req : Fin n × Fin n → Fin n,
      (∀ p ∈ P_req, w_req p ∈ U0 ∧ w_req p ∉ a1_of p.2 ∧
        w_req p ≠ w1_of p.2 ∧ w_req p ≠ w1_of p.1 ∧ w_req p ≠ w2_of p.1 ∧
        ({p.1, w_req p} : Finset (Fin n)) ∉ M) ∧
      (∀ p₁ ∈ P_req, ∀ p₂ ∈ P_req, p₁ ≠ p₂ → p₁.1 = p₂.1 → w_req p₁ ≠ w_req p₂) ∧
      (∀ p₁ ∈ P_req, ∀ p₂ ∈ P_req, p₁ ≠ p₂ → p₁.2 = p₂.2 → w_req p₁ ≠ w_req p₂) := by
    by_cases hm0 : m_req = 0
    · have hPe : P_req = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
        have h1 := hP_row p.1 (hP_sub p hp).1
        have hpos : 0 < (P_req.filter (fun q => q.1 = p.1)).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
        omega
      rw [hPe]; exact ⟨fun p => p.1, by simp, by simp, by simp⟩
    · have hroom : 2 * m_req + 3 ≤ (U0.card + 1) / 2 := hroom_req.resolve_left hm0
      have hind : ∀ L_req : List (Fin n × Fin n), L_req.Nodup → (∀ p ∈ L_req, p ∈ P_req) →
          ∃ w_req : Fin n × Fin n → Fin n,
            (∀ p ∈ L_req, w_req p ∈ U0 ∧ w_req p ∉ a1_of p.2 ∧
              w_req p ≠ w1_of p.2 ∧ w_req p ≠ w1_of p.1 ∧ w_req p ≠ w2_of p.1 ∧
              ({p.1, w_req p} : Finset (Fin n)) ∉ M) ∧
            (∀ p₁ ∈ L_req, ∀ p₂ ∈ L_req, p₁ ≠ p₂ → p₁.1 = p₂.1 → w_req p₁ ≠ w_req p₂) ∧
            (∀ p₁ ∈ L_req, ∀ p₂ ∈ L_req, p₁ ≠ p₂ → p₁.2 = p₂.2 → w_req p₁ ≠ w_req p₂) := by
        intro L_req; induction L_req with
        | nil => intro _ _; exact ⟨fun p => p.1, by simp, by simp, by simp⟩
        | cons p rest ih =>
          intro hnd hsub
          rw [List.nodup_cons] at hnd
          obtain ⟨hp_not, hnd_r⟩ := hnd
          obtain ⟨w_old, hwo_ok, hwo_row, hwo_col⟩ := ih hnd_r (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
          have hpP : p ∈ P_req := hsub p (List.mem_cons_self ..)
          obtain ⟨hp1Y, hp2Y, _⟩ := hP_sub p hpP
          let R := rest.toFinset
          have hR_sub : R ⊆ P_req.erase p := fun q hq =>
            Finset.mem_erase.mpr ⟨fun h => hp_not (h ▸ List.mem_toFinset.mp hq), hsub q (List.mem_cons_of_mem _ (List.mem_toFinset.mp hq))⟩
          let Forb_row := (R.filter (fun q => q.1 = p.1)).image w_old
          let Forb_col := (R.filter (fun q => q.2 = p.2)).image w_old
          have hFr_le : Forb_row.card ≤ m_req - 1 := by
            have hsub1 : R.filter (fun q => q.1 = p.1) ⊆ (P_req.filter (fun q => q.1 = p.1)).erase p := fun q hq => by
              obtain ⟨hqR, hq1⟩ := Finset.mem_filter.mp hq; obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp (hR_sub hqR)
              exact Finset.mem_erase.mpr ⟨hqne, Finset.mem_filter.mpr ⟨hqP, hq1⟩⟩
            have h1 : Forb_row.card ≤ ((P_req.filter (fun q => q.1 = p.1)).erase p).card :=
              Finset.card_image_le.trans (Finset.card_le_card hsub1)
            have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpP, rfl⟩ : p ∈ P_req.filter (fun q => q.1 = p.1))
            have h3 := hP_row p.1 hp1Y; omega
          have hFc_le : Forb_col.card ≤ m_req - 1 := by
            have hsub1 : R.filter (fun q => q.2 = p.2) ⊆ (P_req.filter (fun q => q.2 = p.2)).erase p := fun q hq => by
              obtain ⟨hqR, hq2⟩ := Finset.mem_filter.mp hq; obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp (hR_sub hqR)
              exact Finset.mem_erase.mpr ⟨hqne, Finset.mem_filter.mpr ⟨hqP, hq2⟩⟩
            have h1 : Forb_col.card ≤ ((P_req.filter (fun q => q.2 = p.2)).erase p).card :=
              Finset.card_image_le.trans (Finset.card_le_card hsub1)
            have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hpP, rfl⟩ : p ∈ P_req.filter (fun q => q.2 = p.2))
            have h3 := hP_col p.2 hp2Y; omega
          let Forb := ({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)) ∪ Forb_row ∪ Forb_col
          have hForb_le : Forb.card ≤ 2 * m_req + 1 := by
            have h3 : ({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            have hu1 := Finset.card_union_le (({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)) ∪ Forb_row) Forb_col
            have hu2 := Finset.card_union_le ({w1_of p.2, w1_of p.1, w2_of p.1} : Finset (Fin n)) Forb_row
            dsimp only [Forb]; omega
          let S := (U0 \ a1_of p.2) \ Forb
          have hS_ge2 : 2 ≤ S.card := by
            have hroom2 := (hspec p.2 hp2Y).2.2.2.1
            have hsd := Finset.card_sdiff_add_card_inter (U0 \ a1_of p.2) Forb
            have hi : ((U0 \ a1_of p.2) ∩ Forb).card ≤ Forb.card := Finset.card_le_card Finset.inter_subset_right
            dsimp only [S]; omega
          obtain ⟨w₀, hw₀S, hw₀M⟩ := hpickM p.1 (hYC_sub hp1Y) S (Finset.sdiff_subset.trans Finset.sdiff_subset) hS_ge2
          obtain ⟨hw₀U, hw₀_notF⟩ := Finset.mem_sdiff.mp hw₀S
          obtain ⟨hw₀U0, hw₀_na1⟩ := Finset.mem_sdiff.mp hw₀U
          let w_new (q : Fin n × Fin n) : Fin n := if q = p then w₀ else w_old q
          refine ⟨w_new, ?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hqr
            · dsimp only [w_new]; rw [if_pos rfl]
              refine ⟨hw₀U0, hw₀_na1, ?_, ?_, ?_, hw₀M⟩
              · intro h; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _)))
              · intro h; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
              · intro h; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
            · have hne : q ≠ p := fun h => hp_not (h ▸ hqr)
              dsimp only [w_new]; rw [if_neg hne]; exact hwo_ok q hqr
          · intro q₁ h1 q₂ h2 hne hrow
            rcases List.mem_cons.mp h1 with h1e | h1r <;> rcases List.mem_cons.mp h2 with h2e | h2r
            · exact (hne (h1e.trans h2e.symm)).elim
            · subst h1e; have hne2 : q₂ ≠ q₁ := fun h => hp_not (h ▸ h2r)
              dsimp only [w_new]; rw [if_pos rfl, if_neg hne2]
              intro heq; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2r, hrow.symm⟩, heq.symm⟩)))
            · subst h2e; have hne1 : q₁ ≠ q₂ := fun h => hp_not (h ▸ h1r)
              dsimp only [w_new]; rw [if_neg hne1, if_pos rfl]
              intro heq; exact hw₀_notF (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1r, hrow⟩, heq⟩)))
            · have hne1 : q₁ ≠ p := fun h => hp_not (h ▸ h1r); have hne2 : q₂ ≠ p := fun h => hp_not (h ▸ h2r)
              dsimp only [w_new]; rw [if_neg hne1, if_neg hne2]; exact hwo_row q₁ h1r q₂ h2r hne hrow
          · intro q₁ h1 q₂ h2 hne hcol
            rcases List.mem_cons.mp h1 with h1e | h1r <;> rcases List.mem_cons.mp h2 with h2e | h2r
            · exact (hne (h1e.trans h2e.symm)).elim
            · subst h1e; have hne2 : q₂ ≠ q₁ := fun h => hp_not (h ▸ h2r)
              dsimp only [w_new]; rw [if_pos rfl, if_neg hne2]
              intro heq; exact hw₀_notF (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨q₂, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h2r, hcol.symm⟩, heq.symm⟩))
            · subst h2e; have hne1 : q₁ ≠ q₂ := fun h => hp_not (h ▸ h1r)
              dsimp only [w_new]; rw [if_neg hne1, if_pos rfl]
              intro heq; exact hw₀_notF (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨q₁, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1r, hcol⟩, heq⟩))
            · have hne1 : q₁ ≠ p := fun h => hp_not (h ▸ h1r); have hne2 : q₂ ≠ p := fun h => hp_not (h ▸ h2r)
              dsimp only [w_new]; rw [if_neg hne1, if_neg hne2]; exact hwo_col q₁ h1r q₂ h2r hne hcol
      obtain ⟨w_req, h1, h2, h3⟩ := hind P_req.toList (Finset.nodup_toList P_req) (fun p hp => Finset.mem_toList.mp hp)
      exact ⟨w_req, fun p hp => h1 p (Finset.mem_toList.mpr hp),
        fun p₁ h1' p₂ h2' => h2 p₁ (Finset.mem_toList.mpr h1') p₂ (Finset.mem_toList.mpr h2'),
        fun p₁ h1' p₂ h2' => h3 p₁ (Finset.mem_toList.mpr h1') p₂ (Finset.mem_toList.mpr h2')⟩
  obtain ⟨w_req, hwreq_ok, hwreq_row, hwreq_col⟩ := hwreq_ex
  let ereq_of (p : Fin n × Fin n) : Finset (Fin n) := {p.1, w_req p}
  have ha1_F0 : ∀ y ∈ Y_C, a1_of y ∈ F0 := fun y hy => hTB_F0 (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).1
  have ha2_F0 : ∀ y ∈ Y_C, a2_of y ∈ F0 := fun y hy => hTB_F0 (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).2.1
  have ha1_notM : ∀ y ∈ Y_C, a1_of y ∉ M := fun y hy => hTB_notM (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).1
  have ha2_notM : ∀ y ∈ Y_C, a2_of y ∉ M := fun y hy => hTB_notM (ψ y) (Finset.mem_filter.mp (hψ_B2 y hy)).1 _ (hspec y hy).2.1
  have hpair_F : ∀ y ∈ C0, ∀ w ∈ U0, ({y, w} : Finset (Fin n)) ∈ F := fun y hy w hw =>
    (Finset.mem_filter.mp (hC0_pair_in_H2 y hy w (Finset.mem_sdiff.mp hw).1
      (fun h => (Finset.mem_sdiff.mp hw).2 (h.symm ▸ hy)))).1
  have hpair_notF0 : ∀ y ∈ C0, ∀ w : Fin n, ({y, w} : Finset (Fin n)) ∉ F0 := fun y hy w h0 =>
    Finset.disjoint_left.mp (Finset.mem_filter.mp h0).2 (Finset.mem_insert_self y _) hy
  have hpair_eq_y : ∀ y₁ ∈ C0, ∀ w₁ ∈ U0, ∀ y₂ ∈ C0, ∀ w₂ ∈ U0,
      ({y₁, w₁} : Finset (Fin n)) = {y₂, w₂} → y₁ = y₂ ∧ w₁ = w₂ := by
    intro y₁ hy1 w₁ hw1 y₂ hy2 w₂ hw2 heq
    have hmem1 : y₁ ∈ ({y₂, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self y₁ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
    have hy12 : y₁ = y₂ := hmem1.resolve_right (fun h => (Finset.mem_sdiff.mp hw2).2 (h ▸ hy1))
    subst hy12
    have hmem2 : w₁ ∈ ({y₁, w₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
    exact ⟨rfl, hmem2.resolve_left (fun h => (Finset.mem_sdiff.mp hw1).2 (h ▸ hy1))⟩
  have ha1_inj : Set.InjOn a1_of Y_C := fun y₁ hy₁ y₂ hy₂ heq =>
    hψ_inj hy₁ hy₂ (hTB_unique_x (ψ y₁) (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1 (ψ y₂)
      (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1 (a1_of y₁) (hspec y₁ hy₁).1 (heq ▸ (hspec y₂ hy₂).1))
  have ha2_inj : Set.InjOn a2_of Y_C := fun y₁ hy₁ y₂ hy₂ heq =>
    hψ_inj hy₁ hy₂ (hTB_unique_x (ψ y₁) (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1 (ψ y₂)
      (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1 (a2_of y₁) (hspec y₁ hy₁).2.1 (heq ▸ (hspec y₂ hy₂).2.1))
  have ha1_ne_a2 : ∀ y₁ ∈ Y_C, ∀ y₂ ∈ Y_C, a1_of y₁ ≠ a2_of y₂ := fun y₁ hy₁ y₂ hy₂ heq => by
    have hy12 := hψ_inj hy₁ hy₂ (hTB_unique_x (ψ y₁) (Finset.mem_filter.mp (hψ_B2 y₁ hy₁)).1 (ψ y₂)
      (Finset.mem_filter.mp (hψ_B2 y₂ hy₂)).1 (a1_of y₁) (hspec y₁ hy₁).1 (heq ▸ (hspec y₂ hy₂).2.1))
    subst hy12; exact (hspec y₁ hy₁).2.2.1 heq
  let E_shared := Y_C.image e1_of ∪ Y_C.image e2_of ∪ P_req.image ereq_of
  let F_init := (F0 \ M) ∪ E_shared
  have hFinit_sub : F_init ⊆ F \ M := by
    refine Finset.union_subset (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl) ?_
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨hpair_F y (hYC_sub hy) _ (hspec y hy).2.2.2.2.1, (hspec y hy).2.2.2.2.2.2.2.2.2.1⟩
    · intro e he; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨hpair_F y (hYC_sub hy) _ (hspec y hy).2.2.2.2.2.1, (hspec y hy).2.2.2.2.2.2.2.2.2.2⟩
    · intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_sdiff.mpr ⟨hpair_F p.1 (hYC_sub (hP_sub p hp).1) _ (hwreq_ok p hp).1, (hwreq_ok p hp).2.2.2.2.2⟩
  let d1 (a : Finset (Fin n)) : Fin (n - 1) :=
    if h1 : ∃ y ∈ Y_C, a = a1_of y then c1_of h1.choose h1.choose_spec.1
    else if h2 : ∃ y ∈ Y_C, a = a2_of y then c2_of h2.choose h2.choose_spec.1
    else if h3 : ∃ y ∈ Y_C, a = e1_of y then c1_of h3.choose h3.choose_spec.1
    else if h4 : ∃ y ∈ Y_C, a = e2_of y then c2_of h4.choose h4.choose_spec.1
    else if h5 : ∃ p ∈ P_req, a = ereq_of p then c1_of h5.choose.2 (hP_sub h5.choose h5.choose_spec.1).2.1
    else ⟨(d0 a).val, by have := (d0 a).isLt; omega⟩
  have hc1_eq : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), y₁ = y₂ → c1_of y₁ h1 = c1_of y₂ h2 := by
    intro y₁ h1 y₂ h2 h; subst h; rfl
  have hc2_eq : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), y₁ = y₂ → c2_of y₁ h1 = c2_of y₂ h2 := by
    intro y₁ h1 y₂ h2 h; subst h; rfl
  have hd1_a1 : ∀ y (hy : y ∈ Y_C), d1 (a1_of y) = c1_of y hy := fun y hy => by
    have h1 : ∃ z ∈ Y_C, a1_of y = a1_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_pos h1]; exact hc1_eq _ _ _ _ (ha1_inj h1.choose_spec.1 hy h1.choose_spec.2.symm)
  have hd1_a2 : ∀ y (hy : y ∈ Y_C), d1 (a2_of y) = c2_of y hy := fun y hy => by
    have h1 : ¬ ∃ z ∈ Y_C, a2_of y = a1_of z := fun ⟨z, hz, heq⟩ => ha1_ne_a2 z hz y hy heq.symm
    have h2 : ∃ z ∈ Y_C, a2_of y = a2_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_pos h2]; exact hc2_eq _ _ _ _ (ha2_inj h2.choose_spec.1 hy h2.choose_spec.2.symm)
  have hd1_e1 : ∀ y (hy : y ∈ Y_C), d1 (e1_of y) = c1_of y hy := fun y hy => by
    have h1 : ¬ ∃ z ∈ Y_C, e1_of y = a1_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha1_F0 z hz)
    have h2 : ¬ ∃ z ∈ Y_C, e1_of y = a2_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha2_F0 z hz)
    have h3 : ∃ z ∈ Y_C, e1_of y = e1_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_pos h3]
    exact hc1_eq _ _ _ _ ((hpair_eq_y h3.choose (hYC_sub h3.choose_spec.1) _ (hspec _ h3.choose_spec.1).2.2.2.2.1
      y (hYC_sub hy) _ (hspec y hy).2.2.2.2.1 h3.choose_spec.2.symm).1)
  have hd1_e2 : ∀ y (hy : y ∈ Y_C), d1 (e2_of y) = c2_of y hy := fun y hy => by
    have h1 : ¬ ∃ z ∈ Y_C, e2_of y = a1_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha1_F0 z hz)
    have h2 : ¬ ∃ z ∈ Y_C, e2_of y = a2_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 y (hYC_sub hy) _ (heq ▸ ha2_F0 z hz)
    have h3 : ¬ ∃ z ∈ Y_C, e2_of y = e1_of z := fun ⟨z, hz, heq⟩ => by
      obtain ⟨hyz, hw⟩ := hpair_eq_y y (hYC_sub hy) _ (hspec y hy).2.2.2.2.2.1 z (hYC_sub hz) _ (hspec z hz).2.2.2.2.1 heq
      subst hyz; exact (hspec y hy).2.2.2.2.2.2.1 hw.symm
    have h4 : ∃ z ∈ Y_C, e2_of y = e2_of z := ⟨y, hy, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
    exact hc2_eq _ _ _ _ ((hpair_eq_y h4.choose (hYC_sub h4.choose_spec.1) _ (hspec _ h4.choose_spec.1).2.2.2.2.2.1
      y (hYC_sub hy) _ (hspec y hy).2.2.2.2.2.1 h4.choose_spec.2.symm).1)
  have hd1_req : ∀ p (hp : p ∈ P_req), d1 (ereq_of p) = c1_of p.2 (hP_sub p hp).2.1 := fun p hp => by
    have hp1C := hYC_sub (hP_sub p hp).1
    have h1 : ¬ ∃ z ∈ Y_C, ereq_of p = a1_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 p.1 hp1C _ (heq ▸ ha1_F0 z hz)
    have h2 : ¬ ∃ z ∈ Y_C, ereq_of p = a2_of z := fun ⟨z, hz, heq⟩ => hpair_notF0 p.1 hp1C _ (heq ▸ ha2_F0 z hz)
    have h3 : ¬ ∃ z ∈ Y_C, ereq_of p = e1_of z := fun ⟨z, hz, heq⟩ => by
      obtain ⟨hyz, hw⟩ := hpair_eq_y p.1 hp1C _ (hwreq_ok p hp).1 z (hYC_sub hz) _ (hspec z hz).2.2.2.2.1 heq
      rw [← hyz] at hw; exact (hwreq_ok p hp).2.2.2.1 hw
    have h4 : ¬ ∃ z ∈ Y_C, ereq_of p = e2_of z := fun ⟨z, hz, heq⟩ => by
      obtain ⟨hyz, hw⟩ := hpair_eq_y p.1 hp1C _ (hwreq_ok p hp).1 z (hYC_sub hz) _ (hspec z hz).2.2.2.2.2.1 heq
      rw [← hyz] at hw; exact (hwreq_ok p hp).2.2.2.2.1 hw
    have h5 : ∃ q ∈ P_req, ereq_of p = ereq_of q := ⟨p, hp, rfl⟩
    dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5]
    have hq_eq : h5.choose = p := by
      have hqP := h5.choose_spec.1
      obtain ⟨hq1, hqw⟩ := hpair_eq_y p.1 hp1C _ (hwreq_ok p hp).1 h5.choose.1 (hYC_sub (hP_sub _ hqP).1) _ (hwreq_ok _ hqP).1 h5.choose_spec.2
      by_contra hne; exact hwreq_row _ hqP p hp hne hq1.symm hqw.symm
    exact hc1_eq _ _ _ _ (congrArg Prod.snd hq_eq)
  have hd1_prop : ∀ a ∈ F_init, ∀ c ∈ F_init, a ≠ c → (a ∩ c).Nonempty → d1 a ≠ d1 c := by
    intro a ha c hc hne hmeet heq
    have hv := congrArg Fin.val heq
    have hcl : ∀ x ∈ F_init,
        (∃ y ∈ Y_C, x = a1_of y) ∨ (∃ y ∈ Y_C, x = a2_of y) ∨
        (∃ y ∈ Y_C, x = e1_of y) ∨ (∃ y ∈ Y_C, x = e2_of y) ∨
        (∃ p ∈ P_req, x = ereq_of p) ∨ (x ∈ F0 ∧ (d1 x).val < q0) := by
      intro x hx
      by_cases h1 : ∃ y ∈ Y_C, x = a1_of y; · exact Or.inl h1
      by_cases h2 : ∃ y ∈ Y_C, x = a2_of y; · exact Or.inr (Or.inl h2)
      by_cases h3 : ∃ y ∈ Y_C, x = e1_of y; · exact Or.inr (Or.inr (Or.inl h3))
      by_cases h4 : ∃ y ∈ Y_C, x = e2_of y; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      by_cases h5 : ∃ p ∈ P_req, x = ereq_of p; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · rcases Finset.mem_union.mp hx with hF0M | hE
        · exact (Finset.mem_sdiff.mp hF0M).1
        · rcases Finset.mem_union.mp hE with h12 | hreq
          · rcases Finset.mem_union.mp h12 with h1' | h2'
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1'; exact (h3 ⟨y, hy, rfl⟩).elim
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2'; exact (h4 ⟨y, hy, rfl⟩).elim
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hreq; exact (h5 ⟨p, hp, rfl⟩).elim
      · dsimp only [d1]; rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5]; exact (d0 x).isLt
    have hc1_inj : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), (c1_of y₁ h1).val = (c1_of y₂ h2).val → y₁ = y₂ := by
      intro y₁ h1 y₂ h2 h; dsimp only [c1_of] at h
      have hv' : (eYC ⟨y₁, h1⟩).val = (eYC ⟨y₂, h2⟩).val := by omega
      exact congrArg Subtype.val (eYC.injective (Fin.ext hv'))
    have hc2_inj : ∀ y₁ (h1 : y₁ ∈ Y_C) y₂ (h2 : y₂ ∈ Y_C), (c2_of y₁ h1).val = (c2_of y₂ h2).val → y₁ = y₂ := by
      intro y₁ h1 y₂ h2 h; dsimp only [c2_of] at h
      have hv' : (eYC ⟨y₁, h1⟩).val = (eYC ⟨y₂, h2⟩).val := by omega
      exact congrArg Subtype.val (eYC.injective (Fin.ext hv'))
    have hmeet_pair_F0 : ∀ (y : Fin n) (hy : y ∈ C0) (w : Fin n) (b : Finset (Fin n)),
        b ∈ F0 → w ∉ b → ¬ (({y, w} : Finset (Fin n)) ∩ b).Nonempty := by
      intro y hy w b hb hwb ⟨z, hz⟩
      obtain ⟨hz1, hzb⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hb).2 hzb hy
      · exact hwb hzb
    have hmeet_pairs : ∀ (y₁ : Fin n) (hy₁ : y₁ ∈ C0) (w₁ : Fin n) (hw₁ : w₁ ∈ U0)
        (y₂ : Fin n) (hy₂ : y₂ ∈ C0) (w₂ : Fin n) (hw₂ : w₂ ∈ U0),
        y₁ ≠ y₂ → w₁ ≠ w₂ → ¬ (({y₁, w₁} : Finset (Fin n)) ∩ {y₂, w₂}).Nonempty := by
      intro y₁ hy₁ w₁ hw₁ y₂ hy₂ w₂ hw₂ hyne hwne ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hyne h
      · exact (Finset.mem_sdiff.mp hw₂).2 (h ▸ hy₁)
      · exact (Finset.mem_sdiff.mp hw₁).2 (h.symm ▸ hy₂)
      · exact hwne h
    rcases hcl a ha with ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | ⟨y₁, hy₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ | ⟨haF0, haq⟩ <;>
    rcases hcl c hc with ⟨y₂, hy₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | ⟨y₂, hy₂, rfl⟩ | ⟨p₂, hp₂, rfl⟩ | ⟨hcF0, hcq⟩
    all_goals try (rw [hd1_a1 y₁ hy₁] at hv)
    all_goals try (rw [hd1_a2 y₁ hy₁] at hv)
    all_goals try (rw [hd1_e1 y₁ hy₁] at hv)
    all_goals try (rw [hd1_e2 y₁ hy₁] at hv)
    all_goals try (rw [hd1_req p₁ hp₁] at hv)
    all_goals try (rw [hd1_a1 y₂ hy₂] at hv)
    all_goals try (rw [hd1_a2 y₂ hy₂] at hv)
    all_goals try (rw [hd1_e1 y₂ hy₂] at hv)
    all_goals try (rw [hd1_e2 y₂ hy₂] at hv)
    all_goals try (rw [hd1_req p₂ hp₂] at hv)
    all_goals try (dsimp only [c1_of, c2_of] at hv; omega)
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w1_of y₁) (a1_of y₁) (ha1_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.1 (by rwa [Finset.inter_comm])
    · have := hc1_inj y₁ hy₁ p₂.2 (hP_sub p₂ hp₂).2.1 hv; subst this
      exact hmeet_pair_F0 p₂.1 (hYC_sub (hP_sub p₂ hp₂).1) (w_req p₂) (a1_of p₂.2) (ha1_F0 _ (hP_sub p₂ hp₂).2.1) (hwreq_ok p₂ hp₂).2.1 (by rwa [Finset.inter_comm])
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w2_of y₁) (a2_of y₁) (ha2_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.2.1 (by rwa [Finset.inter_comm])
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w1_of y₁) (a1_of y₁) (ha1_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.1 hmeet
    · have := hc1_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc1_inj y₁ hy₁ p₂.2 (hP_sub p₂ hp₂).2.1 hv; subst this
      exact hmeet_pairs p₂.2 (hYC_sub (hP_sub p₂ hp₂).2.1) (w1_of p₂.2) (hspec _ (hP_sub p₂ hp₂).2.1).2.2.2.2.1
        p₂.1 (hYC_sub (hP_sub p₂ hp₂).1) (w_req p₂) (hwreq_ok p₂ hp₂).1 (hP_sub p₂ hp₂).2.2.symm (hwreq_ok p₂ hp₂).2.2.1.symm hmeet
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 y₁ (hYC_sub hy₁) (w2_of y₁) (a2_of y₁) (ha2_F0 y₁ hy₁) (hspec y₁ hy₁).2.2.2.2.2.2.2.2.1 hmeet
    · have := hc2_inj y₁ hy₁ y₂ hy₂ hv; subst this; exact hne rfl
    · have := hc1_inj p₁.2 (hP_sub p₁ hp₁).2.1 y₂ hy₂ hv; subst this
      exact hmeet_pair_F0 p₁.1 (hYC_sub (hP_sub p₁ hp₁).1) (w_req p₁) (a1_of p₁.2) (ha1_F0 _ (hP_sub p₁ hp₁).2.1) (hwreq_ok p₁ hp₁).2.1 hmeet
    · have := hc1_inj p₁.2 (hP_sub p₁ hp₁).2.1 y₂ hy₂ hv; subst this
      exact hmeet_pairs p₁.1 (hYC_sub (hP_sub p₁ hp₁).1) (w_req p₁) (hwreq_ok p₁ hp₁).1
        p₁.2 (hYC_sub (hP_sub p₁ hp₁).2.1) (w1_of p₁.2) (hspec _ (hP_sub p₁ hp₁).2.1).2.2.2.2.1
        (hP_sub p₁ hp₁).2.2 (hwreq_ok p₁ hp₁).2.2.1 hmeet
    · have hp2eq : p₁.2 = p₂.2 := hc1_inj p₁.2 (hP_sub p₁ hp₁).2.1 p₂.2 (hP_sub p₂ hp₂).2.1 hv
      have hpne : p₁ ≠ p₂ := fun h => hne (congrArg ereq_of h)
      have hp1ne : p₁.1 ≠ p₂.1 := fun h1 => hpne (Prod.ext h1 hp2eq)
      exact hmeet_pairs p₁.1 (hYC_sub (hP_sub p₁ hp₁).1) (w_req p₁) (hwreq_ok p₁ hp₁).1
        p₂.1 (hYC_sub (hP_sub p₂ hp₂).1) (w_req p₂) (hwreq_ok p₂ hp₂).1 hp1ne (hwreq_col p₁ hp₁ p₂ hp₂ hpne hp2eq) hmeet
    · have hna : (¬ ∃ y ∈ Y_C, a = a1_of y) ∧ (¬ ∃ y ∈ Y_C, a = a2_of y) ∧ (¬ ∃ y ∈ Y_C, a = e1_of y) ∧
          (¬ ∃ y ∈ Y_C, a = e2_of y) ∧ (¬ ∃ p ∈ P_req, a = ereq_of p) := by
        refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨p, hp, h⟩ => ?_⟩
        · rw [h, hd1_a1 y hy] at haq; dsimp only [c1_of] at haq; omega
        · rw [h, hd1_a2 y hy] at haq; dsimp only [c2_of] at haq; omega
        · rw [h, hd1_e1 y hy] at haq; dsimp only [c1_of] at haq; omega
        · rw [h, hd1_e2 y hy] at haq; dsimp only [c2_of] at haq; omega
        · rw [h, hd1_req p hp] at haq; dsimp only [c1_of] at haq; omega
      have hnc : (¬ ∃ y ∈ Y_C, c = a1_of y) ∧ (¬ ∃ y ∈ Y_C, c = a2_of y) ∧ (¬ ∃ y ∈ Y_C, c = e1_of y) ∧
          (¬ ∃ y ∈ Y_C, c = e2_of y) ∧ (¬ ∃ p ∈ P_req, c = ereq_of p) := by
        refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨y, hy, h⟩ => ?_, fun ⟨p, hp, h⟩ => ?_⟩
        · rw [h, hd1_a1 y hy] at hcq; dsimp only [c1_of] at hcq; omega
        · rw [h, hd1_a2 y hy] at hcq; dsimp only [c2_of] at hcq; omega
        · rw [h, hd1_e1 y hy] at hcq; dsimp only [c1_of] at hcq; omega
        · rw [h, hd1_e2 y hy] at hcq; dsimp only [c2_of] at hcq; omega
        · rw [h, hd1_req p hp] at hcq; dsimp only [c1_of] at hcq; omega
      dsimp only [d1] at hv
      rw [dif_neg hna.1, dif_neg hna.2.1, dif_neg hna.2.2.1, dif_neg hna.2.2.2.1, dif_neg hna.2.2.2.2,
          dif_neg hnc.1, dif_neg hnc.2.1, dif_neg hnc.2.2.1, dif_neg hnc.2.2.2.1, dif_neg hnc.2.2.2.2] at hv
      exact hd0 a haF0 c hcF0 hne hmeet (Fin.ext hv)
  have hdeg_extra : ∀ e ∈ (F \ M) \ F_init, ((F \ M).filter (fun a => a ≠ e ∧ (e ∩ a).Nonempty)).card < n - 1 := by
    intro e he
    obtain ⟨heFM, he_notI⟩ := Finset.mem_sdiff.mp he
    obtain ⟨heF, he_notM⟩ := Finset.mem_sdiff.mp heFM
    have he_notF0 : e ∉ F0 := fun h0 => he_notI (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h0, he_notM⟩))
    have he_hitC0 : ¬ Disjoint e C0 := fun hd => he_notF0 (Finset.mem_filter.mpr ⟨heF, hd⟩)
    rw [Finset.not_disjoint_iff] at he_hitC0
    obtain ⟨y, hye, hyC⟩ := he_hitC0
    have hyU := (Finset.mem_filter.mp hyC).1; have hyhit := (Finset.mem_filter.mp hyC).2.1; have hyT := (Finset.mem_filter.mp hyC).2.2
    have he2U : (e ∩ U).card = 2 := (T_card_eq_u_sub_one_iff hlin hcov hyU).mp hyT e (Finset.mem_filter.mpr ⟨heF, hye⟩)
    have he_disjB : Disjoint e B := Finset.disjoint_left.mpr fun x hxe hxB => by
      have hpos : 0 < hitB_of F B y := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hye, ⟨x, Finset.mem_inter.mpr ⟨hxe, hxB⟩⟩⟩⟩
      omega
    have he2 : e.card = 2 := by
      have h1 : (e ∩ B).card + (e ∩ U).card = e.card := block_inter_B_add_inter_U B e
      have h0 : (e ∩ B).card = 0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp he_disjB); omega
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (show 0 < (e.erase y).card by rw [Finset.card_erase_of_mem hye]; omega)
    obtain ⟨hwy, hwe⟩ := Finset.mem_erase.mp hw_er
    have hwU : w ∈ U := mem_U_iff.mpr (Finset.disjoint_left.mp he_disjB hwe)
    have he_eq : e = {y, w} := by
      have hsub : ({y, w} : Finset (Fin n)) ⊆ e := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl; exact hye; exact hwe
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hwy.symm]; omega)).symm
    have hsub : (F \ M).filter (fun a => a ≠ e ∧ (e ∩ a).Nonempty) ⊆
        ((F \ M).filter (fun a => y ∈ a)).erase e ∪ ((F \ M).filter (fun a => w ∈ a)).erase e := by
      intro a ha; obtain ⟨haFM, hane, ⟨z, hz⟩⟩ := Finset.mem_filter.mp ha
      obtain ⟨hze, hza⟩ := Finset.mem_inter.mp hz; rw [he_eq] at hze
      simp only [Finset.mem_insert, Finset.mem_singleton] at hze
      rcases hze with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hane, Finset.mem_filter.mpr ⟨haFM, hza⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hane, Finset.mem_filter.mpr ⟨haFM, hza⟩⟩)
    have hRy_le : ((F \ M).filter (fun a => y ∈ a)).card ≤ U.card - 2 := by
      obtain ⟨m0, hmM, hym⟩ := mem_Vcov_iff.mp (hC0_cov hyC)
      have hmT : m0 ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
      have hs : (F \ M).filter (fun a => y ∈ a) ⊆ (T_of F y).erase m0 := fun a ha => by
        obtain ⟨haFM, hya⟩ := Finset.mem_filter.mp ha; obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
        exact Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩
      have h1 := Finset.card_le_card hs; have h2 := Finset.card_erase_add_one hmT
      change (T_of F y).card = U.card - 1 at hyT; omega
    have hRw_le : ((F \ M).filter (fun a => w ∈ a)).card ≤ U.card - 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans (deg_LU_u_le hlin hcov hwU)
    have he_in_y : e ∈ (F \ M).filter (fun a => y ∈ a) := Finset.mem_filter.mpr ⟨heFM, hye⟩
    have he_in_w : e ∈ (F \ M).filter (fun a => w ∈ a) := Finset.mem_filter.mpr ⟨heFM, hwe⟩
    have h1 := Finset.card_erase_add_one he_in_y; have h2 := Finset.card_erase_add_one he_in_w
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  let es := ((F \ M) \ F_init).toList
  have hes_eq : F_init ∪ es.toFinset = F \ M := by
    ext a; simp only [Finset.mem_union, List.mem_toFinset, es, Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun h1 => Finset.mem_sdiff.mp (hFinit_sub h1)) (fun h2 => h2.1),
      fun h => by by_cases hi : a ∈ F_init; exact Or.inl hi; exact Or.inr ⟨h, hi⟩⟩
  have hdeg_es : ∀ e ∈ es, (((F_init ∪ es.toFinset).erase e).filter (fun a => (a ∩ e).Nonempty)).card < n - 1 := by
    intro e he; have he' : e ∈ (F \ M) \ F_init := Finset.mem_toList.mp he; rw [hes_eq]
    have hsub : ((F \ M).erase e).filter (fun a => (a ∩ e).Nonempty) ⊆
        (F \ M).filter (fun a => a ≠ e ∧ (e ∩ a).Nonempty) := fun a ha => by
      obtain ⟨haer, hmeet⟩ := Finset.mem_filter.mp ha; obtain ⟨hane, haFM⟩ := Finset.mem_erase.mp haer
      exact Finset.mem_filter.mpr ⟨haFM, hane, by rwa [Finset.inter_comm]⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (hdeg_extra e he')
  obtain ⟨d, hd_agree, hd_prop_u⟩ := greedy_color_extra_blocks F_init d1 hd1_prop es
    (Finset.nodup_toList _) (fun e he => (Finset.mem_sdiff.mp (Finset.mem_toList.mp he)).2) hdeg_es
  have hd_prop : ∀ a ∈ F \ M, ∀ c ∈ F \ M, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by rw [← hes_eq]; exact hd_prop_u
  refine ⟨d, hd_prop, ?_, ?_⟩
  · intro y hy
    have ha1_in : a1_of y ∈ F_init := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha1_F0 y hy, ha1_notM y hy⟩)
    have ha2_in : a2_of y ∈ F_init := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha2_F0 y hy, ha2_notM y hy⟩)
    have he1_in : e1_of y ∈ F_init := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
    have he2_in : e2_of y ∈ F_init := Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
    refine ⟨c1_of y hy, c2_of y hy, fun heq => by have := congrArg Fin.val heq; dsimp only [c1_of, c2_of] at this; omega, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨a1_of y, Finset.mem_filter.mpr ⟨hFinit_sub ha1_in, (Finset.mem_filter.mp (hspec y hy).1).2⟩, (hd_agree _ ha1_in).trans (hd1_a1 y hy)⟩
    · exact Finset.mem_image.mpr ⟨e1_of y, Finset.mem_filter.mpr ⟨hFinit_sub he1_in, Finset.mem_insert_self _ _⟩, (hd_agree _ he1_in).trans (hd1_e1 y hy)⟩
    · exact Finset.mem_image.mpr ⟨a2_of y, Finset.mem_filter.mpr ⟨hFinit_sub ha2_in, (Finset.mem_filter.mp (hspec y hy).2.1).2⟩, (hd_agree _ ha2_in).trans (hd1_a2 y hy)⟩
    · exact Finset.mem_image.mpr ⟨e2_of y, Finset.mem_filter.mpr ⟨hFinit_sub he2_in, Finset.mem_insert_self _ _⟩, (hd_agree _ he2_in).trans (hd1_e2 y hy)⟩
  · intro p hp
    have hp2Y := (hP_sub p hp).2.1
    have ha1_in : a1_of p.2 ∈ F_init := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha1_F0 p.2 hp2Y, ha1_notM p.2 hp2Y⟩)
    have her_in : ereq_of p ∈ F_init := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    exact ⟨c1_of p.2 hp2Y,
      Finset.mem_image.mpr ⟨a1_of p.2, Finset.mem_filter.mpr ⟨hFinit_sub ha1_in, (Finset.mem_filter.mp (hspec p.2 hp2Y).1).2⟩, (hd_agree _ ha1_in).trans (hd1_a1 p.2 hp2Y)⟩,
      Finset.mem_image.mpr ⟨ereq_of p, Finset.mem_filter.mpr ⟨hFinit_sub her_in, Finset.mem_insert_self _ _⟩, (hd_agree _ her_in).trans (hd1_req p hp)⟩⟩

set_option maxHeartbeats 1600000 in
/-- Unified 2-rank Galvin orientation for general `Db = K` and arbitrary `m ≥ 0`, `M = max m (K - 2)`. -/
private lemma kinf_galvin_step_db {n : ℕ}
    (B U D0 C0 B01 W1 Y_C X_C : Finset (Fin n))
    (G M_C M_D M_1 G'' : Finset (Fin n × Fin n))
    (φ : Fin n → Fin n) (X Y : ℕ → Finset (Fin n)) (m K : ℕ)
    (c'' : Fin n × Fin n → Fin (B.card - 2))
    (R : Fin n → Finset (Finset (Fin n))) (d : Finset (Fin n) → Fin (n - 1))
    (Tcard : Fin n → ℕ)
    (hn : 2 ≤ n) (hUn : U.card + B.card = n) (hub : U.card ≤ B.card) (hu3 : 3 ≤ U.card)
    (hK3 : 3 ≤ K) (hM_b : max m (K - 2) + 2 ≤ B.card)
    (hG_sub : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ U)
    (hMC_eq : M_C = C0.image (fun y => (φ y, y)))
    (hMD_eq : M_D = (D0 \ C0).image (fun y => (φ y, y)))
    (hMC_disj_MD : Disjoint M_C M_D)
    (hM1_disj_Mtop : Disjoint M_1 (M_C ∪ M_D))
    (hG''_eq : G'' = (G \ (M_C ∪ M_D)) \ M_1)
    (hM1_col_DW : ∀ e ∈ M_1, e.2 ∈ D0 ∨ e.2 ∈ W1)
    (hMtop_row_le1 : ∀ e ∈ M_C ∪ M_D, ∀ f ∈ M_C ∪ M_D, e.1 = f.1 → e = f)
    (hMtop_col_le1 : ∀ e ∈ M_C ∪ M_D, ∀ f ∈ M_C ∪ M_D, e.2 = f.2 → e = f)
    (hM1_row_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.1 = f.1 → e = f)
    (hM1_col_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.2 = f.2 → e = f)
    (hYC_eq : Y_C = C0.filter (fun y => φ y ∉ B01))
    (hXC_eq : X_C = Y_C.image φ) (hXC_disj_B01 : Disjoint X_C B01)
    (hX_union : (Finset.range m).biUnion X = X_C)
    (hY_eq : ∀ r, Y r = Y_C.filter (fun y => φ y ∈ X r))
    (hc''_prop : ∀ e ∈ G'', ∀ f ∈ G'', e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → c'' e ≠ c'' f)
    (hc''_avoid_X : ∀ r < m, ∀ e ∈ G'', e.1 ∈ X r → (c'' e).val ≠ B.card - 3 - r)
    (hc''_avoid_Bf : ∀ r < K - 2, ∀ e ∈ G'', r + 3 ≤ Tcard e.1 → (c'' e).val ≠ B.card - 3 - r)
    (hdb : ∀ x ∈ B, Tcard x ≤ K)
    (hB01_T : ∀ x ∈ B01, Tcard x ≤ 1)
    (hXC_T2 : ∀ x ∈ X_C, Tcard x = 2)
    (hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * Tcard x ≤ U.card)
    (hcol_G_le : ∀ y ∈ U, (G.filter (fun e => e.2 = y)).card ≤ B.card)
    (hRx_le : ∀ x ∈ B, (R x).card ≤ Tcard x)
    (hRy_le : ∀ y ∈ U,
      (y ∈ C0 → (R y).card ≤ U.card - 2) ∧
      (y ∈ D0 \ C0 → (R y).card ≤ U.card - 3) ∧
      (y ∈ W1 → (R y).card ≤ U.card - 2) ∧
      (R y).card ≤ U.card - 1)
    (hshared2 : ∀ y ∈ Y_C, ∃ c₁ c₂, c₁ ≠ c₂ ∧
      c₁ ∈ (R (φ y)).image d ∧ c₁ ∈ (R y).image d ∧
      c₂ ∈ (R (φ y)).image d ∧ c₂ ∈ (R y).image d)
    (hsharedZ : ∀ r < m - 2, ∀ e ∈ G'', e.2 ∈ (Finset.Ico (r + 2) m).biUnion Y →
      (c'' e).val = B.card - 3 - r →
      e.1 ∈ X_C ∧ ∃ c₁, c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d) :
    ∃ cG : Fin n × Fin n → Fin (n - 1),
      (∀ e ∈ G, cG e ∉ (R e.1).image d ∪ (R e.2).image d) ∧
      (∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → cG e ≠ cG f) := by
  classical
  let Z (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion Y
  have hstage_ex : ∀ x ∈ X_C, ∃ j < m, x ∈ X j := fun x hx => by
    rw [← hX_union] at hx; obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx; exact ⟨j, Finset.mem_range.mp hj, hxj⟩
  let stage (x : Fin n) : ℕ := if h : x ∈ X_C then (hstage_ex x h).choose else 0
  have hstage_spec : ∀ x (hx : x ∈ X_C), stage x < m ∧ x ∈ X (stage x) := fun x hx => by
    dsimp only [stage]; rw [dif_pos hx]; exact (hstage_ex x hx).choose_spec
  have hG_part : ∀ e ∈ G, e ∈ M_C ∨ e ∈ M_D ∨ e ∈ M_1 ∨ e ∈ G'' := fun e heG => by
    by_cases htop : e ∈ M_C ∪ M_D
    · rcases Finset.mem_union.mp htop with hC | hD; exact Or.inl hC; exact Or.inr (Or.inl hD)
    · by_cases h1 : e ∈ M_1
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (by rw [hG''_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨heG, htop⟩, h1⟩)))
  have hG''_lt_BsubT : ∀ e ∈ G'', 2 ≤ Tcard e.1 → (c'' e).val < B.card - Tcard e.1 := by
    intro e heG'' hT2
    have hlt := (c'' e).isLt
    have hxB := (hG_sub e (by rw [hG''_eq] at heG''; exact Finset.sdiff_subset (Finset.sdiff_subset heG''))).1
    have hdbx := hdb e.1 hxB
    by_cases hT3 : 3 ≤ Tcard e.1
    · by_contra hge
      let r := B.card - 3 - (c'' e).val
      have hr_lt : r < K - 2 := by omega
      have hTge : r + 3 ≤ Tcard e.1 := by omega
      have hav := hc''_avoid_Bf r hr_lt e heG'' hTge; omega
    · omega
  let r₁ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_C then (if e.1 ∈ X_C then stage e.1 + 1 else 0)
    else if e ∈ M_D then 2 * B.card
    else if e ∈ M_1 then 2 * B.card + 1
    else (B.card - 2) - (c'' e).val
  let r₂ (e : Fin n × Fin n) : ℕ :=
    if e ∈ M_C then (if e.1 ∈ X_C ∧ 2 ≤ stage e.1 then 2 * (B.card - 2 - stage e.1) + 5 else 2 * B.card)
    else if e ∈ M_D then 0
    else if e ∈ M_1 then 2
    else 2 * (c'' e).val + 4
  have hr₁_MC : ∀ e ∈ M_C, r₁ e = if e.1 ∈ X_C then stage e.1 + 1 else 0 := fun e h => by dsimp only [r₁]; rw [if_pos h]
  have hr₁_MD : ∀ e ∈ M_D, r₁ e = 2 * B.card := fun e h => by
    dsimp only [r₁]; rw [if_neg (Finset.disjoint_right.mp hMC_disj_MD h), if_pos h]
  have hr₁_M1 : ∀ e ∈ M_1, r₁ e = 2 * B.card + 1 := fun e h => by
    have hnot : e ∉ M_C ∪ M_D := Finset.disjoint_left.mp hM1_disj_Mtop h
    rw [Finset.mem_union, not_or] at hnot
    dsimp only [r₁]; rw [if_neg hnot.1, if_neg hnot.2, if_pos h]
  have hr₁_G'' : ∀ e ∈ G'', r₁ e = (B.card - 2) - (c'' e).val := fun e h => by
    rw [hG''_eq] at h
    have hnot1 : e ∉ M_1 := (Finset.mem_sdiff.mp h).2
    have hnotT : e ∉ M_C ∪ M_D := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
    rw [Finset.mem_union, not_or] at hnotT
    dsimp only [r₁]; rw [if_neg hnotT.1, if_neg hnotT.2, if_neg hnot1]
  have hr₂_MC : ∀ e ∈ M_C, r₂ e = if e.1 ∈ X_C ∧ 2 ≤ stage e.1 then 2 * (B.card - 2 - stage e.1) + 5 else 2 * B.card := fun e h => by
    dsimp only [r₂]; rw [if_pos h]
  have hr₂_MD : ∀ e ∈ M_D, r₂ e = 0 := fun e h => by
    dsimp only [r₂]; rw [if_neg (Finset.disjoint_right.mp hMC_disj_MD h), if_pos h]
  have hr₂_M1 : ∀ e ∈ M_1, r₂ e = 2 := fun e h => by
    have hnot : e ∉ M_C ∪ M_D := Finset.disjoint_left.mp hM1_disj_Mtop h
    rw [Finset.mem_union, not_or] at hnot
    dsimp only [r₂]; rw [if_neg hnot.1, if_neg hnot.2, if_pos h]
  have hr₂_G'' : ∀ e ∈ G'', r₂ e = 2 * (c'' e).val + 4 := fun e h => by
    rw [hG''_eq] at h
    have hnot1 : e ∉ M_1 := (Finset.mem_sdiff.mp h).2
    have hnotT : e ∉ M_C ∪ M_D := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
    rw [Finset.mem_union, not_or] at hnotT
    dsimp only [r₂]; rw [if_neg hnotT.1, if_neg hnotT.2, if_neg hnot1]
  have hr₁_inj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e.1 = f.1 → r₁ e ≠ r₁ f := by
    intro e he f hf hne h1 heq
    rcases hG_part e he with heC | heD | he1 | heG <;> rcases hG_part f hf with hfC | hfD | hf1 | hfG
    · exact hne (hMtop_row_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_left _ hfC) h1)
    · exact hne (hMtop_row_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_right _ hfD) h1)
    · rw [hr₁_MC e heC, hr₁_M1 f hf1] at heq; split_ifs at heq with hX
      have := (hstage_spec e.1 hX).1; omega
    · rw [hr₁_MC e heC, hr₁_G'' f hfG] at heq; split_ifs at heq with hX
      · obtain ⟨hs, hxs⟩ := hstage_spec e.1 hX
        have hlt := (c'' f).isLt; have hne_c := hc''_avoid_X (stage e.1) hs f hfG (h1 ▸ hxs); omega
      · have := (c'' f).isLt; omega
    · exact hne (hMtop_row_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_left _ hfC) h1)
    · exact hne (hMtop_row_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_right _ hfD) h1)
    · rw [hr₁_MD e heD, hr₁_M1 f hf1] at heq; omega
    · rw [hr₁_MD e heD, hr₁_G'' f hfG] at heq; have := (c'' f).isLt; omega
    · rw [hr₁_M1 e he1, hr₁_MC f hfC] at heq; split_ifs at heq with hX
      have := (hstage_spec f.1 hX).1; omega
    · rw [hr₁_M1 e he1, hr₁_MD f hfD] at heq; omega
    · exact hne (hM1_row_le1 e he1 f hf1 h1)
    · rw [hr₁_M1 e he1, hr₁_G'' f hfG] at heq; have := (c'' f).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_MC f hfC] at heq; split_ifs at heq with hX
      · obtain ⟨hs, hxs⟩ := hstage_spec f.1 hX
        have hlt := (c'' e).isLt; have hne_c := hc''_avoid_X (stage f.1) hs e heG (h1.symm ▸ hxs); omega
      · have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_MD f hfD] at heq; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_M1 f hf1] at heq; have := (c'' e).isLt; omega
    · rw [hr₁_G'' e heG, hr₁_G'' f hfG] at heq; have := (c'' e).isLt; have := (c'' f).isLt
      exact hc''_prop e heG f hfG hne (Or.inl h1) (Fin.ext (by omega))
  have hr₂_inj : ∀ e ∈ G, ∀ f ∈ G, e ≠ f → e.2 = f.2 → r₂ e ≠ r₂ f := by
    intro e he f hf hne h2 heq
    rcases hG_part e he with heC | heD | he1 | heG <;> rcases hG_part f hf with hfC | hfD | hf1 | hfG
    · exact hne (hMtop_col_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_left _ hfC) h2)
    · exact hne (hMtop_col_le1 e (Finset.mem_union_left _ heC) f (Finset.mem_union_right _ hfD) h2)
    · rw [hr₂_MC e heC, hr₂_M1 f hf1] at heq; split_ifs at heq with hX
      · have := (hstage_spec e.1 hX.1).1; omega
      · omega
    · rw [hr₂_MC e heC, hr₂_G'' f hfG] at heq; split_ifs at heq with hX
      · omega
      · have := (c'' f).isLt; omega
    · exact hne (hMtop_col_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_left _ hfC) h2)
    · exact hne (hMtop_col_le1 e (Finset.mem_union_right _ heD) f (Finset.mem_union_right _ hfD) h2)
    · rw [hr₂_MD e heD, hr₂_M1 f hf1] at heq; omega
    · rw [hr₂_MD e heD, hr₂_G'' f hfG] at heq; omega
    · rw [hr₂_M1 e he1, hr₂_MC f hfC] at heq; split_ifs at heq with hX
      · have := (hstage_spec f.1 hX.1).1; omega
      · omega
    · rw [hr₂_M1 e he1, hr₂_MD f hfD] at heq; omega
    · exact hne (hM1_col_le1 e he1 f hf1 h2)
    · rw [hr₂_M1 e he1, hr₂_G'' f hfG] at heq; omega
    · rw [hr₂_G'' e heG, hr₂_MC f hfC] at heq; split_ifs at heq with hX
      · omega
      · have := (c'' e).isLt; omega
    · rw [hr₂_G'' e heG, hr₂_MD f hfD] at heq; omega
    · rw [hr₂_G'' e heG, hr₂_M1 f hf1] at heq; omega
    · rw [hr₂_G'' e heG, hr₂_G'' f hfG] at heq
      exact hc''_prop e heG f hfG hne (Or.inr h2) (Fin.ext (by omega))
  let lists (e : Fin n × Fin n) : Finset (Fin (n - 1)) := Finset.univ \ ((R e.1).image d ∪ (R e.2).image d)
  have hlists_ge : ∀ e ∈ G, (n - 1) - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_le ((R e.1).image d) ((R e.2).image d)
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hlists_shared1 : ∀ e ∈ G,
      (∃ c₁, c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d) →
      (n - 1) + 1 - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _ ⟨c₁, hc11, hc12⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_add_card_inter ((R e.1).image d) ((R e.2).image d)
    have hi : 1 ≤ (((R e.1).image d) ∩ ((R e.2).image d)).card := Finset.card_pos.mpr ⟨c₁, Finset.mem_inter.mpr ⟨hc11, hc12⟩⟩
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hlists_shared2 : ∀ e ∈ G,
      (∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d ∧
        c₂ ∈ (R e.1).image d ∧ c₂ ∈ (R e.2).image d) →
      (n - 1) + 2 - (R e.1).card - (R e.2).card ≤ (lists e).card := by
    intro e _ ⟨c₁, c₂, hne, hc11, hc12, hc21, hc22⟩
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ((R e.1).image d ∪ (R e.2).image d))
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := Finset.card_union_add_card_inter ((R e.1).image d) ((R e.2).image d)
    have hsub : ({c₁, c₂} : Finset (Fin (n - 1))) ⊆ ((R e.1).image d) ∩ ((R e.2).image d) := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact Finset.mem_inter.mpr ⟨hc11, hc12⟩; exact Finset.mem_inter.mpr ⟨hc21, hc22⟩
    have hi : 2 ≤ (((R e.1).image d) ∩ ((R e.2).image d)).card :=
      (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have h3 : ((R e.1).image d).card ≤ (R e.1).card := Finset.card_image_le
    have h4 : ((R e.2).image d).card ≤ (R e.2).card := Finset.card_image_le
    dsimp only [lists]; omega
  have hout_split : ∀ e ∈ G,
      (G.filter (directs₂ r₁ r₂ e)).card ≤
      (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card +
      (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card := by
    intro e _
    have hsub : G.filter (directs₂ r₁ r₂ e) ⊆
        G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ∪ G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) := by
      intro f hf; obtain ⟨hfG, hd⟩ := Finset.mem_filter.mp hf
      rcases hd with ⟨h1, hlt⟩ | ⟨h2, hlt⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfG, h1.symm, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG, h2.symm, hlt⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hout_lt : ∀ e ∈ G, (G.filter (directs₂ r₁ r₂ e)).card < (lists e).card := by
    intro e heG
    obtain ⟨hxB, hyU⟩ := hG_sub e heG
    have hRx := hRx_le e.1 hxB; have hdbx := hdb e.1 hxB
    have ⟨hRyC, hRyDC, hRyW1, hRyAll⟩ := hRy_le e.2 hyU
    have hsplit := hout_split e heG
    rcases hG_part e heG with heC | heD | he1 | heG''
    · -- Case 1: e ∈ M_C
      obtain ⟨y, hyC, heq⟩ := Finset.mem_image.mp (hMC_eq ▸ heC)
      have he1 : e.1 = φ y := congrArg Prod.fst heq.symm
      have he2 : e.2 = y := congrArg Prod.snd heq.symm
      have hRy := hRyC (he2 ▸ hyC)
      by_cases hxXC : e.1 ∈ X_C
      · set j := stage e.1
        have hj_lt : j < m := (hstage_spec e.1 hxXC).1
        have hTx2 : Tcard e.1 = 2 := hXC_T2 e.1 hxXC
        have hxB01 : e.1 ∉ B01 := Finset.disjoint_left.mp hXC_disj_B01 hxXC
        have hyYC : y ∈ Y_C := by rw [hYC_eq]; exact Finset.mem_filter.mpr ⟨hyC, he1 ▸ hxB01⟩
        have hsh := hshared2 y hyYC; rw [← he1, ← he2] at hsh
        have hL := hlists_shared2 e heG hsh
        have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤ j := by
          rw [hr₁_MC e heC, if_pos hxXC]
          let S := (G.filter (fun f => f.1 = e.1 ∧ r₁ f < j + 1)).image r₁
          have hcard : S.card = (G.filter (fun f => f.1 = e.1 ∧ r₁ f < j + 1)).card :=
            Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq' => by
              have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁)
              have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
              by_contra hne; exact hr₁_inj f₁ h1.1 f₂ h2.1 hne (h1.2.1.trans h2.2.1.symm) heq'
          have hsub : S ⊆ Finset.Ico 1 (j + 1) := fun t ht => by
            obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
            rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
            · have := hMtop_row_le1 f (Finset.mem_union_left _ hfC) e (Finset.mem_union_left _ heC) hf1
              subst this; rw [hr₁_MC f hfC, if_pos hxXC] at hlt; omega
            · rw [hr₁_MD f hfD] at hlt; omega
            · rw [hr₁_M1 f hf1'] at hlt; omega
            · rw [hr₁_G'' f hfG'] at hlt ⊢; have := (c'' f).isLt; exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
          rw [← hcard]; exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
        by_cases hj2 : 2 ≤ j
        · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - j := by
            rw [hr₂_MC e heC, if_pos ⟨hxXC, hj2⟩]
            change (G.filter (fun f => f.2 = e.2 ∧ r₂ f < 2 * (B.card - 2 - j) + 5)).card ≤ B.card - j
            have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < 2 * (B.card - 2 - j) + 5) ⊆
                M_1.filter (fun f => f.2 = e.2) ∪ G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j) := by
              intro f hf; obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
              rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
              · have := hMtop_col_le1 f (Finset.mem_union_left _ hfC) e (Finset.mem_union_left _ heC) hf2
                subst this; rw [hr₂_MC f hfC, if_pos ⟨hxXC, hj2⟩] at hlt; omega
              · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD)
                dsimp only at hf2; exact ((Finset.mem_sdiff.mp hz).2 (hf2 ▸ he2 ▸ hyC)).elim
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩)
              · rw [hr₂_G'' f hfG'] at hlt; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
            have hM1_le : (M_1.filter (fun f => f.2 = e.2)).card ≤ 1 :=
              Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
                hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
                  ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
            have hG''_le : (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j)).card ≤ B.card - 1 - j := by
              let S := (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j)).image (fun f => (c'' f).val)
              have hcard : S.card = (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < B.card - 1 - j)).card :=
                Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq' => by
                  have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁); have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
                  by_contra hne; exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inr (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq')
              rw [← hcard]
              have hI : S ⊆ Finset.range (B.card - 1 - j) := fun k hk => by
                obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
              exact (Finset.card_le_card hI).trans (by rw [Finset.card_range])
            have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
          omega
        · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - 1 := by
            have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆ (G.filter (fun f => f.2 = e.2)).erase e :=
              fun f hf => by
                obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
                exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h2⟩⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.2 = e.2))
            have hcol := hcol_G_le e.2 hyU; omega
          omega
      · have hxB01 : e.1 ∈ B01 := by
          by_contra hnot
          have : e.1 ∈ X_C := by
            rw [hXC_eq, hYC_eq]; exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyC, he1 ▸ hnot⟩, he1.symm⟩
          exact hxXC this
        have hTx1 : Tcard e.1 ≤ 1 := hB01_T e.1 hxB01
        have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card = 0 := by
          rw [hr₁_MC e heC, if_neg hxXC]
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
        have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ B.card - 1 := by
          have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆ (G.filter (fun f => f.2 = e.2)).erase e :=
            fun f hf => by
              obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
              exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h2⟩⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.2 = e.2))
          have hcol := hcol_G_le e.2 hyU; omega
        have hL := hlists_ge e heG; omega
    · -- Case 2: e ∈ M_D
      have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
        rw [hr₂_MD e heD]; exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => by omega)
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card + 2 * Tcard e.1 ≤ U.card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.1 = e.1))
        have hrow := hrow_G_bound e.1 hxB; omega
      obtain ⟨y, hyDC, heq⟩ := Finset.mem_image.mp (hMD_eq ▸ heD)
      have hRy := hRyDC ((congrArg Prod.snd heq.symm) ▸ hyDC); have hL := hlists_ge e heG; omega
    · -- Case 3: e ∈ M_1
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card + 2 * Tcard e.1 ≤ U.card - 1 := by
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e) ⊆ (G.filter (fun f => f.1 = e.1)).erase e :=
          fun f hf => by
            obtain ⟨hfG, h1, hlt⟩ := Finset.mem_filter.mp hf
            exact Finset.mem_erase.mpr ⟨fun h => by rw [h] at hlt; omega, Finset.mem_filter.mpr ⟨hfG, h1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨heG, rfl⟩ : e ∈ G.filter (fun f => f.1 = e.1))
        have hrow := hrow_G_bound e.1 hxB; omega
      have hL := hlists_ge e heG
      by_cases hyDC : e.2 ∈ D0 \ C0
      · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card ≤ 1 := by
          rw [hr₂_M1 e he1]
          have hsub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < 2) ⊆ M_D.filter (fun f => f.2 = e.2) := by
            intro f hf; obtain ⟨hfG, h2, hlt⟩ := Finset.mem_filter.mp hf
            rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
            · rw [hr₂_MC f hfC] at hlt; split_ifs at hlt with hX
              · have := (hstage_spec f.1 hX.1).1; omega
              · omega
            · exact Finset.mem_filter.mpr ⟨hfD, h2⟩
            · rw [hr₂_M1 f hf1] at hlt; omega
            · rw [hr₂_G'' f hfG'] at hlt; omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_col_le1 f₁ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₁).1)
              f₂ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm))
        have hRy := hRyDC hyDC; omega
      · have hout2 : (G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e)).card = 0 := by
          rw [hr₂_M1 e he1]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfG ⟨h2, hlt⟩ => ?_)
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · rw [hr₂_MC f hfC] at hlt; split_ifs at hlt with hX
            · have := (hstage_spec f.1 hX.1).1; omega
            · omega
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD); exact hyDC (h2 ▸ hy)
          · rw [hr₂_M1 f hf1] at hlt; omega
          · rw [hr₂_G'' f hfG'] at hlt; omega
        have hRy : (R e.2).card ≤ U.card - 2 := by
          rcases hM1_col_DW e he1 with hyD | hyW
          · by_cases hyC : e.2 ∈ C0; exact hRyC hyC; exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
          · exact hRyW1 hyW
        omega
    · -- Case 4: e ∈ G''
      set t := (c'' e).val
      have ht_lt : t < B.card - 2 := (c'' e).isLt
      have hout1 : (G.filter (fun f => f.1 = e.1 ∧ r₁ f < r₁ e)).card ≤
          if e.1 ∈ B01 then (B.card - 2) - t else (B.card - 1 - Tcard e.1) - t := by
        rw [hr₁_G'' e heG'']
        change (G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t)).card ≤ _
        let S := (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).image (fun f => (c'' f).val)
        have hS_eq : S.card = (G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val)).card :=
          Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => by
            have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁); have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
            by_contra hne; exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inl (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq)
        have hsub : G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t) ⊆
            M_C.filter (fun f => f.1 = e.1) ∪ G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val) := by
          intro f hf; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
          rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfC, hf1⟩)
          · rw [hr₁_MD f hfD] at hlt; omega
          · rw [hr₁_M1 f hf1'] at hlt; omega
          · rw [hr₁_G'' f hfG'] at hlt; have := (c'' f).isLt
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf1, by omega⟩)
        have hMC_le : (M_C.filter (fun f => f.1 = e.1)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_row_le1 f₁ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₁).1)
              f₂ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases hxB01 : e.1 ∈ B01
        · rw [if_pos hxB01]
          have hS_le : S.card ≤ (B.card - 3) - t := by
            have hI : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
              obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
              exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, (c'' f).isLt⟩
            exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
          omega
        · rw [if_neg hxB01]
          by_cases hxXC : e.1 ∈ X_C
          · have hTx2 : Tcard e.1 = 2 := hXC_T2 e.1 hxXC
            obtain ⟨hs, hxs⟩ := hstage_spec e.1 hxXC
            have ht_ne : t ≠ B.card - 3 - stage e.1 := hc''_avoid_X (stage e.1) hs e heG'' hxs
            by_cases hgt : B.card - 3 - stage e.1 < t
            · have hsub' : G.filter (fun f => f.1 = e.1 ∧ r₁ f < (B.card - 2) - t) ⊆
                  G''.filter (fun f => f.1 = e.1 ∧ t < (c'' f).val) := by
                intro f hf; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
                rcases hG_part f hfG with hfC | hfD | hf1' | hfG'
                · rw [hr₁_MC f hfC, if_pos (hf1.symm ▸ hxXC), hf1] at hlt; omega
                · rw [hr₁_MD f hfD] at hlt; omega
                · rw [hr₁_M1 f hf1'] at hlt; omega
                · rw [hr₁_G'' f hfG'] at hlt; have := (c'' f).isLt; exact Finset.mem_filter.mpr ⟨hfG', hf1, by omega⟩
              have hS_le : S.card ≤ (B.card - 3) - t := by
                have hI : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
                  exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, (c'' f).isLt⟩
                exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
              have hle' := Finset.card_le_card hsub'; omega
            · have hS_le : S.card ≤ (B.card - 4) - t := by
                have hI : S ⊆ (Finset.Ico (t + 1) (B.card - 2)).erase (B.card - 3 - stage e.1) := fun k hk => by
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨hfG, hf1, _⟩ := Finset.mem_filter.mp hf
                  exact Finset.mem_erase.mpr ⟨hc''_avoid_X (stage e.1) hs f hfG (hf1 ▸ hxs), Finset.mem_Ico.mpr ⟨by omega, (c'' f).isLt⟩⟩
                have hmem : B.card - 3 - stage e.1 ∈ Finset.Ico (t + 1) (B.card - 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                have her := Finset.card_erase_add_one hmem; rw [Nat.card_Ico] at her
                have hleI := Finset.card_le_card hI; omega
              omega
          · have hMC0 : (M_C.filter (fun f => f.1 = e.1)).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfC hf1 => by
                obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp (hMC_eq ▸ hfC); dsimp only at hf1
                have : e.1 ∈ X_C := by
                  rw [hXC_eq, hYC_eq]; exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyC, hf1.symm ▸ hxB01⟩, hf1⟩
                exact hxXC this)
            by_cases hT2 : 2 ≤ Tcard e.1
            · have hS_le : S.card ≤ (B.card - 1 - Tcard e.1) - t := by
                have hI : S ⊆ Finset.Ico (t + 1) (B.card - Tcard e.1) := fun k hk => by
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; obtain ⟨hfG, hf1, hlt⟩ := Finset.mem_filter.mp hf
                  have hltf := hG''_lt_BsubT f hfG (hf1.symm ▸ hT2); rw [hf1] at hltf
                  exact Finset.mem_Ico.mpr ⟨by omega, hltf⟩
                have hlte := hG''_lt_BsubT e heG'' hT2
                exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
              omega
            · have hS_le : S.card ≤ (B.card - 3) - t := by
                have hI : S ⊆ Finset.Ico (t + 1) (B.card - 2) := fun k hk => by
                  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk
                  exact Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hf).2.2; omega, (c'' f).isLt⟩
                exact (Finset.card_le_card hI).trans (by rw [Nat.card_Ico]; omega)
              omega
      have hout2_G'' : (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).card ≤ t := by
        let S := (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).image (fun f => (c'' f).val)
        have hcard_eq : S.card = (G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t)).card :=
          Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => by
            have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₁); have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hf₂)
            by_contra hne; exact hc''_prop f₁ h1.1 f₂ h2.1 hne (Or.inr (h1.2.1.trans h2.2.1.symm)) (Fin.ext heq)
        rw [← hcard_eq]
        have hsub : S ⊆ Finset.range t := fun k hk => by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      set r := (B.card - 3) - t
      by_cases hhit : r < m - 2 ∧ e.2 ∈ Z r
      · obtain ⟨hrm2, hyZr⟩ := hhit
        have hyC : e.2 ∈ C0 := by
          obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyZr
          rw [hY_eq j, hYC_eq] at hyj; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyj).1).1
        have hRy := hRyC hyC
        have hout2_sub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆
            (M_C.filter (fun f => f.2 = e.2) ∪ M_1.filter (fun f => f.2 = e.2)) ∪
            G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t) := by
          intro f hf; obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
          rw [hr₂_G'' e heG''] at hlt
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfC, hf2⟩))
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD)
            dsimp only at hf2; exact ((Finset.mem_sdiff.mp hz).2 (hf2 ▸ hyC)).elim
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩))
          · rw [hr₂_G'' f hfG'] at hlt; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
        have hMC_col : (M_C.filter (fun f => f.2 = e.2)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hMtop_col_le1 f₁ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₁).1)
              f₂ (Finset.mem_union_left _ (Finset.mem_filter.mp hf₂).1)
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hM1_col : (M_1.filter (fun f => f.2 = e.2)).card ≤ 1 :=
          Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
            hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
              ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
        have hout2_le := ((Finset.card_le_card hout2_sub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add (Finset.card_union_le _ _) hout2_G'')
        obtain ⟨hxXC, hsh⟩ := hsharedZ r hrm2 e heG'' hyZr (by dsimp only [r]; omega)
        have hTx2 := hXC_T2 e.1 hxXC
        have hx_notB01 : e.1 ∉ B01 := Finset.disjoint_left.mp hXC_disj_B01 hxXC
        have hL := hlists_shared1 e heG hsh
        rw [if_neg hx_notB01] at hout1; omega
      · have hout2_sub : G.filter (fun f => f.2 = e.2 ∧ r₂ f < r₂ e) ⊆
            (M_D.filter (fun f => f.2 = e.2) ∪ M_1.filter (fun f => f.2 = e.2)) ∪
            G''.filter (fun f => f.2 = e.2 ∧ (c'' f).val < t) := by
          intro f hf; obtain ⟨hfG, hf2, hlt⟩ := Finset.mem_filter.mp hf
          rw [hr₂_G'' e heG''] at hlt
          rcases hG_part f hfG with hfC | hfD | hf1 | hfG'
          · rw [hr₂_MC f hfC] at hlt
            split_ifs at hlt with hX
            · obtain ⟨hs, hxs⟩ := hstage_spec f.1 hX.1
              obtain ⟨z, hzC, rfl⟩ := Finset.mem_image.mp (hMC_eq ▸ hfC)
              dsimp only at hf2 hX hlt hs hxs
              have hzYC : z ∈ Y_C := by rw [hYC_eq]; exact Finset.mem_filter.mpr ⟨hzC, Finset.disjoint_left.mp hXC_disj_B01 hX.1⟩
              have hzY : z ∈ Y (stage (φ z)) := by rw [hY_eq]; exact Finset.mem_filter.mpr ⟨hzYC, hxs⟩
              have hrm2 : r < m - 2 := by dsimp only [r]; omega
              have hzZr : e.2 ∈ Z r := hf2 ▸ Finset.mem_biUnion.mpr ⟨stage (φ z), Finset.mem_Ico.mpr ⟨by dsimp only [r]; omega, hs⟩, hzY⟩
              exact (hhit ⟨hrm2, hzZr⟩).elim
            · omega
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfD, hf2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf1, hf2⟩))
          · rw [hr₂_G'' f hfG'] at hlt; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfG', hf2, by omega⟩)
        have hMD_col_le : (M_D.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0 \ C0 then 1 else 0 := by
          by_cases h : e.2 ∈ D0 \ C0
          · rw [if_pos h]
            exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
              hMtop_col_le1 f₁ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₁).1)
                f₂ (Finset.mem_union_right _ (Finset.mem_filter.mp hf₂).1)
                ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
          · rw [if_neg h]
            exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hfD hf2 => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hMD_eq ▸ hfD); exact h (hf2 ▸ hy)))
        have hM1_col_le : (M_1.filter (fun f => f.2 = e.2)).card ≤ if e.2 ∈ D0 ∨ e.2 ∈ W1 then 1 else 0 := by
          by_cases h : e.2 ∈ D0 ∨ e.2 ∈ W1
          · rw [if_pos h]
            exact Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ =>
              hM1_col_le1 f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1
                ((Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm)
          · rw [if_neg h]
            exact Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun f hf1 hf2 =>
              h (hf2 ▸ hM1_col_DW f hf1)))
        have hout2_le := ((Finset.card_le_card hout2_sub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add (Finset.card_union_le _ _) hout2_G'')
        have hL := hlists_ge e heG
        by_cases hxB01 : e.1 ∈ B01
        · have hTx1 : Tcard e.1 ≤ 1 := hB01_T e.1 hxB01
          rw [if_pos hxB01] at hout1
          by_cases hyDC : e.2 ∈ D0 \ C0
          · rw [if_pos hyDC] at hMD_col_le; rw [if_pos (Or.inl (Finset.mem_sdiff.mp hyDC).1)] at hM1_col_le
            have hRy := hRyDC hyDC; omega
          · rw [if_neg hyDC] at hMD_col_le
            by_cases hyDW : e.2 ∈ D0 ∨ e.2 ∈ W1
            · rw [if_pos hyDW] at hM1_col_le
              have hRy : (R e.2).card ≤ U.card - 2 := by
                rcases hyDW with hyD | hyW
                · by_cases hyC : e.2 ∈ C0; exact hRyC hyC; exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
                · exact hRyW1 hyW
              omega
            · rw [if_neg hyDW] at hM1_col_le; omega
        · rw [if_neg hxB01] at hout1
          have hTlt : t < B.card - Tcard e.1 := by
            by_cases hT2 : 2 ≤ Tcard e.1
            · exact hG''_lt_BsubT e heG'' hT2
            · omega
          by_cases hyDC : e.2 ∈ D0 \ C0
          · rw [if_pos hyDC] at hMD_col_le; rw [if_pos (Or.inl (Finset.mem_sdiff.mp hyDC).1)] at hM1_col_le
            have hRy := hRyDC hyDC; omega
          · rw [if_neg hyDC] at hMD_col_le
            by_cases hyDW : e.2 ∈ D0 ∨ e.2 ∈ W1
            · rw [if_pos hyDW] at hM1_col_le
              have hRy : (R e.2).card ≤ U.card - 2 := by
                rcases hyDW with hyD | hyW
                · by_cases hyC : e.2 ∈ C0; exact hRyC hyC; exact (hyDC (Finset.mem_sdiff.mpr ⟨hyD, hyC⟩)).elim
                · exact hRyW1 hyW
              omega
            · rw [if_neg hyDW] at hM1_col_le; omega
  let z0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨cG, hcG_mem, hcG_prop⟩ := color_from_two_ranks G r₁ r₂ z0 hr₁_inj hr₂_inj lists hout_lt
  exact ⟨cG, fun e heG => (Finset.mem_sdiff.mp (hcG_mem e heG)).2, hcG_prop⟩

set_option maxHeartbeats 1600000 in
/-- Unified Branch B wrapper (`close_branchB_db`): closes ANY `(L, B, K)` satisfying `e ≤ #D`,
`2 ≤ #D ∨ B0 = ∅ ∨ u < #b`, per-stage Slack/D0 Hall for `3..K`, proper `q0`-coloring `d0` of `F0` with
`q0 + 2 * (c - e) ≤ n - 1`, and either `c ≤ e` or an unbounded-`k` witness `k`! -/
private lemma close_branchB_db {n q0 : ℕ}
    (L : Finset (Finset (Fin n))) (B : Finset (Fin n))
    (hB : B ∈ L) (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (K : ℕ) (hK3 : 3 ≤ K) (h2B : n ≤ 2 * B.card) (hu7 : 7 ≤ (U_of B).card) (hKu : 2 * K ≤ (U_of B).card)
    (hdb : ∀ x ∈ B, (T_of (LU_of L B) x).card ≤ K)
    (hdeq : ∃ x ∈ B, (T_of (LU_of L B) x).card = K)
    (he_D0 : (B.filter (fun x => (T_of (LU_of L B) x).card ≤ 1)).card ≤ (D0_of (LU_of L B) B).card)
    (hD0_or : 2 ≤ (D0_of (LU_of L B) B).card ∨ (B0_of (LU_of L B) B).card = 0 ∨ (U_of B).card < B.card)
    (hwB : ∀ j ∈ Finset.Icc 3 K,
      (B.filter (fun x => j ≤ (T_of (LU_of L B) x).card)).card ≤
        (B.card - (U_of B).card) + ((U_of B).filter (fun y => j ≤ hitB_of (LU_of L B) B y)).card ∧
      (j ≤ (B.card - (U_of B).card) + ((U_of B).filter (fun y => j ≤ hitB_of (LU_of L B) B y)).card -
        (B.filter (fun x => j ≤ (T_of (LU_of L B) x).card)).card + 1 ∨
       2 * j ≤ (D0_of (LU_of L B) B).card + 2))
    (d0 : Finset (Fin n) → Fin q0)
    (hd0 : ∀ a ∈ (LU_of L B).filter (fun a => Disjoint a (C0_of (LU_of L B) B)),
      ∀ c ∈ (LU_of L B).filter (fun a => Disjoint a (C0_of (LU_of L B) B)),
      a ≠ c → (a ∩ c).Nonempty → d0 a ≠ d0 c)
    (hq_bud : q0 + 2 * ((C0_of (LU_of L B) B).card - (B.filter (fun x => (T_of (LU_of L B) x).card ≤ 1)).card) ≤ n - 1)
    (hkinf : (C0_of (LU_of L B) B).card ≤ (B.filter (fun x => (T_of (LU_of L B) x).card ≤ 1)).card ∨
      ∃ k : ℕ, 4 * k ≤ (U_of B).card - (C0_of (LU_of L B) B).card + 15 ∧
        2 * k ≤ (D0_of (LU_of L B) B).card + 4 ∧
        (C0_of (LU_of L B) B).card - (B.filter (fun x => (T_of (LU_of L B) x).card ≤ 1)).card ≤
          (Finset.Ico 3 k).sum (fun j => (B.card - (U_of B).card) +
            ((U_of B).filter (fun y => j ≤ hitB_of (LU_of L B) B y)).card -
            (B.filter (fun x => j ≤ (T_of (LU_of L B) x).card)).card) ∧
        (k ≤ 5 ∨ ∀ j ∈ Finset.Ico 3 (k - 1), 2 * j ≤ (B.card - (U_of B).card) +
          ((U_of B).filter (fun y => j ≤ hitB_of (LU_of L B) B y)).card -
          (B.filter (fun x => j ≤ (T_of (LU_of L B) x).card)).card)) :
    ∃ c : L → Fin n, ∀ A C : L, A ≠ C → (A.1 ∩ C.1).Nonempty → c A ≠ c C := by
  classical
  set U := U_of B
  set F := LU_of L B
  set G := crossG L B
  set D0 := D0_of F B
  set C0 := C0_of F B
  set B0 := B0_of F B
  set B2 := B2_of F B
  set B01 := B.filter (fun x => (T_of F x).card ≤ 1)
  set Bhigh := B.filter (fun x => 3 ≤ (T_of F x).card)
  set W1 := U.filter (fun y => hitB_of F B y = 1)
  let Bf (r : ℕ) : Finset (Fin n) := B.filter (fun x => r + 3 ≤ (T_of F x).card)
  let Wf (r : ℕ) : Finset (Fin n) := U.filter (fun y => r + 3 ≤ hitB_of F B y)
  let cap (r : ℕ) : ℕ := (B.card - U.card) + (Wf r).card - (Bf r).card
  have hUn : U.card + B.card = n := card_U_add_card_B B
  have hub : U.card ≤ B.card := by omega
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hC0_sub_D0 : C0 ⊆ D0 := fun y hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
  have hD0_sub_U : D0 ⊆ U := Finset.filter_subset _ _
  have hC0_sub_U : C0 ⊆ U := hC0_sub_D0.trans hD0_sub_U
  have hB0_sub_B01 : B0 ⊆ B01 := fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
  have hB01_sub_B : B01 ⊆ B := Finset.filter_subset _ _
  have hBh_sub_B : Bhigh ⊆ B := Finset.filter_subset _ _
  have hB01_disj_Bh : Disjoint B01 Bhigh := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
  have hC0_le_D0 : C0.card ≤ D0.card := Finset.card_le_card hC0_sub_D0
  have hD0_le_U : D0.card ≤ U.card := Finset.card_le_card hD0_sub_U
  -- Step 1: Reserved matching M covering S_all
  have hx2_ex : ∃ x ∈ B, 2 ≤ (T_of F x).card := by
    obtain ⟨x, hxB, hxe⟩ := hdeq; exact ⟨x, hxB, by omega⟩
  have hres := exists_reserved_matching L B hB hlin hcov hx2_ex
    (show 7 ≤ (U_of B).card by exact hu7) hub
  have hcase1 : ∃ M ⊆ F, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (∀ a ∈ M, Disjoint a B) ∧
      U.filter (fun y =>
        (hitB_of F B y = 0 ∧ U.card - 2 ≤ (T_of F y).card) ∨
        (hitB_of F B y = 1 ∧ (T_of F y).card = U.card - 1)) ⊆ Vcov M := by
    rcases hres with h1 | ⟨_, _, _, hD0_B0, _⟩
    · exact h1
    · have hle : B0.card ≤ B01.card := Finset.card_le_card hB0_sub_B01
      change D0.card + 2 ≤ B0.card at hD0_B0; omega
  obtain ⟨M, hMF, hMpd, hMd, hScov⟩ := hcase1
  have hC0_cov : C0 ⊆ Vcov M := fun y hy => by
    obtain ⟨hyU, hy0, hyT⟩ := Finset.mem_filter.mp hy
    change (T_of F y).card = U.card - 1 at hyT
    exact hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, by omega⟩⟩)
  -- Step 2: Top matching φ : D0 → B avoiding Bhigh on C0, plus M_top, M_1 (#D0 = 0, 1, or ≥ 2), G''
  have hC0_Bh_le_B : C0.card + Bhigh.card ≤ B.card := by
    have h3 := (hwB 3 (Finset.mem_Icc.mpr ⟨le_refl _, hK3⟩)).1
    have hdisj : Disjoint D0 (Wf 0) := Finset.disjoint_filter.mpr fun _ _ h0 h3' => by omega
    have hsub : D0 ∪ Wf 0 ⊆ U := Finset.union_subset hD0_sub_U (Finset.filter_subset _ _)
    have hu := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
    change Bhigh.card ≤ (B.card - U.card) + (Wf 0).card at h3; omega
  obtain ⟨φ, hφ_B, hφ_inj, hB01_sub_img, hφ_C0_noBh, hφ_le, hφ_gt⟩ :=
    exists_top_matching_phi_db B B01 Bhigh D0 C0 hB01_sub_B hBh_sub_B hB01_disj_Bh hC0_sub_D0 he_D0 (by omega) hC0_Bh_le_B
  let M_C := C0.image (fun y => (φ y, y))
  let M_D := (D0 \ C0).image (fun y => (φ y, y))
  let M_top := D0.image (fun y => (φ y, y))
  let Y_C := C0.filter (fun y => φ y ∉ B01)
  let X_C := Y_C.image φ
  have hMtop_eq : M_top = M_C ∪ M_D := by
    ext e; simp only [M_top, M_C, M_D, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, hyD, rfl⟩; by_cases hyC : y ∈ C0; exact Or.inl ⟨y, hyC, rfl⟩; exact Or.inr ⟨y, ⟨hyD, hyC⟩, rfl⟩
    · rintro (⟨y, hyC, rfl⟩ | ⟨y, ⟨hyD, _⟩, rfl⟩); exact ⟨y, hC0_sub_D0 hyC, rfl⟩; exact ⟨y, hyD, rfl⟩
  have hMC_disj_MD : Disjoint M_C M_D := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    exact (Finset.mem_sdiff.mp hy₂).2 ((Prod.mk.inj heq).2 ▸ hy₁)
  have hBD0_in_G : ∀ x ∈ B, ∀ y ∈ D0, (x, y) ∈ G := by
    intro x hxB y hyD
    have hyU := (Finset.mem_filter.mp hyD).1; have hy0 := (Finset.mem_filter.mp hyD).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    have hsub : col G y ⊆ B.image (fun z => (z, y)) := fun e he => by
      obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
      exact Finset.mem_image.mpr ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1, Prod.ext rfl he2.symm⟩
    have himg_card : (B.image (fun z => (z, y))).card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    have heq : col G y = B.image (fun z => (z, y)) :=
      Finset.eq_of_subset_of_card_le hsub (by change (col G y).card + hitB_of F B y = B.card at hcol; omega)
    exact (Finset.mem_filter.mp (heq ▸ Finset.mem_image.mpr ⟨x, hxB, rfl⟩ : (x, y) ∈ col G y)).1
  have hMtop_sub_G : M_top ⊆ G := fun e he => by
    obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he; exact hBD0_in_G (φ y) (hφ_B y hyD) y hyD
  have hYC_sub_C0 : Y_C ⊆ C0 := Finset.filter_subset _ _
  have hφ_YC_B2 : ∀ y ∈ Y_C, φ y ∈ B2 := fun y hy => by
    obtain ⟨hyC, hnot⟩ := Finset.mem_filter.mp hy
    have hxB := hφ_B y (hC0_sub_D0 hyC)
    have hnoBh := hφ_C0_noBh y hyC
    have hgt1 : ¬ (T_of F (φ y)).card ≤ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hxB, h⟩)
    have hlt3 : ¬ 3 ≤ (T_of F (φ y)).card := fun h => hnoBh (Finset.mem_filter.mpr ⟨hxB, h⟩)
    exact Finset.mem_filter.mpr ⟨hxB, by omega⟩
  have hφ_YC_inj : Set.InjOn φ Y_C := hφ_inj.mono (hYC_sub_C0.trans hC0_sub_D0)
  have hXC_sub_B : X_C ⊆ B := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ_B y (hC0_sub_D0 (hYC_sub_C0 hy))
  have hXC_sub_D0img : X_C ⊆ D0.image φ := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_image.mpr ⟨y, hC0_sub_D0 (hYC_sub_C0 hy), rfl⟩
  have hXC_disj_B01 : Disjoint X_C B01 := Finset.disjoint_left.mpr fun x hxX hxB01 => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxX; exact (Finset.mem_filter.mp hy).2 hxB01
  have hXC_T2 : ∀ x ∈ X_C, (T_of F x).card = 2 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (hφ_YC_B2 y hy)).2
  have hXC_card : X_C.card = C0.card - B01.card := by
    by_cases hle : C0.card ≤ B01.card
    · have hemp : Y_C = ∅ := Finset.filter_eq_empty_iff.mpr fun y hy hnot => hnot (hφ_le hle (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      rw [show X_C = ∅ by simp [X_C, hemp], Finset.card_empty]; exact (Nat.sub_eq_zero_of_le hle).symm
    · have hsub : B01 ⊆ C0.image φ := hφ_gt (by omega)
      have hXeq : X_C = C0.image φ \ B01 := by
        ext x; simp only [X_C, Y_C, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨y, ⟨h1, h2⟩, h3⟩ => ⟨⟨y, h1, h3⟩, h3 ▸ h2⟩, fun ⟨⟨y, h1, h3⟩, h2⟩ => ⟨y, ⟨h1, h3.symm ▸ h2⟩, h3⟩⟩
      have himg : (C0.image φ).card = C0.card := Finset.card_image_of_injOn (hφ_inj.mono hC0_sub_D0)
      rw [hXeq]; exact Nat.eq_sub_of_add_eq (by rw [← himg]; exact Finset.card_sdiff_add_card_eq_card hsub)
  -- Build M1_D0 (handles D0.card = 0, D0.card = 1, and D0.card ≥ 2!)
  have hM1D0_ex : ∃ (M1_D0 : Finset (Fin n × Fin n)) (R1 : Finset (Fin n)),
      M1_D0 ⊆ G ∧ Disjoint M1_D0 M_top ∧
      R1 ⊆ B ∧ R1.card = D0.card ∧
      (∀ e ∈ M1_D0, e.1 ∈ R1 ∧ e.2 ∈ D0) ∧
      (∀ e ∈ M1_D0, ∀ f ∈ M1_D0, e.1 = f.1 → e = f) ∧
      (∀ e ∈ M1_D0, ∀ f ∈ M1_D0, e.2 = f.2 → e = f) ∧
      (∀ y ∈ D0, ∃ e ∈ M1_D0, e.2 = y) ∧
      (2 ≤ D0.card → R1 = D0.image φ ∧ ∀ x ∈ D0.image φ, ∃ e ∈ M1_D0, e.1 = x) := by
    by_cases hD2 : 2 ≤ D0.card
    · obtain ⟨σ, hσ_mem, hσ_inj⟩ := exists_derangement D0 hD2
      have hσ_surj : D0.image σ = D0 :=
        Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact (hσ_mem z hz).1)
          (by rw [Finset.card_image_of_injOn hσ_inj])
      refine ⟨D0.image (fun y => (φ (σ y), y)), D0.image φ, ?_, ?_, ?_, Finset.card_image_of_injOn hφ_inj, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he; exact hBD0_in_G (φ (σ y)) (hφ_B (σ y) (hσ_mem y hyD).1) y hyD
      · refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
        have h1eq := (Prod.mk.inj heq).1; have h2eq := (Prod.mk.inj heq).2; subst h2eq
        exact (hσ_mem y₂ hy₁).2 (hφ_inj (hσ_mem y₂ hy₁).1 hy₁ h1eq.symm)
      · intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hφ_B y hy
      · intro e he; obtain ⟨y, hyD, rfl⟩ := Finset.mem_image.mp he; exact ⟨Finset.mem_image.mpr ⟨σ y, (hσ_mem y hyD).1, rfl⟩, hyD⟩
      · intro e he f hf h1; obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
        have := hσ_inj hy₁ hy₂ (hφ_inj (hσ_mem y₁ hy₁).1 (hσ_mem y₂ hy₂).1 h1); subst this; rfl
      · intro e he f hf h2; obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf
        dsimp only at h2; subst h2; rfl
      · intro y hyD; exact ⟨(φ (σ y), y), Finset.mem_image.mpr ⟨y, hyD, rfl⟩, rfl⟩
      · intro _; refine ⟨rfl, fun x hx => ?_⟩
        obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y₂, hy₂, hσ2⟩ := Finset.mem_image.mp (hσ_surj.symm ▸ hy₁ : y₁ ∈ D0.image σ)
        exact ⟨(φ (σ y₂), y₂), Finset.mem_image.mpr ⟨y₂, hy₂, rfl⟩, congrArg φ hσ2⟩
    · by_cases hD0 : D0.card = 0
      · have hDe : D0 = ∅ := Finset.card_eq_zero.mp hD0
        refine ⟨∅, ∅, Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.empty_subset _, by simp [hD0],
          by simp, by simp, by simp, by simp [hDe], fun h => by omega⟩
      · have hD1 : D0.card = 1 := by omega
        obtain ⟨y₀, hD_eq⟩ := Finset.card_eq_one.mp hD1
        have hy₀D : y₀ ∈ D0 := hD_eq.symm ▸ Finset.mem_singleton_self y₀
        obtain ⟨x₁, hx₁_er⟩ := Finset.card_pos.mp (show 0 < (B.erase (φ y₀)).card by rw [Finset.card_erase_of_mem (hφ_B y₀ hy₀D)]; omega)
        obtain ⟨hx1_ne, hx1B⟩ := Finset.mem_erase.mp hx₁_er
        refine ⟨{(x₁, y₀)}, {x₁}, ?_, ?_, Finset.singleton_subset_iff.mpr hx1B, by simp [hD1], ?_, ?_, ?_, ?_, fun h => by omega⟩
        · exact Finset.singleton_subset_iff.mpr (hBD0_in_G x₁ hx1B y₀ hy₀D)
        · refine Finset.disjoint_singleton_left.mpr fun hM => ?_
          obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hM
          have : y = y₀ := by rw [hD_eq] at hy; exact Finset.mem_singleton.mp hy
          subst this; exact hx1_ne (Prod.mk.inj heq).1.symm
        · intro e he; rw [Finset.mem_singleton.mp he]; exact ⟨Finset.mem_singleton_self _, hy₀D⟩
        · intro e he f hf _; rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf]
        · intro e he f hf _; rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hf]
        · intro y hy; rw [hD_eq] at hy; rw [Finset.mem_singleton.mp hy]; exact ⟨(x₁, y₀), Finset.mem_singleton_self _, rfl⟩
  obtain ⟨M1_D0, R1, hM1D0_sub_G, hM1D0_disj_Mtop, hR1_sub_B, hR1_card, hM1D0_ends, hM1D0_row, hM1D0_col, hM1D0_covD, hM1D0_ge2⟩ := hM1D0_ex
  let B_rem := B \ R1
  have hBrem_card : B_rem.card = B.card - D0.card := by
    have h := Finset.card_sdiff_add_card_eq_card hR1_sub_B; dsimp only [B_rem]; omega
  have hW1_card_le : W1.card ≤ B_rem.card - 1 := by
    have h3 := (hwB 3 (Finset.mem_Icc.mpr ⟨le_refl _, hK3⟩)).1
    have hBh_pos : 1 ≤ Bhigh.card := Finset.card_pos.mpr (by obtain ⟨x, hxB, hxe⟩ := hdeq; exact ⟨x, Finset.mem_filter.mpr ⟨hxB, by omega⟩⟩)
    change Bhigh.card ≤ (B.card - U.card) + (Wf 0).card at h3
    have hdisj1 : Disjoint D0 W1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
    have hdisj2 : Disjoint (D0 ∪ W1) (Wf 0) := Finset.disjoint_left.mpr fun y h1 h3' => by
      have hge3 := (Finset.mem_filter.mp h3').2
      rcases Finset.mem_union.mp h1 with h0 | h1'
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1').2; omega
    have hsub : (D0 ∪ W1) ∪ Wf 0 ⊆ U := Finset.union_subset (Finset.union_subset hD0_sub_U (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hc1 := Finset.card_union_of_disjoint hdisj1; have hc2 := Finset.card_union_of_disjoint hdisj2
    have hle := Finset.card_le_card hsub; omega
  have hdeg_W1 : ∀ y ∈ W1, W1.card ≤ (B_rem.filter (fun x => (x, y) ∈ G)).card := by
    intro y hyW1
    have hyU := (Finset.mem_filter.mp hyW1).1; have hy1 := (Finset.mem_filter.mp hyW1).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    have htot : (B.filter (fun x => (x, y) ∈ G)).card = (col G y).card := by
      refine Finset.card_bij (fun x _ => (x, y)) (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun e he => by
          obtain ⟨heG, he2⟩ := Finset.mem_filter.mp he
          exact ⟨e.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp heG).1).1, by rwa [← he2]⟩, Prod.ext rfl he2.symm⟩)
    have hmiss : (B \ B.filter (fun x => (x, y) ∈ G)).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G) B)
      change (col G y).card + hitB_of F B y = B.card at hcol; omega
    have hmiss_rem : (B_rem \ B_rem.filter (fun x => (x, y) ∈ G)).card ≤ 1 := by
      refine (Finset.card_le_card (fun x hx => ?_)).trans hmiss
      obtain ⟨hxR, hnot⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxR).1, fun h => hnot (Finset.mem_filter.mpr ⟨hxR, (Finset.mem_filter.mp h).2⟩)⟩
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => (x, y) ∈ G) B_rem); omega
  obtain ⟨f1, hf1_mem, hf1_inj⟩ := greedy_match_into W1 B_rem (fun y x => (x, y) ∈ G) (fun y hy => by convert hdeg_W1 y hy)
  let M1_W1 := W1.image (fun y => (f1 y, y))
  let M_1 := M1_D0 ∪ M1_W1
  have hM1_sub_G : M_1 ⊆ G := Finset.union_subset hM1D0_sub_G
    (fun e he => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he; exact (hf1_mem y hy).2)
  have hM1W1_disj_Mtop : Disjoint M1_W1 M_top := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y₂, hy₂, heq⟩ := Finset.mem_image.mp h2
    have h2eq := (Prod.mk.inj heq).2; have h0 := (Finset.mem_filter.mp hy₂).2
    have h1' := (Finset.mem_filter.mp hy₁).2; rw [← h2eq] at h1'; omega
  have hM1_disj_Mtop : Disjoint M_1 M_top := Finset.disjoint_union_left.mpr ⟨hM1D0_disj_Mtop, hM1W1_disj_Mtop⟩
  have hMtop_row_le1 : ∀ e ∈ M_top, ∀ f ∈ M_top, e.1 = f.1 → e = f := by
    intro e he f hf h1; obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf
    have := hφ_inj hy₁ hy₂ h1; subst this; rfl
  have hMtop_col_le1 : ∀ e ∈ M_top, ∀ f ∈ M_top, e.2 = f.2 → e = f := by
    intro e he f hf h2; obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he; obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf
    dsimp only at h2; subst h2; rfl
  have hM1_row_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.1 = f.1 → e = f := by
    intro e he f hf h1
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact hM1D0_row e he1 f hf1 h1
    · obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      dsimp only at h1; exact ((Finset.mem_sdiff.mp (hf1_mem y₂ hy₂).1).2 (h1 ▸ (hM1D0_ends e he1).1)).elim
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      dsimp only at h1; exact ((Finset.mem_sdiff.mp (hf1_mem y₁ hy₁).1).2 (h1.symm ▸ (hM1D0_ends f hf1).1)).elim
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      have := hf1_inj hy₁ hy₂ h1; subst this; rfl
  have hM1_col_le1 : ∀ e ∈ M_1, ∀ f ∈ M_1, e.2 = f.2 → e = f := by
    intro e he f hf h2
    rcases Finset.mem_union.mp he with he1 | he2 <;> rcases Finset.mem_union.mp hf with hf1 | hf2
    · exact hM1D0_col e he1 f hf1 h2
    · obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hf2
      have h0 := (Finset.mem_filter.mp (hM1D0_ends e he1).2).2; have h1' := (Finset.mem_filter.mp hy₂).2; dsimp only at h2; rw [h2] at h0; omega
    · obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp he2
      have h0 := (Finset.mem_filter.mp (hM1D0_ends f hf1).2).2; have h1' := (Finset.mem_filter.mp hy₁).2; dsimp only at h2; rw [← h2] at h0; omega
    · obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp he2; obtain ⟨y₂, _, rfl⟩ := Finset.mem_image.mp hf2
      dsimp only at h2; subst h2; rfl
  let G'' := (G \ M_top) \ M_1
  have hG''_sub_G : G'' ⊆ G := Finset.sdiff_subset.trans Finset.sdiff_subset
  have hG_sub_BU : ∀ e ∈ G, e.1 ∈ B ∧ e.2 ∈ U := fun e he => Finset.mem_product.mp (Finset.mem_filter.mp he).1
  have hG''_sub : ∀ e ∈ G'', e.1 ∈ B ∧ e.2 ∈ U := fun e he => hG_sub_BU e (hG''_sub_G he)
  have hrow_G_bound : ∀ x ∈ B, (G.filter (fun e => e.1 = x)).card + 2 * (T_of F x).card ≤ U.card := by
    intro x hxB
    have hrow := row_crossG_card hB hlin hcov hxB
    have hsum : 2 * (T_of F x).card ≤ (T_of F x).sum (fun a => (a ∩ U).card) := by
      calc 2 * (T_of F x).card = (T_of F x).sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ (T_of F x).sum (fun a => (a ∩ U).card) := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    change (G.filter (fun e => e.1 = x)).card + (T_of F x).sum (fun a => (a ∩ U).card) = U.card at hrow; omega
  have hrow_in_Mtop_M1 : 2 ≤ D0.card → ∀ x ∈ D0.image φ,
      (G''.filter (fun e => e.1 = x)).card + 2 = (G.filter (fun e => e.1 = x)).card := by
    intro hD2 x hx
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨e₂, he₂M0, he₂1⟩ := (hM1D0_ge2 hD2).2 (φ y₁) (Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩)
    let e₁ := (φ y₁, y₁)
    have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y₁, hy₁, rfl⟩
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_left _ he₂M0
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hM1_disj_Mtop he₂M (h ▸ he₁M)
    have hfilt_eq : G''.filter (fun e => e.1 = φ y₁) = ((G.filter (fun e => e.1 = φ y₁)).erase e₁).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, hn1⟩, hn2⟩, he1⟩; exact ⟨fun h => hn2 (h ▸ he₂M), fun h => hn1 (h ▸ he₁M), heG, he1⟩
      · rintro ⟨hn2, hn1, heG, he1⟩
        exact ⟨⟨⟨heG, fun hM => hn1 (hMtop_row_le1 e hM e₁ he₁M he1)⟩,
          fun hM => hn2 (hM1_row_le1 e hM e₂ he₂M (he1.trans he₂1.symm))⟩, he1⟩
    rw [hfilt_eq]
    have he₁_in : e₁ ∈ G.filter (fun e => e.1 = φ y₁) := Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩
    have he₂_in : e₂ ∈ (G.filter (fun e => e.1 = φ y₁)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he₁_ne_e₂.symm, Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, he₂1⟩⟩
    have h1 := Finset.card_erase_add_one he₂_in; have h2 := Finset.card_erase_add_one he₁_in; omega
  have hrow_G''_le : ∀ x ∈ B, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 2 := by
    intro x hxB
    by_cases hxB0 : x ∈ B0
    · rcases hD0_or with hD2 | hB00 | hu_lt
      · have h1 := hrow_in_Mtop_M1 hD2 x (hB01_sub_img (hB0_sub_B01 hxB0))
        have h2 := hrow_G_bound x hxB; omega
      · have : 0 < B0.card := Finset.card_pos.mpr ⟨x, hxB0⟩; omega
      · obtain ⟨y, hyD, hφy⟩ := Finset.mem_image.mp (hB01_sub_img (hB0_sub_B01 hxB0))
        let e₁ := (x, y)
        have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y, hyD, Prod.ext hφy rfl⟩
        have hsub : G''.filter (fun e => e.1 = x) ⊆ (G.filter (fun e => e.1 = x)).erase e₁ := fun e he => by
          obtain ⟨heG'', he1⟩ := Finset.mem_filter.mp he
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp heG'').1).2 (h ▸ he₁M),
            Finset.mem_filter.mpr ⟨hG''_sub_G heG'', he1⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩ : e₁ ∈ G.filter (fun e => e.1 = x))
        have h3 := hrow_G_bound x hxB; omega
    · have hT1 : 1 ≤ (T_of F x).card := by by_contra h0; exact hxB0 (Finset.mem_filter.mpr ⟨hxB, by omega⟩)
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hG''_sub_G)
      have h2 := hrow_G_bound x hxB; omega
  have hcol_G''_D0 : ∀ y ∈ D0, (G''.filter (fun e => e.2 = y)).card = B.card - 2 := by
    intro y hyD
    have hyU := hD0_sub_U hyD; have hy0 := (Finset.mem_filter.mp hyD).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    let e₁ := (φ y, y)
    obtain ⟨e₂, he₂M0, he₂2⟩ := hM1D0_covD y hyD
    have he₁M : e₁ ∈ M_top := Finset.mem_image.mpr ⟨y, hyD, rfl⟩
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_left _ he₂M0
    have he₁_ne_e₂ : e₁ ≠ e₂ := fun h => Finset.disjoint_left.mp hM1_disj_Mtop he₂M (h ▸ he₁M)
    have hfilt_eq : G''.filter (fun e => e.2 = y) = ((G.filter (fun e => e.2 = y)).erase e₁).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, hn1⟩, hn2⟩, he2⟩; exact ⟨fun h => hn2 (h ▸ he₂M), fun h => hn1 (h ▸ he₁M), heG, he2⟩
      · rintro ⟨hn2, hn1, heG, he2⟩
        exact ⟨⟨⟨heG, fun hM => hn1 (hMtop_col_le1 e hM e₁ he₁M he2)⟩,
          fun hM => hn2 (hM1_col_le1 e hM e₂ he₂M (he2.trans he₂2.symm))⟩, he2⟩
    rw [hfilt_eq]
    have he₁_in : e₁ ∈ G.filter (fun e => e.2 = y) := Finset.mem_filter.mpr ⟨hMtop_sub_G he₁M, rfl⟩
    have he₂_in : e₂ ∈ (G.filter (fun e => e.2 = y)).erase e₁ :=
      Finset.mem_erase.mpr ⟨he₁_ne_e₂.symm, Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, he₂2⟩⟩
    have h1 := Finset.card_erase_add_one he₂_in; have h2 := Finset.card_erase_add_one he₁_in; omega
  have hcol_G''_W1 : ∀ y ∈ W1, (G''.filter (fun e => e.2 = y)).card = B.card - 2 := by
    intro y hyW1
    have hyU := (Finset.mem_filter.mp hyW1).1; have hy1 := (Finset.mem_filter.mp hyW1).2
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    let e₂ := (f1 y, y)
    have he₂M : e₂ ∈ M_1 := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyW1, rfl⟩)
    have hfilt_eq : G''.filter (fun e => e.2 = y) = (G.filter (fun e => e.2 = y)).erase e₂ := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨⟨heG, _⟩, hn2⟩, he2⟩; exact ⟨fun h => hn2 (h ▸ he₂M), heG, he2⟩
      · rintro ⟨hn2, heG, he2⟩
        refine ⟨⟨⟨heG, fun hM => ?_⟩, fun hM => hn2 (hM1_col_le1 e hM e₂ he₂M he2)⟩, he2⟩
        obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp hM; dsimp only at he2; subst he2
        have := (Finset.mem_filter.mp hzD).2; omega
    rw [hfilt_eq]
    have h1 := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hM1_sub_G he₂M, rfl⟩ : e₂ ∈ G.filter (fun e => e.2 = y)); omega
  have hcol_G''_rest : ∀ y ∈ U, y ∉ D0 → y ∉ W1 → (G''.filter (fun e => e.2 = y)).card = B.card - hitB_of F B y := by
    intro y hyU hyD hyW1
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol
    have hfilt_eq : G''.filter (fun e => e.2 = y) = G.filter (fun e => e.2 = y) := by
      ext e; simp only [G'', Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨heG, _⟩, _⟩, he2⟩; exact ⟨heG, he2⟩
      · rintro ⟨heG, he2⟩
        refine ⟨⟨⟨heG, fun hM => ?_⟩, fun hM => ?_⟩, he2⟩
        · obtain ⟨z, hzD, rfl⟩ := Finset.mem_image.mp hM; dsimp only at he2; exact hyD (he2 ▸ hzD)
        · rcases Finset.mem_union.mp hM with h1 | h2
          · exact hyD (he2 ▸ (hM1D0_ends e h1).2)
          · obtain ⟨z, hzW, rfl⟩ := Finset.mem_image.mp h2; dsimp only at he2; exact hyW1 (he2 ▸ hzW)
    rw [hfilt_eq]; omega
  have hcol_G''_le : ∀ y ∈ U, (G''.filter (fun e => e.2 = y)).card ≤ B.card - 2 := by
    intro y hyU
    by_cases hyD : y ∈ D0
    · rw [hcol_G''_D0 y hyD]
    · by_cases hyW1 : y ∈ W1
      · rw [hcol_G''_W1 y hyW1]
      · rw [hcol_G''_rest y hyU hyD hyW1]
        have hge2 : 2 ≤ hitB_of F B y := by
          by_contra hlt
          have h0 : hitB_of F B y ≠ 0 := fun h => hyD (Finset.mem_filter.mpr ⟨hyU, h⟩)
          have h1 : hitB_of F B y ≠ 1 := fun h => hyW1 (Finset.mem_filter.mpr ⟨hyU, h⟩); omega
        omega
  have hrow_D0_miss2 : ∀ x ∈ B, D0.card - 2 ≤ (D0.filter (fun y => (x, y) ∈ G'')).card := by
    intro x hxB
    have hmiss : (D0 \ D0.filter (fun y => (x, y) ∈ G'')).card ≤ 2 := by
      have hsub : D0 \ D0.filter (fun y => (x, y) ∈ G'') ⊆
          (M_top.filter (fun e => e.1 = x)).image Prod.snd ∪ (M_1.filter (fun e => e.1 = x)).image Prod.snd := by
        intro y hy; obtain ⟨hyD, hy_not⟩ := Finset.mem_sdiff.mp hy
        have hxyG : (x, y) ∈ G := hBD0_in_G x hxB y hyD
        have hxy_not : (x, y) ∉ G'' := fun h => hy_not (Finset.mem_filter.mpr ⟨hyD, h⟩)
        by_cases h1 : (x, y) ∈ M_top
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩)
        · have h2 : (x, y) ∈ M_1 := by
            by_contra hn2; exact hxy_not (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxyG, h1⟩, hn2⟩)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h2, rfl⟩, rfl⟩)
      have hc1 : ((M_top.filter (fun e => e.1 = x)).image Prod.snd).card ≤ 1 :=
        Finset.card_image_le.trans (Finset.card_le_one.mpr fun e he f hf =>
          hMtop_row_le1 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
            ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      have hc2 : ((M_1.filter (fun e => e.1 = x)).image Prod.snd).card ≤ 1 :=
        Finset.card_image_le.trans (Finset.card_le_one.mpr fun e he f hf =>
          hM1_row_le1 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1
            ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun y => (x, y) ∈ G'') D0); omega
  -- Step 3: Build dynamic m and partition X 0..X (m-1) uniformly for c ≤ e (m = 0) and c > e (m ≥ 1)!
  have hpart_ex : ∃ (m : ℕ) (X : ℕ → Finset (Fin n)),
      max m (K - 2) + 2 ≤ B.card ∧
      (∀ r < m, X r ⊆ X_C) ∧
      (∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (X r₁) (X r₂)) ∧
      ((Finset.range m).biUnion X = X_C) ∧
      (∀ r ≥ m, X r = ∅) ∧
      (∀ r < m - 1, (Bf r).card + (X r).card = (B.card - U.card) + (Wf r).card) ∧
      (∀ r < max m (K - 2), (Bf r).card + (X r).card ≤ (B.card - U.card) + (Wf r).card) ∧
      (∀ s < m - 2, 2 * s + 4 ≤ X_C.card - (X s).card ∧
        2 * s + 4 ≤ D0.card - X_C.card + (Finset.range (s + 2)).sum (fun r => (X r).card)) ∧
      (∀ s < max m (K - 2), m - 2 ≤ s →
        (Bf s).card + (X s).card + (s + 2) ≤ (B.card - U.card) + (Wf s).card ∨ 2 * s + 4 ≤ D0.card) ∧
      (m ≤ 2 ∨ 2 * (m - 2) + 3 ≤ ((U \ C0).card + 1) / 2) ∧
      (∀ x ∈ X_C, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 6) := by
    have hBf_le_cap : ∀ r : ℕ, (Bf r).card ≤ (B.card - U.card) + (Wf r).card := fun r => by
      by_cases hrK : r + 3 ≤ K
      · exact (hwB (r + 3) (Finset.mem_Icc.mpr ⟨by omega, hrK⟩)).1
      · have hemp : Bf r = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx hge => by have := hdb x hx; omega
        rw [hemp, Finset.card_empty]; omega
    rcases hkinf with hle | ⟨k0, hk4, hkD, hsum_k0, hcap_k0⟩
    · have hXCe : X_C = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨0, fun _ => ∅, by omega, by simp, by simp, by simp [hXCe], fun _ _ => rfl,
        fun r hr => by omega, fun r _ => by simpa using hBf_le_cap r, fun s hs => by omega, ?_, Or.inl (by omega),
        fun x hx => by simp [hXCe] at hx⟩
      intro s hsM _
      have hsK : s + 3 ∈ Finset.Icc 3 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hws := (hwB (s + 3) hsK).2
      have hbf := hBf_le_cap s
      rcases hws with hsl | hd0
      · left; change s + 3 ≤ (B.card - U.card) + (Wf s).card - (Bf s).card + 1 at hsl; simp; omega
      · right; omega
    · by_cases hle : C0.card ≤ B01.card
      · have hXCe : X_C = ∅ := Finset.card_eq_zero.mp (by omega)
        refine ⟨0, fun _ => ∅, by omega, by simp, by simp, by simp [hXCe], fun _ _ => rfl,
          fun r hr => by omega, fun r _ => by simpa using hBf_le_cap r, fun s hs => by omega, ?_, Or.inl (by omega),
          fun x hx => by simp [hXCe] at hx⟩
        intro s hsM _
        have hsK : s + 3 ∈ Finset.Icc 3 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hws := (hwB (s + 3) hsK).2; have hbf := hBf_le_cap s
        rcases hws with hsl | hd0
        · left; change s + 3 ≤ (B.card - U.card) + (Wf s).card - (Bf s).card + 1 at hsl; simp; omega
        · right; omega
      · have hsum_range : ∀ a : ℕ, (Finset.Ico 3 (a + 3)).sum (fun j => (B.card - U.card) +
            (U.filter (fun y => j ≤ hitB_of F B y)).card - (B.filter (fun x => j ≤ (T_of F x).card)).card) =
            (Finset.range a).sum cap := fun a => by
          refine Finset.sum_bij (fun j _ => j - 3) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
            (fun j₁ h1 j₂ h2 heq => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
            (fun r hr => ⟨r + 3, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
            (fun j hj => by have := Finset.mem_Ico.mp hj; dsimp only [cap, Bf, Wf]; congr 1 <;> congr 1 <;> congr 1 <;> ext _ <;> simp [show j - 3 + 3 = j by omega])
        have hk0_ge4 : 4 ≤ k0 := by
          by_contra hlt
          have hemp : Finset.Ico 3 k0 = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hemp, Finset.sum_empty] at hsum_k0; omega
        have hm_ex : ∃ m, m ≤ k0 - 3 ∧ X_C.card ≤ (Finset.range m).sum cap := by
          refine ⟨k0 - 3, le_refl _, ?_⟩
          rw [← hsum_range (k0 - 3), show k0 - 3 + 3 = k0 by omega]; rw [hXC_card]; exact hsum_k0
        let m := Nat.find hm_ex
        have hm_spec : m ≤ k0 - 3 ∧ X_C.card ≤ (Finset.range m).sum cap := Nat.find_spec hm_ex
        have hm_ge1 : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          rw [hm0, Finset.range_zero, Finset.sum_empty] at hm_spec; omega
        have hm_prev : (Finset.range (m - 1)).sum cap < X_C.card := by
          by_contra hge; exact Nat.find_min hm_ex (by omega : m - 1 < m) ⟨by omega, by omega⟩
        obtain ⟨X, hX_sub, hX_disj, hX_union, hX_eq_cap, hX_emp, hX_last⟩ :=
          partition_finset_by_caps X_C cap m hm_ge1 hm_prev hm_spec.2
        have hD0_ge_2m2 : 2 * m + 2 ≤ D0.card := by omega
        have hU0_room : m ≤ 2 ∨ 2 * (m - 2) + 3 ≤ ((U \ C0).card + 1) / 2 := by
          by_cases hm2 : m ≤ 2
          · exact Or.inl hm2
          · right
            have hsd := Finset.card_sdiff_add_card_eq_card hC0_sub_U
            have h4m : 4 * m ≤ U.card - C0.card + 3 := by omega
            omega
        have hrow_XC : ∀ x ∈ X_C, (G''.filter (fun e => e.1 = x)).card ≤ B.card - 6 := fun x hx => by
          have h1 := hrow_in_Mtop_M1 (by omega) x (hXC_sub_D0img hx)
          have h2 := hrow_G_bound x (hXC_sub_B hx); have h3 := hXC_T2 x hx; omega
        refine ⟨m, X, by omega, hX_sub, hX_disj, hX_union, hX_emp, ?_, ?_, ?_, ?_, hU0_room, hrow_XC⟩
        · intro r hr; have h1 := hX_eq_cap r hr; have h2 := hBf_le_cap r; dsimp only [cap] at h1; omega
        · intro r hr
          by_cases hlt : r < m - 1
          · have h1 := hX_eq_cap r hlt; have h2 := hBf_le_cap r; dsimp only [cap] at h1; omega
          · by_cases heq : r = m - 1
            · subst heq; have h2 := hBf_le_cap (m - 1); dsimp only [cap] at hX_last; omega
            · rw [hX_emp r (by omega), Finset.card_empty, add_zero]; exact hBf_le_cap r
        · intro s hsm2
          have h6k0 : ¬ k0 ≤ 5 := by omega
          have h2j := hcap_k0.resolve_left h6k0
          have hcap_ge : ∀ r < m - 1, 2 * (r + 3) ≤ cap r := fun r hr => by
            have := h2j (r + 3) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            dsimp only [cap, Bf, Wf]; exact this
          have hXs_eq := hX_eq_cap s (by omega)
          have hXs1_eq := hX_eq_cap (s + 1) (by omega)
          have hpair_le : cap s + cap (s + 1) ≤ (Finset.range (m - 1)).sum cap := by
            have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (m - 1) := fun r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
            have hsum_pair : ({s, s + 1} : Finset ℕ).sum cap = cap s + cap (s + 1) := by
              rw [Finset.sum_pair (by omega)]
            rw [← hsum_pair]; exact Finset.sum_le_sum_of_subset hsub
          have hS2_ge : cap s + cap (s + 1) ≤ (Finset.range (s + 2)).sum (fun r => (X r).card) := by
            have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (s + 2) := fun r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rcases hr with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
            have hsum_pair : ({s, s + 1} : Finset ℕ).sum (fun r => (X r).card) = (X s).card + (X (s + 1)).card := by
              rw [Finset.sum_pair (by omega)]
            have hle' := Finset.sum_le_sum_of_subset (f := fun r => (X r).card) hsub
            rw [hsum_pair, hXs_eq, hXs1_eq] at hle'; exact hle'
          have hc_s := hcap_ge s (by omega); have hc_s1 := hcap_ge (s + 1) (by omega)
          omega
        · intro s hsM hge
          by_cases hsm : s < m
          · right; omega
          · have hsK : s + 3 ∈ Finset.Icc 3 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have hws := (hwB (s + 3) hsK).2; have hbf := hBf_le_cap s
            rw [hX_emp s (by omega), Finset.card_empty, add_zero]
            rcases hws with hsl | hd0
            · left; change s + 3 ≤ (B.card - U.card) + (Wf s).card - (Bf s).card + 1 at hsl; omega
            · right; omega
  obtain ⟨m, X, hM_b, hX_sub, hX_disj, hX_union, hX_emp, hXf_eq_cap, hXf_le_cap, hNpre_ok, hHall_ge, hU0_room, hrow_G''_XC⟩ := hpart_ex
  let M_st := max m (K - 2)
  let Y (r : ℕ) : Finset (Fin n) := Y_C.filter (fun y => φ y ∈ X r)
  have hY_img : ∀ r < m, (Y r).image φ = X r := fun r hrm => by
    ext x; simp only [Y, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, h⟩, h2⟩ => h2 ▸ h, fun hxr => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hX_sub r hrm hxr); exact ⟨y, ⟨hy, hxr⟩, rfl⟩⟩
  have hXY_card : ∀ r < m, (Y r).card = (X r).card := fun r hrm => by
    rw [← hY_img r hrm, Finset.card_image_of_injOn (hφ_YC_inj.mono (Finset.filter_subset _ _))]
  have hY_sub_D0 : ∀ r < m, Y r ⊆ D0 := fun r _ => (Finset.filter_subset _ _).trans (hYC_sub_C0.trans hC0_sub_D0)
  have hY_disj : ∀ r₁ < m, ∀ r₂ < m, r₁ ≠ r₂ → Disjoint (Y r₁) (Y r₂) := fun r₁ h1 r₂ h2 hne =>
    Finset.disjoint_left.mpr fun y hy1 hy2 =>
      Finset.disjoint_left.mp (hX_disj r₁ h1 r₂ h2 hne) (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  have hXC_sum : (Finset.range m).sum (fun r => (X r).card) = X_C.card := by
    rw [← hX_union, Finset.card_biUnion (fun a ha b hb hne => hX_disj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne)]
  -- Step 4: Run konig_kinf_db!
  obtain ⟨c'', hc''_prop, hc''_avoid, hc''_Z⟩ := konig_kinf_db B U D0 X_C Bf Wf X Y G'' m M_st
    hn0 (le_trans (by omega) (le_max_right m (K - 2))) (le_max_left _ _) hM_b hub hG''_sub hD0_sub_U hXC_sub_B
    (fun _ _ => Finset.filter_subset _ _)
    (fun r _ => Finset.disjoint_left.mpr fun x hxBf hxXC => by
      have := (Finset.mem_filter.mp hxBf).2; have := hXC_T2 x hxXC; omega)
    (fun r _ y hy => by
      obtain ⟨hyU, hge⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_sdiff.mpr ⟨hyU, fun hyD => by have := (Finset.mem_filter.mp hyD).2; omega⟩)
    (fun r _ y hy => by obtain ⟨hyU, hge⟩ := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hyU, by omega⟩)
    hX_sub hX_disj hX_emp hY_sub_D0 hY_disj hXY_card hXC_sum hXf_eq_cap hXf_le_cap hNpre_ok hHall_ge
    hrow_G''_le hcol_G''_le hrow_G''_XC
    (fun r _ x hxBf => by
      have h1 := Finset.card_le_card (Finset.filter_subset_filter (fun e => e.1 = x) hG''_sub_G)
      have h2 := hrow_G_bound x (Finset.mem_filter.mp hxBf).1
      have h3 := (Finset.mem_filter.mp hxBf).2; omega)
    (fun r _ y hy => by
      obtain ⟨hyU, hge⟩ := Finset.mem_filter.mp hy
      rw [hcol_G''_rest y hyU (fun h => by have := (Finset.mem_filter.mp h).2; omega)
        (fun h => by have := (Finset.mem_filter.mp h).2; omega)]; omega)
    (fun y hyD => le_of_eq (hcol_G''_D0 y hyD).symm)
    (fun _ y hy => by
      obtain ⟨hyU, hy_notW⟩ := Finset.mem_sdiff.mp hy
      by_cases hyD : y ∈ D0; · rw [hcol_G''_D0 y hyD]
      by_cases hyW1 : y ∈ W1; · rw [hcol_G''_W1 y hyW1]
      rw [hcol_G''_rest y hyU hyD hyW1]
      have hle2 : hitB_of F B y ≤ 2 := by by_contra hgt; exact hy_notW (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
      omega)
    (fun r _ y hy => by
      obtain ⟨hyWr, hy_not⟩ := Finset.mem_sdiff.mp hy
      have hyU := (Finset.mem_filter.mp hyWr).1; have hge := (Finset.mem_filter.mp hyWr).2
      have hle : hitB_of F B y ≤ r + 3 := by by_contra hgt; exact hy_not (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
      rw [hcol_G''_rest y hyU (fun h => by have := (Finset.mem_filter.mp h).2; omega)
        (fun h => by have := (Finset.mem_filter.mp h).2; omega)]; omega)
    hrow_D0_miss2
  -- Step 5: Build P_req and run kinf_shared_color_extension_db!
  let Z (r : ℕ) : Finset (Fin n) := (Finset.Ico (r + 2) m).biUnion Y
  have hpartner_ex : ∀ r (hr : r < m - 2), ∀ y (hy : y ∈ Z r),
      ∃ y' ∈ Y_C, (φ y', y) ∈ G'' ∧ (c'' (φ y', y)).val = B.card - 3 - r := fun r hr y hy => by
    obtain ⟨e, heG, he1X, he2, hv⟩ := hc''_Z r hr y hy
    obtain ⟨y', hy', hφeq⟩ := Finset.mem_image.mp he1X
    have heq : (φ y', y) = e := Prod.ext hφeq he2.symm
    exact ⟨y', hy', heq ▸ heG, heq ▸ hv⟩
  let partner (r : ℕ) (y : Fin n) : Fin n :=
    if h : r < m - 2 ∧ y ∈ Z r then (hpartner_ex r h.1 y h.2).choose else y
  have hpartner_spec : ∀ r (hr : r < m - 2), ∀ y (hy : y ∈ Z r),
      partner r y ∈ Y_C ∧ (φ (partner r y), y) ∈ G'' ∧ (c'' (φ (partner r y), y)).val = B.card - 3 - r := fun r hr y hy => by
    dsimp only [partner]; rw [dif_pos ⟨hr, hy⟩]; exact (hpartner_ex r hr y hy).choose_spec
  have hpartner_uniq : ∀ r < m - 2, ∀ y ∈ Z r, ∀ e ∈ G'', e.2 = y → (c'' e).val = B.card - 3 - r → e.1 = φ (partner r y) := by
    intro r hr y hy e he he2 hv
    obtain ⟨_, hpe, hpv⟩ := hpartner_spec r hr y hy
    by_contra hne
    exact hc''_prop e he (φ (partner r y), y) hpe (fun h => hne (congrArg Prod.fst h)) (Or.inr he2) (Fin.ext (hv.trans hpv.symm))
  let P_req : Finset (Fin n × Fin n) := (Finset.range (m - 2)).biUnion fun r => (Z r).image (fun y => (y, partner r y))
  have hP_sub : ∀ p ∈ P_req, p.1 ∈ Y_C ∧ p.2 ∈ Y_C ∧ p.1 ≠ p.2 := by
    intro p hp
    obtain ⟨r, hr, hp_in⟩ := Finset.mem_biUnion.mp hp; obtain ⟨y, hyZ, rfl⟩ := Finset.mem_image.mp hp_in
    have hrm2 := Finset.mem_range.mp hr; obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hyZ
    have hyYC : y ∈ Y_C := (Finset.mem_filter.mp hyj).1
    obtain ⟨hpY, hpG, _⟩ := hpartner_spec r hrm2 y hyZ
    refine ⟨hyYC, hpY, fun heq => ?_⟩
    dsimp only at heq
    have hMtop : (φ (partner r y), y) ∈ M_top := by rw [← heq]; exact Finset.mem_image.mpr ⟨y, hC0_sub_D0 (hYC_sub_C0 hyYC), rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hpG).1).2 hMtop
  have hP_row : ∀ y ∈ Y_C, (P_req.filter (fun p => p.1 = y)).card ≤ m - 2 := fun y _ => by
    have hsub : P_req.filter (fun p => p.1 = y) ⊆ (Finset.range (m - 2)).image (fun r => (y, partner r y)) := fun p hp => by
      obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hp; obtain ⟨r, hr, hp_in⟩ := Finset.mem_biUnion.mp hpP
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hp_in; dsimp only at hp1; subst hp1
      exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hP_col : ∀ y' ∈ Y_C, (P_req.filter (fun p => p.2 = y')).card ≤ m - 2 := fun y' _ => by
    have hsub : P_req.filter (fun p => p.2 = y') ⊆
        (Finset.range (m - 2)).biUnion fun r => ((Z r).filter (fun y => partner r y = y')).image (fun y => (y, y')) := fun p hp => by
      obtain ⟨hpP, hp2⟩ := Finset.mem_filter.mp hp; obtain ⟨r, hr, hp_in⟩ := Finset.mem_biUnion.mp hpP
      obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hp_in; dsimp only at hp2
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzZ, hp2⟩, Prod.ext rfl hp2.symm⟩⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ r ∈ Finset.range (m - 2), (((Z r).filter (fun y => partner r y = y')).image (fun y => (y, y'))).card ≤ 1 := by
      intro r hr
      refine Finset.card_image_le.trans (Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_)
      obtain ⟨h1Z, h1p⟩ := Finset.mem_filter.mp hy₁; obtain ⟨h2Z, h2p⟩ := Finset.mem_filter.mp hy₂
      have hrm2 := Finset.mem_range.mp hr
      obtain ⟨_, hG1, hv1⟩ := hpartner_spec r hrm2 y₁ h1Z; obtain ⟨_, hG2, hv2⟩ := hpartner_spec r hrm2 y₂ h2Z
      rw [h1p] at hG1 hv1; rw [h2p] at hG2 hv2; by_contra hne
      exact hc''_prop _ hG1 _ hG2 (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) (Fin.ext (hv1.trans hv2.symm))
    exact h1.trans ((Finset.sum_le_sum h2).trans (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]))
  have hYC_card : Y_C.card = C0.card - B01.card := by
    rw [← Finset.card_image_of_injOn hφ_YC_inj]; exact hXC_card
  obtain ⟨d, hd_prop, hd_shared2, hd_sharedP⟩ :=
    kinf_shared_color_extension_db L B hB hlin hcov hub (by change 4 ≤ U.card; omega) M hMF hMpd hMd hC0_cov
      Y_C hYC_sub_C0 φ hφ_YC_B2 hφ_YC_inj d0 hd0 (by rw [hYC_card]; exact hq_bud) (m - 2)
      (by rcases hU0_room with h | h; exact Or.inl (by omega); exact Or.inr h) P_req hP_sub hP_row hP_col
  -- Step 6: Run kinf_galvin_step_db + extend_from_coloring!
  let R (v : Fin n) : Finset (Finset (Fin n)) := (F \ M).filter (fun a => v ∈ a)
  have hRy_le : ∀ y ∈ U,
      (y ∈ C0 → (R y).card ≤ U.card - 2) ∧
      (y ∈ D0 \ C0 → (R y).card ≤ U.card - 3) ∧
      (y ∈ W1 → (R y).card ≤ U.card - 2) ∧
      (R y).card ≤ U.card - 1 := by
    intro y hyU
    have hTy_le : (T_of F y).card ≤ U.card - 1 := deg_LU_u_le hlin hcov hyU
    have hR_sub_T : R y ⊆ T_of F y := Finset.filter_subset_filter _ Finset.sdiff_subset
    have hR_cov : y ∈ Vcov M → (R y).card + 1 ≤ (T_of F y).card := fun hcovy => by
      obtain ⟨m0, hmM, hym⟩ := mem_Vcov_iff.mp hcovy
      have hmT : m0 ∈ T_of F y := Finset.mem_filter.mpr ⟨hMF hmM, hym⟩
      have hsub : R y ⊆ (T_of F y).erase m0 := fun a ha => by
        obtain ⟨haFM, hya⟩ := Finset.mem_filter.mp ha; obtain ⟨haF, haM⟩ := Finset.mem_sdiff.mp haFM
        exact Finset.mem_erase.mpr ⟨fun h => haM (h ▸ hmM), Finset.mem_filter.mpr ⟨haF, hya⟩⟩
      have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_add_one hmT; omega
    refine ⟨?_, ?_, ?_, (Finset.card_le_card hR_sub_T).trans hTy_le⟩
    · intro hyC; have := hR_cov (hC0_cov hyC); omega
    · intro hyDC
      obtain ⟨hyD, hy_notC⟩ := Finset.mem_sdiff.mp hyDC; have hy0 := (Finset.mem_filter.mp hyD).2
      have hne : (T_of F y).card ≠ U.card - 1 := fun h => hy_notC (Finset.mem_filter.mpr ⟨hyU, hy0, h⟩)
      by_cases hge : U.card - 2 ≤ (T_of F y).card
      · have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inl ⟨hy0, hge⟩⟩)); omega
      · have := Finset.card_le_card hR_sub_T; omega
    · intro hyW1
      have hy1 := (Finset.mem_filter.mp hyW1).2
      by_cases heq : (T_of F y).card = U.card - 1
      · have := hR_cov (hScov (Finset.mem_filter.mpr ⟨hyU, Or.inr ⟨hy1, heq⟩⟩)); omega
      · have := Finset.card_le_card hR_sub_T; omega
  have hM1_col_DW : ∀ e ∈ M_1, e.2 ∈ D0 ∨ e.2 ∈ W1 := fun e he1 => by
    rcases Finset.mem_union.mp he1 with h1 | h2
    · exact Or.inl (hM1D0_ends e h1).2
    · obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr hyW
  have hcol_G_le : ∀ y ∈ U, (G.filter (fun e => e.2 = y)).card ≤ B.card := fun y hyU => by
    have hcol := col_crossG_card hB hsize hlin hcov hyU
    change (G.filter (fun e => e.2 = y)).card + hitB_of F B y = B.card at hcol; omega
  have hsharedZ : ∀ r < m - 2, ∀ e ∈ G'', e.2 ∈ (Finset.Ico (r + 2) m).biUnion Y →
      (c'' e).val = B.card - 3 - r →
      e.1 ∈ X_C ∧ ∃ c₁, c₁ ∈ (R e.1).image d ∧ c₁ ∈ (R e.2).image d := by
    intro r hrm2 e heG'' hyZr hval
    have he1_eq : e.1 = φ (partner r e.2) := hpartner_uniq r hrm2 e.2 hyZr e heG'' rfl hval
    have hp_in : (e.2, partner r e.2) ∈ P_req :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hrm2, Finset.mem_image.mpr ⟨e.2, hyZr, rfl⟩⟩
    have hsh := hd_sharedP (e.2, partner r e.2) hp_in
    dsimp only at hsh; rw [← he1_eq] at hsh
    exact ⟨he1_eq ▸ Finset.mem_image.mpr ⟨partner r e.2, (hpartner_spec r hrm2 e.2 hyZr).1, rfl⟩, hsh⟩
  obtain ⟨cG, hcG_forb, hcG_prop⟩ := kinf_galvin_step_db B U D0 C0 B01 W1 Y_C X_C G M_C M_D M_1 G''
    φ X Y m K c'' R d (fun x => (T_of F x).card) (by omega) hUn hub (by omega) hK3 hM_b
    hG_sub_BU rfl rfl hMC_disj_MD (by rwa [← hMtop_eq]) (by rw [← hMtop_eq]) hM1_col_DW
    (by rw [← hMtop_eq]; exact hMtop_row_le1) (by rw [← hMtop_eq]; exact hMtop_col_le1)
    hM1_row_le1 hM1_col_le1 rfl rfl hXC_disj_B01 hX_union (fun _ => rfl)
    hc''_prop
    (fun r hrm e he hx => hc''_avoid r (lt_of_lt_of_le hrm (le_max_left _ _)) e he (Finset.mem_union_right _ hx))
    (fun r hrK e he hT => hc''_avoid r (lt_of_lt_of_le hrK (le_max_right _ _)) e he
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hG''_sub e he).1, hT⟩)))
    hdb (fun x hx => (Finset.mem_filter.mp hx).2) hXC_T2 hrow_G_bound hcol_G_le
    (fun x _ => Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
    hRy_le hd_shared2 hsharedZ
  exact extend_from_coloring (by omega) L B hB hsize hlin M hMF hMd
    (fun a ha c hc hne => hMpd ha hc hne) d hd_prop cG hcG_forb hcG_prop

end E19H2R1H1

open Finset E19PairwiseBCollision E19H2R1H1 E19H3PeelV5 in
open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R2_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n L
  dsimp only
  intro hn hsize hlin hcov
  rintro ⟨B, hB, K, h2B, hK6, hD0_raw, huK_raw, hdb_raw, hdb_ex_raw, hcases⟩

  set U := U_of B
  set F := LU_of L B
  set D0 := D0_of F B
  set C0 := C0_of F B
  set B0 := B0_of F B
  set B01 := B.filter (fun x => (T_of F x).card ≤ 1)
  have hUn : U.card + B.card = n := card_U_add_card_B B
  let fcB (p : Fin n → Prop) := #(B.filter p)
  let fcU (p : Fin n → Prop) := #(U.filter p)
  let fcF (p : Finset (Fin n) → Prop) := #(F.filter p)
  let fcS (S : Finset (Fin n)) (p : Fin n → Prop) := #(S.filter p)
  have hT_fc : ∀ v : Fin n, fcF (v ∈ ·) = (T_of F v).card :=
    fun v => by dsimp only [fcF, T_of]; exact congrArg Finset.card (Finset.filter_congr_decidable F _ _)
  have hhb_fc : ∀ y : Fin n, fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty) = hitB_of F B y :=
    fun y => by dsimp only [fcF, hitB_of]; exact congrArg Finset.card (Finset.filter_congr_decidable F _ _)
  have hD0_fc : (U.filter fun y => fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty) = 0) = D0 := by
    ext y; simp only [Finset.mem_filter, D0, D0_of, hhb_fc]; rfl
  have hC0_fc : fcS (U.filter fun y => fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty) = 0)
      (fun y => fcF (y ∈ ·) = U.card - 1) = C0.card := congrArg Finset.card (by
    ext y; simp only [Finset.mem_filter, C0, C0_of, hhb_fc, hT_fc]; tauto)
  have hBk_fc : ∀ k : ℕ, fcB (fun x => k ≤ fcF (x ∈ ·)) = (B.filter (fun x => k ≤ (T_of F x).card)).card :=
    fun k => congrArg Finset.card (by ext x; simp only [Finset.mem_filter, hT_fc])
  have hWk_fc : ∀ k : ℕ, fcU (fun y => k ≤ fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) =
      (U.filter (fun y => k ≤ hitB_of F B y)).card :=
    fun k => congrArg Finset.card (by ext y; simp only [Finset.mem_filter, hhb_fc])
  have hB0_comp : B.card - fcB (fun x => 1 ≤ fcF (x ∈ ·)) = B0.card := by
    rw [hBk_fc 1]
    have h := Finset.card_filter_add_card_filter_not (s := B) (fun x => 1 ≤ (T_of F x).card)
    have heq : B.filter (fun x => ¬ 1 ≤ (T_of F x).card) = B0 := by
      ext x; simp only [Finset.mem_filter, B0, B0_of]; constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩)
    rw [heq] at h; omega
  have hF1_le_B : fcB (fun x => 1 ≤ fcF (x ∈ ·)) ≤ B.card := by
    rw [hBk_fc 1]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hB01_comp : B.card - fcB (fun x => 2 ≤ fcF (x ∈ ·)) = B01.card := by
    rw [hBk_fc 2]
    have h := Finset.card_filter_add_card_filter_not (s := B) (fun x => 2 ≤ (T_of F x).card)
    have heq : B.filter (fun x => ¬ 2 ≤ (T_of F x).card) = B01 := by
      ext x; simp only [Finset.mem_filter, B01]; constructor <;> (rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩)
    rw [heq] at h; omega

  have hdb : ∀ x ∈ B, (T_of F x).card ≤ K := fun x hx => by rw [← hT_fc x]; exact hdb_raw x hx
  have hdb_ex : ∃ x ∈ B, (T_of F x).card = K := by
    obtain ⟨x, hx, heq⟩ := hdb_ex_raw; exact ⟨x, hx, by rw [← hT_fc x]; exact heq⟩
  have hD0_2K : D0.card + 2 * K ≤ U.card := by rw [← hD0_fc]; exact hD0_raw
  have huK : U.card + 6 ≤ 3 * K := huK_raw
  rcases hcases with ⟨hqu_raw, r, hrI, hhy_raw, hrow_raw, hslack_raw⟩ | ⟨he_raw, hD0or_raw, hwB_raw, hbud_raw, hkinf_raw⟩
  · -- Branch A: Direct `konig_direct_r0_md` with `color_LU_qCL_best` `(n - 1)`-coloring of `LU(B)`!
    obtain ⟨hr1, hrle⟩ := Finset.mem_Icc.mp hrI
    have hqbest : qCL_best U.card (K - 1) ≤ n - 1 :=
      qCL_best_bound_of_corner hK6 (by omega) huK (by change U.card + 3 * K ≤ 2 * B.card + 6 at hqu_raw; split_ifs <;> omega)
    obtain ⟨d_sub, hd_sub⟩ := color_LU_qCL_best (db := K - 1) (q := n - 1) L B hB hlin
      (fun x hx => by
        have h1 : (T_of F x).card ≤ K := hdb x hx
        have h2 : (((L.erase B).filter fun e => 2 ≤ (e ∩ (Finset.univ \ B)).card).filter fun e => x ∈ e).card =
            (T_of F x).card := congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
        omega)
      (by have hUeq : (Finset.univ \ B).card = U.card := rfl; rw [hUeq]; omega)
      (by have hUeq : (Finset.univ \ B).card = U.card := rfl; rw [hUeq]; exact hqbest)
    let z0 : Fin (n - 1) := ⟨0, by omega⟩
    let d (a : Finset (Fin n)) : Fin (n - 1) := if h : a ∈ F then d_sub ⟨a, h⟩ else z0
    have hd_prop : ∀ a ∈ F, ∀ c ∈ F, a ≠ c → (a ∩ c).Nonempty → d a ≠ d c := by
      intro a ha c hc hne hmeet; dsimp only [d]; rw [dif_pos ha, dif_pos hc]
      exact hd_sub ⟨a, ha⟩ ⟨c, hc⟩ (fun h => hne (congrArg Subtype.val h)) hmeet
    exact konig_direct_r0_md L B hB hsize hlin hcov K (by omega) h2B (by change 2 * K ≤ U.card; omega) hdb d hd_prop
      r hr1 hrle (fun y hy => by rw [← hhb_fc y]; exact hhy_raw y hy)
      (fun x hx => by rw [← hT_fc x]; exact hrow_raw x hx)
      (fun k hk => by rw [← hBk_fc k, ← hWk_fc k]; exact hslack_raw k hk)
  · -- Branch B: Unified `close_branchB_db` with `color_F0_qCL_best` `q0`-coloring of `F0`!
    have hB01_le : B01.card ≤ D0.card := by rw [← hB01_comp, ← hD0_fc]; exact he_raw
    have hD0_or : 2 ≤ D0.card ∨ B0.card = 0 ∨ U.card < B.card := by
      rcases hD0or_raw with h2 | hF1 | hlt
      · exact Or.inl (by rw [← hD0_fc]; exact h2)
      · exact Or.inr (Or.inl (by change fcB (fun x => 1 ≤ fcF (x ∈ ·)) = B.card at hF1; omega))
      · exact Or.inr (Or.inr hlt)
    have hwB : ∀ j ∈ Finset.Icc 3 K,
        (B.filter (fun x => j ≤ (T_of F x).card)).card ≤ (B.card - U.card) + (U.filter (fun y => j ≤ hitB_of F B y)).card ∧
        (j ≤ (B.card - U.card) + (U.filter (fun y => j ≤ hitB_of F B y)).card -
          (B.filter (fun x => j ≤ (T_of F x).card)).card + 1 ∨
         2 * j ≤ D0.card + 2) := fun j hj => by
      obtain ⟨h1, h2⟩ := hwB_raw j hj
      refine ⟨by rw [← hBk_fc j, ← hWk_fc j]; exact h1, ?_⟩
      rcases h2 with hsl | hd0
      · exact Or.inl (by rw [← hBk_fc j, ← hWk_fc j]; exact hsl)
      · exact Or.inr (by rw [← hD0_fc]; exact hd0)
    have hC0_sub_U : C0 ⊆ U := Finset.filter_subset _ _
    have hC0_le_D0 : C0.card ≤ D0.card := Finset.card_le_card fun y hy =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
    have hU0_card : (U \ C0).card + C0.card = U.card := Finset.card_sdiff_add_card_eq_card hC0_sub_U
    let q0 := (3 * (U \ C0).card + 3 * K - 7) / 2
    have hqbest0 : qCL_best (U \ C0).card (K - 1) ≤ q0 :=
      qCL_best_bound_of_corner hK6 (by omega) (by omega) (by dsimp only [q0]; split_ifs <;> omega)
    obtain ⟨d0, hd0⟩ := color_F0_qCL_best (K := K) (q0 := q0) L B hB hlin (by omega) hdb
      (by change 2 * K ≤ (U \ C0).card; omega) hqbest0 (by dsimp only [q0]; omega)
    have hq_bud : q0 + 2 * (C0.card - B01.card) ≤ n - 1 := by
      have hbud : U.card + 3 * K + 4 * (C0.card - B01.card) ≤ 2 * B.card + 3 * C0.card + 6 := by
        rw [← hC0_fc, ← hB01_comp]; exact hbud_raw
      dsimp only [q0]; omega
    have hkinf : C0.card ≤ B01.card ∨
        ∃ k : ℕ, 4 * k ≤ U.card - C0.card + 15 ∧
          2 * k ≤ D0.card + 4 ∧
          C0.card - B01.card ≤
            (Finset.Ico 3 k).sum (fun j => (B.card - U.card) +
              (U.filter (fun y => j ≤ hitB_of F B y)).card -
              (B.filter (fun x => j ≤ (T_of F x).card)).card) ∧
          (k ≤ 5 ∨ ∀ j ∈ Finset.Ico 3 (k - 1), 2 * j ≤ (B.card - U.card) +
            (U.filter (fun y => j ≤ hitB_of F B y)).card -
            (B.filter (fun x => j ≤ (T_of F x).card)).card) := by
      rcases hkinf_raw with hle | ⟨k, hk4, hkD, hsum, hcap⟩
      · exact Or.inl (by rw [← hC0_fc, ← hB01_comp]; exact hle)
      · refine Or.inr ⟨k, by rw [← hC0_fc]; exact hk4, by rw [← hD0_fc]; exact hkD, ?_, ?_⟩
        · have hsum_eq : (Finset.Ico 3 k).sum (fun j => (B.card - U.card) +
              fcU (fun y => j ≤ fcF (fun a => y ∈ a ∧ (a ∩ B).Nonempty)) -
              fcB (fun x => j ≤ fcF (x ∈ ·))) =
              (Finset.Ico 3 k).sum (fun j => (B.card - U.card) +
              (U.filter (fun y => j ≤ hitB_of F B y)).card -
              (B.filter (fun x => j ≤ (T_of F x).card)).card) :=
            Finset.sum_congr rfl fun j _ => by rw [hBk_fc j, hWk_fc j]
          rw [← hC0_fc, ← hB01_comp, ← hsum_eq]; exact hsum
        · rcases hcap with h5 | h2j
          · exact Or.inl h5
          · exact Or.inr fun j hj => by rw [← hBk_fc j, ← hWk_fc j]; exact h2j j hj
    exact close_branchB_db L B hB hsize hlin hcov K (by omega) h2B
      (by change 7 ≤ U.card; omega) (by change 2 * K ≤ U.card; omega)
      hdb hdb_ex hB01_le hD0_or hwB d0 hd0 hq_bud hkinf
