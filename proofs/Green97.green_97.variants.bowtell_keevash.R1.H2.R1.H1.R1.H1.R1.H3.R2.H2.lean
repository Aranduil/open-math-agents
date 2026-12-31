import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Binary-Chain Mod-n Adder Reduction for Bounded-Choice Zero-Sum Slot Absorbers
(`OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2`).

Reduces `R2.H2` into two decoupled lemmas:
- `H1`: Algebraic lattice decomposition for odd `n` (`O(t * (log2 n + 1))` L1 norm).
- `H2`: 5-dipole elimination turning any bounded-norm signed edge weighting `φ` with boundary `1_K`
  into a disjoint local toroidal absorber `(W, M_off, M_on)` of size at most `33 * N`.

In `main`, we encode each slot option's `(ZMod n)^3` defect in binary via a `D`-way local absorber,
chain all `m` slots through `m - 1` ripple-carry mod-`n` adders (3 passes reducing modulo `n`),
cancel the final root residue (in `{0, n}`) with a single local absorber, and pad to exact size `s`.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

open Filter Topology Finset Green97
open scoped BigOperators

private abbrev H1Spec : Prop :=
  ∀ (n : ℕ) (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    Odd n →
    SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
    (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) →
    (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) →
    (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) →
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r : Fin n, ∑ c : Fin n, φ (r, c) = if r ∈ SR then 1 else 0) ∧
      (∀ c : Fin n, ∑ r : Fin n, φ (r, c) = if c ∈ SC then 1 else 0) ∧
      (∀ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p =
        if m ∈ SM then 1 else 0) ∧
      (∀ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p =
        if u ∈ SP then 1 else 0) ∧
      ∑ p : Fin n × Fin n, (φ p).natAbs ≤ 256 * SR.card * (Nat.log 2 n + 1)

private abbrev H2Spec : Prop :=
  ∀ (n N : ℕ) (FR FC KR KC : Finset (Fin n)) (FM FP KM KP : Finset (ZMod n)) (φ : Fin n × Fin n → ℤ),
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let isM (M : Finset (Fin n × Fin n)) :=
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    Odd n →
    (∀ r, ∑ c, φ (r, c) = if r ∈ KR then 1 else 0) →
    (∀ c, ∑ r, φ (r, c) = if c ∈ KC then 1 else 0) →
    (∀ m, ∑ p ∈ univ.filter (fun p ↦ dm p = m), φ p = if m ∈ KM then 1 else 0) →
    (∀ u, ∑ p ∈ univ.filter (fun p ↦ dp p = u), φ p = if u ∈ KP then 1 else 0) →
    ∑ p, (φ p).natAbs ≤ N →
    40 * (FR.card + FC.card + FM.card + FP.card + KR.card + KC.card + KM.card + KP.card + 33 * N) + 200 < n →
    ∃ (WR WC : Finset (Fin n)) (WM WP : Finset (ZMod n)) (M0 M1 : Finset (Fin n × Fin n)),
      WR.card ≤ 33 * N ∧ WC.card = WR.card ∧ WM.card = WR.card ∧ WP.card = WR.card ∧
      Disjoint WR (FR ∪ KR) ∧ Disjoint WC (FC ∪ KC) ∧ Disjoint WM (FM ∪ KM) ∧ Disjoint WP (FP ∪ KP) ∧
      isM M0 ∧ M0.image Prod.fst = WR ∧ M0.image Prod.snd = WC ∧ M0.image dm = WM ∧ M0.image dp = WP ∧
      isM M1 ∧ M1.image Prod.fst = WR ∪ KR ∧ M1.image Prod.snd = WC ∪ KC ∧
      M1.image dm = WM ∪ KM ∧ M1.image dp = WP ∪ KP

/- Basic toroidal helpers -/

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)

private lemma fin_to_zmod_injective (n : ℕ) :
    Function.Injective (fun x : Fin n ↦ (x.val : ZMod n)) := by
  intro a b h
  have hne : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (Nat.zero_le a.val |>.trans_lt a.isLt)⟩
  have h1 : (a.val : ZMod n).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have h2 : (b.val : ZMod n).val = b.val := ZMod.val_natCast_of_lt b.isLt
  exact Fin.ext (by rw [← h1, ← h2]; exact congrArg ZMod.val h)

private lemma zmod_to_fin (n : ℕ) [NeZero n] (z : ZMod n) :
    ∃ x : Fin n, (x.val : ZMod n) = z := by
  refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_⟩
  simp

private lemma odd_two_mul_inv (n : ℕ) (hodd : Odd n) :
    ∃ inv2 : ZMod n, (2 : ZMod n) * inv2 = 1 := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨((t + 1 : ℕ) : ZMod (2 * t + 1)), ?_⟩
  have h : (2 : ℕ) * (t + 1) = (2 * t + 1) + 1 := by omega
  have hcast : ((2 * (t + 1) : ℕ) : ZMod (2 * t + 1)) = ((2 * t + 1 + 1 : ℕ) : ZMod (2 * t + 1)) :=
    congrArg Nat.cast h
  have hzero : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  push_cast at hcast hzero ⊢
  rw [hzero, zero_add] at hcast
  exact hcast

private lemma mul_two_injective {n : ℕ} (hodd : Odd n) :
    Function.Injective (fun x : ZMod n ↦ (2 : ZMod n) * x) := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  intro x y h
  have h' := congrArg (fun z ↦ i2 * z) h
  linear_combination h' - x * hi2 + y * hi2

private lemma exists_avoid_three_fin {n : ℕ}
    (A : Finset (Fin n)) (B C : Finset (ZMod n))
    (fB fC : Fin n → ZMod n) (hfB : Function.Injective fB) (hfC : Function.Injective fC)
    (hcard : A.card + B.card + C.card < n) :
    ∃ x : Fin n, x ∉ A ∧ fB x ∉ B ∧ fC x ∉ C := by
  classical
  let badB := univ.filter fun x : Fin n ↦ fB x ∈ B
  let badC := univ.filter fun x : Fin n ↦ fC x ∈ C
  have hbadB : badB.card ≤ B.card := by
    have hsub : badB.image fB ⊆ B := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    calc badB.card = (badB.image fB).card := (Finset.card_image_of_injective _ hfB).symm
      _ ≤ B.card := Finset.card_le_card hsub
  have hbadC : badC.card ≤ C.card := by
    have hsub : badC.image fC ⊆ C := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    calc badC.card = (badC.image fC).card := (Finset.card_image_of_injective _ hfC).symm
      _ ≤ C.card := Finset.card_le_card hsub
  have hunion : (A ∪ badB ∪ badC).card < (univ : Finset (Fin n)).card := by
    have h1 := Finset.card_union_le (A ∪ badB) badC
    have h2 := Finset.card_union_le A badB
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  have hne : (univ \ (A ∪ badB ∪ badC)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)) (not_le_of_gt hunion)
  rcases hne with ⟨x, hx⟩
  have hnot := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_union, not_or, badB, badC, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
  exact ⟨x, hnot.1.1, hnot.1.2, hnot.2⟩

private lemma exists_avoid_five_fin {n : ℕ}
    (A : Finset (Fin n)) (B C D E : Finset (ZMod n))
    (fB fC fD fE : Fin n → ZMod n)
    (hfB : Function.Injective fB) (hfC : Function.Injective fC)
    (hfD : Function.Injective fD) (hfE : Function.Injective fE)
    (hcard : A.card + B.card + C.card + D.card + E.card < n) :
    ∃ x : Fin n, x ∉ A ∧ fB x ∉ B ∧ fC x ∉ C ∧ fD x ∉ D ∧ fE x ∉ E := by
  classical
  let badB := univ.filter fun x : Fin n ↦ fB x ∈ B
  let badC := univ.filter fun x : Fin n ↦ fC x ∈ C
  let badD := univ.filter fun x : Fin n ↦ fD x ∈ D
  let badE := univ.filter fun x : Fin n ↦ fE x ∈ E
  have hle : ∀ (S : Finset (ZMod n)) (f : Fin n → ZMod n), Function.Injective f →
      (univ.filter fun x : Fin n ↦ f x ∈ S).card ≤ S.card := by
    intro S f hf
    have hsub : (univ.filter fun x : Fin n ↦ f x ∈ S).image f ⊆ S := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    calc (univ.filter fun x : Fin n ↦ f x ∈ S).card
        = ((univ.filter fun x : Fin n ↦ f x ∈ S).image f).card := (Finset.card_image_of_injective _ hf).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hunion : (A ∪ badB ∪ badC ∪ badD ∪ badE).card < (univ : Finset (Fin n)).card := by
    have h1 := Finset.card_union_le (A ∪ badB ∪ badC ∪ badD) badE
    have h2 := Finset.card_union_le (A ∪ badB ∪ badC) badD
    have h3 := Finset.card_union_le (A ∪ badB) badC
    have h4 := Finset.card_union_le A badB
    have hb : badB.card ≤ B.card := hle B fB hfB
    have hc : badC.card ≤ C.card := hle C fC hfC
    have hd : badD.card ≤ D.card := hle D fD hfD
    have he : badE.card ≤ E.card := hle E fE hfE
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  have hne : (univ \ (A ∪ badB ∪ badC ∪ badD ∪ badE)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)) (not_le_of_gt hunion)
  rcases hne with ⟨x, hx⟩
  have hnot := (Finset.mem_sdiff.mp hx).2
  simp only [Finset.mem_union, not_or, badB, badC, badD, badE, Finset.mem_filter,
    Finset.mem_univ, true_and] at hnot
  exact ⟨x, hnot.1.1.1.1, hnot.1.1.1.2, hnot.1.1.2, hnot.1.2, hnot.2⟩

private lemma exists_disjoint_edges {n : ℕ} :
    ∀ (t : ℕ) (FR FC : Finset (Fin n)) (FM FP : Finset (ZMod n)),
      FR.card + t ≤ n → FC.card + FM.card + FP.card + 3 * t < n →
      ∃ M : Finset (Fin n × Fin n),
        M.card = t ∧
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
        (∀ p ∈ M, p.1 ∉ FR ∧ p.2 ∉ FC ∧ dm p ∉ FM ∧ dp p ∉ FP) := by
  intro t
  induction t with
  | zero =>
    intro FR FC FM FP _ _
    exact ⟨∅, by simp, fun _ hp ↦ (Finset.notMem_empty _ hp).elim, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | succ t ih =>
    intro FR FC FM FP hR hCMP
    have hneR : (univ \ FR).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    rcases hneR with ⟨r0, hr0⟩
    have hr0_not : r0 ∉ FR := (Finset.mem_sdiff.mp hr0).2
    have hfin_inj := fin_to_zmod_injective n
    have hdm_inj : Function.Injective (fun c : Fin n ↦ dm (r0, c)) := fun _ _ h ↦
      hfin_inj (sub_left_inj.mp h)
    have hdp_inj : Function.Injective (fun c : Fin n ↦ dp (r0, c)) := fun _ _ h ↦
      hfin_inj (add_right_cancel h)
    rcases exists_avoid_three_fin FC FM FP (fun c ↦ dm (r0, c)) (fun c ↦ dp (r0, c))
      hdm_inj hdp_inj (by omega) with ⟨c0, hc0, hm0, hu0⟩
    have hR' : (insert r0 FR).card + t ≤ n := by have := Finset.card_insert_le r0 FR; omega
    have hCMP' : (insert c0 FC).card + (insert (dm (r0, c0)) FM).card +
        (insert (dp (r0, c0)) FP).card + 3 * t < n := by
      have := Finset.card_insert_le c0 FC
      have := Finset.card_insert_le (dm (r0, c0)) FM
      have := Finset.card_insert_le (dp (r0, c0)) FP
      omega
    rcases ih (insert r0 FR) (insert c0 FC) (insert (dm (r0, c0)) FM) (insert (dp (r0, c0)) FP)
      hR' hCMP' with ⟨M, hMc, hMm, hMav⟩
    have hnot_in : (r0, c0) ∉ M := fun h ↦ (hMav (r0, c0) h).1 (Finset.mem_insert_self _ _)
    refine ⟨insert (r0, c0) M, by rw [Finset.card_insert_of_notMem hnot_in, hMc], ?_, ?_⟩
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hpM <;> rcases Finset.mem_insert.mp hq with rfl | hqM
      · exact absurd rfl hpq
      · have hav := hMav q hqM
        simp only [Finset.mem_insert, not_or] at hav
        exact ⟨Ne.symm hav.1.1, Ne.symm hav.2.1.1, Ne.symm hav.2.2.1.1, Ne.symm hav.2.2.2.1⟩
      · have hav := hMav p hpM
        simp only [Finset.mem_insert, not_or] at hav
        exact ⟨hav.1.1, hav.2.1.1, hav.2.2.1.1, hav.2.2.2.1⟩
      · exact hMm p hpM q hqM hpq
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpM
      · exact ⟨hr0_not, hc0, hm0, hu0⟩
      · have hav := hMav p hpM
        simp only [Finset.mem_insert, not_or] at hav
        exact ⟨hav.1.2, hav.2.1.2, hav.2.2.1.2, hav.2.2.2.2⟩

/- Balanced 4-part Finset bundles -/

private structure BSet (n : ℕ) where
  R : Finset (Fin n)
  C : Finset (Fin n)
  M : Finset (ZMod n)
  P : Finset (ZMod n)

namespace BSet

private def emp {n : ℕ} : BSet n := ⟨∅, ∅, ∅, ∅⟩

private def sing {n : ℕ} (q : Fin n × Fin n × ZMod n × ZMod n) : BSet n :=
  ⟨{q.1}, {q.2.1}, {q.2.2.1}, {q.2.2.2}⟩

private def union {n : ℕ} (A B : BSet n) : BSet n :=
  ⟨A.R ∪ B.R, A.C ∪ B.C, A.M ∪ B.M, A.P ∪ B.P⟩

private def disj {n : ℕ} (A B : BSet n) : Prop :=
  Disjoint A.R B.R ∧ Disjoint A.C B.C ∧ Disjoint A.M B.M ∧ Disjoint A.P B.P

private structure sub {n : ℕ} (A B : BSet n) : Prop where
  hR : A.R ⊆ B.R
  hC : A.C ⊆ B.C
  hM : A.M ⊆ B.M
  hP : A.P ⊆ B.P

private def bal {n : ℕ} (A : BSet n) : Prop :=
  A.R.card = A.C.card ∧ A.R.card = A.M.card ∧ A.R.card = A.P.card

private def phi1 {n : ℕ} (A : BSet n) : ZMod n :=
  (∑ m ∈ A.M, m) - ((∑ c ∈ A.C, (c.val : ZMod n)) - (∑ r ∈ A.R, (r.val : ZMod n)))

private def phi2 {n : ℕ} (A : BSet n) : ZMod n :=
  (∑ u ∈ A.P, u) - ((∑ c ∈ A.C, (c.val : ZMod n)) + (∑ r ∈ A.R, (r.val : ZMod n)))

private def phi3 {n : ℕ} (A : BSet n) : ZMod n :=
  (∑ m ∈ A.M, m ^ 2) + (∑ u ∈ A.P, u ^ 2) -
    2 * ((∑ r ∈ A.R, (r.val : ZMod n) ^ 2) + (∑ c ∈ A.C, (c.val : ZMod n) ^ 2))

private def hasMatch {n : ℕ} (A : BSet n) : Prop :=
  ∃ M : Finset (Fin n × Fin n),
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
    M.image Prod.fst = A.R ∧ M.image Prod.snd = A.C ∧ M.image dm = A.M ∧ M.image dp = A.P

private lemma disj_symm {n : ℕ} {A B : BSet n} (h : A.disj B) : B.disj A :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

private lemma disj_emp_left {n : ℕ} (A : BSet n) : emp.disj A :=
  ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
   Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

private lemma disj_emp_right {n : ℕ} (A : BSet n) : A.disj emp :=
  disj_symm (disj_emp_left A)

private lemma disj_union_left {n : ℕ} {A B C : BSet n} :
    (A.union B).disj C ↔ A.disj C ∧ B.disj C := by
  simp only [disj, union, Finset.disjoint_union_left]
  tauto

private lemma disj_union_right {n : ℕ} {A B C : BSet n} :
    A.disj (B.union C) ↔ A.disj B ∧ A.disj C := by
  simp only [disj, union, Finset.disjoint_union_right]
  tauto

private lemma disj_of_sub {n : ℕ} {A B C : BSet n} (hAB : A.sub B) (hBC : B.disj C) : A.disj C :=
  ⟨Disjoint.mono_left hAB.hR hBC.1, Disjoint.mono_left hAB.hC hBC.2.1,
   Disjoint.mono_left hAB.hM hBC.2.2.1, Disjoint.mono_left hAB.hP hBC.2.2.2⟩

private lemma sub_refl {n : ℕ} (A : BSet n) : A.sub A := ⟨Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl⟩

private lemma sub.trans {n : ℕ} {A B C : BSet n} (h1 : A.sub B) (h2 : B.sub C) : A.sub C :=
  ⟨h1.hR.trans h2.hR, h1.hC.trans h2.hC, h1.hM.trans h2.hM, h1.hP.trans h2.hP⟩

private lemma sub_trans {n : ℕ} {A B C : BSet n} (h1 : A.sub B) (h2 : B.sub C) : A.sub C :=
  h1.trans h2

private lemma sub_union_left {n : ℕ} (A B : BSet n) : A.sub (A.union B) :=
  ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩

private lemma sub_union_right {n : ℕ} (A B : BSet n) : B.sub (A.union B) :=
  ⟨Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_right⟩

private lemma union_sub {n : ℕ} {A B C : BSet n} (hA : A.sub C) (hB : B.sub C) : (A.union B).sub C :=
  ⟨Finset.union_subset hA.hR hB.hR, Finset.union_subset hA.hC hB.hC,
   Finset.union_subset hA.hM hB.hM, Finset.union_subset hA.hP hB.hP⟩

private lemma emp_sub {n : ℕ} (A : BSet n) : emp.sub A :=
  ⟨Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _, Finset.empty_subset _⟩

private lemma union_assoc {n : ℕ} (A B C : BSet n) : (A.union B).union C = A.union (B.union C) := by
  cases A; cases B; cases C; simp [union, Finset.union_assoc]

private lemma union_comm {n : ℕ} (A B : BSet n) : A.union B = B.union A := by
  cases A; cases B; simp [union, Finset.union_comm]

private lemma emp_union {n : ℕ} (A : BSet n) : emp.union A = A := by
  cases A; simp [emp, union]

private lemma union_emp {n : ℕ} (A : BSet n) : A.union emp = A := by
  cases A; simp [emp, union]

private lemma bal_emp {n : ℕ} : (emp : BSet n).bal := ⟨rfl, rfl, rfl⟩
private lemma bal_sing {n : ℕ} (q : Fin n × Fin n × ZMod n × ZMod n) : (sing q).bal := by
  simp [bal, sing]

private lemma bal_union {n : ℕ} {A B : BSet n} (hA : A.bal) (hB : B.bal) (hD : A.disj B) :
    (A.union B).bal ∧ (A.union B).R.card = A.R.card + B.R.card := by
  rcases hA with ⟨hA1, hA2, hA3⟩
  rcases hB with ⟨hB1, hB2, hB3⟩
  have hR := Finset.card_union_of_disjoint hD.1
  have hC := Finset.card_union_of_disjoint hD.2.1
  have hM := Finset.card_union_of_disjoint hD.2.2.1
  have hP := Finset.card_union_of_disjoint hD.2.2.2
  exact ⟨⟨by dsimp [union]; omega, by dsimp [union]; omega, by dsimp [union]; omega⟩, hR⟩

private lemma phi_emp {n : ℕ} : (emp : BSet n).phi1 = 0 ∧ (emp : BSet n).phi2 = 0 ∧ (emp : BSet n).phi3 = 0 := by
  simp [emp, phi1, phi2, phi3]

private lemma phi_union {n : ℕ} {A B : BSet n} (hD : A.disj B) :
    (A.union B).phi1 = A.phi1 + B.phi1 ∧
    (A.union B).phi2 = A.phi2 + B.phi2 ∧
    (A.union B).phi3 = A.phi3 + B.phi3 := by
  simp only [phi1, phi2, phi3, union,
    Finset.sum_union hD.1, Finset.sum_union hD.2.1,
    Finset.sum_union hD.2.2.1, Finset.sum_union hD.2.2.2]
  exact ⟨by ring, by ring, by ring⟩

private lemma hasMatch_emp {n : ℕ} : (emp : BSet n).hasMatch :=
  ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [emp], by simp [emp], by simp [emp], by simp [emp]⟩

private lemma hasMatch_union {n : ℕ} {A B : BSet n} (hD : A.disj B)
    (hA : A.hasMatch) (hB : B.hasMatch) : (A.union B).hasMatch := by
  rcases hA with ⟨MA, hMAm, hMAR, hMAC, hMAM, hMAP⟩
  rcases hB with ⟨MB, hMBm, hMBR, hMBC, hMBM, hMBP⟩
  refine ⟨MA ∪ MB, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hne
    rcases Finset.mem_union.mp hp with hpA | hpB <;> rcases Finset.mem_union.mp hq with hqA | hqB
    · exact hMAm p hpA q hqA hne
    · exact ⟨fun h ↦ Finset.disjoint_left.mp hD.1 (hMAR ▸ Finset.mem_image_of_mem Prod.fst hpA) (h ▸ hMBR ▸ Finset.mem_image_of_mem Prod.fst hqB),
        fun h ↦ Finset.disjoint_left.mp hD.2.1 (hMAC ▸ Finset.mem_image_of_mem Prod.snd hpA) (h ▸ hMBC ▸ Finset.mem_image_of_mem Prod.snd hqB),
        fun h ↦ Finset.disjoint_left.mp hD.2.2.1 (hMAM ▸ Finset.mem_image_of_mem dm hpA) (h ▸ hMBM ▸ Finset.mem_image_of_mem dm hqB),
        fun h ↦ Finset.disjoint_left.mp hD.2.2.2 (hMAP ▸ Finset.mem_image_of_mem dp hpA) (h ▸ hMBP ▸ Finset.mem_image_of_mem dp hqB)⟩
    · exact ⟨fun h ↦ Finset.disjoint_left.mp hD.1 (hMAR ▸ Finset.mem_image_of_mem Prod.fst hqA) (h.symm ▸ hMBR ▸ Finset.mem_image_of_mem Prod.fst hpB),
        fun h ↦ Finset.disjoint_left.mp hD.2.1 (hMAC ▸ Finset.mem_image_of_mem Prod.snd hqA) (h.symm ▸ hMBC ▸ Finset.mem_image_of_mem Prod.snd hpB),
        fun h ↦ Finset.disjoint_left.mp hD.2.2.1 (hMAM ▸ Finset.mem_image_of_mem dm hqA) (h.symm ▸ hMBM ▸ Finset.mem_image_of_mem dm hpB),
        fun h ↦ Finset.disjoint_left.mp hD.2.2.2 (hMAP ▸ Finset.mem_image_of_mem dp hqA) (h.symm ▸ hMBP ▸ Finset.mem_image_of_mem dp hpB)⟩
    · exact hMBm p hpB q hqB hne
  · rw [Finset.image_union, hMAR, hMBR]; rfl
  · rw [Finset.image_union, hMAC, hMBC]; rfl
  · rw [Finset.image_union, hMAM, hMBM]; rfl
  · rw [Finset.image_union, hMAP, hMBP]; rfl

end BSet

private lemma exists_phi_bset {n : ℕ} [NeZero n] (hodd : Odd n) (F : BSet n)
    (a b d : ZMod n) (hcard : F.R.card + F.C.card + 2 * F.M.card + F.P.card + 10 < n) :
    ∃ T : BSet n, T.bal ∧ T.R.card = 3 ∧ T.disj F ∧ T.phi1 = a ∧ T.phi2 = b ∧ T.phi3 = d := by
  classical
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  have hfin_inj := fin_to_zmod_injective n
  have h2_inj := mul_two_injective hodd
  let a1 : ZMod n := a - 1
  let b1 : ZMod n := b - 1
  have hneR1 : (univ \ F.R).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    simp only [Finset.card_univ, Fintype.card_fin] at this; omega
  rcases hneR1 with ⟨r1, hr1_mem⟩
  have hr1 : r1 ∉ F.R := (Finset.mem_sdiff.mp hr1_mem).2
  rcases exists_avoid_three_fin F.C F.M F.P
    (fun c : Fin n ↦ (c.val : ZMod n) - (r1.val : ZMod n) + a1)
    (fun c : Fin n ↦ (c.val : ZMod n) + (r1.val : ZMod n) + b1)
    (fun _ _ h ↦ hfin_inj (sub_left_inj.mp (add_right_cancel h)))
    (fun _ _ h ↦ hfin_inj (add_right_cancel (add_right_cancel h)))
    (by omega) with ⟨c1, hc1, hm1, hu1⟩
  let m1 : ZMod n := (c1.val : ZMod n) - (r1.val : ZMod n) + a1
  let u1 : ZMod n := (c1.val : ZMod n) + (r1.val : ZMod n) + b1
  have hneR2 : (univ \ insert r1 F.R).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hins := Finset.card_insert_le r1 F.R
    simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
  rcases hneR2 with ⟨r2, hr2_mem⟩
  have hr2_ins : r2 ∉ insert r1 F.R := (Finset.mem_sdiff.mp hr2_mem).2
  have hr2_ne : r2 ≠ r1 := fun h ↦ hr2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hr2 : r2 ∉ F.R := fun h ↦ hr2_ins (Finset.mem_insert_of_mem h)
  let rem : ZMod n := d - 2 - 2 * ((c1.val : ZMod n) - (r1.val : ZMod n)) * a1 - a1 ^ 2 -
    2 * ((c1.val : ZMod n) + (r1.val : ZMod n)) * b1 - b1 ^ 2
  let half_rem : ZMod n := rem * i2
  rcases exists_avoid_five_fin (insert c1 F.C) (insert m1 F.M) (insert u1 F.P) (insert m1 F.M) {half_rem + 1}
    (fun c : Fin n ↦ (c.val : ZMod n) - (r2.val : ZMod n))
    (fun c : Fin n ↦ (c.val : ZMod n) + (r2.val : ZMod n) + 1)
    (fun c : Fin n ↦ half_rem - ((c.val : ZMod n) + (r2.val : ZMod n)) + 1)
    (fun c : Fin n ↦ (2 : ZMod n) * (c.val : ZMod n))
    (fun _ _ h ↦ hfin_inj (sub_left_inj.mp h))
    (fun _ _ h ↦ hfin_inj (add_right_cancel (add_right_cancel h)))
    (fun x y h ↦ by
      have h1 : half_rem - ((x.val : ZMod n) + (r2.val : ZMod n)) =
          half_rem - ((y.val : ZMod n) + (r2.val : ZMod n)) := add_right_cancel h
      have h2 : (x.val : ZMod n) + (r2.val : ZMod n) = (y.val : ZMod n) + (r2.val : ZMod n) := by
        linear_combination -h1
      exact hfin_inj (add_right_cancel h2))
    (fun _ _ h ↦ hfin_inj (h2_inj h))
    (by
      have := Finset.card_insert_le c1 F.C
      have := Finset.card_insert_le m1 F.M
      have := Finset.card_insert_le u1 F.P
      rw [Finset.card_singleton]; omega) with ⟨c2, hc2_ins, hm2_ins, hu2_ins, hm3_ins, h2c2⟩
  let m2 : ZMod n := (c2.val : ZMod n) - (r2.val : ZMod n)
  let u2 : ZMod n := (c2.val : ZMod n) + (r2.val : ZMod n) + 1
  let t : ZMod n := half_rem - ((c2.val : ZMod n) + (r2.val : ZMod n))
  let m3 : ZMod n := t + 1
  have hm3_ne_m2 : m3 ≠ m2 := by
    intro hEq
    exact h2c2 (Finset.mem_singleton.mpr (by dsimp only [m3, m2, t] at hEq; linear_combination -hEq))
  let FC_z : Finset (ZMod n) := (insert c2 (insert c1 F.C)).image (fun x : Fin n ↦ (x.val : ZMod n))
  have hFC_z_card : FC_z.card ≤ F.C.card + 2 := by
    calc FC_z.card ≤ (insert c2 (insert c1 F.C)).card := Finset.card_image_le
      _ ≤ (insert c1 F.C).card + 1 := Finset.card_insert_le _ _
      _ ≤ F.C.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = F.C.card + 2 := by omega
  rcases exists_avoid_three_fin (insert r2 (insert r1 F.R)) FC_z (insert u2 (insert u1 F.P))
    (fun r : Fin n ↦ (r.val : ZMod n) + t)
    (fun r : Fin n ↦ (2 : ZMod n) * (r.val : ZMod n) + t)
    (fun _ _ h ↦ hfin_inj (add_right_cancel h))
    (fun _ _ h ↦ hfin_inj (h2_inj (add_right_cancel h)))
    (by
      have := Finset.card_insert_le r2 (insert r1 F.R)
      have := Finset.card_insert_le r1 F.R
      have := Finset.card_insert_le u2 (insert u1 F.P)
      have := Finset.card_insert_le u1 F.P; omega) with ⟨r3, hr3_ins, hc3_z, hu3_ins⟩
  rcases zmod_to_fin n ((r3.val : ZMod n) + t) with ⟨c3, hc3_eq⟩
  have hc3_ins : c3 ∉ insert c2 (insert c1 F.C) := fun hmem ↦
    hc3_z (hc3_eq ▸ Finset.mem_image_of_mem _ hmem)
  let u3 : ZMod n := (2 : ZMod n) * (r3.val : ZMod n) + t
  have hc2_ne : c2 ≠ c1 := fun h ↦ hc2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hc2 : c2 ∉ F.C := fun h ↦ hc2_ins (Finset.mem_insert_of_mem h)
  have hm2_ne : m2 ≠ m1 := fun h ↦ hm2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hm2 : m2 ∉ F.M := fun h ↦ hm2_ins (Finset.mem_insert_of_mem h)
  have hu2_ne : u2 ≠ u1 := fun h ↦ hu2_ins (Finset.mem_insert.mpr (Or.inl h))
  have hu2 : u2 ∉ F.P := fun h ↦ hu2_ins (Finset.mem_insert_of_mem h)
  have hm3_ne_m1 : m3 ≠ m1 := fun h ↦ hm3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hm3 : m3 ∉ F.M := fun h ↦ hm3_ins (Finset.mem_insert_of_mem h)
  have hr3_ne2 : r3 ≠ r2 := fun h ↦ hr3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hr3_ne1 : r3 ≠ r1 := fun h ↦ hr3_ins (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hr3 : r3 ∉ F.R := fun h ↦ hr3_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hc3_ne2 : c3 ≠ c2 := fun h ↦ hc3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hc3_ne1 : c3 ≠ c1 := fun h ↦ hc3_ins (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hc3 : c3 ∉ F.C := fun h ↦ hc3_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hu3_ne2 : u3 ≠ u2 := fun h ↦ hu3_ins (Finset.mem_insert.mpr (Or.inl h))
  have hu3_ne1 : u3 ≠ u1 := fun h ↦ hu3_ins (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))
  have hu3 : u3 ∉ F.P := fun h ↦ hu3_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  let T : BSet n := ⟨{r1, r2, r3}, {c1, c2, c3}, {m1, m2, m3}, {u1, u2, u3}⟩
  have hTR : T.R.card = 3 := by
    simp [T, hr2_ne.symm, hr3_ne1.symm, hr3_ne2.symm]
  have hTC : T.C.card = 3 := by
    simp [T, hc2_ne.symm, hc3_ne1.symm, hc3_ne2.symm]
  have hTM : T.M.card = 3 := by
    simp [T, hm2_ne.symm, hm3_ne_m1.symm, hm3_ne_m2.symm]
  have hTP : T.P.card = 3 := by
    simp [T, hu2_ne.symm, hu3_ne1.symm, hu3_ne2.symm]
  refine ⟨T, ⟨by omega, by omega, by omega⟩, hTR, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [BSet.phi1, T, Finset.sum_insert (by simp [hr2_ne.symm, hr3_ne1.symm] : r1 ∉ ({r2, r3} : Finset _)),
      Finset.sum_insert (by simp [hr3_ne2.symm] : r2 ∉ ({r3} : Finset _)),
      Finset.sum_insert (by simp [hc2_ne.symm, hc3_ne1.symm] : c1 ∉ ({c2, c3} : Finset _)),
      Finset.sum_insert (by simp [hc3_ne2.symm] : c2 ∉ ({c3} : Finset _)),
      Finset.sum_insert (by simp [hm2_ne.symm, hm3_ne_m1.symm] : m1 ∉ ({m2, m3} : Finset _)),
      Finset.sum_insert (by simp [hm3_ne_m2.symm] : m2 ∉ ({m3} : Finset _)),
      Finset.sum_singleton, m1, m2, m3, a1, hc3_eq]
    ring
  · simp only [BSet.phi2, T, Finset.sum_insert (by simp [hr2_ne.symm, hr3_ne1.symm] : r1 ∉ ({r2, r3} : Finset _)),
      Finset.sum_insert (by simp [hr3_ne2.symm] : r2 ∉ ({r3} : Finset _)),
      Finset.sum_insert (by simp [hc2_ne.symm, hc3_ne1.symm] : c1 ∉ ({c2, c3} : Finset _)),
      Finset.sum_insert (by simp [hc3_ne2.symm] : c2 ∉ ({c3} : Finset _)),
      Finset.sum_insert (by simp [hu2_ne.symm, hu3_ne1.symm] : u1 ∉ ({u2, u3} : Finset _)),
      Finset.sum_insert (by simp [hu3_ne2.symm] : u2 ∉ ({u3} : Finset _)),
      Finset.sum_singleton, u1, u2, u3, b1, hc3_eq]
    ring
  · simp only [BSet.phi3, T, Finset.sum_insert (by simp [hr2_ne.symm, hr3_ne1.symm] : r1 ∉ ({r2, r3} : Finset _)),
      Finset.sum_insert (by simp [hr3_ne2.symm] : r2 ∉ ({r3} : Finset _)),
      Finset.sum_insert (by simp [hc2_ne.symm, hc3_ne1.symm] : c1 ∉ ({c2, c3} : Finset _)),
      Finset.sum_insert (by simp [hc3_ne2.symm] : c2 ∉ ({c3} : Finset _)),
      Finset.sum_insert (by simp [hm2_ne.symm, hm3_ne_m1.symm] : m1 ∉ ({m2, m3} : Finset _)),
      Finset.sum_insert (by simp [hm3_ne_m2.symm] : m2 ∉ ({m3} : Finset _)),
      Finset.sum_insert (by simp [hu2_ne.symm, hu3_ne1.symm] : u1 ∉ ({u2, u3} : Finset _)),
      Finset.sum_insert (by simp [hu3_ne2.symm] : u2 ∉ ({u3} : Finset _)),
      Finset.sum_singleton, m1, m2, m3, u1, u2, u3, hc3_eq, t, half_rem, rem, a1, b1]
    linear_combination (d - 2 - 2 * ((c1.val : ZMod n) - (r1.val : ZMod n)) * (a - 1) -
      (a - 1) ^ 2 - 2 * ((c1.val : ZMod n) + (r1.val : ZMod n)) * (b - 1) - (b - 1) ^ 2) * hi2

/- Local and multi-way absorbers from H1 + H2 -/

private lemma exists_local_abs {n : ℕ} (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (F K : BSet n) (hKbal : K.bal)
    (hKp1 : K.phi1 = 0) (hKp2 : K.phi2 = 0) (hKp3 : K.phi3 = 0)
    (hroom : 40 * (F.R.card + F.C.card + F.M.card + F.P.card + 4 * K.R.card +
      8448 * K.R.card * (Nat.log 2 n + 1)) + 200 < n) :
    ∃ W : BSet n, W.bal ∧ W.R.card ≤ 8448 * K.R.card * (Nat.log 2 n + 1) ∧
      W.disj (F.union K) ∧ W.hasMatch ∧ (W.union K).hasMatch := by
  have hSM : (∑ m ∈ K.M, m) = (∑ c ∈ K.C, (c.val : ZMod n)) - (∑ r ∈ K.R, (r.val : ZMod n)) :=
    sub_eq_zero.mp hKp1
  have hSP : (∑ u ∈ K.P, u) = (∑ c ∈ K.C, (c.val : ZMod n)) + (∑ r ∈ K.R, (r.val : ZMod n)) :=
    sub_eq_zero.mp hKp2
  have hSQ : (∑ m ∈ K.M, m ^ 2) + (∑ u ∈ K.P, u ^ 2) =
      2 * ((∑ r ∈ K.R, (r.val : ZMod n) ^ 2) + (∑ c ∈ K.C, (c.val : ZMod n) ^ 2)) :=
    sub_eq_zero.mp hKp3
  rcases h1 n K.R K.C K.M K.P hodd hKbal.1 hKbal.2.1 hKbal.2.2 hSM hSP hSQ with
    ⟨φ, hφR, hφC, hφM, hφP, hφN⟩
  set N := 256 * K.R.card * (Nat.log 2 n + 1)
  have hroom2 : 40 * (F.R.card + F.C.card + F.M.card + F.P.card +
      K.R.card + K.C.card + K.M.card + K.P.card + 33 * N) + 200 < n := by
    rcases hKbal with ⟨hK1, hK2, hK3⟩
    have : 33 * N = 8448 * K.R.card * (Nat.log 2 n + 1) := by dsimp [N]; ring
    omega
  rcases h2 n N F.R F.C K.R K.C F.M F.P K.M K.P φ hodd hφR hφC hφM hφP hφN hroom2 with
    ⟨WR, WC, WM, WP, Moff, Mon, hWRc, hWCc, hWMc, hWPc, hDR, hDC, hDM, hDP,
     hMoff_m, hMoffR, hMoffC, hMoffM, hMoffP, hMon_m, hMonR, hMonC, hMonM, hMonP⟩
  refine ⟨⟨WR, WC, WM, WP⟩, ⟨hWCc.symm, hWMc.symm, hWPc.symm⟩, ?_,
    ⟨hDR, hDC, hDM, hDP⟩,
    ⟨Moff, hMoff_m, hMoffR, hMoffC, hMoffM, hMoffP⟩,
    ⟨Mon, hMon_m, hMonR, hMonC, hMonM, hMonP⟩⟩
  have : 33 * N = 8448 * K.R.card * (Nat.log 2 n + 1) := by dsimp [N]; ring
  dsimp only; omega

private lemma exists_multi_abs {n : ℕ} (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (t : ℕ) :
    ∀ (l : List (BSet n)) (F : BSet n),
      (∀ K ∈ l, K.bal ∧ K.R.card ≤ t ∧ K.phi1 = 0 ∧ K.phi2 = 0 ∧ K.phi3 = 0 ∧ K.sub F) →
      40 * (F.R.card + F.C.card + F.M.card + F.P.card +
        4 * (l.length * (8448 * t * (Nat.log 2 n + 1))) + 4 * t +
        8448 * t * (Nat.log 2 n + 1)) + 200 < n →
      ∃ W : BSet n, W.bal ∧ W.R.card ≤ l.length * (8448 * t * (Nat.log 2 n + 1)) ∧
        W.disj F ∧ W.hasMatch ∧ ∀ K ∈ l, (W.union K).hasMatch := by
  intro l
  induction l with
  | nil =>
    intro F _ _
    exact ⟨BSet.emp, BSet.bal_emp, by simp [BSet.emp], BSet.disj_emp_left F, BSet.hasMatch_emp,
      fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons K tl ih =>
    intro F hK hroom
    rcases hK K (List.mem_cons_self ..) with ⟨hKb, hKt, hKp1, hKp2, hKp3, hKsub⟩
    set B0 := 8448 * t * (Nat.log 2 n + 1)
    have hK_B0 : 8448 * K.R.card * (Nat.log 2 n + 1) ≤ B0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKt)
    have hroom1 : 40 * (F.R.card + F.C.card + F.M.card + F.P.card + 4 * K.R.card +
        8448 * K.R.card * (Nat.log 2 n + 1)) + 200 < n := by omega
    rcases exists_local_abs h1 h2 hodd F K hKb hKp1 hKp2 hKp3 hroom1 with
      ⟨W1, hW1b, hW1c, hW1d, hW1off, hW1on⟩
    have hW1dF : W1.disj F := (BSet.disj_union_right.mp hW1d).1
    have hW1dK : W1.disj K := (BSet.disj_union_right.mp hW1d).2
    have hW1_le : W1.R.card ≤ B0 := le_trans hW1c hK_B0
    have hroom2 : 40 * ((F.union W1).R.card + (F.union W1).C.card + (F.union W1).M.card +
        (F.union W1).P.card + 4 * (tl.length * B0) + 4 * t + B0) + 200 < n := by
      have hR := Finset.card_union_le F.R W1.R
      have hC := Finset.card_union_le F.C W1.C
      have hM := Finset.card_union_le F.M W1.M
      have hP := Finset.card_union_le F.P W1.P
      simp only [List.length_cons] at hroom
      have hW1C : W1.C.card = W1.R.card := hW1b.1.symm
      have hW1M : W1.M.card = W1.R.card := hW1b.2.1.symm
      have hW1P : W1.P.card = W1.R.card := hW1b.2.2.symm
      dsimp only [BSet.union]
      nlinarith
    rcases ih (F.union W1) (fun K' hK' ↦ by
        rcases hK K' (List.mem_cons_of_mem _ hK') with ⟨a, b, c, d, e, f⟩
        exact ⟨a, b, c, d, e, f.trans (BSet.sub_union_left F W1)⟩) hroom2 with
      ⟨W2, hW2b, hW2c, hW2d, hW2off, hW2on⟩
    have hW2dF : W2.disj F := (BSet.disj_union_right.mp hW2d).1
    have hW2dW1 : W2.disj W1 := (BSet.disj_union_right.mp hW2d).2
    have hW12 := BSet.bal_union hW1b hW2b (BSet.disj_symm hW2dW1)
    refine ⟨W1.union W2, hW12.1, ?_, BSet.disj_union_left.mpr ⟨hW1dF, hW2dF⟩,
      BSet.hasMatch_union (BSet.disj_symm hW2dW1) hW1off hW2off, ?_⟩
    · rw [hW12.2]; simp only [List.length_cons]; nlinarith
    · intro K' hK'
      rcases List.mem_cons.mp hK' with rfl | htl
      · have heq : (W1.union W2).union K' = (W1.union K').union W2 := by
          rw [BSet.union_assoc, BSet.union_comm W2 K', ← BSet.union_assoc]
        rw [heq]
        have hW2dK : W2.disj K' := BSet.disj_symm (BSet.disj_of_sub hKsub (BSet.disj_symm hW2dF))
        exact BSet.hasMatch_union (BSet.disj_union_left.mpr ⟨BSet.disj_symm hW2dW1, BSet.disj_symm hW2dK⟩)
          hW1on hW2off
      · have hK'sub := (hK K' (List.mem_cons_of_mem _ htl)).2.2.2.2.2
        have hW1dK' : W1.disj K' := BSet.disj_symm (BSet.disj_of_sub hK'sub (BSet.disj_symm hW1dF))
        rw [BSet.union_assoc]
        exact BSet.hasMatch_union (BSet.disj_union_right.mpr ⟨BSet.disj_symm hW2dW1, hW1dK'⟩)
          hW1off (hW2on K' htl)

/- Binary token vectors and arithmetic -/

private def bitAt (x j : ℕ) : Bool := (x / 2 ^ j) % 2 == 1

private def unit1 {n : ℕ} (coord : Fin 3) (v : ZMod n) : ZMod n := if coord = 0 then v else 0
private def unit2 {n : ℕ} (coord : Fin 3) (v : ZMod n) : ZMod n := if coord = 1 then v else 0
private def unit3 {n : ℕ} (coord : Fin 3) (v : ZMod n) : ZMod n := if coord = 2 then v else 0

private lemma unit_add {n : ℕ} (coord : Fin 3) (v w : ZMod n) :
    unit1 coord (v + w) = unit1 coord v + unit1 coord w ∧
    unit2 coord (v + w) = unit2 coord v + unit2 coord w ∧
    unit3 coord (v + w) = unit3 coord v + unit3 coord w := by
  fin_cases coord <;> simp [unit1, unit2, unit3]

private lemma unit_zero {n : ℕ} (coord : Fin 3) :
    unit1 coord (0 : ZMod n) = 0 ∧ unit2 coord (0 : ZMod n) = 0 ∧ unit3 coord (0 : ZMod n) = 0 := by
  fin_cases coord <;> simp [unit1, unit2, unit3]

private def vecUnion {n : ℕ} (τ : ℕ → BSet n) (S : Finset ℕ) : BSet n :=
  ⟨S.biUnion fun j ↦ (τ j).R, S.biUnion fun j ↦ (τ j).C,
   S.biUnion fun j ↦ (τ j).M, S.biUnion fun j ↦ (τ j).P⟩

private def vecAct {n : ℕ} (τ : ℕ → BSet n) (b x : ℕ) : BSet n :=
  vecUnion τ ((Finset.range b).filter fun j ↦ bitAt x j)

private def vecInact {n : ℕ} (τ : ℕ → BSet n) (b x : ℕ) : BSet n :=
  vecUnion τ ((Finset.range b).filter fun j ↦ !bitAt x j)

private def vecAll {n : ℕ} (τ : ℕ → BSet n) (b : ℕ) : BSet n :=
  vecUnion τ (Finset.range b)

private def IsBitVec {n : ℕ} (coord : Fin 3) (b : ℕ) (τ : ℕ → BSet n) : Prop :=
  (∀ j < b, (τ j).bal ∧ (τ j).R.card = 3 ∧
    (τ j).phi1 = unit1 coord (2 ^ j : ZMod n) ∧
    (τ j).phi2 = unit2 coord (2 ^ j : ZMod n) ∧
    (τ j).phi3 = unit3 coord (2 ^ j : ZMod n)) ∧
  (∀ i < b, ∀ j < b, i ≠ j → (τ i).disj (τ j))

private lemma vecUnion_empty {n : ℕ} (τ : ℕ → BSet n) : vecUnion τ ∅ = BSet.emp := by
  simp [vecUnion, BSet.emp]

private lemma vecUnion_insert {n : ℕ} (τ : ℕ → BSet n) (j : ℕ) (S : Finset ℕ) :
    vecUnion τ (insert j S) = (τ j).union (vecUnion τ S) := by
  simp [vecUnion, BSet.union, Finset.biUnion_insert]

private lemma vecUnion_disj_right {n : ℕ} {τ : ℕ → BSet n} {S : Finset ℕ} {A : BSet n}
    (h : ∀ j ∈ S, (τ j).disj A) : (vecUnion τ S).disj A := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [vecUnion, Finset.disjoint_biUnion_left] <;> intro j hj
  · exact (h j hj).1
  · exact (h j hj).2.1
  · exact (h j hj).2.2.1
  · exact (h j hj).2.2.2

private lemma vecUnion_disj_sets {n : ℕ} {τ : ℕ → BSet n} {S T : Finset ℕ}
    (hST : Disjoint S T) (hpw : ∀ i ∈ S, ∀ j ∈ T, (τ i).disj (τ j)) :
    (vecUnion τ S).disj (vecUnion τ T) := by
  refine vecUnion_disj_right fun i hi ↦ BSet.disj_symm (vecUnion_disj_right fun j hj ↦ ?_)
  exact BSet.disj_symm (hpw i hi j hj)

private lemma vecUnion_sub {n : ℕ} {τ : ℕ → BSet n} {S T : Finset ℕ} (hST : S ⊆ T) :
    (vecUnion τ S).sub (vecUnion τ T) := by
  refine ⟨Finset.biUnion_subset_biUnion_of_subset_left _ hST,
    Finset.biUnion_subset_biUnion_of_subset_left _ hST,
    Finset.biUnion_subset_biUnion_of_subset_left _ hST,
    Finset.biUnion_subset_biUnion_of_subset_left _ hST⟩

private lemma vecUnion_union {n : ℕ} (τ : ℕ → BSet n) (S T : Finset ℕ) :
    vecUnion τ (S ∪ T) = (vecUnion τ S).union (vecUnion τ T) := by
  simp only [vecUnion, BSet.union]
  congr 1 <;> (ext x; simp [Finset.mem_biUnion, Finset.mem_union, or_and_right, exists_or])

private lemma vecUnion_bal_card {n : ℕ} {coord : Fin 3} {b : ℕ} {τ : ℕ → BSet n}
    (hτ : IsBitVec coord b τ) :
    ∀ S : Finset ℕ, S ⊆ Finset.range b →
      (vecUnion τ S).bal ∧ (vecUnion τ S).R.card = 3 * S.card := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; rw [vecUnion_empty]; exact ⟨BSet.bal_emp, by simp [BSet.emp]⟩
  | insert j S hj ih =>
    intro hsub
    have hjlt : j < b := Finset.mem_range.mp (hsub (Finset.mem_insert_self _ _))
    have hSsub : S ⊆ Finset.range b := (Finset.subset_insert _ _).trans hsub
    rcases ih hSsub with ⟨hSb, hSc⟩
    have hdj : (τ j).disj (vecUnion τ S) := BSet.disj_symm (vecUnion_disj_right fun i hi ↦
      hτ.2 i (Finset.mem_range.mp (hSsub hi)) j hjlt (fun h ↦ hj (h ▸ hi)))
    have hu := BSet.bal_union (hτ.1 j hjlt).1 hSb hdj
    rw [vecUnion_insert, Finset.card_insert_of_notMem hj]
    exact ⟨hu.1, by rw [hu.2, (hτ.1 j hjlt).2.1, hSc]; omega⟩

private lemma vecUnion_phi {n : ℕ} {coord : Fin 3} {b : ℕ} {τ : ℕ → BSet n}
    (hτ : IsBitVec coord b τ) :
    ∀ S : Finset ℕ, S ⊆ Finset.range b →
      (vecUnion τ S).phi1 = unit1 coord (∑ j ∈ S, (2 ^ j : ZMod n)) ∧
      (vecUnion τ S).phi2 = unit2 coord (∑ j ∈ S, (2 ^ j : ZMod n)) ∧
      (vecUnion τ S).phi3 = unit3 coord (∑ j ∈ S, (2 ^ j : ZMod n)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [vecUnion_empty, BSet.phi_emp, unit_zero]
  | insert j S hj ih =>
    intro hsub
    have hjlt : j < b := Finset.mem_range.mp (hsub (Finset.mem_insert_self _ _))
    have hSsub : S ⊆ Finset.range b := (Finset.subset_insert _ _).trans hsub
    rcases ih hSsub with ⟨hp1, hp2, hp3⟩
    have hdj : (τ j).disj (vecUnion τ S) := BSet.disj_symm (vecUnion_disj_right fun i hi ↦
      hτ.2 i (Finset.mem_range.mp (hSsub hi)) j hjlt (fun h ↦ hj (h ▸ hi)))
    have hu := BSet.phi_union hdj
    rw [vecUnion_insert, Finset.sum_insert hj]
    have hta := unit_add coord (2 ^ j : ZMod n) (∑ i ∈ S, (2 ^ i : ZMod n))
    refine ⟨?_, ?_, ?_⟩
    · rw [hu.1, (hτ.1 j hjlt).2.2.1, hp1, hta.1]
    · rw [hu.2.1, (hτ.1 j hjlt).2.2.2.1, hp2, hta.2.1]
    · rw [hu.2.2, (hτ.1 j hjlt).2.2.2.2, hp3, hta.2.2]

private lemma sum_pow_two_bitAt (b x : ℕ) :
    ∑ j ∈ (Finset.range b).filter (fun j ↦ bitAt x j), 2 ^ j = x % 2 ^ b := by
  induction b with
  | zero => simp [Nat.mod_one]
  | succ b ih =>
    have hsplit : (Finset.range (b + 1)).filter (fun j ↦ bitAt x j) =
        if bitAt x b then insert b ((Finset.range b).filter (fun j ↦ bitAt x j))
        else (Finset.range b).filter (fun j ↦ bitAt x j) := by
      ext j
      split_ifs with hb
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hbx⟩
          by_cases hjb : j = b
          · left; exact hjb
          · right; exact ⟨by omega, hbx⟩
        · rintro (rfl | ⟨hj, hbx⟩)
          · exact ⟨by omega, hb⟩
          · exact ⟨by omega, hbx⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hbx⟩
          have hne : j ≠ b := fun h ↦ hb (h ▸ hbx)
          exact ⟨by omega, hbx⟩
        · rintro ⟨hj, hbx⟩; exact ⟨by omega, hbx⟩
    have hmod_step : x % 2 ^ (b + 1) = x % 2 ^ b + (if bitAt x b then 2 ^ b else 0) := by
      have hdiv : x = 2 ^ b * (x / 2 ^ b) + x % 2 ^ b := (Nat.div_add_mod x (2 ^ b)).symm
      have hdiv2 : x / 2 ^ b = 2 * ((x / 2 ^ b) / 2) + (x / 2 ^ b) % 2 :=
        (Nat.div_add_mod (x / 2 ^ b) 2).symm
      have h2b_pos : 0 < 2 ^ b := by positivity
      have hrem_lt : x % 2 ^ b < 2 ^ b := Nat.mod_lt x h2b_pos
      have hbit_eq : (if bitAt x b then 2 ^ b else 0) = ((x / 2 ^ b) % 2) * 2 ^ b := by
        have hlt2 : (x / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        by_cases h : (x / 2 ^ b) % 2 = 1
        · simp [bitAt, h]
        · have h0 : (x / 2 ^ b) % 2 = 0 := by omega
          simp [bitAt, h0]
      rw [hbit_eq]
      have hx_eq : x = 2 ^ (b + 1) * ((x / 2 ^ b) / 2) + (((x / 2 ^ b) % 2) * 2 ^ b + x % 2 ^ b) := by
        rw [pow_succ']
        have := hdiv
        rw [hdiv2] at this
        linarith
      have hlt : ((x / 2 ^ b) % 2) * 2 ^ b + x % 2 ^ b < 2 ^ (b + 1) := by
        have : (x / 2 ^ b) % 2 ≤ 1 := by omega
        rw [pow_succ']; nlinarith
      conv_lhs => rw [hx_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, add_comm]
    rw [hsplit, hmod_step]
    split_ifs with hb
    · have hnot : b ∉ (Finset.range b).filter (fun j ↦ bitAt x j) := by simp
      rw [Finset.sum_insert hnot, ih, add_comm]
    · rw [ih, add_zero]

private lemma vecAct_phi {n : ℕ} {coord : Fin 3} {b : ℕ} {τ : ℕ → BSet n}
    (hτ : IsBitVec coord b τ) (x : ℕ) :
    (vecAct τ b x).phi1 = unit1 coord ((x % 2 ^ b : ℕ) : ZMod n) ∧
    (vecAct τ b x).phi2 = unit2 coord ((x % 2 ^ b : ℕ) : ZMod n) ∧
    (vecAct τ b x).phi3 = unit3 coord ((x % 2 ^ b : ℕ) : ZMod n) := by
  have h := vecUnion_phi hτ ((Finset.range b).filter fun j ↦ bitAt x j) (Finset.filter_subset _ _)
  have hsum : (∑ j ∈ (Finset.range b).filter (fun j ↦ bitAt x j), (2 ^ j : ZMod n)) =
      ((x % 2 ^ b : ℕ) : ZMod n) := by
    rw [← sum_pow_two_bitAt b x]; push_cast; rfl
  rwa [hsum] at h

private lemma vecAct_inact_partition {n : ℕ} {coord : Fin 3} {b : ℕ} {τ : ℕ → BSet n}
    (hτ : IsBitVec coord b τ) (x : ℕ) :
    (vecAct τ b x).disj (vecInact τ b x) ∧
    (vecAct τ b x).union (vecInact τ b x) = vecAll τ b := by
  have hdisjS : Disjoint ((Finset.range b).filter fun j ↦ bitAt x j)
      ((Finset.range b).filter fun j ↦ !bitAt x j) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_filter, Bool.not_eq_true'] at h1 h2
    rw [h1.2] at h2; cases h2.2
  have hunionS : ((Finset.range b).filter fun j ↦ bitAt x j) ∪
      ((Finset.range b).filter fun j ↦ !bitAt x j) = Finset.range b := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; cases hb : bitAt x j
      · right; exact ⟨h, rfl⟩
      · left; exact ⟨h, rfl⟩
  refine ⟨vecUnion_disj_sets hdisjS (fun i hi j hj ↦ ?_), ?_⟩
  · have hne : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisjS hi (heq ▸ hj)
    exact hτ.2 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hne
  · rw [vecAct, vecInact, ← vecUnion_union, hunionS]; rfl

private lemma exists_bit_vec {n : ℕ} [NeZero n] (hodd : Odd n) (coord : Fin 3) :
    ∀ (b : ℕ) (F : BSet n),
      F.R.card + F.C.card + 2 * F.M.card + F.P.card + 15 * b + 10 < n →
      ∃ τ : ℕ → BSet n, IsBitVec coord b τ ∧ (vecAll τ b).disj F := by
  intro b
  induction b with
  | zero =>
    intro F _
    refine ⟨fun _ ↦ BSet.emp, ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩, ?_⟩
    simp [vecAll, vecUnion_empty, BSet.disj_emp_left]
  | succ b ih =>
    intro F hroom
    rcases ih F (by omega) with ⟨τ, hτ, hτF⟩
    have hAll_bc := vecUnion_bal_card hτ (Finset.range b) Subset.rfl
    have hAll_c : (vecAll τ b).R.card = 3 * b := by
      simpa [vecAll, Finset.card_range] using hAll_bc.2
    have hroom_b : (F.union (vecAll τ b)).R.card + (F.union (vecAll τ b)).C.card +
        2 * (F.union (vecAll τ b)).M.card + (F.union (vecAll τ b)).P.card + 10 < n := by
      have hR := Finset.card_union_le F.R (vecAll τ b).R
      have hC := Finset.card_union_le F.C (vecAll τ b).C
      have hM := Finset.card_union_le F.M (vecAll τ b).M
      have hP := Finset.card_union_le F.P (vecAll τ b).P
      rcases hAll_bc.1 with ⟨hbal1, hbal2, hbal3⟩
      dsimp only [BSet.union, vecAll] at *
      omega
    rcases exists_phi_bset hodd (F.union (vecAll τ b))
      (unit1 coord (2 ^ b : ZMod n)) (unit2 coord (2 ^ b : ZMod n)) (unit3 coord (2 ^ b : ZMod n))
      hroom_b with ⟨Tb, hTbb, hTbc, hTbd, hTbp1, hTbp2, hTbp3⟩
    have hTbdF : Tb.disj F := (BSet.disj_union_right.mp hTbd).1
    have hTbdAll : Tb.disj (vecAll τ b) := (BSet.disj_union_right.mp hTbd).2
    let τ' : ℕ → BSet n := fun j ↦ if j = b then Tb else τ j
    have hτ'_eq : ∀ j < b, τ' j = τ j := fun j hj ↦ if_neg (by omega)
    have hAll' : vecAll τ' (b + 1) = Tb.union (vecAll τ b) := by
      have h1 : vecUnion τ' (Finset.range b) = vecUnion τ (Finset.range b) := by
        simp only [vecUnion]
        congr 1 <;> exact Finset.biUnion_congr rfl (fun j hj ↦ by rw [hτ'_eq j (Finset.mem_range.mp hj)])
      rw [vecAll, Finset.range_add_one, vecUnion_insert, h1]; simp [τ', vecAll]
    refine ⟨τ', ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      by_cases hjb : j = b
      · subst hjb; simp only [τ', if_pos rfl]; exact ⟨hTbb, hTbc, hTbp1, hTbp2, hTbp3⟩
      · rw [hτ'_eq j (by omega)]; exact hτ.1 j (by omega)
    · intro i hi j hj hij
      by_cases hib : i = b
      · have hjlt : j < b := by omega
        simp only [τ', if_pos hib, if_neg (by omega : j ≠ b)]
        have hsub : (τ j).sub (vecAll τ b) := by
          have h := vecUnion_sub (τ := τ) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hjlt))
          simpa [vecAll, vecUnion] using h
        exact BSet.disj_symm (BSet.disj_of_sub hsub (BSet.disj_symm hTbdAll))
      · by_cases hjb : j = b
        · have hilt : i < b := by omega
          simp only [τ', if_pos hjb, if_neg hib]
          have hsub : (τ i).sub (vecAll τ b) := by
            have h := vecUnion_sub (τ := τ) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hilt))
            simpa [vecAll, vecUnion] using h
          exact BSet.disj_of_sub hsub (BSet.disj_symm hTbdAll)
        · rw [hτ'_eq i (by omega), hτ'_eq j (by omega)]
          exact hτ.2 i (by omega) j (by omega) hij
    · rw [hAll']
      exact BSet.disj_union_left.mpr ⟨hTbdF, hτF⟩

/- Single 1-bit full adder gadget -/

private def bitOpt {n : ℕ} (T : BSet n) (b : Bool) : BSet n := if b then T else BSet.emp

private lemma exists_full_adder {n : ℕ} [NeZero n] (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (coord : Fin 3) (w : ZMod n) (x y cin F : BSet n)
    (hx : x.bal ∧ x.R.card ≤ 3 ∧ x.phi1 = unit1 coord w ∧ x.phi2 = unit2 coord w ∧ x.phi3 = unit3 coord w ∧ x.sub F)
    (hy : y.bal ∧ y.R.card ≤ 3 ∧ y.phi1 = unit1 coord w ∧ y.phi2 = unit2 coord w ∧ y.phi3 = unit3 coord w ∧ y.sub F)
    (hc : cin.bal ∧ cin.R.card ≤ 3 ∧ cin.phi1 = unit1 coord w ∧ cin.phi2 = unit2 coord w ∧ cin.phi3 = unit3 coord w ∧ cin.sub F)
    (hxy : x.disj y) (hxc : x.disj cin) (hyc : y.disj cin)
    (hroom : 40 * (F.R.card + F.C.card + F.M.card + F.P.card + 13000000 * (Nat.log 2 n + 1)) + 500 < n) :
    ∃ (sout cout G : BSet n),
      sout.bal ∧ sout.R.card = 3 ∧
      sout.phi1 = unit1 coord w ∧ sout.phi2 = unit2 coord w ∧ sout.phi3 = unit3 coord w ∧
      cout.bal ∧ cout.R.card = 3 ∧
      cout.phi1 = unit1 coord (2 * w) ∧ cout.phi2 = unit2 coord (2 * w) ∧ cout.phi3 = unit3 coord (2 * w) ∧
      G.bal ∧ G.R.card ≤ 1300000 * (Nat.log 2 n + 1) ∧
      sout.disj F ∧ cout.disj F ∧ G.disj F ∧
      sout.disj cout ∧ G.disj sout ∧ G.disj cout ∧
      ∀ (bx by_ bc : Bool),
        let tot := bx.toNat + by_.toNat + bc.toNat
        let bs : Bool := (tot % 2 == 1)
        let bc' : Bool := (tot / 2 == 1)
        ((G.union (bitOpt x bx)).union ((bitOpt y by_).union ((bitOpt cin bc).union
          ((bitOpt sout (!bs)).union (bitOpt cout (!bc')))))).hasMatch := by
  rcases exists_phi_bset hodd F (unit1 coord w) (unit2 coord w) (unit3 coord w) (by omega) with
    ⟨sout, hsb, hsc, hsdF, hsp1, hsp2, hsp3⟩
  let F1 := F.union sout
  have hF1_c : F1.R.card + F1.C.card + 2 * F1.M.card + F1.P.card ≤
      F.R.card + F.C.card + 2 * F.M.card + F.P.card + 15 := by
    have := Finset.card_union_le F.R sout.R; have := Finset.card_union_le F.C sout.C
    have := Finset.card_union_le F.M sout.M; have := Finset.card_union_le F.P sout.P
    have := hsb.1; have := hsb.2.1; have := hsb.2.2; dsimp [F1, BSet.union]; omega
  rcases exists_phi_bset hodd F1 (unit1 coord (2 * w)) (unit2 coord (2 * w)) (unit3 coord (2 * w))
    (by omega) with ⟨cout, hcb, hcc, hcdF1, hcp1, hcp2, hcp3⟩
  let F2 := F1.union cout
  have hF2_c : F2.R.card + F2.C.card + 2 * F2.M.card + F2.P.card ≤
      F.R.card + F.C.card + 2 * F.M.card + F.P.card + 30 := by
    have := Finset.card_union_le F1.R cout.R; have := Finset.card_union_le F1.C cout.C
    have := Finset.card_union_le F1.M cout.M; have := Finset.card_union_le F1.P cout.P
    have := hcb.1; have := hcb.2.1; have := hcb.2.2; dsimp [F2, BSet.union]; omega
  rcases exists_phi_bset hodd F2 (unit1 coord (-(3 * w))) (unit2 coord (-(3 * w))) (unit3 coord (-(3 * w)))
    (by omega) with ⟨Z, hZb, hZc, hZdF2, hZp1, hZp2, hZp3⟩
  let F3 := F2.union Z
  have hcdF : cout.disj F := (BSet.disj_union_right.mp hcdF1).1
  have hcds : cout.disj sout := (BSet.disj_union_right.mp hcdF1).2
  have hZdF1 : Z.disj F1 := (BSet.disj_union_right.mp hZdF2).1
  have hZdC : Z.disj cout := (BSet.disj_union_right.mp hZdF2).2
  have hZdF : Z.disj F := (BSet.disj_union_right.mp hZdF1).1
  have hZdS : Z.disj sout := (BSet.disj_union_right.mp hZdF1).2
  let Kcase (bx by_ bc : Bool) : BSet n :=
    let tot := bx.toNat + by_.toNat + bc.toNat
    let bs : Bool := (tot % 2 == 1)
    let bc' : Bool := (tot / 2 == 1)
    ((Z.union (bitOpt x bx)).union ((bitOpt y by_).union ((bitOpt cin bc).union
      ((bitOpt sout (!bs)).union (bitOpt cout (!bc'))))))
  let allBools : List (Bool × Bool × Bool) :=
    [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
     (true, false, false), (true, false, true), (true, true, false), (true, true, true)]
  let lK : List (BSet n) := allBools.map fun p ↦ Kcase p.1 p.2.1 p.2.2
  have hKcase_ok : ∀ (bx by_ bc : Bool),
      (Kcase bx by_ bc).bal ∧ (Kcase bx by_ bc).R.card ≤ 18 ∧
      (Kcase bx by_ bc).phi1 = 0 ∧ (Kcase bx by_ bc).phi2 = 0 ∧ (Kcase bx by_ bc).phi3 = 0 ∧
      (Kcase bx by_ bc).sub F3 := by
    intro bx by_ bc
    have hdx_s : x.disj sout := BSet.disj_of_sub hx.2.2.2.2.2 (BSet.disj_symm hsdF)
    have hdy_s : y.disj sout := BSet.disj_of_sub hy.2.2.2.2.2 (BSet.disj_symm hsdF)
    have hdc_s : cin.disj sout := BSet.disj_of_sub hc.2.2.2.2.2 (BSet.disj_symm hsdF)
    have hdx_c : x.disj cout := BSet.disj_of_sub hx.2.2.2.2.2 (BSet.disj_symm hcdF)
    have hdy_c : y.disj cout := BSet.disj_of_sub hy.2.2.2.2.2 (BSet.disj_symm hcdF)
    have hdc_c : cin.disj cout := BSet.disj_of_sub hc.2.2.2.2.2 (BSet.disj_symm hcdF)
    have hZd_x : Z.disj x := BSet.disj_symm (BSet.disj_of_sub hx.2.2.2.2.2 (BSet.disj_symm hZdF))
    have hZd_y : Z.disj y := BSet.disj_symm (BSet.disj_of_sub hy.2.2.2.2.2 (BSet.disj_symm hZdF))
    have hZd_c : Z.disj cin := BSet.disj_symm (BSet.disj_of_sub hc.2.2.2.2.2 (BSet.disj_symm hZdF))
    have hbo_d : ∀ {A B : BSet n} (b1 b2 : Bool), A.disj B → (bitOpt A b1).disj (bitOpt B b2) := by
      intro A B b1 b2 hd; cases b1 <;> cases b2 <;> simp [bitOpt, BSet.disj_emp_left, BSet.disj_emp_right, hd]
    have hbo_b : ∀ {A : BSet n} (b1 : Bool), A.bal → (bitOpt A b1).bal ∧ (bitOpt A b1).R.card ≤ A.R.card := by
      intro A b1 hb; cases b1
      · exact ⟨BSet.bal_emp, by simp [bitOpt, BSet.emp]⟩
      · exact ⟨hb, le_refl _⟩
    have hbo_s : ∀ {A B : BSet n} (b1 : Bool), A.sub B → (bitOpt A b1).sub B := by
      intro A B b1 hs; cases b1 <;> simp [bitOpt, BSet.emp_sub, hs]
    have hbo_p : ∀ {A : BSet n} (b1 : Bool) (v : ZMod n),
        A.phi1 = unit1 coord v → A.phi2 = unit2 coord v → A.phi3 = unit3 coord v →
        (bitOpt A b1).phi1 = unit1 coord (if b1 then v else 0) ∧
        (bitOpt A b1).phi2 = unit2 coord (if b1 then v else 0) ∧
        (bitOpt A b1).phi3 = unit3 coord (if b1 then v else 0) := by
      intro A b1 v p1 p2 p3; cases b1 <;> simp [bitOpt, BSet.phi_emp, unit_zero, p1, p2, p3]
    set tot := bx.toNat + by_.toNat + bc.toNat
    set bs : Bool := (tot % 2 == 1)
    set bc' : Bool := (tot / 2 == 1)
    have hd1 : (bitOpt sout (!bs)).disj (bitOpt cout (!bc')) := hbo_d _ _ (BSet.disj_symm hcds)
    have hd2 : (bitOpt cin bc).disj ((bitOpt sout (!bs)).union (bitOpt cout (!bc'))) :=
      BSet.disj_union_right.mpr ⟨hbo_d _ _ hdc_s, hbo_d _ _ hdc_c⟩
    have hd3 : (bitOpt y by_).disj ((bitOpt cin bc).union ((bitOpt sout (!bs)).union (bitOpt cout (!bc')))) :=
      BSet.disj_union_right.mpr ⟨hbo_d _ _ hyc, BSet.disj_union_right.mpr ⟨hbo_d _ _ hdy_s, hbo_d _ _ hdy_c⟩⟩
    have hd4 : Z.disj (bitOpt x bx) := by cases bx <;> simp [bitOpt, BSet.disj_emp_right, hZd_x]
    have hd5 : (Z.union (bitOpt x bx)).disj ((bitOpt y by_).union ((bitOpt cin bc).union
        ((bitOpt sout (!bs)).union (bitOpt cout (!bc'))))) := by
      refine BSet.disj_union_left.mpr ⟨?_, ?_⟩
      · refine BSet.disj_union_right.mpr ⟨by cases by_ <;> simp [bitOpt, BSet.disj_emp_right, hZd_y],
          BSet.disj_union_right.mpr ⟨by cases bc <;> simp [bitOpt, BSet.disj_emp_right, hZd_c],
          BSet.disj_union_right.mpr ⟨by cases (!bs) <;> simp [bitOpt, BSet.disj_emp_right, hZdS],
            by cases (!bc') <;> simp [bitOpt, BSet.disj_emp_right, hZdC]⟩⟩⟩
      · refine BSet.disj_union_right.mpr ⟨hbo_d _ _ hxy, BSet.disj_union_right.mpr ⟨hbo_d _ _ hxc,
          BSet.disj_union_right.mpr ⟨hbo_d _ _ hdx_s, hbo_d _ _ hdx_c⟩⟩⟩
    have hu1 := BSet.bal_union (hbo_b (!bs) hsb).1 (hbo_b (!bc') hcb).1 hd1
    have hu2 := BSet.bal_union (hbo_b bc hc.1).1 hu1.1 hd2
    have hu3 := BSet.bal_union (hbo_b by_ hy.1).1 hu2.1 hd3
    have hu4 := BSet.bal_union hZb (hbo_b bx hx.1).1 hd4
    have hu5 := BSet.bal_union hu4.1 hu3.1 hd5
    have hp1 := BSet.phi_union hd1
    have hp2 := BSet.phi_union hd2
    have hp3 := BSet.phi_union hd3
    have hp4 := BSet.phi_union hd4
    have hp5 := BSet.phi_union hd5
    have hpx := hbo_p bx w hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
    have hpy := hbo_p by_ w hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1
    have hpc := hbo_p bc w hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1
    have hps := hbo_p (!bs) w hsp1 hsp2 hsp3
    have hpc' := hbo_p (!bc') (2 * w) hcp1 hcp2 hcp3
    have harith : -(3 * w) + (if bx then w else 0) + ((if by_ then w else 0) +
        ((if bc then w else 0) + ((if !bs then w else 0) + (if !bc' then 2 * w else 0)))) = 0 := by
      cases bx <;> cases by_ <;> cases bc <;> simp [bs, bc', tot] <;> ring
    have hsubF3 : (Kcase bx by_ bc).sub F3 := by
      have hF_F3 : F.sub F3 := ((BSet.sub_union_left F sout).trans (BSet.sub_union_left F1 cout)).trans (BSet.sub_union_left F2 Z)
      have hs_F3 : sout.sub F3 := ((BSet.sub_union_right F sout).trans (BSet.sub_union_left F1 cout)).trans (BSet.sub_union_left F2 Z)
      have hc_F3 : cout.sub F3 := (BSet.sub_union_right F1 cout).trans (BSet.sub_union_left F2 Z)
      have hZ_F3 : Z.sub F3 := BSet.sub_union_right F2 Z
      exact BSet.union_sub (BSet.union_sub hZ_F3 (hbo_s _ (hx.2.2.2.2.2.trans hF_F3)))
        (BSet.union_sub (hbo_s _ (hy.2.2.2.2.2.trans hF_F3))
          (BSet.union_sub (hbo_s _ (hc.2.2.2.2.2.trans hF_F3))
            (BSet.union_sub (hbo_s _ hs_F3) (hbo_s _ hc_F3))))
    refine ⟨hu5.1, ?_, ?_, ?_, ?_, hsubF3⟩
    · have := (hbo_b bx hx.1).2; have := (hbo_b by_ hy.1).2; have := (hbo_b bc hc.1).2
      have := (hbo_b (!bs) hsb).2; have := (hbo_b (!bc') hcb).2
      dsimp only [Kcase]; rw [hu5.2, hu4.2, hu3.2, hu2.2, hu1.2]; omega
    · dsimp only [Kcase]
      rw [hp5.1, hp4.1, hp3.1, hp2.1, hp1.1, hZp1, hpx.1, hpy.1, hpc.1, hps.1, hpc'.1]
      by_cases h0 : coord = 0
      · simp only [unit1, h0, ite_true]; exact harith
      · simp [unit1, h0]
    · dsimp only [Kcase]
      rw [hp5.2.1, hp4.2.1, hp3.2.1, hp2.2.1, hp1.2.1, hZp2, hpx.2.1, hpy.2.1, hpc.2.1, hps.2.1, hpc'.2.1]
      by_cases h1 : coord = 1
      · simp only [unit2, h1, ite_true]; exact harith
      · simp [unit2, h1]
    · dsimp only [Kcase]
      rw [hp5.2.2, hp4.2.2, hp3.2.2, hp2.2.2, hp1.2.2, hZp3, hpx.2.2, hpy.2.2, hpc.2.2, hps.2.2, hpc'.2.2]
      by_cases h2 : coord = 2
      · simp only [unit3, h2, ite_true]; exact harith
      · simp [unit3, h2]
  have hroomW : 40 * (F3.R.card + F3.C.card + F3.M.card + F3.P.card +
      4 * (lK.length * (8448 * 18 * (Nat.log 2 n + 1))) + 4 * 18 +
      8448 * 18 * (Nat.log 2 n + 1)) + 200 < n := by
    have hF3_R : F3.R.card ≤ F.R.card + 9 := by
      have := Finset.card_union_le F2.R Z.R; have := Finset.card_union_le F1.R cout.R
      have := Finset.card_union_le F.R sout.R; dsimp only [F3, F2, F1, BSet.union] at *; omega
    have hF3_C : F3.C.card ≤ F.C.card + 9 := by
      have := Finset.card_union_le F2.C Z.C; have := Finset.card_union_le F1.C cout.C
      have := Finset.card_union_le F.C sout.C
      have := hsb.1; have := hcb.1; have := hZb.1; dsimp only [F3, F2, F1, BSet.union] at *; omega
    have hF3_M : F3.M.card ≤ F.M.card + 9 := by
      have := Finset.card_union_le F2.M Z.M; have := Finset.card_union_le F1.M cout.M
      have := Finset.card_union_le F.M sout.M
      have := hsb.2.1; have := hcb.2.1; have := hZb.2.1; dsimp only [F3, F2, F1, BSet.union] at *; omega
    have hF3_P : F3.P.card ≤ F.P.card + 9 := by
      have := Finset.card_union_le F2.P Z.P; have := Finset.card_union_le F1.P cout.P
      have := Finset.card_union_le F.P sout.P
      have := hsb.2.2; have := hcb.2.2; have := hZb.2.2; dsimp only [F3, F2, F1, BSet.union] at *; omega
    have hlen : lK.length = 8 := rfl
    set L := Nat.log 2 n + 1
    have hL1 : 1 ≤ L := by omega
    rw [hlen]; linarith
  rcases exists_multi_abs h1 h2 hodd 18 lK F3
    (fun K hK ↦ by rcases List.mem_map.mp hK with ⟨p, _, rfl⟩; exact hKcase_ok p.1 p.2.1 p.2.2)
    hroomW with ⟨W, hWb, hWc, hWdF3, _, hWon⟩
  have hWdF2 : W.disj F2 := (BSet.disj_union_right.mp hWdF3).1
  have hWdZ : W.disj Z := (BSet.disj_union_right.mp hWdF3).2
  have hWdF1 : W.disj F1 := (BSet.disj_union_right.mp hWdF2).1
  have hWdC : W.disj cout := (BSet.disj_union_right.mp hWdF2).2
  have hWdF : W.disj F := (BSet.disj_union_right.mp hWdF1).1
  have hWdS : W.disj sout := (BSet.disj_union_right.mp hWdF1).2
  have hGbc := BSet.bal_union hWb hZb hWdZ
  refine ⟨sout, cout, W.union Z, hsb, hsc, hsp1, hsp2, hsp3, hcb, hcc, hcp1, hcp2, hcp3,
    hGbc.1, ?_, hsdF, hcdF, BSet.disj_union_left.mpr ⟨hWdF, hZdF⟩,
    BSet.disj_symm hcds, BSet.disj_union_left.mpr ⟨hWdS, hZdS⟩,
    BSet.disj_union_left.mpr ⟨hWdC, hZdC⟩, ?_⟩
  · have hlen : lK.length = 8 := rfl
    set L := Nat.log 2 n + 1
    have hL1 : 1 ≤ L := by omega
    rw [hGbc.2, hZc]; rw [hlen] at hWc; linarith
  · intro bx by_ bc
    have hmem : Kcase bx by_ bc ∈ lK := List.mem_map.mpr ⟨(bx, by_, bc), by cases bx <;> cases by_ <;> cases bc <;> simp [allBools], rfl⟩
    have hm := hWon (Kcase bx by_ bc) hmem
    dsimp only [Kcase] at hm
    rw [← BSet.union_assoc W (Z.union _), ← BSet.union_assoc W Z] at hm
    exact hm

/- Ripple-carry adder, conditional constant adder, and mod-n adder -/

private lemma bitOpt_partition {n : ℕ} (T : BSet n) (b : Bool) :
    (bitOpt T b).disj (bitOpt T (!b)) ∧ (bitOpt T b).union (bitOpt T (!b)) = T := by
  cases b <;> simp [bitOpt, BSet.disj_emp_left, BSet.disj_emp_right, BSet.emp_union, BSet.union_emp]

private lemma vecAct_succ {n : ℕ} (τ : ℕ → BSet n) (b x : ℕ) :
    vecAct τ (b + 1) x = (vecAct τ b x).union (bitOpt (τ b) (bitAt x b)) := by
  have h : (Finset.range (b + 1)).filter (fun j ↦ bitAt x j) =
      if bitAt x b then insert b ((Finset.range b).filter (fun j ↦ bitAt x j))
      else (Finset.range b).filter (fun j ↦ bitAt x j) := by
    ext j
    split_ifs with hb
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hbx⟩
        by_cases hjb : j = b
        · exact Or.inl hjb
        · exact Or.inr ⟨by omega, hbx⟩
      · rintro (rfl | ⟨hj, hbx⟩)
        · exact ⟨by omega, hb⟩
        · exact ⟨by omega, hbx⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hbx⟩; exact ⟨by have : j ≠ b := fun h ↦ hb (h ▸ hbx); omega, hbx⟩
      · rintro ⟨hj, hbx⟩; exact ⟨by omega, hbx⟩
  rw [vecAct, h]
  split_ifs with hb
  · rw [vecUnion_insert, BSet.union_comm]; simp [vecAct, bitOpt, hb]
  · simp [vecAct, bitOpt, hb, BSet.union_emp]

private lemma vecInact_succ {n : ℕ} (τ : ℕ → BSet n) (b x : ℕ) :
    vecInact τ (b + 1) x = (vecInact τ b x).union (bitOpt (τ b) (!bitAt x b)) := by
  have h : (Finset.range (b + 1)).filter (fun j ↦ !bitAt x j) =
      if !bitAt x b then insert b ((Finset.range b).filter (fun j ↦ !bitAt x j))
      else (Finset.range b).filter (fun j ↦ !bitAt x j) := by
    ext j
    split_ifs with hb
    · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hbx⟩
        by_cases hjb : j = b
        · exact Or.inl hjb
        · exact Or.inr ⟨by omega, hbx⟩
      · rintro (rfl | ⟨hj, hbx⟩)
        · exact ⟨by omega, hb⟩
        · exact ⟨by omega, hbx⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hbx⟩; exact ⟨by have : j ≠ b := fun h ↦ hb (h ▸ hbx); omega, hbx⟩
      · rintro ⟨hj, hbx⟩; exact ⟨by omega, hbx⟩
  rw [vecInact, h]
  split_ifs with hb
  · rw [vecUnion_insert, BSet.union_comm]; simp [vecInact, bitOpt, hb]
  · simp [vecInact, bitOpt, hb, BSet.union_emp]

private lemma ripple_step_arith (b x y : ℕ) :
    let xb := x % 2 ^ b; let yb := y % 2 ^ b
    let x1 := x % 2 ^ (b + 1); let y1 := y % 2 ^ (b + 1)
    let cb : Bool := ((xb + yb) / 2 ^ b == 1)
    let tot := (bitAt x b).toNat + (bitAt y b).toNat + cb.toNat
    bitAt (x1 + y1) b = (tot % 2 == 1) ∧
    ((x1 + y1) / 2 ^ (b + 1) == 1) = (tot / 2 == 1) ∧
    ∀ j < b, bitAt (x1 + y1) j = bitAt (xb + yb) j := by
  have h2b : 0 < 2 ^ b := by positivity
  have hxb : x % 2 ^ b < 2 ^ b := Nat.mod_lt x h2b
  have hyb : y % 2 ^ b < 2 ^ b := Nat.mod_lt y h2b
  have hcb_le : (x % 2 ^ b + y % 2 ^ b) / 2 ^ b ≤ 1 := by
    have : x % 2 ^ b + y % 2 ^ b < 2 * 2 ^ b := by omega
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
  have hcb_val : (((x % 2 ^ b + y % 2 ^ b) / 2 ^ b == 1) : Bool).toNat =
      (x % 2 ^ b + y % 2 ^ b) / 2 ^ b := by
    rcases Nat.eq_zero_or_pos ((x % 2 ^ b + y % 2 ^ b) / 2 ^ b) with h | h
    · rw [h]; rfl
    · have h1 : (x % 2 ^ b + y % 2 ^ b) / 2 ^ b = 1 := Nat.le_antisymm hcb_le h
      rw [h1]; rfl
  have hx1 : x % 2 ^ (b + 1) = x % 2 ^ b + (bitAt x b).toNat * 2 ^ b := by
    have hdiv : x = 2 ^ b * (x / 2 ^ b) + x % 2 ^ b := (Nat.div_add_mod x (2 ^ b)).symm
    have hdiv2 : x / 2 ^ b = 2 * ((x / 2 ^ b) / 2) + (x / 2 ^ b) % 2 := (Nat.div_add_mod _ 2).symm
    have hbit : (bitAt x b).toNat = (x / 2 ^ b) % 2 := by
      have hlt2 : (x / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : (x / 2 ^ b) % 2 = 0 ∨ (x / 2 ^ b) % 2 = 1) with h | h <;> simp [bitAt, h]
    rw [hbit]
    have hx_eq : x = 2 ^ (b + 1) * ((x / 2 ^ b) / 2) + ((x / 2 ^ b) % 2 * 2 ^ b + x % 2 ^ b) := by
      rw [pow_succ']; rw [hdiv2] at hdiv; linarith
    have hlt : (x / 2 ^ b) % 2 * 2 ^ b + x % 2 ^ b < 2 ^ (b + 1) := by
      have : (x / 2 ^ b) % 2 ≤ 1 := by omega
      rw [pow_succ']; nlinarith
    conv_lhs => rw [hx_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, add_comm]
  have hy1 : y % 2 ^ (b + 1) = y % 2 ^ b + (bitAt y b).toNat * 2 ^ b := by
    have hdiv : y = 2 ^ b * (y / 2 ^ b) + y % 2 ^ b := (Nat.div_add_mod y (2 ^ b)).symm
    have hdiv2 : y / 2 ^ b = 2 * ((y / 2 ^ b) / 2) + (y / 2 ^ b) % 2 := (Nat.div_add_mod _ 2).symm
    have hbit : (bitAt y b).toNat = (y / 2 ^ b) % 2 := by
      have hlt2 : (y / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : (y / 2 ^ b) % 2 = 0 ∨ (y / 2 ^ b) % 2 = 1) with h | h <;> simp [bitAt, h]
    rw [hbit]
    have hy_eq : y = 2 ^ (b + 1) * ((y / 2 ^ b) / 2) + ((y / 2 ^ b) % 2 * 2 ^ b + y % 2 ^ b) := by
      rw [pow_succ']; rw [hdiv2] at hdiv; linarith
    have hlt : (y / 2 ^ b) % 2 * 2 ^ b + y % 2 ^ b < 2 ^ (b + 1) := by
      have : (y / 2 ^ b) % 2 ≤ 1 := by omega
      rw [pow_succ']; nlinarith
    conv_lhs => rw [hy_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, add_comm]
  have hsum_eq : x % 2 ^ (b + 1) + y % 2 ^ (b + 1) =
      ((bitAt x b).toNat + (bitAt y b).toNat + ((x % 2 ^ b + y % 2 ^ b) / 2 ^ b)) * 2 ^ b +
        (x % 2 ^ b + y % 2 ^ b) % 2 ^ b := by
    have hdm := (Nat.div_add_mod (x % 2 ^ b + y % 2 ^ b) (2 ^ b)).symm
    rw [hx1, hy1]; linarith
  have hrem_lt : (x % 2 ^ b + y % 2 ^ b) % 2 ^ b < 2 ^ b := Nat.mod_lt _ h2b
  have hdiv_b : (x % 2 ^ (b + 1) + y % 2 ^ (b + 1)) / 2 ^ b =
      (bitAt x b).toNat + (bitAt y b).toNat + ((x % 2 ^ b + y % 2 ^ b) / 2 ^ b) := by
    rw [hsum_eq, mul_comm, Nat.mul_add_div h2b, Nat.div_eq_of_lt hrem_lt, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp only [bitAt, hdiv_b, hcb_val]
  · have hdiv2 : (x % 2 ^ (b + 1) + y % 2 ^ (b + 1)) / 2 ^ (b + 1) =
        ((x % 2 ^ (b + 1) + y % 2 ^ (b + 1)) / 2 ^ b) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hdiv2, hdiv_b, hcb_val]
  · intro j hj
    dsimp only [bitAt]
    have h2j : 0 < 2 ^ j := by positivity
    have hpow : 2 ^ b = 2 ^ j * 2 ^ (b - j) := by rw [← pow_add]; congr 1; omega
    have heven : 2 ∣ 2 ^ (b - j) := by
      have : b - j = (b - j - 1) + 1 := by omega
      rw [this, pow_succ]; exact dvd_mul_left 2 _
    rcases heven with ⟨q, hq⟩
    have hdiff : x % 2 ^ (b + 1) + y % 2 ^ (b + 1) =
        (x % 2 ^ b + y % 2 ^ b) + ((bitAt x b).toNat + (bitAt y b).toNat) * 2 ^ b := by
      rw [hx1, hy1]; ring
    have hdivj : (x % 2 ^ (b + 1) + y % 2 ^ (b + 1)) / 2 ^ j =
        (x % 2 ^ b + y % 2 ^ b) / 2 ^ j + ((bitAt x b).toNat + (bitAt y b).toNat) * (2 * q) := by
      rw [hdiff, hpow, hq]
      have hmul : ((bitAt x b).toNat + (bitAt y b).toNat) * (2 ^ j * (2 * q)) =
          2 ^ j * (((bitAt x b).toNat + (bitAt y b).toNat) * (2 * q)) := by ring
      rw [hmul, add_comm, Nat.mul_add_div h2j, add_comm]
    rw [hdivj]
    have hmod : ((x % 2 ^ b + y % 2 ^ b) / 2 ^ j +
        ((bitAt x b).toNat + (bitAt y b).toNat) * (2 * q)) % 2 =
        ((x % 2 ^ b + y % 2 ^ b) / 2 ^ j) % 2 := by
      have : ((bitAt x b).toNat + (bitAt y b).toNat) * (2 * q) =
          2 * (((bitAt x b).toNat + (bitAt y b).toNat) * q) := by ring
      rw [this, add_comm, Nat.mul_add_mod]
    rw [hmod]

set_option maxHeartbeats 800000 in
private lemma exists_ripple_adder {n : ℕ} [NeZero n] (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (coord : Fin 3) :
    ∀ (b : ℕ) (X Y : ℕ → BSet n) (F : BSet n),
      IsBitVec coord b X → IsBitVec coord b Y →
      (vecAll X b).disj (vecAll Y b) →
      (vecAll X b).sub F → (vecAll Y b).sub F →
      40 * (F.R.card + F.C.card + F.M.card + F.P.card +
        4 * b * (1400000 * (Nat.log 2 n + 1)) + 14000000 * (Nat.log 2 n + 1)) + 1000 < n →
      ∃ (S : ℕ → BSet n) (cout G : BSet n),
        IsBitVec coord b S ∧
        cout.bal ∧ cout.R.card = 3 ∧
        cout.phi1 = unit1 coord (2 ^ b : ZMod n) ∧
        cout.phi2 = unit2 coord (2 ^ b : ZMod n) ∧
        cout.phi3 = unit3 coord (2 ^ b : ZMod n) ∧
        G.bal ∧ G.R.card ≤ b * (1350000 * (Nat.log 2 n + 1)) + 100000 * (Nat.log 2 n + 1) ∧
        (vecAll S b).disj F ∧ cout.disj F ∧ G.disj F ∧
        (vecAll S b).disj cout ∧ G.disj (vecAll S b) ∧ G.disj cout ∧
        ∀ x y : ℕ,
          let s := (x % 2 ^ b + y % 2 ^ b) % 2 ^ b
          let co : Bool := ((x % 2 ^ b + y % 2 ^ b) / 2 ^ b == 1)
          ((G.union (vecAct X b x)).union ((vecAct Y b y).union
            ((vecInact S b s).union (bitOpt cout (!co))))).hasMatch := by
  intro b
  induction b with
  | zero =>
    intro X Y F _ _ _ _ _ hroom
    rcases exists_phi_bset hodd F (unit1 coord 1) (unit2 coord 1) (unit3 coord 1) (by omega) with
      ⟨cout, hcb, hcc, hcdF, hcp1, hcp2, hcp3⟩
    let F1 := F.union cout
    rcases exists_phi_bset hodd F1 (unit1 coord (-1)) (unit2 coord (-1)) (unit3 coord (-1))
      (by
        have := Finset.card_union_le F.R cout.R; have := Finset.card_union_le F.C cout.C
        have := Finset.card_union_le F.M cout.M; have := Finset.card_union_le F.P cout.P
        have := hcb.1; have := hcb.2.1; have := hcb.2.2; dsimp [F1, BSet.union]; omega) with
      ⟨Z, hZb, hZc, hZdF1, hZp1, hZp2, hZp3⟩
    have hZdF : Z.disj F := (BSet.disj_union_right.mp hZdF1).1
    have hZdC : Z.disj cout := (BSet.disj_union_right.mp hZdF1).2
    have hKbc := BSet.bal_union hZb hcb hZdC
    have hKp := BSet.phi_union hZdC
    have hKp1 : (Z.union cout).phi1 = 0 := by rw [hKp.1, hZp1, hcp1]; fin_cases coord <;> simp [unit1]
    have hKp2 : (Z.union cout).phi2 = 0 := by rw [hKp.2.1, hZp2, hcp2]; fin_cases coord <;> simp [unit2]
    have hKp3 : (Z.union cout).phi3 = 0 := by rw [hKp.2.2, hZp3, hcp3]; fin_cases coord <;> simp [unit3]
    rcases exists_local_abs h1 h2 hodd F (Z.union cout) hKbc.1 hKp1 hKp2 hKp3
      (by
        set L := Nat.log 2 n + 1
        have hL1 : 1 ≤ L := by omega
        rw [hKbc.2, hZc, hcc]
        linarith) with ⟨W, hWb, hWc, hWd, _, hWon⟩
    have hWdF : W.disj F := (BSet.disj_union_right.mp hWd).1
    have hWdZC : W.disj (Z.union cout) := (BSet.disj_union_right.mp hWd).2
    have hWdZ : W.disj Z := (BSet.disj_union_right.mp hWdZC).1
    have hWdC : W.disj cout := (BSet.disj_union_right.mp hWdZC).2
    have hGbc := BSet.bal_union hWb hZb hWdZ
    refine ⟨fun _ ↦ BSet.emp, cout, W.union Z,
      ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩,
      hcb, hcc, by simpa using hcp1, by simpa using hcp2, by simpa using hcp3,
      hGbc.1, ?_,
      by simp [vecAll, vecUnion_empty, BSet.disj_emp_left], hcdF,
      BSet.disj_union_left.mpr ⟨hWdF, hZdF⟩,
      by simp [vecAll, vecUnion_empty, BSet.disj_emp_left],
      by simp [vecAll, vecUnion_empty, BSet.disj_emp_right],
      BSet.disj_union_left.mpr ⟨hWdC, hZdC⟩, ?_⟩
    · set L := Nat.log 2 n + 1; have hL1 : 1 ≤ L := by omega
      rw [hGbc.2, hZc]; rw [hKbc.2, hZc, hcc] at hWc; linarith
    · intro x y
      have h01 : (!(0 == 1)) = true := rfl
      dsimp only
      simp only [pow_zero, Nat.mod_one, add_zero, Nat.zero_div, h01,
        vecAct, vecInact, Finset.range_zero, Finset.filter_empty, vecUnion_empty, bitOpt,
        ite_true, BSet.union_emp, BSet.emp_union]
      rwa [BSet.union_assoc]
  | succ b ih =>
    intro X Y F hX hY hXY hXF hYF hroom
    have hXb : IsBitVec coord b X := ⟨fun j hj ↦ hX.1 j (by omega), fun i hi j hj h ↦ hX.2 i (by omega) j (by omega) h⟩
    have hYb : IsBitVec coord b Y := ⟨fun j hj ↦ hY.1 j (by omega), fun i hi j hj h ↦ hY.2 i (by omega) j (by omega) h⟩
    have hXsub : (vecAll X b).sub (vecAll X (b + 1)) := vecUnion_sub (Finset.range_mono (Nat.le_succ b))
    have hYsub : (vecAll Y b).sub (vecAll Y (b + 1)) := vecUnion_sub (Finset.range_mono (Nat.le_succ b))
    have hXYb : (vecAll X b).disj (vecAll Y b) :=
      BSet.disj_of_sub hXsub (BSet.disj_symm (BSet.disj_of_sub hYsub (BSet.disj_symm hXY)))
    rcases ih X Y F hXb hYb hXYb (hXsub.trans hXF) (hYsub.trans hYF)
      (by
        set L := Nat.log 2 n + 1
        have h1 : b * (1400000 * L) ≤ (b + 1) * (1400000 * L) := Nat.mul_le_mul_right _ (Nat.le_succ b)
        linarith) with
      ⟨Sb, cb, Gb, hSb, hcbb, hcbc, hcbp1, hcbp2, hcbp3, hGbb, hGbc,
       hSbF, hcbF, hGbF, hSbcb, hGbSb, hGbcb, hMatchb⟩
    let F1 := ((F.union (vecAll Sb b)).union cb).union Gb
    have hSb_bc := vecUnion_bal_card hSb (Finset.range b) Subset.rfl
    have hSb_c : (vecAll Sb b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hSb_bc.2
    have hF1_bound : F1.R.card + F1.C.card + F1.M.card + F1.P.card ≤
        F.R.card + F.C.card + F.M.card + F.P.card + 12 * b + 12 + 4 * Gb.R.card := by
      have h1 := Finset.card_union_le ((F.union (vecAll Sb b)).union cb).R Gb.R
      have h2 := Finset.card_union_le (F.union (vecAll Sb b)).R cb.R
      have h3 := Finset.card_union_le F.R (vecAll Sb b).R
      have h4 := Finset.card_union_le ((F.union (vecAll Sb b)).union cb).C Gb.C
      have h5 := Finset.card_union_le (F.union (vecAll Sb b)).C cb.C
      have h6 := Finset.card_union_le F.C (vecAll Sb b).C
      have h7 := Finset.card_union_le ((F.union (vecAll Sb b)).union cb).M Gb.M
      have h8 := Finset.card_union_le (F.union (vecAll Sb b)).M cb.M
      have h9 := Finset.card_union_le F.M (vecAll Sb b).M
      have h10 := Finset.card_union_le ((F.union (vecAll Sb b)).union cb).P Gb.P
      have h11 := Finset.card_union_le (F.union (vecAll Sb b)).P cb.P
      have h12 := Finset.card_union_le F.P (vecAll Sb b).P
      have := hSb_bc.1.1; have := hSb_bc.1.2.1; have := hSb_bc.1.2.2
      have := hcbb.1; have := hcbb.2.1; have := hcbb.2.2
      have := hGbb.1; have := hGbb.2.1; have := hGbb.2.2
      dsimp only [F1, BSet.union, vecAll] at *; omega
    have hXb_sub : (X b).sub (vecAll X (b + 1)) := by
      have h := vecUnion_sub (τ := X) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self b)))
      simpa [vecAll, vecUnion] using h
    have hYb_sub : (Y b).sub (vecAll Y (b + 1)) := by
      have h := vecUnion_sub (τ := Y) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (Nat.lt_succ_self b)))
      simpa [vecAll, vecUnion] using h
    have hF_F1 : F.sub F1 := ((BSet.sub_union_left F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hcb_F1 : cb.sub F1 := (BSet.sub_union_right _ cb).trans (BSet.sub_union_left _ _)
    have hXb_ok := hX.1 b (Nat.lt_succ_self b)
    have hYb_ok := hY.1 b (Nat.lt_succ_self b)
    have hXbYb : (X b).disj (Y b) :=
      BSet.disj_of_sub hXb_sub (BSet.disj_symm (BSet.disj_of_sub hYb_sub (BSet.disj_symm hXY)))
    have hXbcb : (X b).disj cb := BSet.disj_of_sub (hXb_sub.trans hXF) (BSet.disj_symm hcbF)
    have hYbcb : (Y b).disj cb := BSet.disj_of_sub (hYb_sub.trans hYF) (BSet.disj_symm hcbF)
    rcases exists_full_adder h1 h2 hodd coord (2 ^ b : ZMod n) (X b) (Y b) cb F1
      ⟨hXb_ok.1, by omega, hXb_ok.2.2.1, hXb_ok.2.2.2.1, hXb_ok.2.2.2.2, (hXb_sub.trans hXF).trans hF_F1⟩
      ⟨hYb_ok.1, by omega, hYb_ok.2.2.1, hYb_ok.2.2.2.1, hYb_ok.2.2.2.2, (hYb_sub.trans hYF).trans hF_F1⟩
      ⟨hcbb, by omega, hcbp1, hcbp2, hcbp3, hcb_F1⟩
      hXbYb hXbcb hYbcb
      (by
        set L := Nat.log 2 n + 1
        have hL1 : 1 ≤ L := by omega
        have hbL : b ≤ b * L := Nat.le_mul_of_pos_right b hL1
        have hmul : 4 * (b + 1) * (1400000 * L) = 4 * b * (1400000 * L) + 5600000 * L := by ring
        have hmul2 : 4 * (b * (1350000 * L)) = 4 * b * (1350000 * L) := by ring
        have hdiff : 4 * b * (1400000 * L) = 4 * b * (1350000 * L) + 200000 * (b * L) := by ring
        linarith) with
      ⟨sb, cout, Gstep, hsbb, hsbc, hsbp1, hsbp2, hsbp3,
       hcoutb, hcoutc, hcoutp1, hcoutp2, hcoutp3, hGstepb, hGstepc,
       hsbF1, hcoutF1, hGstepF1, hsbcout, hGstepsb, hGstepcout, hMatchStep⟩
    have hsbF : sb.disj F := BSet.disj_symm (BSet.disj_of_sub hF_F1 (BSet.disj_symm hsbF1))
    have hsbSb : sb.disj (vecAll Sb b) :=
      BSet.disj_symm (BSet.disj_of_sub (((BSet.sub_union_right F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)) (BSet.disj_symm hsbF1))
    have hsbcb : sb.disj cb := BSet.disj_symm (BSet.disj_of_sub hcb_F1 (BSet.disj_symm hsbF1))
    have hsbGb : sb.disj Gb := BSet.disj_symm (BSet.disj_of_sub (BSet.sub_union_right _ Gb) (BSet.disj_symm hsbF1))
    have hcoutF : cout.disj F := BSet.disj_symm (BSet.disj_of_sub hF_F1 (BSet.disj_symm hcoutF1))
    have hcoutSb : cout.disj (vecAll Sb b) :=
      BSet.disj_symm (BSet.disj_of_sub (((BSet.sub_union_right F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)) (BSet.disj_symm hcoutF1))
    have hcoutcb : cout.disj cb := BSet.disj_symm (BSet.disj_of_sub hcb_F1 (BSet.disj_symm hcoutF1))
    have hcoutGb : cout.disj Gb := BSet.disj_symm (BSet.disj_of_sub (BSet.sub_union_right _ Gb) (BSet.disj_symm hcoutF1))
    have hGstepF : Gstep.disj F := BSet.disj_symm (BSet.disj_of_sub hF_F1 (BSet.disj_symm hGstepF1))
    have hGstepSb : Gstep.disj (vecAll Sb b) :=
      BSet.disj_symm (BSet.disj_of_sub (((BSet.sub_union_right F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)) (BSet.disj_symm hGstepF1))
    have hGstepcb : Gstep.disj cb := BSet.disj_symm (BSet.disj_of_sub hcb_F1 (BSet.disj_symm hGstepF1))
    have hGstepGb : Gstep.disj Gb := BSet.disj_symm (BSet.disj_of_sub (BSet.sub_union_right _ Gb) (BSet.disj_symm hGstepF1))
    let S' : ℕ → BSet n := fun j ↦ if j = b then sb else Sb j
    have hS'_lt : ∀ j < b, S' j = Sb j := fun j hj ↦ if_neg (by omega)
    have hAllS' : vecAll S' (b + 1) = sb.union (vecAll Sb b) := by
      have h1 : vecUnion S' (Finset.range b) = vecUnion Sb (Finset.range b) := by
        simp only [vecUnion]
        congr 1 <;> exact Finset.biUnion_congr rfl (fun j hj ↦ by rw [hS'_lt j (Finset.mem_range.mp hj)])
      rw [vecAll, Finset.range_add_one, vecUnion_insert, h1]; simp [S', vecAll]
    have hS'_bv : IsBitVec coord (b + 1) S' := by
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hjb : j = b
        · subst hjb; simp only [S', if_pos rfl]; exact ⟨hsbb, hsbc, hsbp1, hsbp2, hsbp3⟩
        · rw [hS'_lt j (by omega)]; exact hSb.1 j (by omega)
      · intro i hi j hj hij
        by_cases hib : i = b
        · have hjlt : j < b := by omega
          simp only [S', if_pos hib, if_neg (by omega : j ≠ b)]
          have hsub : (Sb j).sub (vecAll Sb b) := by
            have h := vecUnion_sub (τ := Sb) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hjlt))
            simpa [vecAll, vecUnion] using h
          exact BSet.disj_symm (BSet.disj_of_sub hsub (BSet.disj_symm hsbSb))
        · by_cases hjb : j = b
          · have hilt : i < b := by omega
            simp only [S', if_pos hjb, if_neg hib]
            have hsub : (Sb i).sub (vecAll Sb b) := by
              have h := vecUnion_sub (τ := Sb) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hilt))
              simpa [vecAll, vecUnion] using h
            exact BSet.disj_of_sub hsub (BSet.disj_symm hsbSb)
          · rw [hS'_lt i (by omega), hS'_lt j (by omega)]; exact hSb.2 i (by omega) j (by omega) hij
    let G' := (Gb.union Gstep).union cb
    have hG1 := BSet.bal_union hGbb hGstepb (BSet.disj_symm hGstepGb)
    have hG2 := BSet.bal_union hG1.1 hcbb (BSet.disj_union_left.mpr ⟨hGbcb, hGstepcb⟩)
    have h2pow : (2 : ZMod n) * (2 ^ b : ZMod n) = (2 ^ (b + 1) : ZMod n) := by rw [pow_succ']
    refine ⟨S', cout, G', hS'_bv, hcoutb, hcoutc,
      by rw [← h2pow]; exact hcoutp1, by rw [← h2pow]; exact hcoutp2, by rw [← h2pow]; exact hcoutp3,
      hG2.1, ?_,
      by rw [hAllS']; exact BSet.disj_union_left.mpr ⟨hsbF, hSbF⟩, hcoutF,
      BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hGbF, hGstepF⟩, hcbF⟩,
      by rw [hAllS']; exact BSet.disj_union_left.mpr ⟨hsbcout, BSet.disj_symm hcoutSb⟩,
      by rw [hAllS']; exact BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_union_right.mpr ⟨BSet.disj_symm hsbGb, hGbSb⟩,
         BSet.disj_union_right.mpr ⟨hGstepsb, hGstepSb⟩⟩,
        BSet.disj_union_right.mpr ⟨BSet.disj_symm hsbcb, BSet.disj_symm hSbcb⟩⟩,
      BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_symm hcoutGb, hGstepcout⟩, BSet.disj_symm hcoutcb⟩,
      ?_⟩
    · set L := Nat.log 2 n + 1
      have hL1 : 1 ≤ L := by omega
      have hmul : (b + 1) * (1350000 * L) = b * (1350000 * L) + 1350000 * L := by ring
      rw [hG2.2, hG1.2, hcbc]
      linarith
    · intro x y
      set s_old := (x % 2 ^ b + y % 2 ^ b) % 2 ^ b
      set co_old : Bool := ((x % 2 ^ b + y % 2 ^ b) / 2 ^ b == 1)
      set s_new := (x % 2 ^ (b + 1) + y % 2 ^ (b + 1)) % 2 ^ (b + 1)
      set co_new : Bool := ((x % 2 ^ (b + 1) + y % 2 ^ (b + 1)) / 2 ^ (b + 1) == 1)
      have har := ripple_step_arith b x y
      have hbit_eq : ∀ (a : ℕ) (j : ℕ), j < b + 1 → bitAt (a % 2 ^ (b + 1)) j = bitAt a j := by
        intro a j hj
        dsimp only [bitAt]
        have h2j : 0 < 2 ^ j := by positivity
        have hpow : 2 ^ (b + 1) = 2 ^ j * 2 ^ (b + 1 - j) := by rw [← pow_add]; congr 1; omega
        have heven : 2 ∣ 2 ^ (b + 1 - j) := by
          have : b + 1 - j = (b - j) + 1 := by omega
          rw [this, pow_succ]; exact dvd_mul_left 2 _
        rcases heven with ⟨q, hq⟩
        have hdm := (Nat.div_add_mod a (2 ^ (b + 1))).symm
        have hdiv : a / 2 ^ j = (a % 2 ^ (b + 1)) / 2 ^ j + (a / 2 ^ (b + 1)) * (2 * q) := by
          conv_lhs => rw [hdm, hpow, hq]
          have : 2 ^ j * (2 * q) * (a / (2 ^ j * (2 * q))) = 2 ^ j * ((a / (2 ^ j * (2 * q))) * (2 * q)) := by ring
          rw [this, Nat.mul_add_div h2j, add_comm]
          have : 2 ^ j * (2 * q) = 2 ^ (b + 1) := by rw [← hq, ← hpow]
          rw [this]
        rw [hdiv]
        have : (a / 2 ^ (b + 1)) * (2 * q) = 2 * ((a / 2 ^ (b + 1)) * q) := by ring
        rw [this, Nat.add_mul_mod_self_left]
      have hbit_s_b : bitAt s_new b = (((bitAt x b).toNat + (bitAt y b).toNat + co_old.toNat) % 2 == 1) := by
        rw [hbit_eq _ b (Nat.lt_succ_self b)]; exact har.1
      have hbit_s_lt : ∀ j < b, bitAt s_new j = bitAt s_old j := by
        intro j hj
        rw [hbit_eq _ j (by omega), har.2.2 j hj]
        have hbit_old : ∀ (a : ℕ), bitAt (a % 2 ^ b) j = bitAt a j := by
          intro a; dsimp only [bitAt]
          have h2j : 0 < 2 ^ j := by positivity
          have hpow : 2 ^ b = 2 ^ j * 2 ^ (b - j) := by rw [← pow_add]; congr 1; omega
          have heven : 2 ∣ 2 ^ (b - j) := by
            have : b - j = (b - j - 1) + 1 := by omega
            rw [this, pow_succ]; exact dvd_mul_left 2 _
          rcases heven with ⟨q, hq⟩
          have hdm := (Nat.div_add_mod a (2 ^ b)).symm
          have hdiv : a / 2 ^ j = (a % 2 ^ b) / 2 ^ j + (a / 2 ^ b) * (2 * q) := by
            conv_lhs => rw [hdm, hpow, hq]
            have : 2 ^ j * (2 * q) * (a / (2 ^ j * (2 * q))) = 2 ^ j * ((a / (2 ^ j * (2 * q))) * (2 * q)) := by ring
            rw [this, Nat.mul_add_div h2j, add_comm]
            have : 2 ^ j * (2 * q) = 2 ^ b := by rw [← hq, ← hpow]
            rw [this]
          rw [hdiv]
          have : (a / 2 ^ b) * (2 * q) = 2 * ((a / 2 ^ b) * q) := by ring
          rw [this, Nat.add_mul_mod_self_left]
        exact (hbit_old _).symm
      have hInactS' : vecInact S' (b + 1) s_new = (vecInact Sb b s_old).union (bitOpt sb (!bitAt s_new b)) := by
        rw [vecInact_succ]
        have h1 : vecInact S' b s_new = vecInact Sb b s_old := by
          have hf : (Finset.range b).filter (fun j ↦ !bitAt s_new j) =
              (Finset.range b).filter (fun j ↦ !bitAt s_old j) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨fun ⟨hj, hb⟩ ↦ ⟨hj, by rwa [← hbit_s_lt j hj]⟩, fun ⟨hj, hb⟩ ↦ ⟨hj, by rwa [hbit_s_lt j hj]⟩⟩
          rw [vecInact, vecInact, hf]
          simp only [vecUnion]
          congr 1 <;> exact Finset.biUnion_congr rfl (fun j hj ↦ by rw [hS'_lt j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)])
        simp only [S', if_pos rfl, h1]
      have hco_new_eq : co_new = (((bitAt x b).toNat + (bitAt y b).toNat + co_old.toNat) / 2 == 1) := har.2.1
      have hM1 := hMatchb x y
      dsimp only at hM1
      have hM2 := hMatchStep (bitAt x b) (bitAt y b) co_old
      dsimp only at hM2
      rw [← hbit_s_b, ← hco_new_eq] at hM2
      set A1 := (Gb.union (vecAct X b x)).union ((vecAct Y b y).union ((vecInact Sb b s_old).union (bitOpt cb (!co_old))))
      set A2 := (Gstep.union (bitOpt (X b) (bitAt x b))).union ((bitOpt (Y b) (bitAt y b)).union
        ((bitOpt cb co_old).union ((bitOpt sb (!bitAt s_new b)).union (bitOpt cout (!co_new)))))
      have hdisj12 : A1.disj A2 := by
        have hsubA1 : A1.sub F1 := by
          refine BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ Gb)
            (((vecUnion_sub (Finset.filter_subset _ _)).trans hXsub).trans hXF |>.trans hF_F1))
            (BSet.union_sub (((vecUnion_sub (Finset.filter_subset _ _)).trans hYsub).trans hYF |>.trans hF_F1)
              (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans (((BSet.sub_union_right F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)))
                (by cases !co_old <;> simp [bitOpt, BSet.emp_sub, hcb_F1])))
        have hGstep_d1 : Gstep.disj A1 := BSet.disj_symm (BSet.disj_of_sub hsubA1 (BSet.disj_symm hGstepF1))
        have hsb_d1 : sb.disj A1 := BSet.disj_symm (BSet.disj_of_sub hsubA1 (BSet.disj_symm hsbF1))
        have hcout_d1 : cout.disj A1 := BSet.disj_symm (BSet.disj_of_sub hsubA1 (BSet.disj_symm hcoutF1))
        have hXb_d1 : (X b).disj A1 := by
          have h1 : (X b).disj Gb := BSet.disj_of_sub (hXb_sub.trans hXF) (BSet.disj_symm hGbF)
          have h2 : (X b).disj (vecAct X b x) := BSet.disj_symm (vecUnion_disj_right fun j hj ↦
            hX.2 j (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega) b (Nat.lt_succ_self b)
              (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega))
          have h3 : (X b).disj (vecAct Y b y) := BSet.disj_of_sub hXb_sub
            (BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hYsub) (BSet.disj_symm hXY)))
          have h4 : (X b).disj (vecInact Sb b s_old) := BSet.disj_of_sub (hXb_sub.trans hXF)
            (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hSbF))
          have h5 : (X b).disj (bitOpt cb (!co_old)) := by cases !co_old <;> simp [bitOpt, BSet.disj_emp_right, hXbcb]
          exact BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨h1, h2⟩,
            BSet.disj_union_right.mpr ⟨h3, BSet.disj_union_right.mpr ⟨h4, h5⟩⟩⟩
        have hYb_d1 : (Y b).disj A1 := by
          have h1 : (Y b).disj Gb := BSet.disj_of_sub (hYb_sub.trans hYF) (BSet.disj_symm hGbF)
          have h2 : (Y b).disj (vecAct X b x) := BSet.disj_of_sub hYb_sub
            (BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hXsub) hXY))
          have h3 : (Y b).disj (vecAct Y b y) := BSet.disj_symm (vecUnion_disj_right fun j hj ↦
            hY.2 j (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega) b (Nat.lt_succ_self b)
              (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega))
          have h4 : (Y b).disj (vecInact Sb b s_old) := BSet.disj_of_sub (hYb_sub.trans hYF)
            (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hSbF))
          have h5 : (Y b).disj (bitOpt cb (!co_old)) := by cases !co_old <;> simp [bitOpt, BSet.disj_emp_right, hYbcb]
          exact BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨h1, h2⟩,
            BSet.disj_union_right.mpr ⟨h3, BSet.disj_union_right.mpr ⟨h4, h5⟩⟩⟩
        have hcb_d1 : (bitOpt cb co_old).disj A1 := by
          have h1 : cb.disj Gb := BSet.disj_symm hGbcb
          have h2 : cb.disj (vecAct X b x) := BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans (hXsub.trans hXF)) (BSet.disj_symm hcbF))
          have h3 : cb.disj (vecAct Y b y) := BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans (hYsub.trans hYF)) (BSet.disj_symm hcbF))
          have h4 : cb.disj (vecInact Sb b s_old) := BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hSbcb)
          have h5 : (bitOpt cb co_old).disj (bitOpt cb (!co_old)) := (bitOpt_partition cb co_old).1
          exact BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨by cases co_old <;> simp [bitOpt, BSet.disj_emp_left, h1],
             by cases co_old <;> simp [bitOpt, BSet.disj_emp_left, h2]⟩,
            BSet.disj_union_right.mpr
            ⟨by cases co_old <;> simp [bitOpt, BSet.disj_emp_left, h3],
             BSet.disj_union_right.mpr
             ⟨by cases co_old <;> simp [bitOpt, BSet.disj_emp_left, h4], h5⟩⟩⟩
        refine BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hGstep_d1,
            by cases bitAt x b <;> simp [bitOpt, BSet.disj_emp_left, hXb_d1]⟩,
          BSet.disj_union_left.mpr ⟨by cases bitAt y b <;> simp [bitOpt, BSet.disj_emp_left, hYb_d1],
            BSet.disj_union_left.mpr ⟨hcb_d1,
              BSet.disj_union_left.mpr ⟨by cases !bitAt s_new b <;> simp [bitOpt, BSet.disj_emp_left, hsb_d1],
                by cases !co_new <;> simp [bitOpt, BSet.disj_emp_left, hcout_d1]⟩⟩⟩⟩)
      have hEq : A1.union A2 =
          ((G'.union (vecAct X (b + 1) x)).union ((vecAct Y (b + 1) y).union
            ((vecInact S' (b + 1) s_new).union (bitOpt cout (!co_new))))) := by
        rw [vecAct_succ, vecAct_succ, hInactS']
        have hcb_eq := (bitOpt_partition cb co_old).2
        have hpart : ∀ (U V : BSet n), U.R = V.R → U.C = V.C → U.M = V.M → U.P = V.P → U = V := by
          intro U V h1 h2 h3 h4; cases U; cases V; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
        have hfin : ∀ {α : Type} [DecidableEq α]
            (Gb Gstep Xa Xb Ya Yb Sbi sb cba cbi cb cout_ : Finset α),
            cba ∪ cbi = cb →
            (((Gb ∪ Xa) ∪ (Ya ∪ (Sbi ∪ cbi))) ∪ ((Gstep ∪ Xb) ∪ (Yb ∪ (cba ∪ (sb ∪ cout_))))) =
            ((((Gb ∪ Gstep) ∪ cb) ∪ (Xa ∪ Xb)) ∪ ((Ya ∪ Yb) ∪ ((Sbi ∪ sb) ∪ cout_))) := by
          intro α _ Gb Gstep Xa Xb Ya Yb Sbi sb cba cbi cb cout_ hcb
          rw [← hcb]; ac_rfl
        refine hpart _ _ ?_ ?_ ?_ ?_
        · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.R hcb_eq)
        · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.C hcb_eq)
        · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.M hcb_eq)
        · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.P hcb_eq)
      dsimp only
      rw [← hEq]
      exact BSet.hasMatch_union hdisj12 hM1 hM2

private lemma bset_eq_of_parts {n : ℕ} {U V : BSet n}
    (h1 : U.R = V.R) (h2 : U.C = V.C) (h3 : U.M = V.M) (h4 : U.P = V.P) : U = V := by
  cases U; cases V; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

private lemma exists_cond_const {n : ℕ} [NeZero n] (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (coord : Fin 3) (b : ℕ) (hb : n < 2 ^ b) (c F : BSet n)
    (hc : c.bal ∧ c.R.card = 3 ∧
      c.phi1 = unit1 coord (2 ^ b : ZMod n) ∧
      c.phi2 = unit2 coord (2 ^ b : ZMod n) ∧
      c.phi3 = unit3 coord (2 ^ b : ZMod n) ∧ c.sub F)
    (hroom : 40 * (F.R.card + F.C.card + F.M.card + F.P.card +
      400000 * (b + 2) * (Nat.log 2 n + 1)) + 1000 < n) :
    let r0 := 2 ^ b - n
    ∃ (R : ℕ → BSet n) (G : BSet n),
      IsBitVec coord b R ∧ G.bal ∧
      G.R.card ≤ 60000 * (b + 2) * (Nat.log 2 n + 1) ∧
      (vecAll R b).disj F ∧ G.disj F ∧ G.disj (vecAll R b) ∧
      ∀ bc : Bool,
        ((G.union (bitOpt c bc)).union (vecInact R b (if bc then r0 else 0))).hasMatch := by
  set r0 := 2 ^ b - n
  have hr0_lt : r0 < 2 ^ b := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  have hr0_mod : (r0 : ZMod n) = (2 ^ b : ZMod n) := by
    have h : r0 + n = 2 ^ b := by omega
    have hcast := congrArg (Nat.cast (R := ZMod n)) h
    push_cast at hcast
    rw [ZMod.natCast_self, add_zero] at hcast
    exact hcast
  rcases exists_bit_vec hodd coord b F
    (by
      set L := Nat.log 2 n + 1
      have hL : 1 ≤ L := by omega
      have hbl : b + 2 ≤ (b + 2) * L := Nat.le_mul_of_pos_right _ hL
      linarith) with ⟨R, hR, hRdF⟩
  have hRbc := vecUnion_bal_card hR (Finset.range b) Subset.rfl
  have hRc : (vecAll R b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hRbc.2
  have hRp := vecUnion_phi hR (Finset.range b) Subset.rfl
  let sumAll : ZMod n := ∑ j ∈ Finset.range b, (2 ^ j : ZMod n)
  let F1 := F.union (vecAll R b)
  have hF1_c : F1.R.card + F1.C.card + 2 * F1.M.card + F1.P.card ≤
      F.R.card + F.C.card + 2 * F.M.card + F.P.card + 15 * b := by
    have := Finset.card_union_le F.R (vecAll R b).R; have := Finset.card_union_le F.C (vecAll R b).C
    have := Finset.card_union_le F.M (vecAll R b).M; have := Finset.card_union_le F.P (vecAll R b).P
    have := hRbc.1.1; have := hRbc.1.2.1; have := hRbc.1.2.2; dsimp [F1, BSet.union, vecAll] at *; omega
  rcases exists_phi_bset hodd F1 (unit1 coord (-sumAll)) (unit2 coord (-sumAll)) (unit3 coord (-sumAll))
    (by
      set L := Nat.log 2 n + 1
      have hL : 1 ≤ L := by omega
      have hbl : b + 2 ≤ (b + 2) * L := Nat.le_mul_of_pos_right _ hL
      linarith) with ⟨Z, hZb, hZc, hZdF1, hZp1, hZp2, hZp3⟩
  have hZdF : Z.disj F := (BSet.disj_union_right.mp hZdF1).1
  have hZdR : Z.disj (vecAll R b) := (BSet.disj_union_right.mp hZdF1).2
  let F2 := F1.union Z
  let K0 : BSet n := Z.union (vecAll R b)
  let K1 : BSet n := (Z.union c).union (vecInact R b r0)
  have hcdR : c.disj (vecAll R b) := BSet.disj_of_sub hc.2.2.2.2.2 (BSet.disj_symm hRdF)
  have hZdc : Z.disj c := BSet.disj_symm (BSet.disj_of_sub hc.2.2.2.2.2 (BSet.disj_symm hZdF))
  have hK0_bc := BSet.bal_union hZb hRbc.1 hZdR
  have hK0_p := BSet.phi_union hZdR
  have hK0_ok : K0.bal ∧ K0.R.card ≤ 3 * (b + 2) ∧ K0.phi1 = 0 ∧ K0.phi2 = 0 ∧ K0.phi3 = 0 ∧ K0.sub F2 := by
    refine ⟨hK0_bc.1, by dsimp only [K0, vecAll]; rw [hK0_bc.2, hZc]; dsimp only [vecAll] at hRc; omega, ?_, ?_, ?_,
      BSet.union_sub (BSet.sub_union_right F1 Z) ((BSet.sub_union_right F _).trans (BSet.sub_union_left F1 Z))⟩
    · dsimp only [K0]; rw [hK0_p.1, hZp1]; dsimp only [vecAll]; rw [hRp.1]; fin_cases coord <;> simp [unit1, sumAll]
    · dsimp only [K0]; rw [hK0_p.2.1, hZp2]; dsimp only [vecAll]; rw [hRp.2.1]; fin_cases coord <;> simp [unit2, sumAll]
    · dsimp only [K0]; rw [hK0_p.2.2, hZp3]; dsimp only [vecAll]; rw [hRp.2.2]; fin_cases coord <;> simp [unit3, sumAll]
  have hRpart := vecAct_inact_partition hR r0
  have hRact_p := vecAct_phi hR r0
  rw [Nat.mod_eq_of_lt hr0_lt, hr0_mod] at hRact_p
  have hRinact_p : (vecInact R b r0).phi1 = unit1 coord (sumAll - (2 ^ b : ZMod n)) ∧
      (vecInact R b r0).phi2 = unit2 coord (sumAll - (2 ^ b : ZMod n)) ∧
      (vecInact R b r0).phi3 = unit3 coord (sumAll - (2 ^ b : ZMod n)) := by
    have hu := BSet.phi_union hRpart.1
    rw [hRpart.2] at hu
    have h1 : (vecInact R b r0).phi1 = (vecUnion R (Finset.range b)).phi1 - (vecAct R b r0).phi1 := by
      dsimp only [vecAll] at hu; linear_combination -hu.1
    have h2 : (vecInact R b r0).phi2 = (vecUnion R (Finset.range b)).phi2 - (vecAct R b r0).phi2 := by
      dsimp only [vecAll] at hu; linear_combination -hu.2.1
    have h3 : (vecInact R b r0).phi3 = (vecUnion R (Finset.range b)).phi3 - (vecAct R b r0).phi3 := by
      dsimp only [vecAll] at hu; linear_combination -hu.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, hRp.1, hRact_p.1]; fin_cases coord <;> simp [unit1, sumAll]
    · rw [h2, hRp.2.1, hRact_p.2.1]; fin_cases coord <;> simp [unit2, sumAll]
    · rw [h3, hRp.2.2, hRact_p.2.2]; fin_cases coord <;> simp [unit3, sumAll]
  have hRinact_bc := vecUnion_bal_card hR ((Finset.range b).filter fun j ↦ !bitAt r0 j) (Finset.filter_subset _ _)
  have hRinact_sub : (vecInact R b r0).sub (vecAll R b) := vecUnion_sub (Finset.filter_subset _ _)
  have hZc_bc := BSet.bal_union hZb hc.1 hZdc
  have hZc_d : (Z.union c).disj (vecInact R b r0) :=
    BSet.disj_union_left.mpr ⟨BSet.disj_symm (BSet.disj_of_sub hRinact_sub (BSet.disj_symm hZdR)),
      BSet.disj_symm (BSet.disj_of_sub hRinact_sub (BSet.disj_symm hcdR))⟩
  have hK1_bc := BSet.bal_union hZc_bc.1 hRinact_bc.1 hZc_d
  have hK1_p := BSet.phi_union hZc_d
  have hZc_p := BSet.phi_union hZdc
  have hK1_ok : K1.bal ∧ K1.R.card ≤ 3 * (b + 2) ∧ K1.phi1 = 0 ∧ K1.phi2 = 0 ∧ K1.phi3 = 0 ∧ K1.sub F2 := by
    have hflt_le : ((Finset.range b).filter fun j ↦ !bitAt r0 j).card ≤ b := by
      calc ((Finset.range b).filter fun j ↦ !bitAt r0 j).card ≤ (Finset.range b).card := Finset.card_filter_le _ _
        _ = b := Finset.card_range b
    refine ⟨hK1_bc.1, ?_, ?_, ?_, ?_,
      BSet.union_sub (BSet.union_sub (BSet.sub_union_right F1 Z)
        ((hc.2.2.2.2.2.trans (BSet.sub_union_left F _)).trans (BSet.sub_union_left F1 Z)))
        ((hRinact_sub.trans (BSet.sub_union_right F _)).trans (BSet.sub_union_left F1 Z))⟩
    · dsimp only [K1, vecInact]; rw [hK1_bc.2, hZc_bc.2, hZc, hc.2.1, hRinact_bc.2]; omega
    · rw [hK1_p.1, hZc_p.1, hZp1, hc.2.2.1, hRinact_p.1]; fin_cases coord <;> simp [unit1]
    · rw [hK1_p.2.1, hZc_p.2.1, hZp2, hc.2.2.2.1, hRinact_p.2.1]; fin_cases coord <;> simp [unit2]
    · rw [hK1_p.2.2, hZc_p.2.2, hZp3, hc.2.2.2.2.1, hRinact_p.2.2]; fin_cases coord <;> simp [unit3]
  have hF2_sum : F2.R.card + F2.C.card + F2.M.card + F2.P.card ≤
      F.R.card + F.C.card + F.M.card + F.P.card + 12 * b + 12 := by
    have := Finset.card_union_le F1.R Z.R; have := Finset.card_union_le F1.C Z.C
    have := Finset.card_union_le F1.M Z.M; have := Finset.card_union_le F1.P Z.P
    have := Finset.card_union_le F.R (vecAll R b).R; have := Finset.card_union_le F.C (vecAll R b).C
    have := Finset.card_union_le F.M (vecAll R b).M; have := Finset.card_union_le F.P (vecAll R b).P
    have := hRbc.1.1; have := hRbc.1.2.1; have := hRbc.1.2.2
    have := hZb.1; have := hZb.2.1; have := hZb.2.2; dsimp [F2, F1, BSet.union, vecAll] at *; omega
  rcases exists_multi_abs h1 h2 hodd (3 * (b + 2)) [K0, K1] F2
    (fun K hK ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hK; rcases hK with rfl | rfl; exact hK0_ok; exact hK1_ok)
    (by
      set L := Nat.log 2 n + 1
      have hL : 1 ≤ L := by omega
      have hbl : b + 2 ≤ (b + 2) * L := Nat.le_mul_of_pos_right _ hL
      simp only [List.length_cons, List.length_nil]
      linarith) with
    ⟨W, hWb, hWc, hWdF2, _, hWon⟩
  have hWdF1 : W.disj F1 := (BSet.disj_union_right.mp hWdF2).1
  have hWdZ : W.disj Z := (BSet.disj_union_right.mp hWdF2).2
  have hWdF : W.disj F := (BSet.disj_union_right.mp hWdF1).1
  have hWdR : W.disj (vecAll R b) := (BSet.disj_union_right.mp hWdF1).2
  have hGbc := BSet.bal_union hWb hZb hWdZ
  refine ⟨R, W.union Z, hR, hGbc.1, ?_, hRdF,
    BSet.disj_union_left.mpr ⟨hWdF, hZdF⟩, BSet.disj_union_left.mpr ⟨hWdR, hZdR⟩, ?_⟩
  · set L := Nat.log 2 n + 1
    have hL : 1 ≤ L := by omega
    have hbl : b + 2 ≤ (b + 2) * L := Nat.le_mul_of_pos_right _ hL
    simp only [List.length_cons, List.length_nil] at hWc
    rw [hGbc.2, hZc]
    linarith
  · intro bc
    cases bc with
    | false =>
      have h0 : vecInact R b 0 = vecAll R b := by
        simp only [vecInact, vecAll, bitAt, Nat.zero_div, Nat.zero_mod]
        congr 1; ext j; simp
      have hm := hWon K0 (List.mem_cons_self ..)
      simp only [bitOpt, Bool.false_eq_true, ite_false, BSet.union_emp, h0]
      rwa [BSet.union_assoc]
    | true =>
      have hm := hWon K1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [bitOpt, ite_true]
      dsimp only [K1] at hm
      rw [← BSet.union_assoc W (Z.union c), ← BSet.union_assoc W Z c] at hm
      exact hm

private lemma add_mod_n_three_pass (n b x y : ℕ) (hb1 : n < 2 ^ b) (hb2 : 2 ^ b ≤ 2 * n)
    (hx : x < 2 ^ b) (hy : y < 2 ^ b) :
    let r0 := 2 ^ b - n
    let s1 := (x + y) % 2 ^ b; let c1 := (x + y) / 2 ^ b
    let s2 := (s1 + c1 * r0) % 2 ^ b; let c2 := (s1 + c1 * r0) / 2 ^ b
    let s3 := (s2 + c2 * r0) % 2 ^ b; let c3 := (s2 + c2 * r0) / 2 ^ b
    c3 = 0 ∧ s3 < 2 ^ b ∧ (s3 : ZMod n) = (x : ZMod n) + (y : ZMod n) := by
  set r0 := 2 ^ b - n
  have h2b : 0 < 2 ^ b := by positivity
  have hr0_le : 2 * r0 ≤ 2 ^ b := by omega
  have hr0_z : (r0 : ZMod n) = (2 ^ b : ZMod n) := by
    have h : r0 + n = 2 ^ b := by omega
    have hc := congrArg (Nat.cast (R := ZMod n)) h
    push_cast at hc; rw [ZMod.natCast_self, add_zero] at hc; exact hc
  set s1 := (x + y) % 2 ^ b
  set c1 := (x + y) / 2 ^ b
  have hc1_le : c1 ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  set s2 := (s1 + c1 * r0) % 2 ^ b
  set c2 := (s1 + c1 * r0) / 2 ^ b
  have hc2_le : c2 ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by
    have : s1 < 2 ^ b := Nat.mod_lt _ h2b; nlinarith))
  have hs2_small : c2 = 1 → s2 < r0 := by
    intro h1
    have hdm : 2 ^ b * c2 + s2 = s1 + c1 * r0 := Nat.div_add_mod _ _
    have : s1 < 2 ^ b := Nat.mod_lt _ h2b
    nlinarith
  have hc3 : (s2 + c2 * r0) / 2 ^ b = 0 := by
    apply Nat.div_eq_of_lt
    rcases Nat.eq_zero_or_pos c2 with h0 | hp
    · rw [h0, zero_mul, add_zero]; exact Nat.mod_lt _ h2b
    · have h1 : c2 = 1 := Nat.le_antisymm hc2_le hp
      have := hs2_small h1; rw [h1, one_mul]; omega
  have hmod_step : ∀ a : ℕ, ((a % 2 ^ b + (a / 2 ^ b) * r0 : ℕ) : ZMod n) = (a : ZMod n) := by
    intro a
    have hdm : 2 ^ b * (a / 2 ^ b) + a % 2 ^ b = a := Nat.div_add_mod a (2 ^ b)
    have hc := congrArg (Nat.cast (R := ZMod n)) hdm
    push_cast at hc ⊢
    rw [hr0_z]; linear_combination hc
  refine ⟨hc3, Nat.mod_lt _ h2b, ?_⟩
  have h3 : (((s2 + c2 * r0) % 2 ^ b : ℕ) : ZMod n) = ((s2 + c2 * r0 : ℕ) : ZMod n) := by
    have hdm := Nat.div_add_mod (s2 + c2 * r0) (2 ^ b)
    rw [hc3, mul_zero, zero_add] at hdm
    rw [hdm]
  rw [h3, hmod_step (s1 + c1 * r0), hmod_step (x + y)]
  push_cast; rfl

set_option maxHeartbeats 1600000 in
private lemma exists_mod_n_adder {n : ℕ} [NeZero n] (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (coord : Fin 3) (X Y : ℕ → BSet n) (F : BSet n)
    (hX : IsBitVec coord (Nat.log 2 n + 1) X) (hY : IsBitVec coord (Nat.log 2 n + 1) Y)
    (hXY : (vecAll X (Nat.log 2 n + 1)).disj (vecAll Y (Nat.log 2 n + 1)))
    (hXF : (vecAll X (Nat.log 2 n + 1)).sub F) (hYF : (vecAll Y (Nat.log 2 n + 1)).sub F)
    (hroom : 40 * (F.R.card + F.C.card + F.M.card + F.P.card +
      40000000 * (Nat.log 2 n + 2) ^ 2) + 5000 < n) :
    let b := Nat.log 2 n + 1
    let r0 := 2 ^ b - n
    ∃ (Z : ℕ → BSet n) (G : BSet n),
      IsBitVec coord b Z ∧ G.bal ∧
      G.R.card ≤ 6000000 * (Nat.log 2 n + 2) ^ 2 ∧
      (vecAll Z b).disj F ∧ G.disj F ∧ G.disj (vecAll Z b) ∧
      ∀ x y : ℕ, x < 2 ^ b → y < 2 ^ b →
        let s1 := (x + y) % 2 ^ b; let c1 := (x + y) / 2 ^ b
        let s2 := (s1 + c1 * r0) % 2 ^ b; let c2 := (s1 + c1 * r0) / 2 ^ b
        let s3 := (s2 + c2 * r0) % 2 ^ b
        ((G.union (vecAct X b x)).union ((vecAct Y b y).union (vecInact Z b s3))).hasMatch := by
  set b := Nat.log 2 n + 1
  set Q := (Nat.log 2 n + 2) ^ 2
  have hQ1 : 1 ≤ Q := by dsimp [Q]; exact Nat.one_le_pow 2 _ (by omega)
  have hQ_ge_b : b ≤ Q := by
    have h1 : b ≤ Nat.log 2 n + 2 := by omega
    have h2 : Nat.log 2 n + 2 ≤ Q := Nat.le_self_pow (by norm_num) _
    omega
  have hbb_le_Q : b * b ≤ Q := by
    dsimp [Q]; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hrip_ovh : 4 * b * (1400000 * (Nat.log 2 n + 1)) + 14000000 * (Nat.log 2 n + 1) ≤ 19600000 * Q := by
    change 4 * b * (1400000 * b) + 14000000 * b ≤ 19600000 * Q
    calc 4 * b * (1400000 * b) + 14000000 * b = 5600000 * (b * b) + 14000000 * b := by ring
      _ ≤ 5600000 * Q + 14000000 * Q := Nat.add_le_add (Nat.mul_le_mul_left _ hbb_le_Q) (Nat.mul_le_mul_left _ hQ_ge_b)
      _ = 19600000 * Q := by ring
  have hrip_G : ∀ g : ℕ, g ≤ b * (1350000 * (Nat.log 2 n + 1)) + 100000 * (Nat.log 2 n + 1) → g ≤ 1500000 * Q := by
    intro g hg
    change g ≤ b * (1350000 * b) + 100000 * b at hg
    calc g ≤ 1350000 * (b * b) + 100000 * b := by linarith
      _ ≤ 1350000 * Q + 100000 * Q := Nat.add_le_add (Nat.mul_le_mul_left _ hbb_le_Q) (Nat.mul_le_mul_left _ hQ_ge_b)
      _ ≤ 1500000 * Q := by linarith
  have hcc_ovh : 400000 * (b + 2) * (Nat.log 2 n + 1) ≤ 1200000 * Q := by
    change 400000 * (b + 2) * b ≤ 1200000 * Q
    calc 400000 * (b + 2) * b = 400000 * (b * b) + 800000 * b := by ring
      _ ≤ 400000 * Q + 800000 * Q := Nat.add_le_add (Nat.mul_le_mul_left _ hbb_le_Q) (Nat.mul_le_mul_left _ hQ_ge_b)
      _ = 1200000 * Q := by ring
  have hcc_G : ∀ g : ℕ, g ≤ 60000 * (b + 2) * (Nat.log 2 n + 1) → g ≤ 180000 * Q := by
    intro g hg
    change g ≤ 60000 * (b + 2) * b at hg
    calc g ≤ 60000 * (b * b) + 120000 * b := by linarith
      _ ≤ 60000 * Q + 120000 * Q := Nat.add_le_add (Nat.mul_le_mul_left _ hbb_le_Q) (Nat.mul_le_mul_left _ hQ_ge_b)
      _ = 180000 * Q := by ring
  set r0 := 2 ^ b - n
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hb1 : n < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) n
  have hb2 : 2 ^ b ≤ 2 * n := by
    have h := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
    dsimp [b]; rw [pow_succ']; omega
  have hr0_lt : r0 < 2 ^ b := by omega
  -- Pass 1: ripple(X, Y) -> (S1, c1, G1)
  rcases exists_ripple_adder h1 h2 hodd coord b X Y F hX hY hXY hXF hYF (by linarith) with
    ⟨S1, c1, G1, hS1, hc1b, hc1c, hc1p1, hc1p2, hc1p3, hG1b, hG1c,
     hS1F, hc1F, hG1F, hS1c1, hG1S1, hG1c1, hM1⟩
  have hG1_Q : G1.R.card ≤ 1500000 * Q := hrip_G _ hG1c
  let F1 := ((F.union (vecAll S1 b)).union c1).union G1
  have hS1_bc := vecUnion_bal_card hS1 (Finset.range b) Subset.rfl
  have hS1_c : (vecAll S1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hS1_bc.2
  have hF1_sum : F1.R.card + F1.C.card + F1.M.card + F1.P.card ≤
      F.R.card + F.C.card + F.M.card + F.P.card + 12 * b + 12 + 4 * G1.R.card := by
    have := Finset.card_union_le ((F.union (vecAll S1 b)).union c1).R G1.R
    have := Finset.card_union_le (F.union (vecAll S1 b)).R c1.R
    have := Finset.card_union_le F.R (vecAll S1 b).R
    have := Finset.card_union_le ((F.union (vecAll S1 b)).union c1).C G1.C
    have := Finset.card_union_le (F.union (vecAll S1 b)).C c1.C
    have := Finset.card_union_le F.C (vecAll S1 b).C
    have := Finset.card_union_le ((F.union (vecAll S1 b)).union c1).M G1.M
    have := Finset.card_union_le (F.union (vecAll S1 b)).M c1.M
    have := Finset.card_union_le F.M (vecAll S1 b).M
    have := Finset.card_union_le ((F.union (vecAll S1 b)).union c1).P G1.P
    have := Finset.card_union_le (F.union (vecAll S1 b)).P c1.P
    have := Finset.card_union_le F.P (vecAll S1 b).P
    have := hS1_bc.1.1; have := hS1_bc.1.2.1; have := hS1_bc.1.2.2
    have := hc1b.1; have := hc1b.2.1; have := hc1b.2.2
    have := hG1b.1; have := hG1b.2.1; have := hG1b.2.2
    dsimp [F1, BSet.union, vecAll] at *; omega
  -- Split 1: cond_const(c1) -> (R1, Gs1)
  have hc1_F1 : c1.sub F1 := (BSet.sub_union_right _ c1).trans (BSet.sub_union_left _ _)
  rcases exists_cond_const h1 h2 hodd coord b hb1 c1 F1 ⟨hc1b, hc1c, hc1p1, hc1p2, hc1p3, hc1_F1⟩
    (by linarith) with ⟨R1, Gs1, hR1, hGs1b, hGs1c, hR1F1, hGs1F1, hGs1R1, hMs1⟩
  have hGs1_Q : Gs1.R.card ≤ 180000 * Q := hcc_G _ hGs1c
  let F2 := (F1.union (vecAll R1 b)).union Gs1
  have hR1_bc := vecUnion_bal_card hR1 (Finset.range b) Subset.rfl
  have hR1_c : (vecAll R1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hR1_bc.2
  have hF2_sum : F2.R.card + F2.C.card + F2.M.card + F2.P.card ≤
      F1.R.card + F1.C.card + F1.M.card + F1.P.card + 12 * b + 4 * Gs1.R.card := by
    have := Finset.card_union_le (F1.union (vecAll R1 b)).R Gs1.R; have := Finset.card_union_le F1.R (vecAll R1 b).R
    have := Finset.card_union_le (F1.union (vecAll R1 b)).C Gs1.C; have := Finset.card_union_le F1.C (vecAll R1 b).C
    have := Finset.card_union_le (F1.union (vecAll R1 b)).M Gs1.M; have := Finset.card_union_le F1.M (vecAll R1 b).M
    have := Finset.card_union_le (F1.union (vecAll R1 b)).P Gs1.P; have := Finset.card_union_le F1.P (vecAll R1 b).P
    have := hR1_bc.1.1; have := hR1_bc.1.2.1; have := hR1_bc.1.2.2
    have := hGs1b.1; have := hGs1b.2.1; have := hGs1b.2.2
    dsimp [F2, BSet.union, vecAll] at *; omega
  -- Pass 2: ripple(S1, R1) -> (S2, c2, G2)
  have hS1_F1 : (vecAll S1 b).sub F1 := ((BSet.sub_union_right F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
  have hS1_R1 : (vecAll S1 b).disj (vecAll R1 b) := BSet.disj_of_sub hS1_F1 (BSet.disj_symm hR1F1)
  have hS1_F2 : (vecAll S1 b).sub F2 := (hS1_F1.trans (BSet.sub_union_left F1 _)).trans (BSet.sub_union_left _ _)
  have hR1_F2 : (vecAll R1 b).sub F2 := (BSet.sub_union_right F1 _).trans (BSet.sub_union_left _ _)
  rcases exists_ripple_adder h1 h2 hodd coord b S1 R1 F2 hS1 hR1 hS1_R1 hS1_F2 hR1_F2 (by linarith) with
    ⟨S2, c2, G2, hS2, hc2b, hc2c, hc2p1, hc2p2, hc2p3, hG2b, hG2c,
     hS2F2, hc2F2, hG2F2, hS2c2, hG2S2, hG2c2, hM2⟩
  have hG2_Q : G2.R.card ≤ 1500000 * Q := hrip_G _ hG2c
  let F3 := ((F2.union (vecAll S2 b)).union c2).union G2
  have hS2_bc := vecUnion_bal_card hS2 (Finset.range b) Subset.rfl
  have hS2_c : (vecAll S2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hS2_bc.2
  have hF3_sum : F3.R.card + F3.C.card + F3.M.card + F3.P.card ≤
      F2.R.card + F2.C.card + F2.M.card + F2.P.card + 12 * b + 12 + 4 * G2.R.card := by
    have := Finset.card_union_le ((F2.union (vecAll S2 b)).union c2).R G2.R
    have := Finset.card_union_le (F2.union (vecAll S2 b)).R c2.R
    have := Finset.card_union_le F2.R (vecAll S2 b).R
    have := Finset.card_union_le ((F2.union (vecAll S2 b)).union c2).C G2.C
    have := Finset.card_union_le (F2.union (vecAll S2 b)).C c2.C
    have := Finset.card_union_le F2.C (vecAll S2 b).C
    have := Finset.card_union_le ((F2.union (vecAll S2 b)).union c2).M G2.M
    have := Finset.card_union_le (F2.union (vecAll S2 b)).M c2.M
    have := Finset.card_union_le F2.M (vecAll S2 b).M
    have := Finset.card_union_le ((F2.union (vecAll S2 b)).union c2).P G2.P
    have := Finset.card_union_le (F2.union (vecAll S2 b)).P c2.P
    have := Finset.card_union_le F2.P (vecAll S2 b).P
    have := hS2_bc.1.1; have := hS2_bc.1.2.1; have := hS2_bc.1.2.2
    have := hc2b.1; have := hc2b.2.1; have := hc2b.2.2
    have := hG2b.1; have := hG2b.2.1; have := hG2b.2.2
    dsimp [F3, BSet.union, vecAll] at *; omega
  -- Split 2: cond_const(c2) -> (R2, Gs2)
  have hc2_F3 : c2.sub F3 := (BSet.sub_union_right _ c2).trans (BSet.sub_union_left _ _)
  rcases exists_cond_const h1 h2 hodd coord b hb1 c2 F3 ⟨hc2b, hc2c, hc2p1, hc2p2, hc2p3, hc2_F3⟩
    (by linarith) with ⟨R2, Gs2, hR2, hGs2b, hGs2c, hR2F3, hGs2F3, hGs2R2, hMs2⟩
  have hGs2_Q : Gs2.R.card ≤ 180000 * Q := hcc_G _ hGs2c
  let F4 := (F3.union (vecAll R2 b)).union Gs2
  have hR2_bc := vecUnion_bal_card hR2 (Finset.range b) Subset.rfl
  have hR2_c : (vecAll R2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hR2_bc.2
  have hF4_sum : F4.R.card + F4.C.card + F4.M.card + F4.P.card ≤
      F3.R.card + F3.C.card + F3.M.card + F3.P.card + 12 * b + 4 * Gs2.R.card := by
    have := Finset.card_union_le (F3.union (vecAll R2 b)).R Gs2.R; have := Finset.card_union_le F3.R (vecAll R2 b).R
    have := Finset.card_union_le (F3.union (vecAll R2 b)).C Gs2.C; have := Finset.card_union_le F3.C (vecAll R2 b).C
    have := Finset.card_union_le (F3.union (vecAll R2 b)).M Gs2.M; have := Finset.card_union_le F3.M (vecAll R2 b).M
    have := Finset.card_union_le (F3.union (vecAll R2 b)).P Gs2.P; have := Finset.card_union_le F3.P (vecAll R2 b).P
    have := hR2_bc.1.1; have := hR2_bc.1.2.1; have := hR2_bc.1.2.2
    have := hGs2b.1; have := hGs2b.2.1; have := hGs2b.2.2
    dsimp [F4, BSet.union, vecAll] at *; omega
  -- Pass 3: ripple(S2, R2) -> (S3, c3, G3)
  have hS2_F3 : (vecAll S2 b).sub F3 := ((BSet.sub_union_right F2 _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
  have hS2_R2 : (vecAll S2 b).disj (vecAll R2 b) := BSet.disj_of_sub hS2_F3 (BSet.disj_symm hR2F3)
  have hS2_F4 : (vecAll S2 b).sub F4 := (hS2_F3.trans (BSet.sub_union_left F3 _)).trans (BSet.sub_union_left _ _)
  have hR2_F4 : (vecAll R2 b).sub F4 := (BSet.sub_union_right F3 _).trans (BSet.sub_union_left _ _)
  rcases exists_ripple_adder h1 h2 hodd coord b S2 R2 F4 hS2 hR2 hS2_R2 hS2_F4 hR2_F4 (by linarith) with
    ⟨S3, c3, G3, hS3, hc3b, hc3c, _, _, _, hG3b, hG3c,
     hS3F4, hc3F4, hG3F4, hS3c3, hG3S3, hG3c3, hM3⟩
  have hG3_Q : G3.R.card ≤ 1500000 * Q := hrip_G _ hG3c
  -- Assemble G as disjoint union of all internal pieces
  have hF_F1 : F.sub F1 := ((BSet.sub_union_left F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
  have hF1_F2 : F1.sub F2 := (BSet.sub_union_left F1 _).trans (BSet.sub_union_left _ _)
  have hF2_F3 : F2.sub F3 := ((BSet.sub_union_left F2 _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
  have hF3_F4 : F3.sub F4 := (BSet.sub_union_left F3 _).trans (BSet.sub_union_left _ _)
  -- Build internal G step by step: I1 = S1 u c1 u G1, I2 = R1 u Gs1, I3 = S2 u c2 u G2, I4 = R2 u Gs2, I5 = c3 u G3
  let I1 := ((vecAll S1 b).union c1).union G1
  let I2 := (vecAll R1 b).union Gs1
  let I3 := ((vecAll S2 b).union c2).union G2
  let I4 := (vecAll R2 b).union Gs2
  let I5 := c3.union G3
  have hI1_sub : I1.sub F1 := BSet.union_sub (BSet.union_sub hS1_F1 hc1_F1) (BSet.sub_union_right _ G1)
  have hI2_sub : I2.sub F2 := BSet.union_sub hR1_F2 (BSet.sub_union_right _ Gs1)
  have hI3_sub : I3.sub F3 := BSet.union_sub (BSet.union_sub hS2_F3 hc2_F3) (BSet.sub_union_right _ G2)
  have hI4_sub : I4.sub F4 := BSet.union_sub hR2_F4 (BSet.sub_union_right _ Gs2)
  have hI1_dF : I1.disj F := BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hS1F, hc1F⟩, hG1F⟩
  have hI2_dF1 : I2.disj F1 := BSet.disj_union_left.mpr ⟨hR1F1, hGs1F1⟩
  have hI3_dF2 : I3.disj F2 := BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hS2F2, hc2F2⟩, hG2F2⟩
  have hI4_dF3 : I4.disj F3 := BSet.disj_union_left.mpr ⟨hR2F3, hGs2F3⟩
  have hI5_dF4 : I5.disj F4 := BSet.disj_union_left.mpr ⟨hc3F4, hG3F4⟩
  have hI1_bc1 := BSet.bal_union hS1_bc.1 hc1b hS1c1
  have hI1_bc := BSet.bal_union hI1_bc1.1 hG1b (BSet.disj_union_left.mpr ⟨BSet.disj_symm hG1S1, BSet.disj_symm hG1c1⟩)
  have hI2_bc := BSet.bal_union hR1_bc.1 hGs1b (BSet.disj_symm hGs1R1)
  have hI3_bc1 := BSet.bal_union hS2_bc.1 hc2b hS2c2
  have hI3_bc := BSet.bal_union hI3_bc1.1 hG2b (BSet.disj_union_left.mpr ⟨BSet.disj_symm hG2S2, BSet.disj_symm hG2c2⟩)
  have hI4_bc := BSet.bal_union hR2_bc.1 hGs2b (BSet.disj_symm hGs2R2)
  have hI5_bc := BSet.bal_union hc3b hG3b (BSet.disj_symm hG3c3)
  let G := (((I1.union I2).union I3).union I4).union I5
  have hd12 : I1.disj I2 := BSet.disj_of_sub hI1_sub (BSet.disj_symm hI2_dF1)
  have h12_sub : (I1.union I2).sub F2 := BSet.union_sub (hI1_sub.trans hF1_F2) hI2_sub
  have hd12_3 : (I1.union I2).disj I3 := BSet.disj_of_sub h12_sub (BSet.disj_symm hI3_dF2)
  have h123_sub : ((I1.union I2).union I3).sub F3 := BSet.union_sub (h12_sub.trans hF2_F3) hI3_sub
  have hd123_4 : ((I1.union I2).union I3).disj I4 := BSet.disj_of_sub h123_sub (BSet.disj_symm hI4_dF3)
  have h1234_sub : (((I1.union I2).union I3).union I4).sub F4 := BSet.union_sub (h123_sub.trans hF3_F4) hI4_sub
  have hd1234_5 : (((I1.union I2).union I3).union I4).disj I5 := BSet.disj_of_sub h1234_sub (BSet.disj_symm hI5_dF4)
  have hG_b1 := BSet.bal_union hI1_bc.1 hI2_bc.1 hd12
  have hG_b2 := BSet.bal_union hG_b1.1 hI3_bc.1 hd12_3
  have hG_b3 := BSet.bal_union hG_b2.1 hI4_bc.1 hd123_4
  have hG_b4 := BSet.bal_union hG_b3.1 hI5_bc.1 hd1234_5
  have hS3_dF : (vecAll S3 b).disj F := BSet.disj_symm (BSet.disj_of_sub ((hF_F1.trans hF1_F2).trans (hF2_F3.trans hF3_F4)) (BSet.disj_symm hS3F4))
  have hG_dF : G.disj F := BSet.disj_union_left.mpr
    ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
      ⟨hI1_dF, BSet.disj_symm (BSet.disj_of_sub hF_F1 (BSet.disj_symm hI2_dF1))⟩,
      BSet.disj_symm (BSet.disj_of_sub (hF_F1.trans hF1_F2) (BSet.disj_symm hI3_dF2))⟩,
      BSet.disj_symm (BSet.disj_of_sub ((hF_F1.trans hF1_F2).trans hF2_F3) (BSet.disj_symm hI4_dF3))⟩,
      BSet.disj_symm (BSet.disj_of_sub ((hF_F1.trans hF1_F2).trans (hF2_F3.trans hF3_F4)) (BSet.disj_symm hI5_dF4))⟩
  have hG_dS3 : G.disj (vecAll S3 b) := BSet.disj_union_left.mpr
    ⟨BSet.disj_of_sub h1234_sub (BSet.disj_symm hS3F4),
      BSet.disj_union_left.mpr ⟨BSet.disj_symm hS3c3, hG3S3⟩⟩
  refine ⟨S3, G, hS3, hG_b4.1, ?_, hS3_dF, hG_dF, hG_dS3, ?_⟩
  · dsimp only [G, I1, I2, I3, I4, I5, vecAll]
    rw [hG_b4.2, hG_b3.2, hG_b2.2, hG_b1.2, hI1_bc.2, hI1_bc1.2, hI2_bc.2, hI3_bc.2, hI3_bc1.2,
      hI4_bc.2, hI5_bc.2, hc1c, hc2c, hc3c]
    dsimp only [vecAll] at hS1_c hR1_c hS2_c hR2_c
    change _ ≤ 6000000 * Q
    linarith
  · intro x y hx hy
    have har := add_mod_n_three_pass n b x y hb1 hb2 hx hy
    set s1 := (x + y) % 2 ^ b; set c1n := (x + y) / 2 ^ b
    set s2 := (s1 + c1n * r0) % 2 ^ b; set c2n := (s1 + c1n * r0) / 2 ^ b
    set s3 := (s2 + c2n * r0) % 2 ^ b
    have h2b_pos : 0 < 2 ^ b := by positivity
    have hs1_lt : s1 < 2 ^ b := Nat.mod_lt _ h2b_pos
    have hs2_lt : s2 < 2 ^ b := Nat.mod_lt _ h2b_pos
    have hc1_le : c1n ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith only [hx, hy]))
    have hc1r_lt : c1n * r0 < 2 ^ b :=
      lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right r0 hc1_le) hr0_lt
    have hc2_le : c2n ≤ 1 :=
      Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith only [hs1_lt, hc1r_lt]))
    have hc2r_lt : c2n * r0 < 2 ^ b :=
      lt_of_le_of_lt (by simpa using Nat.mul_le_mul_right r0 hc2_le) hr0_lt
    have h1_val : (if (c1n == 1) then r0 else 0) = c1n * r0 := by
      rcases Nat.eq_zero_or_pos c1n with h0 | hp
      · rw [h0]; change (if false then r0 else 0) = 0 * r0; simp
      · have h1 : c1n = 1 := Nat.le_antisymm hc1_le hp
        rw [h1]; change (if true then r0 else 0) = 1 * r0; simp
    have h2_val : (if (c2n == 1) then r0 else 0) = c2n * r0 := by
      rcases Nat.eq_zero_or_pos c2n with h0 | hp
      · rw [h0]; change (if false then r0 else 0) = 0 * r0; simp
      · have h1 : c2n = 1 := Nat.le_antisymm hc2_le hp
        rw [h1]; change (if true then r0 else 0) = 1 * r0; simp
    have hM1' := hM1 x y
    dsimp only at hM1'
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hM1'
    have hMs1' := hMs1 (c1n == 1)
    rw [h1_val] at hMs1'
    have hM2' := hM2 s1 (c1n * r0)
    dsimp only at hM2'
    rw [Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hc1r_lt] at hM2'
    have hMs2' := hMs2 (c2n == 1)
    rw [h2_val] at hMs2'
    have hM3' := hM3 s2 (c2n * r0)
    dsimp only at hM3'
    have h01 : (!(0 == 1)) = true := rfl
    rw [Nat.mod_eq_of_lt hs2_lt, Nat.mod_eq_of_lt hc2r_lt, har.1, h01] at hM3'
    simp only [bitOpt, ite_true] at hM3'
    -- Combine the 5 pairwise-disjoint matchings!
    set P1 := (G1.union (vecAct X b x)).union ((vecAct Y b y).union ((vecInact S1 b s1).union (bitOpt c1 (!(c1n == 1)))))
    set P2 := (Gs1.union (bitOpt c1 (c1n == 1))).union (vecInact R1 b (c1n * r0))
    set P3 := (G2.union (vecAct S1 b s1)).union ((vecAct R1 b (c1n * r0)).union ((vecInact S2 b s2).union (bitOpt c2 (!(c2n == 1)))))
    set P4 := (Gs2.union (bitOpt c2 (c2n == 1))).union (vecInact R2 b (c2n * r0))
    set P5 := (G3.union (vecAct S2 b s2)).union ((vecAct R2 b (c2n * r0)).union ((vecInact S3 b s3).union c3))
    -- Disjointness checks via filtration F <= F1 <= F2 <= F3 <= F4
    have hsub_P1 : P1.sub F1 := BSet.union_sub
      (BSet.union_sub (BSet.sub_union_right _ G1) ((vecUnion_sub (Finset.filter_subset _ _)).trans (hXF.trans hF_F1)))
      (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans (hYF.trans hF_F1))
        (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hS1_F1)
          (by cases !(c1n == 1) <;> simp [bitOpt, BSet.emp_sub, hc1_F1])))
    have hd_P1_P2 : P1.disj P2 := by
      have hc1_dP1 : (bitOpt c1 (c1n == 1)).disj P1 := by
        have h1 : c1.disj G1 := BSet.disj_symm hG1c1
        have h2 : c1.disj (vecAct X b x) := BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hXF) (BSet.disj_symm hc1F))
        have h3 : c1.disj (vecAct Y b y) := BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hYF) (BSet.disj_symm hc1F))
        have h4 : c1.disj (vecInact S1 b s1) := BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hS1c1)
        have h5 : (bitOpt c1 (c1n == 1)).disj (bitOpt c1 (!(c1n == 1))) := (bitOpt_partition c1 (c1n == 1)).1
        exact BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
          ⟨by cases (c1n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h1],
           by cases (c1n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h2]⟩,
          BSet.disj_union_right.mpr
          ⟨by cases (c1n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h3],
           BSet.disj_union_right.mpr ⟨by cases (c1n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h4], h5⟩⟩⟩
      exact BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P1 (BSet.disj_symm hGs1F1)), hc1_dP1⟩,
        BSet.disj_symm (BSet.disj_of_sub hsub_P1 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hR1F1)))⟩)
    have hsub_P12 : (P1.union P2).sub F2 := BSet.union_sub (hsub_P1.trans hF1_F2)
      (BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ Gs1)
        (by cases (c1n == 1) <;> simp [bitOpt, BSet.emp_sub, hc1_F1.trans hF1_F2]))
        ((vecUnion_sub (Finset.filter_subset _ _)).trans hR1_F2))
    have hd_P12_P3 : (P1.union P2).disj P3 := by
      have hS1a_d : (vecAct S1 b s1).disj (P1.union P2) := by
        have h1 : (vecAll S1 b).disj G1 := BSet.disj_symm hG1S1
        have h2 : (vecAll S1 b).disj F := hS1F
        have h3 : (vecAll S1 b).disj c1 := hS1c1
        have h4 : (vecAll S1 b).disj I2 := BSet.disj_of_sub hS1_F1 (BSet.disj_symm hI2_dF1)
        have hsubA : (vecAct S1 b s1).sub (vecAll S1 b) := vecUnion_sub (Finset.filter_subset _ _)
        refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
          ⟨BSet.disj_of_sub hsubA h1, BSet.disj_of_sub hsubA (BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hXF) (BSet.disj_symm h2)))⟩,
          BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hsubA (BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hYF) (BSet.disj_symm h2))),
            BSet.disj_union_right.mpr ⟨(vecAct_inact_partition hS1 s1).1,
              by cases !(c1n == 1) <;> simp [bitOpt, BSet.disj_emp_right, BSet.disj_of_sub hsubA h3]⟩⟩⟩,
          BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_of_sub hsubA (BSet.disj_symm (BSet.disj_of_sub (BSet.sub_union_right _ Gs1) (BSet.disj_symm h4))),
             by cases (c1n == 1) <;> simp [bitOpt, BSet.disj_emp_right, BSet.disj_of_sub hsubA h3]⟩,
            BSet.disj_of_sub hsubA (BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans (BSet.sub_union_left _ Gs1)) (BSet.disj_symm h4)))⟩⟩
      have hR1a_d : (vecAct R1 b (c1n * r0)).disj (P1.union P2) := by
        have hsubA : (vecAct R1 b (c1n * r0)).sub (vecAll R1 b) := vecUnion_sub (Finset.filter_subset _ _)
        refine BSet.disj_union_right.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P1 (BSet.disj_symm (BSet.disj_of_sub hsubA hR1F1))),
           BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_of_sub hsubA (BSet.disj_symm hGs1R1),
             by cases (c1n == 1) <;> simp [bitOpt, BSet.disj_emp_right, BSet.disj_symm (BSet.disj_of_sub hc1_F1 (BSet.disj_symm (BSet.disj_of_sub hsubA hR1F1)))]⟩,
            (vecAct_inact_partition hR1 (c1n * r0)).1⟩⟩
      exact BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P12 (BSet.disj_symm hG2F2)), hS1a_d⟩,
        BSet.disj_union_left.mpr ⟨hR1a_d, BSet.disj_union_left.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P12 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hS2F2))),
           by cases !(c2n == 1) <;> simp [bitOpt, BSet.disj_emp_left, BSet.disj_symm (BSet.disj_of_sub hsub_P12 (BSet.disj_symm hc2F2))]⟩⟩⟩)
    have hsub_P123 : ((P1.union P2).union P3).sub F3 := BSet.union_sub (hsub_P12.trans hF2_F3)
      (BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ G2) ((vecUnion_sub (Finset.filter_subset _ _)).trans (hS1_F2.trans hF2_F3)))
        (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans (hR1_F2.trans hF2_F3))
          (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hS2_F3)
            (by cases !(c2n == 1) <;> simp [bitOpt, BSet.emp_sub, hc2_F3]))))
    have hd_P123_P4 : ((P1.union P2).union P3).disj P4 := by
      have hc2_d : (bitOpt c2 (c2n == 1)).disj ((P1.union P2).union P3) := by
        have h1 : c2.disj (P1.union P2) := BSet.disj_symm (BSet.disj_of_sub hsub_P12 (BSet.disj_symm hc2F2))
        have h2 : c2.disj G2 := BSet.disj_symm hG2c2
        have h3 : c2.disj (vecAct S1 b s1) := BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hS1_F2) (BSet.disj_symm hc2F2))
        have h4 : c2.disj (vecAct R1 b (c1n * r0)) := BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hR1_F2) (BSet.disj_symm hc2F2))
        have h5 : c2.disj (vecInact S2 b s2) := BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hS2c2)
        refine BSet.disj_union_right.mpr
          ⟨by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h1],
           BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h2],
             by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h3]⟩,
            BSet.disj_union_right.mpr
            ⟨by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h4],
             BSet.disj_union_right.mpr
             ⟨by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_left, h5],
              (bitOpt_partition c2 (c2n == 1)).1⟩⟩⟩⟩
      exact BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P123 (BSet.disj_symm hGs2F3)), hc2_d⟩,
        BSet.disj_symm (BSet.disj_of_sub hsub_P123 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hR2F3)))⟩)
    have hsub_P1234 : (((P1.union P2).union P3).union P4).sub F4 := BSet.union_sub (hsub_P123.trans hF3_F4)
      (BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ Gs2)
        (by cases (c2n == 1) <;> simp [bitOpt, BSet.emp_sub, hc2_F3.trans hF3_F4]))
        ((vecUnion_sub (Finset.filter_subset _ _)).trans hR2_F4))
    have hd_P1234_P5 : (((P1.union P2).union P3).union P4).disj P5 := by
      have hS2a_d : (vecAct S2 b s2).disj (((P1.union P2).union P3).union P4) := by
        have hsubA : (vecAct S2 b s2).sub (vecAll S2 b) := vecUnion_sub (Finset.filter_subset _ _)
        refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P12 (BSet.disj_symm (BSet.disj_of_sub hsubA hS2F2))),
           BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_of_sub hsubA (BSet.disj_symm hG2S2),
             BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hS1_F2) (BSet.disj_symm (BSet.disj_of_sub hsubA hS2F2)))⟩,
            BSet.disj_union_right.mpr
            ⟨BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hR1_F2) (BSet.disj_symm (BSet.disj_of_sub hsubA hS2F2))),
             BSet.disj_union_right.mpr ⟨(vecAct_inact_partition hS2 s2).1,
              by cases !(c2n == 1) <;> simp [bitOpt, BSet.disj_emp_right, BSet.disj_of_sub hsubA hS2c2]⟩⟩⟩⟩,
          BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_of_sub (hsubA.trans hS2_F3) (BSet.disj_symm hGs2F3),
             by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_right, BSet.disj_of_sub hsubA hS2c2]⟩,
            BSet.disj_of_sub (hsubA.trans hS2_F3) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hR2F3))⟩⟩
      have hR2a_d : (vecAct R2 b (c2n * r0)).disj (((P1.union P2).union P3).union P4) := by
        have hsubA : (vecAct R2 b (c2n * r0)).sub (vecAll R2 b) := vecUnion_sub (Finset.filter_subset _ _)
        refine BSet.disj_union_right.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P123 (BSet.disj_symm (BSet.disj_of_sub hsubA hR2F3))),
           BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_of_sub hsubA (BSet.disj_symm hGs2R2),
             by cases (c2n == 1) <;> simp [bitOpt, BSet.disj_emp_right, BSet.disj_symm (BSet.disj_of_sub hc2_F3 (BSet.disj_symm (BSet.disj_of_sub hsubA hR2F3)))]⟩,
            (vecAct_inact_partition hR2 (c2n * r0)).1⟩⟩
      exact BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P1234 (BSet.disj_symm hG3F4)), hS2a_d⟩,
        BSet.disj_union_left.mpr ⟨hR2a_d, BSet.disj_union_left.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hsub_P1234 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hS3F4))),
           BSet.disj_symm (BSet.disj_of_sub hsub_P1234 (BSet.disj_symm hc3F4))⟩⟩⟩)
    have hMall := BSet.hasMatch_union hd_P1234_P5
      (BSet.hasMatch_union hd_P123_P4 (BSet.hasMatch_union hd_P12_P3 (BSet.hasMatch_union hd_P1_P2 hM1' hMs1') hM2') hMs2') hM3'
    have hEq : (((P1.union P2).union P3).union P4).union P5 =
        (G.union (vecAct X b x)).union ((vecAct Y b y).union (vecInact S3 b s3)) := by
      have hpS1 := (vecAct_inact_partition hS1 s1).2
      have hpR1 := (vecAct_inact_partition hR1 (c1n * r0)).2
      have hpS2 := (vecAct_inact_partition hS2 s2).2
      have hpR2 := (vecAct_inact_partition hR2 (c2n * r0)).2
      have hpc1 := (bitOpt_partition c1 (c1n == 1)).2
      have hpc2 := (bitOpt_partition c2 (c2n == 1)).2
      have hfin : ∀ {α : Type} [DecidableEq α]
          (G1 Gs1 G2 Gs2 G3 Xa Ya S3i c3 S1a S1i S1 R1a R1i R1 S2a S2i S2 R2a R2i R2 c1a c1i c1 c2a c2i c2 : Finset α),
          S1a ∪ S1i = S1 → R1a ∪ R1i = R1 → S2a ∪ S2i = S2 → R2a ∪ R2i = R2 →
          c1a ∪ c1i = c1 → c2a ∪ c2i = c2 →
          ((((((G1 ∪ Xa) ∪ (Ya ∪ (S1i ∪ c1i))) ∪ ((Gs1 ∪ c1a) ∪ R1i)) ∪
            ((G2 ∪ S1a) ∪ (R1a ∪ (S2i ∪ c2i)))) ∪ ((Gs2 ∪ c2a) ∪ R2i)) ∪
            ((G3 ∪ S2a) ∪ (R2a ∪ (S3i ∪ c3)))) =
          ((((((((S1 ∪ c1) ∪ G1) ∪ (R1 ∪ Gs1)) ∪ ((S2 ∪ c2) ∪ G2)) ∪ (R2 ∪ Gs2)) ∪ (c3 ∪ G3)) ∪ Xa) ∪
            (Ya ∪ S3i)) := by
        intro α _ G1 Gs1 G2 Gs2 G3 Xa Ya S3i c3 S1a S1i S1 R1a R1i R1 S2a S2i S2 R2a R2i R2 c1a c1i c1 c2a c2i c2
          h1 h2 h3 h4 h5 h6
        rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6]; ac_rfl
      refine bset_eq_of_parts ?_ ?_ ?_ ?_
      · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (congrArg BSet.R hpS1) (congrArg BSet.R hpR1) (congrArg BSet.R hpS2)
          (congrArg BSet.R hpR2) (congrArg BSet.R hpc1) (congrArg BSet.R hpc2)
      · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (congrArg BSet.C hpS1) (congrArg BSet.C hpR1) (congrArg BSet.C hpS2)
          (congrArg BSet.C hpR2) (congrArg BSet.C hpc1) (congrArg BSet.C hpc2)
      · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (congrArg BSet.M hpS1) (congrArg BSet.M hpR1) (congrArg BSet.M hpS2)
          (congrArg BSet.M hpR2) (congrArg BSet.M hpc1) (congrArg BSet.M hpc2)
      · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (congrArg BSet.P hpS1) (congrArg BSet.P hpR1) (congrArg BSet.P hpS2)
          (congrArg BSet.P hpR2) (congrArg BSet.P hpc1) (congrArg BSet.P hpc2)
    dsimp only; rwa [← hEq]

/- Slot encoder, linear mod-n chain over m slots, root absorber, and main -/

private def qPhi1 {n : ℕ} (q : Fin n × Fin n × ZMod n × ZMod n) : ZMod n :=
  q.2.2.1 - ((q.2.1.val : ZMod n) - (q.1.val : ZMod n))

private def qPhi2 {n : ℕ} (q : Fin n × Fin n × ZMod n × ZMod n) : ZMod n :=
  q.2.2.2 - ((q.2.1.val : ZMod n) + (q.1.val : ZMod n))

private def qPhi3 {n : ℕ} (q : Fin n × Fin n × ZMod n × ZMod n) : ZMod n :=
  q.2.2.1 ^ 2 + q.2.2.2 ^ 2 - 2 * ((q.1.val : ZMod n) ^ 2 + (q.2.1.val : ZMod n) ^ 2)

private lemma exists_slot_encoder {n : ℕ} [NeZero n] (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (D : ℕ) (opts : Finset (Fin n × Fin n × ZMod n × ZMod n)) (F : BSet n)
    (hopts_c : opts.card ≤ D)
    (hopts_in : ∀ q ∈ opts, q.1 ∈ F.R ∧ q.2.1 ∈ F.C ∧ q.2.2.1 ∈ F.M ∧ q.2.2.2 ∈ F.P)
    (hroom : 40 * (F.R.card + F.C.card + F.M.card + F.P.card +
      400000 * (D + 2) * (Nat.log 2 n + 2) ^ 2) + 5000 < n) :
    let b := Nat.log 2 n + 1
    ∃ (U0 U1 U2 : ℕ → BSet n) (G : BSet n),
      IsBitVec 0 b U0 ∧ IsBitVec 1 b U1 ∧ IsBitVec 2 b U2 ∧
      G.bal ∧ G.R.card ≤ 100000 * (D + 1) * (Nat.log 2 n + 2) ^ 2 ∧
      (vecAll U0 b).disj F ∧ (vecAll U1 b).disj F ∧ (vecAll U2 b).disj F ∧ G.disj F ∧
      (vecAll U0 b).disj (vecAll U1 b) ∧ (vecAll U0 b).disj (vecAll U2 b) ∧
      (vecAll U1 b).disj (vecAll U2 b) ∧
      G.disj (vecAll U0 b) ∧ G.disj (vecAll U1 b) ∧ G.disj (vecAll U2 b) ∧
      ∀ q ∈ opts,
        ((G.union (BSet.sing q)).union
          ((vecInact U0 b (qPhi1 q).val).union
            ((vecInact U1 b (qPhi2 q).val).union (vecInact U2 b (qPhi3 q).val)))).hasMatch := by
  classical
  set b := Nat.log 2 n + 1
  set Q := (Nat.log 2 n + 2) ^ 2
  have hQ_ge_b : b ≤ Q := by
    have h1 : b ≤ Nat.log 2 n + 2 := by omega
    have h2 : Nat.log 2 n + 2 ≤ Q := Nat.le_self_pow (by norm_num) _
    omega
  have hDQ_ge : 800000 * Q ≤ 400000 * (D + 2) * Q :=
    Nat.mul_le_mul_right Q (by omega)
  have hb1 : n < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) n
  rcases exists_bit_vec hodd 0 b F (by omega) with ⟨U0, hU0, hU0F⟩
  let F1 := F.union (vecAll U0 b)
  have hU0_bc := vecUnion_bal_card hU0 (Finset.range b) Subset.rfl
  have hU0_c : (vecAll U0 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hU0_bc.2
  have hF1_sum : F1.R.card + F1.C.card + 2 * F1.M.card + F1.P.card ≤
      F.R.card + F.C.card + 2 * F.M.card + F.P.card + 15 * b := by
    have := Finset.card_union_le F.R (vecAll U0 b).R; have := Finset.card_union_le F.C (vecAll U0 b).C
    have := Finset.card_union_le F.M (vecAll U0 b).M; have := Finset.card_union_le F.P (vecAll U0 b).P
    have := hU0_bc.1.1; have := hU0_bc.1.2.1; have := hU0_bc.1.2.2; dsimp [F1, BSet.union, vecAll] at *; omega
  rcases exists_bit_vec hodd 1 b F1 (by omega) with ⟨U1, hU1, hU1F1⟩
  let F2 := F1.union (vecAll U1 b)
  have hU1_bc := vecUnion_bal_card hU1 (Finset.range b) Subset.rfl
  have hU1_c : (vecAll U1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hU1_bc.2
  have hF2_sum : F2.R.card + F2.C.card + 2 * F2.M.card + F2.P.card ≤
      F1.R.card + F1.C.card + 2 * F1.M.card + F1.P.card + 15 * b := by
    have := Finset.card_union_le F1.R (vecAll U1 b).R; have := Finset.card_union_le F1.C (vecAll U1 b).C
    have := Finset.card_union_le F1.M (vecAll U1 b).M; have := Finset.card_union_le F1.P (vecAll U1 b).P
    have := hU1_bc.1.1; have := hU1_bc.1.2.1; have := hU1_bc.1.2.2; dsimp [F2, BSet.union, vecAll] at *; omega
  rcases exists_bit_vec hodd 2 b F2 (by omega) with ⟨U2, hU2, hU2F2⟩
  let F3 := F2.union (vecAll U2 b)
  have hU2_bc := vecUnion_bal_card hU2 (Finset.range b) Subset.rfl
  have hU2_c : (vecAll U2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hU2_bc.2
  have hF3_sum : F3.R.card + F3.C.card + 2 * F3.M.card + F3.P.card ≤
      F2.R.card + F2.C.card + 2 * F2.M.card + F2.P.card + 15 * b := by
    have := Finset.card_union_le F2.R (vecAll U2 b).R; have := Finset.card_union_le F2.C (vecAll U2 b).C
    have := Finset.card_union_le F2.M (vecAll U2 b).M; have := Finset.card_union_le F2.P (vecAll U2 b).P
    have := hU2_bc.1.1; have := hU2_bc.1.2.1; have := hU2_bc.1.2.2; dsimp [F3, BSet.union, vecAll] at *; omega
  let sumAll : ZMod n := ∑ j ∈ Finset.range b, (2 ^ j : ZMod n)
  rcases exists_phi_bset hodd F3 (-sumAll) (-sumAll) (-sumAll) (by omega) with
    ⟨Z, hZb, hZc, hZdF3, hZp1, hZp2, hZp3⟩
  let F4 := F3.union Z
  have hU1F : (vecAll U1 b).disj F := (BSet.disj_union_right.mp hU1F1).1
  have hU1U0 : (vecAll U1 b).disj (vecAll U0 b) := (BSet.disj_union_right.mp hU1F1).2
  have hU2F1 : (vecAll U2 b).disj F1 := (BSet.disj_union_right.mp hU2F2).1
  have hU2U1 : (vecAll U2 b).disj (vecAll U1 b) := (BSet.disj_union_right.mp hU2F2).2
  have hU2F : (vecAll U2 b).disj F := (BSet.disj_union_right.mp hU2F1).1
  have hU2U0 : (vecAll U2 b).disj (vecAll U0 b) := (BSet.disj_union_right.mp hU2F1).2
  have hZdF2 : Z.disj F2 := (BSet.disj_union_right.mp hZdF3).1
  have hZdU2 : Z.disj (vecAll U2 b) := (BSet.disj_union_right.mp hZdF3).2
  have hZdF1 : Z.disj F1 := (BSet.disj_union_right.mp hZdF2).1
  have hZdU1 : Z.disj (vecAll U1 b) := (BSet.disj_union_right.mp hZdF2).2
  have hZdF : Z.disj F := (BSet.disj_union_right.mp hZdF1).1
  have hZdU0 : Z.disj (vecAll U0 b) := (BSet.disj_union_right.mp hZdF1).2
  let Kq (q : Fin n × Fin n × ZMod n × ZMod n) : BSet n :=
    (Z.union (BSet.sing q)).union
      ((vecInact U0 b (qPhi1 q).val).union
        ((vecInact U1 b (qPhi2 q).val).union (vecInact U2 b (qPhi3 q).val)))
  let lK : List (BSet n) := opts.toList.map Kq
  have hlK_len : lK.length ≤ D := by simp [lK, Finset.length_toList]; exact hopts_c
  have hKq_ok : ∀ q ∈ opts,
      (Kq q).bal ∧ (Kq q).R.card ≤ 9 * b + 4 ∧
      (Kq q).phi1 = 0 ∧ (Kq q).phi2 = 0 ∧ (Kq q).phi3 = 0 ∧ (Kq q).sub F4 := by
    intro q hq
    have hqF : (BSet.sing q).sub F := by
      rcases hopts_in q hq with ⟨h1, h2, h3, h4⟩
      exact ⟨Finset.singleton_subset_iff.mpr h1, Finset.singleton_subset_iff.mpr h2,
        Finset.singleton_subset_iff.mpr h3, Finset.singleton_subset_iff.mpr h4⟩
    have hZdq : Z.disj (BSet.sing q) := BSet.disj_symm (BSet.disj_of_sub hqF (BSet.disj_symm hZdF))
    have hs0 : (vecInact U0 b (qPhi1 q).val).sub (vecAll U0 b) := vecUnion_sub (Finset.filter_subset _ _)
    have hs1 : (vecInact U1 b (qPhi2 q).val).sub (vecAll U1 b) := vecUnion_sub (Finset.filter_subset _ _)
    have hs2 : (vecInact U2 b (qPhi3 q).val).sub (vecAll U2 b) := vecUnion_sub (Finset.filter_subset _ _)
    have hd12 : (vecInact U1 b (qPhi2 q).val).disj (vecInact U2 b (qPhi3 q).val) :=
      BSet.disj_of_sub hs1 (BSet.disj_symm (BSet.disj_of_sub hs2 hU2U1))
    have hd012 : (vecInact U0 b (qPhi1 q).val).disj
        ((vecInact U1 b (qPhi2 q).val).union (vecInact U2 b (qPhi3 q).val)) :=
      BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hs0 (BSet.disj_symm (BSet.disj_of_sub hs1 hU1U0)),
        BSet.disj_of_sub hs0 (BSet.disj_symm (BSet.disj_of_sub hs2 hU2U0))⟩
    have hdZq_U : (Z.union (BSet.sing q)).disj
        ((vecInact U0 b (qPhi1 q).val).union ((vecInact U1 b (qPhi2 q).val).union (vecInact U2 b (qPhi3 q).val))) := by
      refine BSet.disj_union_left.mpr ⟨BSet.disj_union_right.mpr
        ⟨BSet.disj_symm (BSet.disj_of_sub hs0 (BSet.disj_symm hZdU0)),
         BSet.disj_union_right.mpr ⟨BSet.disj_symm (BSet.disj_of_sub hs1 (BSet.disj_symm hZdU1)),
          BSet.disj_symm (BSet.disj_of_sub hs2 (BSet.disj_symm hZdU2))⟩⟩,
        BSet.disj_union_right.mpr
        ⟨BSet.disj_of_sub hqF (BSet.disj_symm (BSet.disj_of_sub hs0 hU0F)),
         BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hqF (BSet.disj_symm (BSet.disj_of_sub hs1 hU1F)),
          BSet.disj_of_sub hqF (BSet.disj_symm (BSet.disj_of_sub hs2 hU2F))⟩⟩⟩
    have hb0 := vecUnion_bal_card hU0 ((Finset.range b).filter fun j ↦ !bitAt (qPhi1 q).val j) (Finset.filter_subset _ _)
    have hb1' := vecUnion_bal_card hU1 ((Finset.range b).filter fun j ↦ !bitAt (qPhi2 q).val j) (Finset.filter_subset _ _)
    have hb2' := vecUnion_bal_card hU2 ((Finset.range b).filter fun j ↦ !bitAt (qPhi3 q).val j) (Finset.filter_subset _ _)
    have hu1 := BSet.bal_union hb1'.1 hb2'.1 hd12
    have hu2 := BSet.bal_union hb0.1 hu1.1 hd012
    have hu3 := BSet.bal_union hZb (BSet.bal_sing q) hZdq
    have hu4 := BSet.bal_union hu3.1 hu2.1 hdZq_U
    have hp_inact : ∀ {coord : Fin 3} {U : ℕ → BSet n} (hU : IsBitVec coord b U) (v : ZMod n),
        (vecInact U b v.val).phi1 = unit1 coord (sumAll - v) ∧
        (vecInact U b v.val).phi2 = unit2 coord (sumAll - v) ∧
        (vecInact U b v.val).phi3 = unit3 coord (sumAll - v) := by
      intro coord U hU v
      have hpart := vecAct_inact_partition hU v.val
      have hall := vecUnion_phi hU (Finset.range b) Subset.rfl
      have hact := vecAct_phi hU v.val
      have hlt : v.val < 2 ^ b := lt_trans (ZMod.val_lt v) hb1
      rw [Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val] at hact
      have hu := BSet.phi_union hpart.1
      rw [hpart.2] at hu
      have h1 : (vecInact U b v.val).phi1 = (vecUnion U (Finset.range b)).phi1 - (vecAct U b v.val).phi1 := by
        dsimp only [vecAll] at hu; linear_combination -hu.1
      have h2 : (vecInact U b v.val).phi2 = (vecUnion U (Finset.range b)).phi2 - (vecAct U b v.val).phi2 := by
        dsimp only [vecAll] at hu; linear_combination -hu.2.1
      have h3 : (vecInact U b v.val).phi3 = (vecUnion U (Finset.range b)).phi3 - (vecAct U b v.val).phi3 := by
        dsimp only [vecAll] at hu; linear_combination -hu.2.2
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, hall.1, hact.1]; fin_cases coord <;> simp [unit1, sumAll]
      · rw [h2, hall.2.1, hact.2.1]; fin_cases coord <;> simp [unit2, sumAll]
      · rw [h3, hall.2.2, hact.2.2]; fin_cases coord <;> simp [unit3, sumAll]
    have hi0 := hp_inact hU0 (qPhi1 q)
    have hi1 := hp_inact hU1 (qPhi2 q)
    have hi2 := hp_inact hU2 (qPhi3 q)
    have hp1 := BSet.phi_union hd12
    have hp2 := BSet.phi_union hd012
    have hp3 := BSet.phi_union hZdq
    have hp4 := BSet.phi_union hdZq_U
    have hq_phi : (BSet.sing q).phi1 = qPhi1 q ∧ (BSet.sing q).phi2 = qPhi2 q ∧ (BSet.sing q).phi3 = qPhi3 q := by
      simp [BSet.sing, BSet.phi1, BSet.phi2, BSet.phi3, qPhi1, qPhi2, qPhi3]
    have hF_F4 : F.sub F4 := (((BSet.sub_union_left F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hU0_F4 : (vecAll U0 b).sub F4 := (((BSet.sub_union_right F _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hU1_F4 : (vecAll U1 b).sub F4 := ((BSet.sub_union_right F1 _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hU2_F4 : (vecAll U2 b).sub F4 := (BSet.sub_union_right F2 _).trans (BSet.sub_union_left _ _)
    refine ⟨hu4.1, ?_, ?_, ?_, ?_,
      BSet.union_sub (BSet.union_sub (BSet.sub_union_right F3 Z) (hqF.trans hF_F4))
        (BSet.union_sub (hs0.trans hU0_F4) (BSet.union_sub (hs1.trans hU1_F4) (hs2.trans hU2_F4)))⟩
    · have hc0 : ((Finset.range b).filter fun j ↦ !bitAt (qPhi1 q).val j).card ≤ b :=
        le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have hc1 : ((Finset.range b).filter fun j ↦ !bitAt (qPhi2 q).val j).card ≤ b :=
        le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have hc2 : ((Finset.range b).filter fun j ↦ !bitAt (qPhi3 q).val j).card ≤ b :=
        le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have hsq : (BSet.sing q).R.card = 1 := by simp [BSet.sing]
      dsimp only [Kq, vecInact] at *; omega
    · dsimp only [Kq]; rw [hp4.1, hp3.1, hp2.1, hp1.1, hZp1, hq_phi.1, hi0.1, hi1.1, hi2.1]; simp [unit1]
    · dsimp only [Kq]; rw [hp4.2.1, hp3.2.1, hp2.2.1, hp1.2.1, hZp2, hq_phi.2.1, hi0.2.1, hi1.2.1, hi2.2.1]; simp [unit2]
    · dsimp only [Kq]; rw [hp4.2.2, hp3.2.2, hp2.2.2, hp1.2.2, hZp3, hq_phi.2.2, hi0.2.2, hi1.2.2, hi2.2.2]; simp [unit3]
  have hF4_sum : F4.R.card + F4.C.card + F4.M.card + F4.P.card ≤
      F.R.card + F.C.card + F.M.card + F.P.card + 36 * b + 12 := by
    have := Finset.card_union_le F3.R Z.R; have := Finset.card_union_le F3.C Z.C
    have := Finset.card_union_le F3.M Z.M; have := Finset.card_union_le F3.P Z.P
    have := Finset.card_union_le F2.R (vecAll U2 b).R; have := Finset.card_union_le F2.C (vecAll U2 b).C
    have := Finset.card_union_le F2.M (vecAll U2 b).M; have := Finset.card_union_le F2.P (vecAll U2 b).P
    have := Finset.card_union_le F1.R (vecAll U1 b).R; have := Finset.card_union_le F1.C (vecAll U1 b).C
    have := Finset.card_union_le F1.M (vecAll U1 b).M; have := Finset.card_union_le F1.P (vecAll U1 b).P
    have := Finset.card_union_le F.R (vecAll U0 b).R; have := Finset.card_union_le F.C (vecAll U0 b).C
    have := Finset.card_union_le F.M (vecAll U0 b).M; have := Finset.card_union_le F.P (vecAll U0 b).P
    have := hU0_bc.1.1; have := hU0_bc.1.2.1; have := hU0_bc.1.2.2
    have := hU1_bc.1.1; have := hU1_bc.1.2.1; have := hU1_bc.1.2.2
    have := hU2_bc.1.1; have := hU2_bc.1.2.1; have := hU2_bc.1.2.2
    have := hZb.1; have := hZb.2.1; have := hZb.2.2
    dsimp [F4, F3, F2, F1, BSet.union, vecAll] at *; omega
  have hB9_le2 : 8448 * (9 * b + 4) * b ≤ 99900 * Q := by
    have h1 : 9 * b + 4 ≤ 11 * (Nat.log 2 n + 2) := by omega
    have h2 : b ≤ Nat.log 2 n + 2 := by omega
    calc 8448 * (9 * b + 4) * b ≤ 8448 * (11 * (Nat.log 2 n + 2)) * (Nat.log 2 n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8448 h1) h2
      _ = 92928 * Q := by dsimp [Q]; ring
      _ ≤ 99900 * Q := Nat.mul_le_mul_right Q (by omega)
  have hroomW : 40 * (F4.R.card + F4.C.card + F4.M.card + F4.P.card +
      4 * (lK.length * (8448 * (9 * b + 4) * b)) + 4 * (9 * b + 4) +
      8448 * (9 * b + 4) * b) + 200 < n := by
    have h1 : lK.length * (8448 * (9 * b + 4) * b) ≤ D * (99900 * Q) :=
      Nat.mul_le_mul hlK_len hB9_le2
    have h2 : 4 * (D * (99900 * Q)) + 99900 * Q + 36 * b + 4 * (9 * b + 4) ≤
        400000 * (D + 2) * Q := by
      have hQ1 : 1 ≤ Q := by dsimp [Q]; exact Nat.one_le_pow 2 _ (by omega)
      calc 4 * (D * (99900 * Q)) + 99900 * Q + 36 * b + 4 * (9 * b + 4)
          ≤ 4 * (D * (99900 * Q)) + 99900 * Q + 36 * Q + (36 * Q + 16 * Q) := by linarith
        _ = (399600 * D + 99988) * Q := by ring
        _ ≤ (400000 * D + 800000) * Q := Nat.mul_le_mul_right Q (by linarith)
        _ = 400000 * (D + 2) * Q := by ring
    linarith
  rcases exists_multi_abs h1 h2 hodd (9 * b + 4) lK F4
    (fun K hK ↦ by rcases List.mem_map.mp hK with ⟨q, hq, rfl⟩; exact hKq_ok q (Finset.mem_toList.mp hq))
    hroomW with ⟨W, hWb, hWc, hWdF4, _, hWon⟩
  have hWdF3 : W.disj F3 := (BSet.disj_union_right.mp hWdF4).1
  have hWdZ : W.disj Z := (BSet.disj_union_right.mp hWdF4).2
  have hWdF2 : W.disj F2 := (BSet.disj_union_right.mp hWdF3).1
  have hWdU2 : W.disj (vecAll U2 b) := (BSet.disj_union_right.mp hWdF3).2
  have hWdF1 : W.disj F1 := (BSet.disj_union_right.mp hWdF2).1
  have hWdU1 : W.disj (vecAll U1 b) := (BSet.disj_union_right.mp hWdF2).2
  have hWdF : W.disj F := (BSet.disj_union_right.mp hWdF1).1
  have hWdU0 : W.disj (vecAll U0 b) := (BSet.disj_union_right.mp hWdF1).2
  have hGbc := BSet.bal_union hWb hZb hWdZ
  refine ⟨U0, U1, U2, W.union Z, hU0, hU1, hU2, hGbc.1, ?_,
    hU0F, hU1F, hU2F, BSet.disj_union_left.mpr ⟨hWdF, hZdF⟩,
    BSet.disj_symm hU1U0, BSet.disj_symm hU2U0, BSet.disj_symm hU2U1,
    BSet.disj_union_left.mpr ⟨hWdU0, hZdU0⟩,
    BSet.disj_union_left.mpr ⟨hWdU1, hZdU1⟩,
    BSet.disj_union_left.mpr ⟨hWdU2, hZdU2⟩, ?_⟩
  · rw [hGbc.2, hZc]
    have hQ1 : 1 ≤ Q := by dsimp [Q]; exact Nat.one_le_pow 2 _ (by omega)
    have h1 : W.R.card ≤ D * (99900 * Q) := le_trans hWc (Nat.mul_le_mul hlK_len hB9_le2)
    calc W.R.card + 3 ≤ D * (99900 * Q) + 3 * Q := by omega
      _ = (99900 * D + 3) * Q := by ring
      _ ≤ (100000 * D + 100000) * Q := Nat.mul_le_mul_right Q (by omega)
      _ = 100000 * (D + 1) * Q := by ring
  · intro q hq
    have hm := hWon (Kq q) (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩)
    dsimp only [Kq] at hm
    rw [← BSet.union_assoc W (Z.union (BSet.sing q)), ← BSet.union_assoc W Z (BSet.sing q)] at hm
    exact hm

set_option maxHeartbeats 1200000 in
private lemma exists_slot_chain {n : ℕ} [NeZero n] (h1 : H1Spec) (h2 : H2Spec) (hodd : Odd n)
    (D : ℕ) (A : BSet n) :
    ∀ (m : ℕ) (opts : Fin m → Finset (Fin n × Fin n × ZMod n × ZMod n)),
      (∀ i, (opts i).card ≤ D) →
      (∀ i, ∀ q ∈ opts i, q.1 ∈ A.R ∧ q.2.1 ∈ A.C ∧ q.2.2.1 ∈ A.M ∧ q.2.2.2 ∈ A.P) →
      40 * (A.R.card + A.C.card + A.M.card + A.P.card +
        (m + 1) * (1000000 * D + 200000000) * (Nat.log 2 n + 2) ^ 2) + 10000 < n →
      let b := Nat.log 2 n + 1
      ∃ (Z0 Z1 Z2 : ℕ → BSet n) (G : BSet n),
        IsBitVec 0 b Z0 ∧ IsBitVec 1 b Z1 ∧ IsBitVec 2 b Z2 ∧
        G.bal ∧ G.R.card ≤ (m + 1) * (200000 * D + 20000000) * (Nat.log 2 n + 2) ^ 2 ∧
        (vecAll Z0 b).disj A ∧ (vecAll Z1 b).disj A ∧ (vecAll Z2 b).disj A ∧ G.disj A ∧
        (vecAll Z0 b).disj (vecAll Z1 b) ∧ (vecAll Z0 b).disj (vecAll Z2 b) ∧
        (vecAll Z1 b).disj (vecAll Z2 b) ∧
        G.disj (vecAll Z0 b) ∧ G.disj (vecAll Z1 b) ∧ G.disj (vecAll Z2 b) ∧
        ∀ sel : Fin m → Fin n × Fin n × ZMod n × ZMod n,
          (∀ i, sel i ∈ opts i) →
          (∀ i j, i ≠ j → (sel i).1 ≠ (sel j).1 ∧ (sel i).2.1 ≠ (sel j).2.1 ∧
            (sel i).2.2.1 ≠ (sel j).2.2.1 ∧ (sel i).2.2.2 ≠ (sel j).2.2.2) →
          ∃ x0 x1 x2 : ℕ, x0 < 2 ^ b ∧ x1 < 2 ^ b ∧ x2 < 2 ^ b ∧
            (x0 : ZMod n) = ∑ i : Fin m, qPhi1 (sel i) ∧
            (x1 : ZMod n) = ∑ i : Fin m, qPhi2 (sel i) ∧
            (x2 : ZMod n) = ∑ i : Fin m, qPhi3 (sel i) ∧
            let selB : BSet n :=
              ⟨univ.image (fun i ↦ (sel i).1), univ.image (fun i ↦ (sel i).2.1),
               univ.image (fun i ↦ (sel i).2.2.1), univ.image (fun i ↦ (sel i).2.2.2)⟩
            ((G.union selB).union
              ((vecInact Z0 b x0).union ((vecInact Z1 b x1).union (vecInact Z2 b x2)))).hasMatch := by
  intro m
  induction m with
  | zero =>
    intro opts _ _ hroom
    set b := Nat.log 2 n + 1
    set Q := (Nat.log 2 n + 2) ^ 2
    have hQ1 : 1 ≤ Q := by dsimp [Q]; exact Nat.one_le_pow 2 _ (by omega)
    have hQ_ge_b : b ≤ Q := by
      have h1 : b ≤ Nat.log 2 n + 2 := by omega
      have h2 : Nat.log 2 n + 2 ≤ Q := Nat.le_self_pow (by norm_num) _
      omega
    have hbb_le_Q : b * b ≤ Q := by
      dsimp [Q]; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hroom_Q : 200000000 * Q ≤ (0 + 1) * (1000000 * D + 200000000) * Q :=
      Nat.mul_le_mul_right Q (by omega)
    have hroom_enc0 : 40 * (A.R.card + A.C.card + A.M.card + A.P.card +
        400000 * (1 + 2) * Q) + 5000 < n := by omega
    have hb_pos : 0 < 2 ^ b := by positivity
    rcases exists_slot_encoder h1 h2 hodd 1 ∅ A (by simp) (by simp) hroom_enc0 with
      ⟨U0, U1, U2, G, hU0, hU1, hU2, hGb, hGc, hU0A, hU1A, hU2A, hGA,
       hU01, hU02, hU12, hGU0, hGU1, hGU2, _⟩
    let sumAll : ZMod n := ∑ j ∈ Finset.range b, (2 ^ j : ZMod n)
    let F1 := ((A.union (vecAll U0 b)).union (vecAll U1 b)).union (vecAll U2 b)
    have hU0_bc := vecUnion_bal_card hU0 (Finset.range b) Subset.rfl
    have hU1_bc := vecUnion_bal_card hU1 (Finset.range b) Subset.rfl
    have hU2_bc := vecUnion_bal_card hU2 (Finset.range b) Subset.rfl
    have hU0_c : (vecAll U0 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hU0_bc.2
    have hU1_c : (vecAll U1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hU1_bc.2
    have hU2_c : (vecAll U2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hU2_bc.2
    have hF1_sum : F1.R.card + F1.C.card + 2 * F1.M.card + F1.P.card ≤
        A.R.card + A.C.card + 2 * A.M.card + A.P.card + 45 * b := by
      have := Finset.card_union_le ((A.union (vecAll U0 b)).union (vecAll U1 b)).R (vecAll U2 b).R
      have := Finset.card_union_le (A.union (vecAll U0 b)).R (vecAll U1 b).R
      have := Finset.card_union_le A.R (vecAll U0 b).R
      have := Finset.card_union_le ((A.union (vecAll U0 b)).union (vecAll U1 b)).C (vecAll U2 b).C
      have := Finset.card_union_le (A.union (vecAll U0 b)).C (vecAll U1 b).C
      have := Finset.card_union_le A.C (vecAll U0 b).C
      have := Finset.card_union_le ((A.union (vecAll U0 b)).union (vecAll U1 b)).M (vecAll U2 b).M
      have := Finset.card_union_le (A.union (vecAll U0 b)).M (vecAll U1 b).M
      have := Finset.card_union_le A.M (vecAll U0 b).M
      have := Finset.card_union_le ((A.union (vecAll U0 b)).union (vecAll U1 b)).P (vecAll U2 b).P
      have := Finset.card_union_le (A.union (vecAll U0 b)).P (vecAll U1 b).P
      have := Finset.card_union_le A.P (vecAll U0 b).P
      have := hU0_bc.1.1; have := hU0_bc.1.2.1; have := hU0_bc.1.2.2
      have := hU1_bc.1.1; have := hU1_bc.1.2.1; have := hU1_bc.1.2.2
      have := hU2_bc.1.1; have := hU2_bc.1.2.1; have := hU2_bc.1.2.2
      dsimp [F1, BSet.union, vecAll] at *; omega
    rcases exists_phi_bset hodd F1 (-sumAll) (-sumAll) (-sumAll) (by omega) with
      ⟨Z, hZb, hZc, hZdF1, hZp1, hZp2, hZp3⟩
    have hZdU2 : Z.disj (vecAll U2 b) := (BSet.disj_union_right.mp hZdF1).2
    have hZd1 := (BSet.disj_union_right.mp hZdF1).1
    have hZdU1 : Z.disj (vecAll U1 b) := (BSet.disj_union_right.mp hZd1).2
    have hZd0 := (BSet.disj_union_right.mp hZd1).1
    have hZdU0 : Z.disj (vecAll U0 b) := (BSet.disj_union_right.mp hZd0).2
    have hZdA : Z.disj A := (BSet.disj_union_right.mp hZd0).1
    let K0 := Z.union ((vecAll U0 b).union ((vecAll U1 b).union (vecAll U2 b)))
    have hK_bc1 := BSet.bal_union hU1_bc.1 hU2_bc.1 hU12
    have hK_bc2 := BSet.bal_union hU0_bc.1 hK_bc1.1 (BSet.disj_union_right.mpr ⟨hU01, hU02⟩)
    have hK_bc3 := BSet.bal_union hZb hK_bc2.1 (BSet.disj_union_right.mpr ⟨hZdU0, BSet.disj_union_right.mpr ⟨hZdU1, hZdU2⟩⟩)
    have hK0_c : K0.R.card = 3 + 9 * b := by
      dsimp only [K0, vecAll]
      rw [hK_bc3.2, hK_bc2.2, hK_bc1.2, hZc]
      dsimp only [vecAll] at hU0_c hU1_c hU2_c
      omega
    have hK0_8448 : 8448 * K0.R.card * (Nat.log 2 n + 1) ≤ 110000 * Q := by
      rw [hK0_c]
      change 8448 * (3 + 9 * b) * b ≤ 110000 * Q
      calc 8448 * (3 + 9 * b) * b = 25344 * b + 76032 * (b * b) := by ring
        _ ≤ 25344 * Q + 76032 * Q := Nat.add_le_add (Nat.mul_le_mul_left _ hQ_ge_b) (Nat.mul_le_mul_left _ hbb_le_Q)
        _ ≤ 110000 * Q := by omega
    have hp0 := vecUnion_phi hU0 (Finset.range b) Subset.rfl
    have hp1 := vecUnion_phi hU1 (Finset.range b) Subset.rfl
    have hp2 := vecUnion_phi hU2 (Finset.range b) Subset.rfl
    have hpu1 := BSet.phi_union hU12
    have hpu2 := BSet.phi_union (BSet.disj_union_right.mpr ⟨hU01, hU02⟩)
    have hpu3 := BSet.phi_union (BSet.disj_union_right.mpr ⟨hZdU0, BSet.disj_union_right.mpr ⟨hZdU1, hZdU2⟩⟩)
    have hK0p1 : K0.phi1 = 0 := by
      dsimp only [K0]; rw [hpu3.1, hpu2.1, hpu1.1, hZp1]; dsimp only [vecAll]; rw [hp0.1, hp1.1, hp2.1]; simp [unit1, sumAll]
    have hK0p2 : K0.phi2 = 0 := by
      dsimp only [K0]; rw [hpu3.2.1, hpu2.2.1, hpu1.2.1, hZp2]; dsimp only [vecAll]; rw [hp0.2.1, hp1.2.1, hp2.2.1]; simp [unit2, sumAll]
    have hK0p3 : K0.phi3 = 0 := by
      dsimp only [K0]; rw [hpu3.2.2, hpu2.2.2, hpu1.2.2, hZp3]; dsimp only [vecAll]; rw [hp0.2.2, hp1.2.2, hp2.2.2]; simp [unit3, sumAll]
    rcases exists_local_abs h1 h2 hodd A K0 hK_bc3.1 hK0p1 hK0p2 hK0p3 (by omega) with
      ⟨W, hWb, hWc, hWd, _, hWon⟩
    have hWdA : W.disj A := (BSet.disj_union_right.mp hWd).1
    have hWdK0 : W.disj K0 := (BSet.disj_union_right.mp hWd).2
    have hWdZ : W.disj Z := (BSet.disj_union_right.mp hWdK0).1
    have hWdU : W.disj ((vecAll U0 b).union ((vecAll U1 b).union (vecAll U2 b))) := (BSet.disj_union_right.mp hWdK0).2
    have hWdU0 : W.disj (vecAll U0 b) := (BSet.disj_union_right.mp hWdU).1
    have hWdU1 : W.disj (vecAll U1 b) := (BSet.disj_union_right.mp (BSet.disj_union_right.mp hWdU).2).1
    have hWdU2 : W.disj (vecAll U2 b) := (BSet.disj_union_right.mp (BSet.disj_union_right.mp hWdU).2).2
    have hWZ := BSet.bal_union hWb hZb hWdZ
    refine ⟨U0, U1, U2, W.union Z, hU0, hU1, hU2, hWZ.1, ?_,
      hU0A, hU1A, hU2A, BSet.disj_union_left.mpr ⟨hWdA, hZdA⟩,
      hU01, hU02, hU12,
      BSet.disj_union_left.mpr ⟨hWdU0, hZdU0⟩,
      BSet.disj_union_left.mpr ⟨hWdU1, hZdU1⟩,
      BSet.disj_union_left.mpr ⟨hWdU2, hZdU2⟩, ?_⟩
    · have hG_Q : 20000000 * Q ≤ (0 + 1) * (200000 * D + 20000000) * Q :=
        Nat.mul_le_mul_right Q (by omega)
      rw [hWZ.2, hZc]; omega
    · intro sel _ _
      refine ⟨0, 0, 0, hb_pos, hb_pos, hb_pos, by simp, by simp, by simp, ?_⟩
      have h0 : ∀ U : ℕ → BSet n, vecInact U b 0 = vecAll U b := fun U ↦ by
        simp only [vecInact, vecAll, bitAt, Nat.zero_div, Nat.zero_mod]
        congr 1; ext j; simp
      have hemp : (⟨univ.image (fun i : Fin 0 ↦ (sel i).1), univ.image (fun i : Fin 0 ↦ (sel i).2.1),
          univ.image (fun i : Fin 0 ↦ (sel i).2.2.1), univ.image (fun i : Fin 0 ↦ (sel i).2.2.2)⟩ : BSet n) = BSet.emp := by
        simp [BSet.emp]
      dsimp only
      simp only [h0, hemp, BSet.union_emp]
      dsimp only [K0] at hWon
      rwa [BSet.union_assoc]
  | succ m ih =>
    intro opts hopts_c hopts_in hroom
    set b := Nat.log 2 n + 1
    set Q := (Nat.log 2 n + 2) ^ 2
    have hQ_ge_b : b ≤ Q := by
      have h1 : b ≤ Nat.log 2 n + 2 := by omega
      have h2 : Nat.log 2 n + 2 ≤ Q := Nat.le_self_pow (by norm_num) _
      omega
    set r0 := 2 ^ b - n
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hb1 : n < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) n
    have hb2 : 2 ^ b ≤ 2 * n := by
      have h := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
      dsimp [b]; rw [pow_succ']; omega
    -- Recurse on first m slots
    have hroom_ih : 40 * (A.R.card + A.C.card + A.M.card + A.P.card +
        (m + 1) * (1000000 * D + 200000000) * Q) + 10000 < n := by
      have hle : (m + 1) * (1000000 * D + 200000000) * Q ≤
          (m + 1 + 1) * (1000000 * D + 200000000) * Q :=
        Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _ (Nat.le_succ _))
      linarith
    rcases ih (fun i : Fin m ↦ opts i.castSucc) (fun i ↦ hopts_c i.castSucc)
      (fun i q hq ↦ hopts_in i.castSucc q hq) hroom_ih with
      ⟨P0, P1, P2, Gp, hP0, hP1, hP2, hGpb, hGpc,
       hP0A, hP1A, hP2A, hGpA, hP01, hP02, hP12, hGpP0, hGpP1, hGpP2, hMatchP⟩
    have hGp_bound : 4 * Gp.R.card ≤ (m + 1) * (800000 * D + 80000000) * Q := by
      calc 4 * Gp.R.card ≤ 4 * ((m + 1) * (200000 * D + 20000000) * Q) := Nat.mul_le_mul_left 4 hGpc
        _ = (m + 1) * (800000 * D + 80000000) * Q := by ring
    have hprev_le : (m + 1) * (800000 * D + 80000000) * Q ≤
        (m + 1) * (1000000 * D + 200000000) * Q :=
      Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (m + 1) (by omega))
    have hstep_split : (m + 1) * (1000000 * D + 200000000) * Q + (1000000 * D + 200000000) * Q =
        (m + 1 + 1) * (1000000 * D + 200000000) * Q := by ring
    let F1 := (((A.union (vecAll P0 b)).union (vecAll P1 b)).union (vecAll P2 b)).union Gp
    have hP0_bc := vecUnion_bal_card hP0 (Finset.range b) Subset.rfl
    have hP1_bc := vecUnion_bal_card hP1 (Finset.range b) Subset.rfl
    have hP2_bc := vecUnion_bal_card hP2 (Finset.range b) Subset.rfl
    have hP0_c : (vecAll P0 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hP0_bc.2
    have hP1_c : (vecAll P1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hP1_bc.2
    have hP2_c : (vecAll P2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hP2_bc.2
    have hF1_sum : F1.R.card + F1.C.card + F1.M.card + F1.P.card ≤
        A.R.card + A.C.card + A.M.card + A.P.card + 36 * b + 4 * Gp.R.card := by
      have := Finset.card_union_le (((A.union (vecAll P0 b)).union (vecAll P1 b)).union (vecAll P2 b)).R Gp.R
      have := Finset.card_union_le ((A.union (vecAll P0 b)).union (vecAll P1 b)).R (vecAll P2 b).R
      have := Finset.card_union_le (A.union (vecAll P0 b)).R (vecAll P1 b).R
      have := Finset.card_union_le A.R (vecAll P0 b).R
      have := Finset.card_union_le (((A.union (vecAll P0 b)).union (vecAll P1 b)).union (vecAll P2 b)).C Gp.C
      have := Finset.card_union_le ((A.union (vecAll P0 b)).union (vecAll P1 b)).C (vecAll P2 b).C
      have := Finset.card_union_le (A.union (vecAll P0 b)).C (vecAll P1 b).C
      have := Finset.card_union_le A.C (vecAll P0 b).C
      have := Finset.card_union_le (((A.union (vecAll P0 b)).union (vecAll P1 b)).union (vecAll P2 b)).M Gp.M
      have := Finset.card_union_le ((A.union (vecAll P0 b)).union (vecAll P1 b)).M (vecAll P2 b).M
      have := Finset.card_union_le (A.union (vecAll P0 b)).M (vecAll P1 b).M
      have := Finset.card_union_le A.M (vecAll P0 b).M
      have := Finset.card_union_le (((A.union (vecAll P0 b)).union (vecAll P1 b)).union (vecAll P2 b)).P Gp.P
      have := Finset.card_union_le ((A.union (vecAll P0 b)).union (vecAll P1 b)).P (vecAll P2 b).P
      have := Finset.card_union_le (A.union (vecAll P0 b)).P (vecAll P1 b).P
      have := Finset.card_union_le A.P (vecAll P0 b).P
      have := hP0_bc.1.1; have := hP0_bc.1.2.1; have := hP0_bc.1.2.2
      have := hP1_bc.1.1; have := hP1_bc.1.2.1; have := hP1_bc.1.2.2
      have := hP2_bc.1.1; have := hP2_bc.1.2.1; have := hP2_bc.1.2.2
      have := hGpb.1; have := hGpb.2.1; have := hGpb.2.2
      dsimp [F1, BSet.union, vecAll] at *; omega
    have hA_F1 : A.sub F1 := ((((BSet.sub_union_left A _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _))
    -- Encode slot m (Fin.last m)
    have hroom_enc : 40 * (F1.R.card + F1.C.card + F1.M.card + F1.P.card +
        400000 * (D + 2) * Q) + 5000 < n := by
      have h1 : 36 * b + 400000 * (D + 2) * Q ≤ (1000000 * D + 200000000) * Q := by
        calc 36 * b + 400000 * (D + 2) * Q ≤ 36 * Q + 400000 * (D + 2) * Q := Nat.add_le_add_right (Nat.mul_le_mul_left 36 hQ_ge_b) _
          _ = (400000 * D + 800036) * Q := by ring
          _ ≤ (1000000 * D + 200000000) * Q := Nat.mul_le_mul_right Q (by omega)
      omega
    rcases exists_slot_encoder h1 h2 hodd D (opts (Fin.last m)) F1 (hopts_c (Fin.last m))
      (fun q hq ↦ by rcases hopts_in (Fin.last m) q hq with ⟨h1, h2, h3, h4⟩; exact ⟨hA_F1.hR h1, hA_F1.hC h2, hA_F1.hM h3, hA_F1.hP h4⟩)
      hroom_enc with
      ⟨Q0, Q1, Q2, Gq, hQ0, hQ1, hQ2, hGqb, hGqc,
       hQ0F1, hQ1F1, hQ2F1, hGqF1, hQ01, hQ02, hQ12, hGqQ0, hGqQ1, hGqQ2, hMatchQ⟩
    let F2 := (((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).union (vecAll Q2 b)).union Gq
    have hQ0_bc := vecUnion_bal_card hQ0 (Finset.range b) Subset.rfl
    have hQ1_bc := vecUnion_bal_card hQ1 (Finset.range b) Subset.rfl
    have hQ2_bc := vecUnion_bal_card hQ2 (Finset.range b) Subset.rfl
    have hQ0_c : (vecAll Q0 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hQ0_bc.2
    have hQ1_c : (vecAll Q1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hQ1_bc.2
    have hQ2_c : (vecAll Q2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hQ2_bc.2
    have hF2_sum : F2.R.card + F2.C.card + F2.M.card + F2.P.card ≤
        F1.R.card + F1.C.card + F1.M.card + F1.P.card + 36 * b + 4 * Gq.R.card := by
      have := Finset.card_union_le (((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).union (vecAll Q2 b)).R Gq.R
      have := Finset.card_union_le ((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).R (vecAll Q2 b).R
      have := Finset.card_union_le (F1.union (vecAll Q0 b)).R (vecAll Q1 b).R
      have := Finset.card_union_le F1.R (vecAll Q0 b).R
      have := Finset.card_union_le (((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).union (vecAll Q2 b)).C Gq.C
      have := Finset.card_union_le ((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).C (vecAll Q2 b).C
      have := Finset.card_union_le (F1.union (vecAll Q0 b)).C (vecAll Q1 b).C
      have := Finset.card_union_le F1.C (vecAll Q0 b).C
      have := Finset.card_union_le (((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).union (vecAll Q2 b)).M Gq.M
      have := Finset.card_union_le ((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).M (vecAll Q2 b).M
      have := Finset.card_union_le (F1.union (vecAll Q0 b)).M (vecAll Q1 b).M
      have := Finset.card_union_le F1.M (vecAll Q0 b).M
      have := Finset.card_union_le (((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).union (vecAll Q2 b)).P Gq.P
      have := Finset.card_union_le ((F1.union (vecAll Q0 b)).union (vecAll Q1 b)).P (vecAll Q2 b).P
      have := Finset.card_union_le (F1.union (vecAll Q0 b)).P (vecAll Q1 b).P
      have := Finset.card_union_le F1.P (vecAll Q0 b).P
      have := hQ0_bc.1.1; have := hQ0_bc.1.2.1; have := hQ0_bc.1.2.2
      have := hQ1_bc.1.1; have := hQ1_bc.1.2.1; have := hQ1_bc.1.2.2
      have := hQ2_bc.1.1; have := hQ2_bc.1.2.1; have := hQ2_bc.1.2.2
      have := hGqb.1; have := hGqb.2.1; have := hGqb.2.2
      dsimp [F2, BSet.union, vecAll] at *; omega
    have hF1_F2 : F1.sub F2 := (((BSet.sub_union_left F1 _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hP0_F1 : (vecAll P0 b).sub F1 := (((BSet.sub_union_right A _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hP1_F1 : (vecAll P1 b).sub F1 := ((BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hP2_F1 : (vecAll P2 b).sub F1 := (BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)
    have hQ0_F2 : (vecAll Q0 b).sub F2 := (((BSet.sub_union_right F1 _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hQ1_F2 : (vecAll Q1 b).sub F2 := ((BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
    have hQ2_F2 : (vecAll Q2 b).sub F2 := (BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)
    -- Add coord 0, 1, 2
    have hGq_4 : 4 * Gq.R.card ≤ (400000 * D + 400000) * Q := by
      calc 4 * Gq.R.card ≤ 4 * (100000 * (D + 1) * Q) := Nat.mul_le_mul_left 4 hGqc
        _ = (400000 * D + 400000) * Q := by ring
    have hroom_a0 : 40 * (F2.R.card + F2.C.card + F2.M.card + F2.P.card + 40000000 * Q) + 5000 < n := by
      have h1 : 36 * b + 36 * b + (400000 * D + 400000) * Q + 40000000 * Q ≤ (1000000 * D + 200000000) * Q := by
        calc 36 * b + 36 * b + (400000 * D + 400000) * Q + 40000000 * Q
            ≤ 72 * Q + (400000 * D + 400000) * Q + 40000000 * Q := by
              have := Nat.mul_le_mul_left 72 hQ_ge_b; omega
          _ = (400000 * D + 40400072) * Q := by ring
          _ ≤ (1000000 * D + 200000000) * Q := Nat.mul_le_mul_right Q (by omega)
      omega
    rcases exists_mod_n_adder h1 h2 hodd 0 P0 Q0 F2 hP0 hQ0
      (BSet.disj_of_sub hP0_F1 (BSet.disj_symm hQ0F1)) (hP0_F1.trans hF1_F2) hQ0_F2 hroom_a0 with
      ⟨Z0, Ga0, hZ0, hGa0b, hGa0c, hZ0F2, hGa0F2, hGa0Z0, hMa0⟩
    let F3 := (F2.union (vecAll Z0 b)).union Ga0
    have hZ0_bc := vecUnion_bal_card hZ0 (Finset.range b) Subset.rfl
    have hZ0_c : (vecAll Z0 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hZ0_bc.2
    have hF3_sum : F3.R.card + F3.C.card + F3.M.card + F3.P.card ≤
        F2.R.card + F2.C.card + F2.M.card + F2.P.card + 12 * b + 4 * Ga0.R.card := by
      have := Finset.card_union_le (F2.union (vecAll Z0 b)).R Ga0.R; have := Finset.card_union_le F2.R (vecAll Z0 b).R
      have := Finset.card_union_le (F2.union (vecAll Z0 b)).C Ga0.C; have := Finset.card_union_le F2.C (vecAll Z0 b).C
      have := Finset.card_union_le (F2.union (vecAll Z0 b)).M Ga0.M; have := Finset.card_union_le F2.M (vecAll Z0 b).M
      have := Finset.card_union_le (F2.union (vecAll Z0 b)).P Ga0.P; have := Finset.card_union_le F2.P (vecAll Z0 b).P
      have := hZ0_bc.1.1; have := hZ0_bc.1.2.1; have := hZ0_bc.1.2.2
      have := hGa0b.1; have := hGa0b.2.1; have := hGa0b.2.2; dsimp [F3, BSet.union, vecAll] at *; omega
    have hF2_F3 : F2.sub F3 := (BSet.sub_union_left F2 _).trans (BSet.sub_union_left _ _)
    have hroom_a1 : 40 * (F3.R.card + F3.C.card + F3.M.card + F3.P.card + 40000000 * Q) + 5000 < n := by
      have h1 : 84 * b + (400000 * D + 400000) * Q + 24000000 * Q + 40000000 * Q ≤ (1000000 * D + 200000000) * Q := by
        calc 84 * b + (400000 * D + 400000) * Q + 24000000 * Q + 40000000 * Q
            ≤ 84 * Q + (400000 * D + 400000) * Q + 24000000 * Q + 40000000 * Q := by
              have := Nat.mul_le_mul_left 84 hQ_ge_b; omega
          _ = (400000 * D + 64400084) * Q := by ring
          _ ≤ (1000000 * D + 200000000) * Q := Nat.mul_le_mul_right Q (by omega)
      have hGa0_4 : 4 * Ga0.R.card ≤ 24000000 * Q := by
        calc 4 * Ga0.R.card ≤ 4 * (6000000 * Q) := Nat.mul_le_mul_left 4 hGa0c
          _ = 24000000 * Q := by ring
      omega
    rcases exists_mod_n_adder h1 h2 hodd 1 P1 Q1 F3 hP1 hQ1
      (BSet.disj_of_sub hP1_F1 (BSet.disj_symm hQ1F1)) ((hP1_F1.trans hF1_F2).trans hF2_F3) (hQ1_F2.trans hF2_F3) hroom_a1 with
      ⟨Z1, Ga1, hZ1, hGa1b, hGa1c, hZ1F3, hGa1F3, hGa1Z1, hMa1⟩
    let F4 := (F3.union (vecAll Z1 b)).union Ga1
    have hZ1_bc := vecUnion_bal_card hZ1 (Finset.range b) Subset.rfl
    have hZ1_c : (vecAll Z1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hZ1_bc.2
    have hF4_sum : F4.R.card + F4.C.card + F4.M.card + F4.P.card ≤
        F3.R.card + F3.C.card + F3.M.card + F3.P.card + 12 * b + 4 * Ga1.R.card := by
      have := Finset.card_union_le (F3.union (vecAll Z1 b)).R Ga1.R; have := Finset.card_union_le F3.R (vecAll Z1 b).R
      have := Finset.card_union_le (F3.union (vecAll Z1 b)).C Ga1.C; have := Finset.card_union_le F3.C (vecAll Z1 b).C
      have := Finset.card_union_le (F3.union (vecAll Z1 b)).M Ga1.M; have := Finset.card_union_le F3.M (vecAll Z1 b).M
      have := Finset.card_union_le (F3.union (vecAll Z1 b)).P Ga1.P; have := Finset.card_union_le F3.P (vecAll Z1 b).P
      have := hZ1_bc.1.1; have := hZ1_bc.1.2.1; have := hZ1_bc.1.2.2
      have := hGa1b.1; have := hGa1b.2.1; have := hGa1b.2.2; dsimp [F4, BSet.union, vecAll] at *; omega
    have hF3_F4 : F3.sub F4 := (BSet.sub_union_left F3 _).trans (BSet.sub_union_left _ _)
    have hroom_a2 : 40 * (F4.R.card + F4.C.card + F4.M.card + F4.P.card + 40000000 * Q) + 5000 < n := by
      have h1 : 96 * b + (400000 * D + 400000) * Q + 24000000 * Q + 24000000 * Q + 40000000 * Q ≤
          (1000000 * D + 200000000) * Q := by
        calc 96 * b + (400000 * D + 400000) * Q + 24000000 * Q + 24000000 * Q + 40000000 * Q
            ≤ 96 * Q + (400000 * D + 400000) * Q + 24000000 * Q + 24000000 * Q + 40000000 * Q := by
              have := Nat.mul_le_mul_left 96 hQ_ge_b; omega
          _ = (400000 * D + 88400096) * Q := by ring
          _ ≤ (1000000 * D + 200000000) * Q := Nat.mul_le_mul_right Q (by omega)
      have hGa0_4 : 4 * Ga0.R.card ≤ 24000000 * Q := by
        calc 4 * Ga0.R.card ≤ 4 * (6000000 * Q) := Nat.mul_le_mul_left 4 hGa0c
          _ = 24000000 * Q := by ring
      have hGa1_4 : 4 * Ga1.R.card ≤ 24000000 * Q := by
        calc 4 * Ga1.R.card ≤ 4 * (6000000 * Q) := Nat.mul_le_mul_left 4 hGa1c
          _ = 24000000 * Q := by ring
      omega
    rcases exists_mod_n_adder h1 h2 hodd 2 P2 Q2 F4 hP2 hQ2
      (BSet.disj_of_sub hP2_F1 (BSet.disj_symm hQ2F1)) (((hP2_F1.trans hF1_F2).trans hF2_F3).trans hF3_F4)
      ((hQ2_F2.trans hF2_F3).trans hF3_F4) hroom_a2 with
      ⟨Z2, Ga2, hZ2, hGa2b, hGa2c, hZ2F4, hGa2F4, hGa2Z2, hMa2⟩
    -- Combine internal sets
    let J1 := (((vecAll P0 b).union (vecAll P1 b)).union (vecAll P2 b)).union Gp
    let J2 := (((vecAll Q0 b).union (vecAll Q1 b)).union (vecAll Q2 b)).union Gq
    let G := (((J1.union J2).union Ga0).union Ga1).union Ga2
    have hJ1_sub : J1.sub F1 := BSet.union_sub (BSet.union_sub (BSet.union_sub hP0_F1 hP1_F1) hP2_F1) (BSet.sub_union_right _ Gp)
    have hJ2_sub : J2.sub F2 := BSet.union_sub (BSet.union_sub (BSet.union_sub hQ0_F2 hQ1_F2) hQ2_F2) (BSet.sub_union_right _ Gq)
    have hJ1_dA : J1.disj A := BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hP0A, hP1A⟩, hP2A⟩, hGpA⟩
    have hJ2_dF1 : J2.disj F1 := BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hQ0F1, hQ1F1⟩, hQ2F1⟩, hGqF1⟩
    have hJ1_bc1 := BSet.bal_union hP0_bc.1 hP1_bc.1 hP01
    have hJ1_bc2 := BSet.bal_union hJ1_bc1.1 hP2_bc.1 (BSet.disj_union_left.mpr ⟨hP02, hP12⟩)
    have hJ1_bc := BSet.bal_union hJ1_bc2.1 hGpb (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_symm hGpP0, BSet.disj_symm hGpP1⟩, BSet.disj_symm hGpP2⟩)
    have hJ2_bc1 := BSet.bal_union hQ0_bc.1 hQ1_bc.1 hQ01
    have hJ2_bc2 := BSet.bal_union hJ2_bc1.1 hQ2_bc.1 (BSet.disj_union_left.mpr ⟨hQ02, hQ12⟩)
    have hJ2_bc := BSet.bal_union hJ2_bc2.1 hGqb (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_symm hGqQ0, BSet.disj_symm hGqQ1⟩, BSet.disj_symm hGqQ2⟩)
    have hdJ12 : J1.disj J2 := BSet.disj_of_sub hJ1_sub (BSet.disj_symm hJ2_dF1)
    have hJ12_sub : (J1.union J2).sub F2 := BSet.union_sub (hJ1_sub.trans hF1_F2) hJ2_sub
    have hd_a0 : (J1.union J2).disj Ga0 := BSet.disj_of_sub hJ12_sub (BSet.disj_symm hGa0F2)
    have h12a0_sub : ((J1.union J2).union Ga0).sub F3 := BSet.union_sub (hJ12_sub.trans hF2_F3) (BSet.sub_union_right _ Ga0)
    have hd_a1 : ((J1.union J2).union Ga0).disj Ga1 := BSet.disj_of_sub h12a0_sub (BSet.disj_symm hGa1F3)
    have h12a01_sub : (((J1.union J2).union Ga0).union Ga1).sub F4 := BSet.union_sub (h12a0_sub.trans hF3_F4) (BSet.sub_union_right _ Ga1)
    have hd_a2 : (((J1.union J2).union Ga0).union Ga1).disj Ga2 := BSet.disj_of_sub h12a01_sub (BSet.disj_symm hGa2F4)
    have hGb1 := BSet.bal_union hJ1_bc.1 hJ2_bc.1 hdJ12
    have hGb2 := BSet.bal_union hGb1.1 hGa0b hd_a0
    have hGb3 := BSet.bal_union hGb2.1 hGa1b hd_a1
    have hGb4 := BSet.bal_union hGb3.1 hGa2b hd_a2
    have hZ0_F3 : (vecAll Z0 b).sub F3 := (BSet.sub_union_right F2 _).trans (BSet.sub_union_left _ _)
    have hZ1_F4 : (vecAll Z1 b).sub F4 := (BSet.sub_union_right F3 _).trans (BSet.sub_union_left _ _)
    refine ⟨Z0, Z1, Z2, G, hZ0, hZ1, hZ2, hGb4.1, ?_,
      BSet.disj_symm (BSet.disj_of_sub (hA_F1.trans hF1_F2) (BSet.disj_symm hZ0F2)),
      BSet.disj_symm (BSet.disj_of_sub ((hA_F1.trans hF1_F2).trans hF2_F3) (BSet.disj_symm hZ1F3)),
      BSet.disj_symm (BSet.disj_of_sub (((hA_F1.trans hF1_F2).trans hF2_F3).trans hF3_F4) (BSet.disj_symm hZ2F4)),
      BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨hJ1_dA, BSet.disj_symm (BSet.disj_of_sub hA_F1 (BSet.disj_symm hJ2_dF1))⟩,
        BSet.disj_symm (BSet.disj_of_sub (hA_F1.trans hF1_F2) (BSet.disj_symm hGa0F2))⟩,
        BSet.disj_symm (BSet.disj_of_sub ((hA_F1.trans hF1_F2).trans hF2_F3) (BSet.disj_symm hGa1F3))⟩,
        BSet.disj_symm (BSet.disj_of_sub (((hA_F1.trans hF1_F2).trans hF2_F3).trans hF3_F4) (BSet.disj_symm hGa2F4))⟩,
      BSet.disj_of_sub hZ0_F3 (BSet.disj_symm hZ1F3),
      BSet.disj_of_sub (hZ0_F3.trans hF3_F4) (BSet.disj_symm hZ2F4),
      BSet.disj_of_sub hZ1_F4 (BSet.disj_symm hZ2F4),
      BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_of_sub hJ12_sub (BSet.disj_symm hZ0F2), hGa0Z0⟩,
        BSet.disj_symm (BSet.disj_of_sub hZ0_F3 (BSet.disj_symm hGa1F3))⟩,
        BSet.disj_symm (BSet.disj_of_sub (hZ0_F3.trans hF3_F4) (BSet.disj_symm hGa2F4))⟩,
      BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
        ⟨BSet.disj_of_sub h12a0_sub (BSet.disj_symm hZ1F3), hGa1Z1⟩,
        BSet.disj_symm (BSet.disj_of_sub hZ1_F4 (BSet.disj_symm hGa2F4))⟩,
      BSet.disj_union_left.mpr ⟨BSet.disj_of_sub h12a01_sub (BSet.disj_symm hZ2F4), hGa2Z2⟩,
      ?_⟩
    · dsimp only [G, J1, J2, vecAll]
      rw [hGb4.2, hGb3.2, hGb2.2, hGb1.2, hJ1_bc.2, hJ1_bc2.2, hJ1_bc1.2, hJ2_bc.2, hJ2_bc2.2, hJ2_bc1.2]
      dsimp only [vecAll] at hP0_c hP1_c hP2_c hQ0_c hQ1_c hQ2_c
      change Gq.R.card ≤ 100000 * (D + 1) * Q at hGqc
      change Gp.R.card ≤ (m + 1) * (200000 * D + 20000000) * Q at hGpc
      change Ga0.R.card ≤ 6000000 * Q at hGa0c
      change Ga1.R.card ≤ 6000000 * Q at hGa1c
      change Ga2.R.card ≤ 6000000 * Q at hGa2c
      change _ ≤ (m + 1 + 1) * (200000 * D + 20000000) * Q
      have hsplit : (m + 1 + 1) * (200000 * D + 20000000) * Q =
          (m + 1) * (200000 * D + 20000000) * Q + (200000 * D + 20000000) * Q := by ring
      have hstep : 18 * b + 100000 * (D + 1) * Q + 6000000 * Q + 6000000 * Q + 6000000 * Q ≤
          (200000 * D + 20000000) * Q := by
        calc 18 * b + 100000 * (D + 1) * Q + 6000000 * Q + 6000000 * Q + 6000000 * Q
            ≤ 18 * Q + 100000 * (D + 1) * Q + 6000000 * Q + 6000000 * Q + 6000000 * Q := by
              have := Nat.mul_le_mul_left 18 hQ_ge_b; omega
          _ = (100000 * D + 18100018) * Q := by ring
          _ ≤ (200000 * D + 20000000) * Q := Nat.mul_le_mul_right Q (by omega)
      omega
    · intro sel hsel_in hsel_disj
      rcases hMatchP (fun i : Fin m ↦ sel i.castSucc) (fun i ↦ hsel_in i.castSucc)
        (fun i j hij ↦ hsel_disj i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective m h))) with
        ⟨x0, x1, x2, hx0, hx1, hx2, hx0e, hx1e, hx2e, hMP⟩
      set q := sel (Fin.last m)
      have hMQ := hMatchQ q (hsel_in (Fin.last m))
      set y0 := (qPhi1 q).val; set y1 := (qPhi2 q).val; set y2 := (qPhi3 q).val
      have hy0 : y0 < 2 ^ b := lt_trans (ZMod.val_lt _) hb1
      have hy1 : y1 < 2 ^ b := lt_trans (ZMod.val_lt _) hb1
      have hy2 : y2 < 2 ^ b := lt_trans (ZMod.val_lt _) hb1
      have har0 := add_mod_n_three_pass n b x0 y0 hb1 hb2 hx0 hy0
      have har1 := add_mod_n_three_pass n b x1 y1 hb1 hb2 hx1 hy1
      have har2 := add_mod_n_three_pass n b x2 y2 hb1 hb2 hx2 hy2
      set z0 := (((x0 + y0) % 2 ^ b + ((x0 + y0) / 2 ^ b) * r0) % 2 ^ b +
        (((x0 + y0) % 2 ^ b + ((x0 + y0) / 2 ^ b) * r0) / 2 ^ b) * r0) % 2 ^ b
      set z1 := (((x1 + y1) % 2 ^ b + ((x1 + y1) / 2 ^ b) * r0) % 2 ^ b +
        (((x1 + y1) % 2 ^ b + ((x1 + y1) / 2 ^ b) * r0) / 2 ^ b) * r0) % 2 ^ b
      set z2 := (((x2 + y2) % 2 ^ b + ((x2 + y2) / 2 ^ b) * r0) % 2 ^ b +
        (((x2 + y2) % 2 ^ b + ((x2 + y2) / 2 ^ b) * r0) / 2 ^ b) * r0) % 2 ^ b
      refine ⟨z0, z1, z2, har0.2.1, har1.2.1, har2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [har0.2.2, hx0e, ZMod.natCast_zmod_val, Fin.sum_univ_castSucc]
      · rw [har1.2.2, hx1e, ZMod.natCast_zmod_val, Fin.sum_univ_castSucc]
      · rw [har2.2.2, hx2e, ZMod.natCast_zmod_val, Fin.sum_univ_castSucc]
      · have hMa0' := hMa0 x0 y0 hx0 hy0
        have hMa1' := hMa1 x1 y1 hx1 hy1
        have hMa2' := hMa2 x2 y2 hx2 hy2
        set selP : BSet n :=
          ⟨univ.image (fun i : Fin m ↦ (sel i.castSucc).1),
           univ.image (fun i : Fin m ↦ (sel i.castSucc).2.1),
           univ.image (fun i : Fin m ↦ (sel i.castSucc).2.2.1),
           univ.image (fun i : Fin m ↦ (sel i.castSucc).2.2.2)⟩
        set selAll : BSet n :=
          ⟨univ.image (fun i : Fin (m + 1) ↦ (sel i).1),
           univ.image (fun i : Fin (m + 1) ↦ (sel i).2.1),
           univ.image (fun i : Fin (m + 1) ↦ (sel i).2.2.1),
           univ.image (fun i : Fin (m + 1) ↦ (sel i).2.2.2)⟩
        have hselP_A : selP.sub A := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          · exact (hopts_in i.castSucc _ (hsel_in i.castSucc)).1
          · exact (hopts_in i.castSucc _ (hsel_in i.castSucc)).2.1
          · exact (hopts_in i.castSucc _ (hsel_in i.castSucc)).2.2.1
          · exact (hopts_in i.castSucc _ (hsel_in i.castSucc)).2.2.2
        have hq_A : (BSet.sing q).sub A := by
          rcases hopts_in (Fin.last m) q (hsel_in (Fin.last m)) with ⟨h1, h2, h3, h4⟩
          exact ⟨Finset.singleton_subset_iff.mpr h1, Finset.singleton_subset_iff.mpr h2,
            Finset.singleton_subset_iff.mpr h3, Finset.singleton_subset_iff.mpr h4⟩
        have hselP_dq : selP.disj (BSet.sing q) := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_right] <;> intro x hx hmem <;>
            (rw [Finset.mem_singleton.mp hx] at hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩)
          · exact (hsel_disj i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne).1 hi
          · exact (hsel_disj i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne).2.1 hi
          · exact (hsel_disj i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne).2.2.1 hi
          · exact (hsel_disj i.castSucc (Fin.last m) (Fin.castSucc_lt_last i).ne).2.2.2 hi
        have hsel_eq : selP.union (BSet.sing q) = selAll := by
          refine bset_eq_of_parts ?_ ?_ ?_ ?_ <;>
            (ext x; simp only [selP, selAll, BSet.sing, BSet.union, Finset.mem_union,
              Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton];
             constructor
             · rintro (⟨i, rfl⟩ | rfl); exact ⟨i.castSucc, rfl⟩; exact ⟨Fin.last m, rfl⟩
             · rintro ⟨i, rfl⟩; refine Fin.lastCases ?_ (fun j ↦ ?_) i; right; rfl; left; exact ⟨j, rfl⟩)
        set C1 := (Gp.union selP).union ((vecInact P0 b x0).union ((vecInact P1 b x1).union (vecInact P2 b x2)))
        set C2 := (Gq.union (BSet.sing q)).union ((vecInact Q0 b y0).union ((vecInact Q1 b y1).union (vecInact Q2 b y2)))
        set C3 := (Ga0.union (vecAct P0 b x0)).union ((vecAct Q0 b y0).union (vecInact Z0 b z0))
        set C4 := (Ga1.union (vecAct P1 b x1)).union ((vecAct Q1 b y1).union (vecInact Z1 b z1))
        set C5 := (Ga2.union (vecAct P2 b x2)).union ((vecAct Q2 b y2).union (vecInact Z2 b z2))
        have hC1_F1 : C1.sub F1 := BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ Gp) (hselP_A.trans hA_F1))
          (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hP0_F1)
            (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hP1_F1)
              ((vecUnion_sub (Finset.filter_subset _ _)).trans hP2_F1)))
        have hd12 : C1.disj C2 := by
          have hq_dC1 : (BSet.sing q).disj C1 := BSet.disj_union_right.mpr
            ⟨BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hq_A (BSet.disj_symm hGpA), BSet.disj_symm hselP_dq⟩,
             BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hq_A (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP0A)),
              BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hq_A (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP1A)),
                BSet.disj_of_sub hq_A (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP2A))⟩⟩⟩
          exact BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
            ⟨BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm hGqF1)), hq_dC1⟩,
            BSet.disj_union_left.mpr
            ⟨BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ0F1))),
             BSet.disj_union_left.mpr
             ⟨BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ1F1))),
              BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ2F1)))⟩⟩⟩)
        have hC12_F2 : (C1.union C2).sub F2 := BSet.union_sub (hC1_F1.trans hF1_F2)
          (BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ Gq) ((hq_A.trans hA_F1).trans hF1_F2))
            (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hQ0_F2)
              (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hQ1_F2)
                ((vecUnion_sub (Finset.filter_subset _ _)).trans hQ2_F2))))
        have hC1_part_disj : ∀ (U : BSet n), U.disj Gp → U.disj A → U.disj (vecInact P0 b x0) →
            U.disj (vecInact P1 b x1) → U.disj (vecInact P2 b x2) → U.disj C1 := fun U h1 h2 h3 h4 h5 ↦
          BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨h1, BSet.disj_symm (BSet.disj_of_sub hselP_A (BSet.disj_symm h2))⟩,
            BSet.disj_union_right.mpr ⟨h3, BSet.disj_union_right.mpr ⟨h4, h5⟩⟩⟩
        have hC2_part_disj : ∀ (U : BSet n), U.disj Gq → U.disj A → U.disj (vecInact Q0 b y0) →
            U.disj (vecInact Q1 b y1) → U.disj (vecInact Q2 b y2) → U.disj C2 := fun U h1 h2 h3 h4 h5 ↦
          BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨h1, BSet.disj_symm (BSet.disj_of_sub hq_A (BSet.disj_symm h2))⟩,
            BSet.disj_union_right.mpr ⟨h3, BSet.disj_union_right.mpr ⟨h4, h5⟩⟩⟩
        have hP0a_d12 : (vecAct P0 b x0).disj (C1.union C2) := by
          have hs := vecUnion_sub (τ := P0) (Finset.filter_subset (fun j ↦ bitAt x0 j) (Finset.range b))
          refine BSet.disj_union_right.mpr ⟨hC1_part_disj _ (BSet.disj_of_sub hs (BSet.disj_symm hGpP0))
            (BSet.disj_of_sub hs hP0A) (vecAct_inact_partition hP0 x0).1
            (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hP01))))
            (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hP02)))),
            hC2_part_disj _ (BSet.disj_of_sub (hs.trans hP0_F1) (BSet.disj_symm hGqF1)) (BSet.disj_of_sub hs hP0A)
            (BSet.disj_of_sub (hs.trans hP0_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ0F1)))
            (BSet.disj_of_sub (hs.trans hP0_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ1F1)))
            (BSet.disj_of_sub (hs.trans hP0_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ2F1)))⟩
        have hQ0a_d12 : (vecAct Q0 b y0).disj (C1.union C2) := by
          have hs := vecUnion_sub (τ := Q0) (Finset.filter_subset (fun j ↦ bitAt y0 j) (Finset.range b))
          refine BSet.disj_union_right.mpr
            ⟨BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm (BSet.disj_of_sub hs hQ0F1))),
             hC2_part_disj _ (BSet.disj_of_sub hs (BSet.disj_symm hGqQ0))
              (BSet.disj_symm (BSet.disj_of_sub hA_F1 (BSet.disj_symm (BSet.disj_of_sub hs hQ0F1))))
              (vecAct_inact_partition hQ0 y0).1
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hQ01))))
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hQ02))))⟩
        have hd12_3 : (C1.union C2).disj C3 := BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hC12_F2 (BSet.disj_symm hGa0F2)), hP0a_d12⟩,
          BSet.disj_union_left.mpr ⟨hQ0a_d12,
            BSet.disj_symm (BSet.disj_of_sub hC12_F2 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ0F2)))⟩⟩)
        have hC3_F3 : C3.sub F3 := BSet.union_sub
          (BSet.union_sub (BSet.sub_union_right _ Ga0) (((vecUnion_sub (Finset.filter_subset _ _)).trans hP0_F1).trans (hF1_F2.trans hF2_F3)))
          (BSet.union_sub (((vecUnion_sub (Finset.filter_subset _ _)).trans hQ0_F2).trans hF2_F3)
            ((vecUnion_sub (Finset.filter_subset _ _)).trans hZ0_F3))
        have hC123_F3 : ((C1.union C2).union C3).sub F3 := BSet.union_sub (hC12_F2.trans hF2_F3) hC3_F3
        have hP1a_d123 : (vecAct P1 b x1).disj ((C1.union C2).union C3) := by
          have hs := vecUnion_sub (τ := P1) (Finset.filter_subset (fun j ↦ bitAt x1 j) (Finset.range b))
          refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨hC1_part_disj _ (BSet.disj_of_sub hs (BSet.disj_symm hGpP1)) (BSet.disj_of_sub hs hP1A)
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP01)))
              (vecAct_inact_partition hP1 x1).1
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hP12)))),
             hC2_part_disj _ (BSet.disj_of_sub (hs.trans hP1_F1) (BSet.disj_symm hGqF1)) (BSet.disj_of_sub hs hP1A)
              (BSet.disj_of_sub (hs.trans hP1_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ0F1)))
              (BSet.disj_of_sub (hs.trans hP1_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ1F1)))
              (BSet.disj_of_sub (hs.trans hP1_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ2F1)))⟩,
            BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub ((hs.trans hP1_F1).trans hF1_F2) (BSet.disj_symm hGa0F2),
               BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP01))⟩,
              BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub (hs.trans hP1_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ0F1)),
               BSet.disj_of_sub ((hs.trans hP1_F1).trans hF1_F2) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ0F2))⟩⟩⟩
        have hQ1a_d123 : (vecAct Q1 b y1).disj ((C1.union C2).union C3) := by
          have hs := vecUnion_sub (τ := Q1) (Finset.filter_subset (fun j ↦ bitAt y1 j) (Finset.range b))
          refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm (BSet.disj_of_sub hs hQ1F1))),
             hC2_part_disj _ (BSet.disj_of_sub hs (BSet.disj_symm hGqQ1))
              (BSet.disj_symm (BSet.disj_of_sub hA_F1 (BSet.disj_symm (BSet.disj_of_sub hs hQ1F1))))
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ01)))
              (vecAct_inact_partition hQ1 y1).1
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hQ12))))⟩,
            BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub (hs.trans hQ1_F2) (BSet.disj_symm hGa0F2),
               BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hP0_F1) (BSet.disj_symm (BSet.disj_of_sub hs hQ1F1)))⟩,
              BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ01)),
               BSet.disj_of_sub (hs.trans hQ1_F2) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ0F2))⟩⟩⟩
        have hd123_4 : ((C1.union C2).union C3).disj C4 := BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hC123_F3 (BSet.disj_symm hGa1F3)), hP1a_d123⟩,
          BSet.disj_union_left.mpr ⟨hQ1a_d123,
            BSet.disj_symm (BSet.disj_of_sub hC123_F3 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ1F3)))⟩⟩)
        have hC4_F4 : C4.sub F4 := BSet.union_sub
          (BSet.union_sub (BSet.sub_union_right _ Ga1) (((vecUnion_sub (Finset.filter_subset _ _)).trans hP1_F1).trans ((hF1_F2.trans hF2_F3).trans hF3_F4)))
          (BSet.union_sub ((((vecUnion_sub (Finset.filter_subset _ _)).trans hQ1_F2).trans hF2_F3).trans hF3_F4)
            ((vecUnion_sub (Finset.filter_subset _ _)).trans hZ1_F4))
        have hC1234_F4 : (((C1.union C2).union C3).union C4).sub F4 := BSet.union_sub (hC123_F3.trans hF3_F4) hC4_F4
        have hP2a_d1234 : (vecAct P2 b x2).disj (((C1.union C2).union C3).union C4) := by
          have hs := vecUnion_sub (τ := P2) (Finset.filter_subset (fun j ↦ bitAt x2 j) (Finset.range b))
          refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨hC1_part_disj _ (BSet.disj_of_sub hs (BSet.disj_symm hGpP2)) (BSet.disj_of_sub hs hP2A)
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP02)))
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP12)))
              (vecAct_inact_partition hP2 x2).1,
             hC2_part_disj _ (BSet.disj_of_sub (hs.trans hP2_F1) (BSet.disj_symm hGqF1)) (BSet.disj_of_sub hs hP2A)
              (BSet.disj_of_sub (hs.trans hP2_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ0F1)))
              (BSet.disj_of_sub (hs.trans hP2_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ1F1)))
              (BSet.disj_of_sub (hs.trans hP2_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ2F1)))⟩,
            BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub ((hs.trans hP2_F1).trans hF1_F2) (BSet.disj_symm hGa0F2),
               BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP02))⟩,
              BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub (hs.trans hP2_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ0F1)),
               BSet.disj_of_sub ((hs.trans hP2_F1).trans hF1_F2) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ0F2))⟩⟩⟩,
            BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub (((hs.trans hP2_F1).trans hF1_F2).trans hF2_F3) (BSet.disj_symm hGa1F3),
               BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hP12))⟩,
              BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub (hs.trans hP2_F1) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ1F1)),
               BSet.disj_of_sub (((hs.trans hP2_F1).trans hF1_F2).trans hF2_F3) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ1F3))⟩⟩⟩
        have hQ2a_d1234 : (vecAct Q2 b y2).disj (((C1.union C2).union C3).union C4) := by
          have hs := vecUnion_sub (τ := Q2) (Finset.filter_subset (fun j ↦ bitAt y2 j) (Finset.range b))
          refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
            ⟨BSet.disj_symm (BSet.disj_of_sub hC1_F1 (BSet.disj_symm (BSet.disj_of_sub hs hQ2F1))),
             hC2_part_disj _ (BSet.disj_of_sub hs (BSet.disj_symm hGqQ2))
              (BSet.disj_symm (BSet.disj_of_sub hA_F1 (BSet.disj_symm (BSet.disj_of_sub hs hQ2F1))))
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ02)))
              (BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ12)))
              (vecAct_inact_partition hQ2 y2).1⟩,
            BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub (hs.trans hQ2_F2) (BSet.disj_symm hGa0F2),
               BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hP0_F1) (BSet.disj_symm (BSet.disj_of_sub hs hQ2F1)))⟩,
              BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ02)),
               BSet.disj_of_sub (hs.trans hQ2_F2) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ0F2))⟩⟩⟩,
            BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub ((hs.trans hQ2_F2).trans hF2_F3) (BSet.disj_symm hGa1F3),
               BSet.disj_symm (BSet.disj_of_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hP1_F1) (BSet.disj_symm (BSet.disj_of_sub hs hQ2F1)))⟩,
              BSet.disj_union_right.mpr
              ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hQ12)),
               BSet.disj_of_sub ((hs.trans hQ2_F2).trans hF2_F3) (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ1F3))⟩⟩⟩
        have hd1234_5 : (((C1.union C2).union C3).union C4).disj C5 := BSet.disj_symm (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
          ⟨BSet.disj_symm (BSet.disj_of_sub hC1234_F4 (BSet.disj_symm hGa2F4)), hP2a_d1234⟩,
          BSet.disj_union_left.mpr ⟨hQ2a_d1234,
            BSet.disj_symm (BSet.disj_of_sub hC1234_F4 (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ2F4)))⟩⟩)
        have hMall := BSet.hasMatch_union hd1234_5
          (BSet.hasMatch_union hd123_4 (BSet.hasMatch_union hd12_3 (BSet.hasMatch_union hd12 hMP hMQ) hMa0') hMa1') hMa2'
        have hEq : (((C1.union C2).union C3).union C4).union C5 =
            (G.union selAll).union ((vecInact Z0 b z0).union ((vecInact Z1 b z1).union (vecInact Z2 b z2))) := by
          have hpP0 := (vecAct_inact_partition hP0 x0).2
          have hpP1 := (vecAct_inact_partition hP1 x1).2
          have hpP2 := (vecAct_inact_partition hP2 x2).2
          have hpQ0 := (vecAct_inact_partition hQ0 y0).2
          have hpQ1 := (vecAct_inact_partition hQ1 y1).2
          have hpQ2 := (vecAct_inact_partition hQ2 y2).2
          have hfin : ∀ {α : Type} [DecidableEq α]
              (Gp Gq Ga0 Ga1 Ga2 selP sq selAll P0a P0i P0 P1a P1i P1 P2a P2i P2 Q0a Q0i Q0 Q1a Q1i Q1 Q2a Q2i Q2 Z0i Z1i Z2i : Finset α),
              P0a ∪ P0i = P0 → P1a ∪ P1i = P1 → P2a ∪ P2i = P2 →
              Q0a ∪ Q0i = Q0 → Q1a ∪ Q1i = Q1 → Q2a ∪ Q2i = Q2 → selP ∪ sq = selAll →
              (((((Gp ∪ selP) ∪ (P0i ∪ (P1i ∪ P2i))) ∪ ((Gq ∪ sq) ∪ (Q0i ∪ (Q1i ∪ Q2i)))) ∪
                ((Ga0 ∪ P0a) ∪ (Q0a ∪ Z0i))) ∪ ((Ga1 ∪ P1a) ∪ (Q1a ∪ Z1i))) ∪ ((Ga2 ∪ P2a) ∪ (Q2a ∪ Z2i)) =
              ((((((((P0 ∪ P1) ∪ P2) ∪ Gp) ∪ (((Q0 ∪ Q1) ∪ Q2) ∪ Gq)) ∪ Ga0) ∪ Ga1) ∪ Ga2) ∪ selAll) ∪
                (Z0i ∪ (Z1i ∪ Z2i)) := by
            intro α _ Gp Gq Ga0 Ga1 Ga2 selP sq selAll P0a P0i P0 P1a P1i P1 P2a P2i P2 Q0a Q0i Q0 Q1a Q1i Q1 Q2a Q2i Q2 Z0i Z1i Z2i
              h0 h1 h2 h3 h4 h5 hs
            rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← hs]; ac_rfl
          refine bset_eq_of_parts ?_ ?_ ?_ ?_
          · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (congrArg BSet.R hpP0) (congrArg BSet.R hpP1) (congrArg BSet.R hpP2)
              (congrArg BSet.R hpQ0) (congrArg BSet.R hpQ1) (congrArg BSet.R hpQ2) (congrArg BSet.R hsel_eq)
          · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (congrArg BSet.C hpP0) (congrArg BSet.C hpP1) (congrArg BSet.C hpP2)
              (congrArg BSet.C hpQ0) (congrArg BSet.C hpQ1) (congrArg BSet.C hpQ2) (congrArg BSet.C hsel_eq)
          · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (congrArg BSet.M hpP0) (congrArg BSet.M hpP1) (congrArg BSet.M hpP2)
              (congrArg BSet.M hpQ0) (congrArg BSet.M hpQ1) (congrArg BSet.M hpQ2) (congrArg BSet.M hsel_eq)
          · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (congrArg BSet.P hpP0) (congrArg BSet.P hpP1) (congrArg BSet.P hpP2)
              (congrArg BSet.P hpQ0) (congrArg BSet.P hpQ1) (congrArg BSet.P hpQ2) (congrArg BSet.P hsel_eq)
        dsimp only; rwa [← hEq]

private lemma natLog_pow_eventually_le (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, b * (Nat.log 2 n) ^ a ≤ n := by
  have hpow : ∀ᶠ L : ℕ in atTop, b * L ^ a ≤ 2 ^ L := by
    have hlim : Tendsto (fun L : ℕ ↦ ((b : ℝ) * (L : ℝ) ^ a) / (2 : ℝ) ^ L) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ a / (2 : ℝ) ^ L) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1 : ℝ) < 2)
      simpa [mul_div_assoc] using h1.const_mul (b : ℝ)
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with L hL
    have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hle : (b : ℝ) * (L : ℝ) ^ a ≤ (2 : ℝ) ^ L := by have := (div_lt_one hpos).mp hL; linarith
    exact_mod_cast hle
  rcases Filter.eventually_atTop.mp hpow with ⟨L0, hL0⟩
  refine Filter.eventually_atTop.mpr ⟨max 1 (2 ^ L0), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hL_ge : L0 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (le_trans (le_max_right _ _) hn)
  exact le_trans (hL0 _ hL_ge) (Nat.pow_log_le_self 2 (by omega))

/-- Deterministic algebraic lattice decomposition for odd `n` with `O(t * (log2 n + 1))` L1 norm. -/
def H1 : Prop :=
  ∀ (n : ℕ) (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n)),
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    Odd n →
    SR.card = SC.card → SR.card = SM.card → SR.card = SP.card →
    (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)) →
    (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)) →
    (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) →
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r : Fin n, ∑ c : Fin n, φ (r, c) = if r ∈ SR then 1 else 0) ∧
      (∀ c : Fin n, ∑ r : Fin n, φ (r, c) = if c ∈ SC then 1 else 0) ∧
      (∀ m : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p =
        if m ∈ SM then 1 else 0) ∧
      (∀ u : ZMod n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p =
        if u ∈ SP then 1 else 0) ∧
      ∑ p : Fin n × Fin n, (φ p).natAbs ≤ 256 * SR.card * (Nat.log 2 n + 1)

/-- 5-dipole elimination turning a signed edge weighting into a disjoint local toroidal absorber. -/
def H2 : Prop :=
  ∀ (n N : ℕ) (FR FC KR KC : Finset (Fin n)) (FM FP KM KP : Finset (ZMod n)) (φ : Fin n × Fin n → ℤ),
    let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
    let isM (M : Finset (Fin n × Fin n)) :=
      ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
    Odd n →
    (∀ r, ∑ c, φ (r, c) = if r ∈ KR then 1 else 0) →
    (∀ c, ∑ r, φ (r, c) = if c ∈ KC then 1 else 0) →
    (∀ m, ∑ p ∈ univ.filter (fun p ↦ dm p = m), φ p = if m ∈ KM then 1 else 0) →
    (∀ u, ∑ p ∈ univ.filter (fun p ↦ dp p = u), φ p = if u ∈ KP then 1 else 0) →
    ∑ p, (φ p).natAbs ≤ N →
    40 * (FR.card + FC.card + FM.card + FP.card + KR.card + KC.card + KM.card + KP.card + 33 * N) + 200 < n →
    ∃ (WR WC : Finset (Fin n)) (WM WP : Finset (ZMod n)) (M0 M1 : Finset (Fin n × Fin n)),
      WR.card ≤ 33 * N ∧ WC.card = WR.card ∧ WM.card = WR.card ∧ WP.card = WR.card ∧
      Disjoint WR (FR ∪ KR) ∧ Disjoint WC (FC ∪ KC) ∧ Disjoint WM (FM ∪ KM) ∧ Disjoint WP (FP ∪ KP) ∧
      isM M0 ∧ M0.image Prod.fst = WR ∧ M0.image Prod.snd = WC ∧ M0.image dm = WM ∧ M0.image dp = WP ∧
      isM M1 ∧ M1.image Prod.fst = WR ∪ KR ∧ M1.image Prod.snd = WC ∪ KC ∧
      M1.image dm = WM ∪ KM ∧ M1.image dp = WP ∪ KP

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 →
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro h1 h2 D hD
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hbig : ∀ᶠ n : ℕ in toroidalDegrees,
      let L := Nat.log 2 n; let s := n / L ^ 50; let v := n / L ^ 60
      1000 ≤ L ∧ 200 * s + 20000 < n ∧
      (13 * v + 1) * (2000000 * D + 400000000) * (L + 2) ^ 2 + 1000000 * (L + 2) ^ 2 + 13 * v ≤ s := by
    refine Filter.Eventually.filter_mono inf_le_left ?_
    let K0 : ℕ := max 1000 (20 * (2000000 * D + 400000000) + 10000000)
    filter_upwards [Filter.eventually_ge_atTop (2 ^ K0), natLog_pow_eventually_le 60 100] with n hnK hn60
    dsimp only
    set L := Nat.log 2 n; set s := n / L ^ 50; set v := n / L ^ 60
    have hLK : K0 ≤ L := Nat.le_log_of_pow_le (by norm_num) hnK
    have hL1000 : 1000 ≤ L := le_trans (le_max_left _ _) hLK
    have hL50_pos : 0 < L ^ 50 := by positivity
    have hL60_pos : 0 < L ^ 60 := by positivity
    have hv_le : v * L ^ 60 ≤ n := Nat.div_mul_le_self n (L ^ 60)
    have hs_le : s * L ^ 50 ≤ n := Nat.div_mul_le_self n (L ^ 50)
    have hs_gt : n < (s + 1) * L ^ 50 := by
      calc n < s * L ^ 50 + L ^ 50 := Nat.lt_div_mul_add hL50_pos
        _ = (s + 1) * L ^ 50 := by ring
    have hL10_v : v * L ^ 10 ≤ s := by
      have hmul : (v * L ^ 10) * L ^ 50 ≤ n := by
        calc (v * L ^ 10) * L ^ 50 = v * L ^ 60 := by rw [mul_assoc, ← pow_add]
          _ ≤ n := hv_le
      exact (Nat.le_div_iff_mul_le hL50_pos).mpr hmul
    have hv_pos : 1 ≤ v := (Nat.le_div_iff_mul_le hL60_pos).mpr (by nlinarith)
    have hL8_big : (15 * (2000000 * D + 400000000) + 2000000) * (L + 2) ^ 2 ≤ L ^ 10 := by
      have hL2 : L + 2 ≤ 2 * L := by omega
      have hsq : (L + 2) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have hcoeff : (15 * (2000000 * D + 400000000) + 2000000) * 4 ≤ L ^ 8 := by
        have h1 : (15 * (2000000 * D + 400000000) + 2000000) * 4 ≤ K0 * 4 := by
          have : 20 * (2000000 * D + 400000000) + 10000000 ≤ K0 := le_max_right _ _
          linarith
        have h2 : K0 * 4 ≤ L * L := by nlinarith
        have h3 : L * L ≤ L ^ 8 := by
          calc L * L = L ^ 2 := by ring
            _ ≤ L ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
        exact le_trans (le_trans h1 h2) h3
      calc (15 * (2000000 * D + 400000000) + 2000000) * (L + 2) ^ 2
          ≤ (15 * (2000000 * D + 400000000) + 2000000) * (4 * L ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = ((15 * (2000000 * D + 400000000) + 2000000) * 4) * L ^ 2 := by ring
        _ ≤ L ^ 8 * L ^ 2 := Nat.mul_le_mul_right _ hcoeff
        _ = L ^ 10 := by rw [← pow_add]
    have h200s : 200 * s + 20000 < n := by
      have hL50 : 1000 ≤ L ^ 50 := le_trans (by norm_num) (Nat.pow_le_pow_left hL1000 50)
      have hs_big : 1000 ≤ s := by
        have : 1000 * L ^ 50 ≤ L ^ 60 := by
          rw [show L ^ 60 = L ^ 10 * L ^ 50 by rw [← pow_add]]
          exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hL1000 10))
        exact (Nat.le_div_iff_mul_le hL50_pos).mpr (by nlinarith)
      nlinarith
    refine ⟨hL1000, h200s, ?_⟩
    have hmul_v : (13 * v + 1) * (2000000 * D + 400000000) * (L + 2) ^ 2 +
        1000000 * (L + 2) ^ 2 + 13 * v ≤
        v * ((15 * (2000000 * D + 400000000) + 2000000) * (L + 2) ^ 2) := by
      set Q := (L + 2) ^ 2
      have hQ1 : 1 ≤ Q := by dsimp [Q]; exact Nat.one_le_pow 2 _ (by omega)
      have h1 : (13 * v + 1) * (2000000 * D + 400000000) * Q ≤
          v * (14 * (2000000 * D + 400000000) * Q) := by
        calc (13 * v + 1) * (2000000 * D + 400000000) * Q
            ≤ (14 * v) * (2000000 * D + 400000000) * Q :=
              Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _ (by omega))
          _ = v * (14 * (2000000 * D + 400000000) * Q) := by ring
      have h2 : 1000000 * Q ≤ v * (1000000 * Q) := Nat.le_mul_of_pos_left _ hv_pos
      have h3 : 13 * v ≤ v * (1000000 * Q) := by
        calc 13 * v = v * 13 := by ring
          _ ≤ v * (1000000 * Q) := Nat.mul_le_mul_left v (by omega)
      have hsum : v * (14 * (2000000 * D + 400000000) * Q) + v * (1000000 * Q) + v * (1000000 * Q) ≤
          v * ((15 * (2000000 * D + 400000000) + 2000000) * Q) := by
        have : v * (14 * (2000000 * D + 400000000) * Q) + v * (1000000 * Q) + v * (1000000 * Q) =
            v * ((14 * (2000000 * D + 400000000) + 2000000) * Q) := by ring
        rw [this]
        exact Nat.mul_le_mul_left v (Nat.mul_le_mul_right Q (by omega))
      omega
    exact le_trans hmul_v (le_trans (Nat.mul_le_mul_left v hL8_big) hL10_v)
  filter_upwards [hmod, hbig] with n hmodn hbign
  dsimp only at hbign ⊢
  rcases hbign with ⟨hL1000, h200s, hbudget⟩
  set L := Nat.log 2 n; set s := n / L ^ 50; set v := n / L ^ 60; set b := L + 1
  set Q := (L + 2) ^ 2
  have hQ_ge_b : b ≤ Q := by
    have h1 : b ≤ L + 2 := by omega
    have h2 : L + 2 ≤ Q := Nat.le_self_pow (by norm_num) _
    omega
  have hodd : Odd n := by rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  have hb1 : n < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) n
  have hb2 : 2 ^ b ≤ 2 * n := by
    have h := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
    dsimp [b, L]; rw [pow_succ']; omega
  intro m AR AC AM AP opts hm hARv hARC hARM hARP hopts_c hopts_in
  let A : BSet n := ⟨AR, AC, AM, AP⟩
  have hA_bal : A.bal := ⟨hARC, hARM, hARP⟩
  have hroom_chain : 40 * (A.R.card + A.C.card + A.M.card + A.P.card +
      (m + 1) * (1000000 * D + 200000000) * Q) + 10000 < n := by
    have h1 : (m + 1) * (1000000 * D + 200000000) * Q ≤
        (13 * v + 1) * (2000000 * D + 400000000) * Q :=
      Nat.mul_le_mul_right Q (Nat.mul_le_mul (by omega) (by omega))
    dsimp [A]; omega
  rcases exists_slot_chain h1 h2 hodd D A m opts hopts_c hopts_in hroom_chain with
    ⟨Z0, Z1, Z2, Gc, hZ0, hZ1, hZ2, hGcb, hGcc,
     hZ0A, hZ1A, hZ2A, hGcA, hZ01, hZ02, hZ12, hGcZ0, hGcZ1, hGcZ2, hMatchChain⟩
  -- Root 2-way absorbers on Z0, Z1, Z2 for residue in {0, n}!
  let F1 := (((A.union (vecAll Z0 b)).union (vecAll Z1 b)).union (vecAll Z2 b)).union Gc
  have hZ0_bc := vecUnion_bal_card hZ0 (Finset.range b) Subset.rfl
  have hZ1_bc := vecUnion_bal_card hZ1 (Finset.range b) Subset.rfl
  have hZ2_bc := vecUnion_bal_card hZ2 (Finset.range b) Subset.rfl
  have hZ0_c : (vecAll Z0 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hZ0_bc.2
  have hZ1_c : (vecAll Z1 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hZ1_bc.2
  have hZ2_c : (vecAll Z2 b).R.card = 3 * b := by simpa [vecAll, Finset.card_range] using hZ2_bc.2
  have hF1_sum : F1.R.card + F1.C.card + F1.M.card + F1.P.card ≤
      A.R.card + A.C.card + A.M.card + A.P.card + 36 * b + 4 * Gc.R.card := by
    have := Finset.card_union_le (((A.union (vecAll Z0 b)).union (vecAll Z1 b)).union (vecAll Z2 b)).R Gc.R
    have := Finset.card_union_le ((A.union (vecAll Z0 b)).union (vecAll Z1 b)).R (vecAll Z2 b).R
    have := Finset.card_union_le (A.union (vecAll Z0 b)).R (vecAll Z1 b).R
    have := Finset.card_union_le A.R (vecAll Z0 b).R
    have := Finset.card_union_le (((A.union (vecAll Z0 b)).union (vecAll Z1 b)).union (vecAll Z2 b)).C Gc.C
    have := Finset.card_union_le ((A.union (vecAll Z0 b)).union (vecAll Z1 b)).C (vecAll Z2 b).C
    have := Finset.card_union_le (A.union (vecAll Z0 b)).C (vecAll Z1 b).C
    have := Finset.card_union_le A.C (vecAll Z0 b).C
    have := Finset.card_union_le (((A.union (vecAll Z0 b)).union (vecAll Z1 b)).union (vecAll Z2 b)).M Gc.M
    have := Finset.card_union_le ((A.union (vecAll Z0 b)).union (vecAll Z1 b)).M (vecAll Z2 b).M
    have := Finset.card_union_le (A.union (vecAll Z0 b)).M (vecAll Z1 b).M
    have := Finset.card_union_le A.M (vecAll Z0 b).M
    have := Finset.card_union_le (((A.union (vecAll Z0 b)).union (vecAll Z1 b)).union (vecAll Z2 b)).P Gc.P
    have := Finset.card_union_le ((A.union (vecAll Z0 b)).union (vecAll Z1 b)).P (vecAll Z2 b).P
    have := Finset.card_union_le (A.union (vecAll Z0 b)).P (vecAll Z1 b).P
    have := Finset.card_union_le A.P (vecAll Z0 b).P
    have := hZ0_bc.1.1; have := hZ0_bc.1.2.1; have := hZ0_bc.1.2.2
    have := hZ1_bc.1.1; have := hZ1_bc.1.2.1; have := hZ1_bc.1.2.2
    have := hZ2_bc.1.1; have := hZ2_bc.1.2.1; have := hZ2_bc.1.2.2
    have := hGcb.1; have := hGcb.2.1; have := hGcb.2.2; dsimp [F1, BSet.union, vecAll] at *; omega
  have hroot_phi : ∀ {coord : Fin 3} {U : ℕ → BSet n} (hU : IsBitVec coord b U),
      (vecAct U b n).bal ∧ (vecAct U b n).R.card ≤ 3 * b ∧
      (vecAct U b n).phi1 = 0 ∧ (vecAct U b n).phi2 = 0 ∧ (vecAct U b n).phi3 = 0 := by
    intro coord U hU
    have hbc := vecUnion_bal_card hU ((Finset.range b).filter fun j ↦ bitAt n j) (Finset.filter_subset _ _)
    have hp := vecAct_phi hU n
    rw [Nat.mod_eq_of_lt hb1, ZMod.natCast_self] at hp
    have hle : ((Finset.range b).filter fun j ↦ bitAt n j).card ≤ b :=
      le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    refine ⟨hbc.1, by dsimp [vecAct]; omega, ?_, ?_, ?_⟩
    · rw [hp.1]; exact (unit_zero coord).1
    · rw [hp.2.1]; exact (unit_zero coord).2.1
    · rw [hp.2.2]; exact (unit_zero coord).2.2
  have hr0 := hroot_phi hZ0; have hr1 := hroot_phi hZ1; have hr2 := hroot_phi hZ2
  have hGc_le_s : Gc.R.card ≤ (13 * v + 1) * (2000000 * D + 400000000) * Q :=
    le_trans hGcc (Nat.mul_le_mul_right Q (Nat.mul_le_mul (by omega) (by omega)))
  have h8448_le : ∀ k : ℕ, k ≤ 3 * b → 8448 * k * b ≤ 30000 * Q := by
    intro k hk
    calc 8448 * k * b ≤ 8448 * (3 * b) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul_left 8448 hk)
      _ = 25344 * (b * b) := by ring
      _ ≤ 25344 * Q := Nat.mul_le_mul_left 25344 (by dsimp [Q]; rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
      _ ≤ 30000 * Q := Nat.mul_le_mul_right Q (by omega)
  have hF1_le_s : F1.R.card + F1.C.card + F1.M.card + F1.P.card ≤ 4 * s := by
    dsimp [A] at hF1_sum; omega
  have hW0_room : 40 * (F1.R.card + F1.C.card + F1.M.card + F1.P.card +
      4 * (vecAct Z0 b n).R.card + 8448 * (vecAct Z0 b n).R.card * b) + 200 < n := by
    have h1 := h8448_le _ hr0.2.1; omega
  rcases exists_local_abs h1 h2 hodd F1 (vecAct Z0 b n) hr0.1 hr0.2.2.1 hr0.2.2.2.1 hr0.2.2.2.2
    hW0_room with ⟨W0, hW0b, hW0c, hW0d, hW0off, hW0on⟩
  have hW0_le : W0.R.card ≤ 30000 * Q := le_trans hW0c (h8448_le _ hr0.2.1)
  have hW0F1 : W0.disj F1 := (BSet.disj_union_right.mp hW0d).1
  let F2 := F1.union W0
  have hF2_sum : F2.R.card + F2.C.card + F2.M.card + F2.P.card ≤
      F1.R.card + F1.C.card + F1.M.card + F1.P.card + 4 * W0.R.card := by
    have := Finset.card_union_le F1.R W0.R; have := Finset.card_union_le F1.C W0.C
    have := Finset.card_union_le F1.M W0.M; have := Finset.card_union_le F1.P W0.P
    have := hW0b.1; have := hW0b.2.1; have := hW0b.2.2; dsimp [F2, BSet.union] at *; omega
  have hW1_room : 40 * (F2.R.card + F2.C.card + F2.M.card + F2.P.card +
      4 * (vecAct Z1 b n).R.card + 8448 * (vecAct Z1 b n).R.card * b) + 200 < n := by
    have h1 := h8448_le _ hr1.2.1; omega
  rcases exists_local_abs h1 h2 hodd F2 (vecAct Z1 b n) hr1.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2
    hW1_room with ⟨W1, hW1b, hW1c, hW1d, hW1off, hW1on⟩
  have hW1_le : W1.R.card ≤ 30000 * Q := le_trans hW1c (h8448_le _ hr1.2.1)
  have hW1F2 : W1.disj F2 := (BSet.disj_union_right.mp hW1d).1
  let F3 := F2.union W1
  have hF3_sum : F3.R.card + F3.C.card + F3.M.card + F3.P.card ≤
      F2.R.card + F2.C.card + F2.M.card + F2.P.card + 4 * W1.R.card := by
    have := Finset.card_union_le F2.R W1.R; have := Finset.card_union_le F2.C W1.C
    have := Finset.card_union_le F2.M W1.M; have := Finset.card_union_le F2.P W1.P
    have := hW1b.1; have := hW1b.2.1; have := hW1b.2.2; dsimp [F3, BSet.union] at *; omega
  have hW2_room : 40 * (F3.R.card + F3.C.card + F3.M.card + F3.P.card +
      4 * (vecAct Z2 b n).R.card + 8448 * (vecAct Z2 b n).R.card * b) + 200 < n := by
    have h1 := h8448_le _ hr2.2.1; omega
  rcases exists_local_abs h1 h2 hodd F3 (vecAct Z2 b n) hr2.1 hr2.2.2.1 hr2.2.2.2.1 hr2.2.2.2.2
    hW2_room with ⟨W2, hW2b, hW2c, hW2d, hW2off, hW2on⟩
  have hW2_le : W2.R.card ≤ 30000 * Q := le_trans hW2c (h8448_le _ hr2.2.1)
  have hW2F3 : W2.disj F3 := (BSet.disj_union_right.mp hW2d).1
  -- Assemble B_core = Z0 u Z1 u Z2 u Gc u W0 u W1 u W2 (disjoint from A!)
  let Core0 := (((vecAll Z0 b).union (vecAll Z1 b)).union (vecAll Z2 b)).union Gc
  let Core := ((Core0.union W0).union W1).union W2
  have hCore0_sub : Core0.sub F1 := BSet.union_sub
    (BSet.union_sub (BSet.union_sub
      ((((BSet.sub_union_right A _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _))
      (((BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)))
      ((BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)))
    (BSet.sub_union_right _ Gc)
  have hCore0_dA : Core0.disj A := BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨hZ0A, hZ1A⟩, hZ2A⟩, hGcA⟩
  have hCore0_bc1 := BSet.bal_union hZ0_bc.1 hZ1_bc.1 hZ01
  have hCore0_bc2 := BSet.bal_union hCore0_bc1.1 hZ2_bc.1 (BSet.disj_union_left.mpr ⟨hZ02, hZ12⟩)
  have hCore0_bc := BSet.bal_union hCore0_bc2.1 hGcb (BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_symm hGcZ0, BSet.disj_symm hGcZ1⟩, BSet.disj_symm hGcZ2⟩)
  have hW0_dCore0 : W0.disj Core0 := BSet.disj_symm (BSet.disj_of_sub hCore0_sub (BSet.disj_symm hW0F1))
  have hCore1_sub : (Core0.union W0).sub F2 := BSet.union_sub (hCore0_sub.trans (BSet.sub_union_left F1 W0)) (BSet.sub_union_right F1 W0)
  have hW1_dCore1 : W1.disj (Core0.union W0) := BSet.disj_symm (BSet.disj_of_sub hCore1_sub (BSet.disj_symm hW1F2))
  have hCore2_sub : ((Core0.union W0).union W1).sub F3 := BSet.union_sub (hCore1_sub.trans (BSet.sub_union_left F2 W1)) (BSet.sub_union_right F2 W1)
  have hW2_dCore2 : W2.disj ((Core0.union W0).union W1) := BSet.disj_symm (BSet.disj_of_sub hCore2_sub (BSet.disj_symm hW2F3))
  have hCbc1 := BSet.bal_union hCore0_bc.1 hW0b (BSet.disj_symm hW0_dCore0)
  have hCbc2 := BSet.bal_union hCbc1.1 hW1b (BSet.disj_symm hW1_dCore1)
  have hCbc3 := BSet.bal_union hCbc2.1 hW2b (BSet.disj_symm hW2_dCore2)
  have hA_F1 : A.sub F1 := ((((BSet.sub_union_left A _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _))
  have hCore_dA : Core.disj A := BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr ⟨BSet.disj_union_left.mpr
    ⟨hCore0_dA, BSet.disj_symm (BSet.disj_of_sub hA_F1 (BSet.disj_symm hW0F1))⟩,
    BSet.disj_symm (BSet.disj_of_sub (hA_F1.trans (BSet.sub_union_left F1 W0)) (BSet.disj_symm hW1F2))⟩,
    BSet.disj_symm (BSet.disj_of_sub ((hA_F1.trans (BSet.sub_union_left F1 W0)).trans (BSet.sub_union_left F2 W1)) (BSet.disj_symm hW2F3))⟩
  have hCore_card_le : A.R.card + Core.R.card ≤ s := by
    dsimp only [Core, Core0, vecAll]
    rw [hCbc3.2, hCbc2.2, hCbc1.2, hCore0_bc.2, hCore0_bc2.2, hCore0_bc1.2]
    dsimp only [vecAll] at hZ0_c hZ1_c hZ2_c
    dsimp [A]
    omega
  -- Pad remaining (s - (A.R.card + Core.R.card)) vertices with disjoint real toroidal edges!
  let B0 := A.union Core
  have hB0_bc := BSet.bal_union hA_bal hCbc3.1 (BSet.disj_symm hCore_dA)
  have hB0_R : B0.R.card = A.R.card + Core.R.card := hB0_bc.2
  have hB0_bal : B0.bal := hB0_bc.1
  have hB0_le_s : B0.R.card ≤ s := by omega
  set pad_n := s - B0.R.card
  rcases exists_disjoint_edges pad_n B0.R B0.C B0.M B0.P (by omega)
    (by have := hB0_bal.1; have := hB0_bal.2.1; have := hB0_bal.2.2; omega) with
    ⟨Mpad, hMpad_c, hMpad_m, hMpad_av⟩
  let Pad : BSet n := ⟨Mpad.image Prod.fst, Mpad.image Prod.snd, Mpad.image dm, Mpad.image dp⟩
  have hPad_R : Pad.R.card = pad_n := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ by_contra fun hne ↦ (hMpad_m p hp q hq hne).1 h), hMpad_c]
  have hPad_C : Pad.C.card = pad_n := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ by_contra fun hne ↦ (hMpad_m p hp q hq hne).2.1 h), hMpad_c]
  have hPad_M : Pad.M.card = pad_n := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ by_contra fun hne ↦ (hMpad_m p hp q hq hne).2.2.1 h), hMpad_c]
  have hPad_P : Pad.P.card = pad_n := by
    rw [Finset.card_image_of_injOn (fun p hp q hq h ↦ by_contra fun hne ↦ (hMpad_m p hp q hq hne).2.2.2 h), hMpad_c]
  have hPad_bal : Pad.bal := ⟨by omega, by omega, by omega⟩
  have hPad_dB0 : Pad.disj B0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;> intro x hx <;> rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    · exact (hMpad_av p hp).1
    · exact (hMpad_av p hp).2.1
    · exact (hMpad_av p hp).2.2.1
    · exact (hMpad_av p hp).2.2.2
  have hPad_match : Pad.hasMatch := ⟨Mpad, hMpad_m, rfl, rfl, rfl, rfl⟩
  let B := B0.union Pad
  have hB_bc := BSet.bal_union hB0_bc.1 hPad_bal (BSet.disj_symm hPad_dB0)
  have hB_bal : B.bal := hB_bc.1
  have hBR_c : B.R.card = s := by
    have h1 : B.R.card = B0.R.card + Pad.R.card := hB_bc.2
    omega
  have hA_B : A.sub B := (BSet.sub_union_left A Core).trans (BSet.sub_union_left B0 Pad)
  refine ⟨B.R, B.C, B.M, B.P, hA_B.hR, hA_B.hC, hA_B.hM, hA_B.hP,
    hBR_c, hB_bal.1.symm.trans hBR_c, hB_bal.2.1.symm.trans hBR_c, hB_bal.2.2.symm.trans hBR_c, ?_⟩
  intro sel hsel_in hsel_disj hSumM hSumP hQuad
  rcases hMatchChain sel hsel_in hsel_disj with
    ⟨x0, x1, x2, hx0, hx1, hx2, hx0e, hx1e, hx2e, hMchain⟩
  have hx0_zero : (x0 : ZMod n) = 0 := by
    rw [hx0e]; simp only [qPhi1, Finset.sum_sub_distrib]; linear_combination hSumM
  have hx1_zero : (x1 : ZMod n) = 0 := by
    rw [hx1e]; simp only [qPhi2, Finset.sum_sub_distrib, Finset.sum_add_distrib]; linear_combination hSumP
  have hx2_zero : (x2 : ZMod n) = 0 := by
    rw [hx2e]; simp only [qPhi3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; linear_combination hQuad
  have h0_or_n : ∀ x : ℕ, x < 2 ^ b → (x : ZMod n) = 0 → x = 0 ∨ x = n := by
    intro x hlt hz
    have hdvd : n ∣ x := (ZMod.natCast_eq_zero_iff x n).mp hz
    rcases hdvd with ⟨q, rfl⟩
    have hq2 : q < 2 := by
      by_contra hge
      have h2n : 2 * n ≤ n * q := by rw [mul_comm]; exact Nat.mul_le_mul_left n (by omega)
      omega
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> [left; right] <;> ring
  have hroot_match : ∀ {coord : Fin 3} {U : ℕ → BSet n} {W : BSet n}
      (hU : IsBitVec coord b U) (hWoff : W.hasMatch) (hWon : (W.union (vecAct U b n)).hasMatch)
      (x : ℕ), x < 2 ^ b → (x : ZMod n) = 0 → (W.union (vecAct U b x)).hasMatch := by
    intro coord U W hU hWoff hWon x hlt hz
    rcases h0_or_n x hlt hz with rfl | rfl
    · have : vecAct U b 0 = BSet.emp := by
        simp [vecAct, bitAt, vecUnion_empty]
      rwa [this, BSet.union_emp]
    · exact hWon
  have hMW0 := hroot_match hZ0 hW0off hW0on x0 hx0 hx0_zero
  have hMW1 := hroot_match hZ1 hW1off hW1on x1 hx1 hx1_zero
  have hMW2 := hroot_match hZ2 hW2off hW2on x2 hx2 hx2_zero
  set selB : BSet n :=
    ⟨univ.image (fun i ↦ (sel i).1), univ.image (fun i ↦ (sel i).2.1),
     univ.image (fun i ↦ (sel i).2.2.1), univ.image (fun i ↦ (sel i).2.2.2)⟩
  have hselB_A : selB.sub A := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    · exact (hopts_in i _ (hsel_in i)).1
    · exact (hopts_in i _ (hsel_in i)).2.1
    · exact (hopts_in i _ (hsel_in i)).2.2.1
    · exact (hopts_in i _ (hsel_in i)).2.2.2
  set S0 := (Gc.union selB).union ((vecInact Z0 b x0).union ((vecInact Z1 b x1).union (vecInact Z2 b x2)))
  set S1 := W0.union (vecAct Z0 b x0)
  set S2 := W1.union (vecAct Z1 b x1)
  set S3 := W2.union (vecAct Z2 b x2)
  have hZ0_F1 : (vecAll Z0 b).sub F1 :=
    (((BSet.sub_union_right A _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
  have hZ1_F1 : (vecAll Z1 b).sub F1 :=
    ((BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)).trans (BSet.sub_union_left _ _)
  have hZ2_F1 : (vecAll Z2 b).sub F1 :=
    (BSet.sub_union_right _ _).trans (BSet.sub_union_left _ _)
  have hS0_F1 : S0.sub F1 := BSet.union_sub (BSet.union_sub (BSet.sub_union_right _ Gc) (hselB_A.trans hA_F1))
    (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hZ0_F1)
      (BSet.union_sub ((vecUnion_sub (Finset.filter_subset _ _)).trans hZ1_F1)
        ((vecUnion_sub (Finset.filter_subset _ _)).trans hZ2_F1)))
  have hZ0a_dS0 : (vecAct Z0 b x0).disj S0 := by
    have hs := vecUnion_sub (τ := Z0) (Finset.filter_subset (fun j ↦ bitAt x0 j) (Finset.range b))
    exact BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
      ⟨BSet.disj_of_sub hs (BSet.disj_symm hGcZ0), BSet.disj_symm (BSet.disj_of_sub hselB_A (BSet.disj_symm (BSet.disj_of_sub hs hZ0A)))⟩,
      BSet.disj_union_right.mpr ⟨(vecAct_inact_partition hZ0 x0).1,
        BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hZ01))),
          BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hZ02)))⟩⟩⟩
  have hd01 : S0.disj S1 := BSet.disj_symm (BSet.disj_union_left.mpr
    ⟨BSet.disj_symm (BSet.disj_of_sub hS0_F1 (BSet.disj_symm hW0F1)), hZ0a_dS0⟩)
  have hS01_F2 : (S0.union S1).sub F2 := BSet.union_sub (hS0_F1.trans (BSet.sub_union_left F1 W0))
    (BSet.union_sub (BSet.sub_union_right F1 W0)
      (((vecUnion_sub (Finset.filter_subset _ _)).trans hZ0_F1).trans (BSet.sub_union_left F1 W0)))
  have hZ1a_dS01 : (vecAct Z1 b x1).disj (S0.union S1) := by
    have hs := vecUnion_sub (τ := Z1) (Finset.filter_subset (fun j ↦ bitAt x1 j) (Finset.range b))
    refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
      ⟨BSet.disj_of_sub hs (BSet.disj_symm hGcZ1), BSet.disj_symm (BSet.disj_of_sub hselB_A (BSet.disj_symm (BSet.disj_of_sub hs hZ1A)))⟩,
      BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ01)),
        BSet.disj_union_right.mpr ⟨(vecAct_inact_partition hZ1 x1).1,
          BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) (BSet.disj_symm hZ12)))⟩⟩⟩,
      BSet.disj_union_right.mpr ⟨BSet.disj_of_sub (hs.trans hZ1_F1) (BSet.disj_symm hW0F1),
        BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ01))⟩⟩
  have hd01_2 : (S0.union S1).disj S2 := BSet.disj_symm (BSet.disj_union_left.mpr
    ⟨BSet.disj_symm (BSet.disj_of_sub hS01_F2 (BSet.disj_symm hW1F2)), hZ1a_dS01⟩)
  have hS012_F3 : ((S0.union S1).union S2).sub F3 := BSet.union_sub (hS01_F2.trans (BSet.sub_union_left F2 W1))
    (BSet.union_sub (BSet.sub_union_right F2 W1)
      (((vecUnion_sub (Finset.filter_subset _ _)).trans hZ1_F1).trans ((BSet.sub_union_left F1 W0).trans (BSet.sub_union_left F2 W1))))
  have hZ2a_dS012 : (vecAct Z2 b x2).disj ((S0.union S1).union S2) := by
    have hs := vecUnion_sub (τ := Z2) (Finset.filter_subset (fun j ↦ bitAt x2 j) (Finset.range b))
    refine BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr ⟨BSet.disj_union_right.mpr
      ⟨BSet.disj_of_sub hs (BSet.disj_symm hGcZ2), BSet.disj_symm (BSet.disj_of_sub hselB_A (BSet.disj_symm (BSet.disj_of_sub hs hZ2A)))⟩,
      BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ02)),
        BSet.disj_union_right.mpr ⟨BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ12)),
          (vecAct_inact_partition hZ2 x2).1⟩⟩⟩,
      BSet.disj_union_right.mpr ⟨BSet.disj_of_sub (hs.trans hZ2_F1) (BSet.disj_symm hW0F1),
        BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ02))⟩⟩,
      BSet.disj_union_right.mpr ⟨BSet.disj_of_sub ((hs.trans hZ2_F1).trans (BSet.sub_union_left F1 W0)) (BSet.disj_symm hW1F2),
        BSet.disj_of_sub hs (BSet.disj_symm (BSet.disj_of_sub (vecUnion_sub (Finset.filter_subset _ _)) hZ12))⟩⟩
  have hd012_3 : ((S0.union S1).union S2).disj S3 := BSet.disj_symm (BSet.disj_union_left.mpr
    ⟨BSet.disj_symm (BSet.disj_of_sub hS012_F3 (BSet.disj_symm hW2F3)), hZ2a_dS012⟩)
  have hMcore := BSet.hasMatch_union hd012_3 (BSet.hasMatch_union hd01_2 (BSet.hasMatch_union hd01 hMchain hMW0) hMW1) hMW2
  have hEqCore : (((S0.union S1).union S2).union S3) = Core.union selB := by
    have hp0 := (vecAct_inact_partition hZ0 x0).2
    have hp1 := (vecAct_inact_partition hZ1 x1).2
    have hp2 := (vecAct_inact_partition hZ2 x2).2
    have hfin : ∀ {α : Type} [DecidableEq α]
        (Gc selB W0 W1 W2 Z0a Z0i Z0 Z1a Z1i Z1 Z2a Z2i Z2 : Finset α),
        Z0a ∪ Z0i = Z0 → Z1a ∪ Z1i = Z1 → Z2a ∪ Z2i = Z2 →
        (((((Gc ∪ selB) ∪ (Z0i ∪ (Z1i ∪ Z2i))) ∪ (W0 ∪ Z0a)) ∪ (W1 ∪ Z1a)) ∪ (W2 ∪ Z2a)) =
        ((((((Z0 ∪ Z1) ∪ Z2) ∪ Gc) ∪ W0) ∪ W1) ∪ W2) ∪ selB := by
      intro α _ Gc selB W0 W1 W2 Z0a Z0i Z0 Z1a Z1i Z1 Z2a Z2i Z2 h0 h1 h2
      rw [← h0, ← h1, ← h2]; ac_rfl
    refine bset_eq_of_parts ?_ ?_ ?_ ?_
    · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.R hp0) (congrArg BSet.R hp1) (congrArg BSet.R hp2)
    · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.C hp0) (congrArg BSet.C hp1) (congrArg BSet.C hp2)
    · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.M hp0) (congrArg BSet.M hp1) (congrArg BSet.M hp2)
    · exact hfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ (congrArg BSet.P hp0) (congrArg BSet.P hp1) (congrArg BSet.P hp2)
  rw [hEqCore] at hMcore
  have hCoreSel_dPad : (Core.union selB).disj Pad :=
    BSet.disj_of_sub (BSet.union_sub (BSet.sub_union_right A Core) (hselB_A.trans (BSet.sub_union_left A Core)))
      (BSet.disj_symm hPad_dB0)
  have hMfinal := BSet.hasMatch_union hCoreSel_dPad hMcore hPad_match
  have hB_sdiff : ∀ {α : Type} [DecidableEq α] (X Y Z : Finset α),
      Disjoint Y X → Disjoint Z (X ∪ Y) → ((X ∪ Y) ∪ Z) \ X = Y ∪ Z := by
    intro α _ X Y Z hYX hZ
    ext w; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(hX | hY) | hZ', hnotX⟩
      · exact absurd hX hnotX
      · left; exact hY
      · right; exact hZ'
    · rintro (hY | hZ')
      · exact ⟨Or.inl (Or.inr hY), fun hX ↦ Finset.disjoint_left.mp hYX hY hX⟩
      · exact ⟨Or.inr hZ', fun hX ↦ Finset.disjoint_left.mp hZ hZ' (Finset.mem_union_left _ hX)⟩
  rcases hMfinal with ⟨M, hMm, hMR, hMC, hMM, hMP⟩
  refine ⟨M, hMm, ?_, ?_, ?_, ?_⟩
  · rw [hMR]; dsimp only [B, B0, A, BSet.union]; rw [hB_sdiff AR Core.R Pad.R hCore_dA.1 hPad_dB0.1]
    dsimp only [selB]; ac_rfl
  · rw [hMC]; dsimp only [B, B0, A, BSet.union]; rw [hB_sdiff AC Core.C Pad.C hCore_dA.2.1 hPad_dB0.2.1]
    dsimp only [selB]; ac_rfl
  · change M.image dm = _; rw [hMM]; dsimp only [B, B0, A, BSet.union]; rw [hB_sdiff AM Core.M Pad.M hCore_dA.2.2.1 hPad_dB0.2.2.1]
    dsimp only [selB]; ac_rfl
  · change M.image dp = _; rw [hMP]; dsimp only [B, B0, A, BSet.union]; rw [hB_sdiff AP Core.P Pad.P hCore_dA.2.2.2 hPad_dB0.2.2.2]
    dsimp only [selB]; ac_rfl

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

section

-- Credit: @bigdegenenergy

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1

open Finset
open scoped BigOperators

private lemma odd_two_mul_inv (n : ℕ) (hodd : Odd n) :
    ∃ inv2 : ZMod n, (2 : ZMod n) * inv2 = 1 := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨((t + 1 : ℕ) : ZMod (2 * t + 1)), ?_⟩
  have h : (2 : ℕ) * (t + 1) = (2 * t + 1) + 1 := by omega
  have hcast : ((2 * (t + 1) : ℕ) : ZMod (2 * t + 1)) = ((2 * t + 1 + 1 : ℕ) : ZMod (2 * t + 1)) :=
    congrArg Nat.cast h
  have hzero : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  push_cast at hcast hzero ⊢
  rw [hzero, zero_add] at hcast
  exact hcast

private lemma zmod_to_fin (n : ℕ) [NeZero n] (z : ZMod n) :
    ∃ x : Fin n, (x.val : ZMod n) = z := by
  refine ⟨⟨z.val, ZMod.val_lt z⟩, ?_⟩
  simp

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)

private def bR {n : ℕ} (φ : Fin n × Fin n → ℤ) (r : Fin n) : ℤ := ∑ c : Fin n, φ (r, c)
private def bC {n : ℕ} (φ : Fin n × Fin n → ℤ) (c : Fin n) : ℤ := ∑ r : Fin n, φ (r, c)
private def bM {n : ℕ} (φ : Fin n × Fin n → ℤ) (m : ZMod n) : ℤ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dm p = m), φ p
private def bP {n : ℕ} (φ : Fin n × Fin n → ℤ) (u : ZMod n) : ℤ :=
  ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ dp p = u), φ p
private def norm1 {n : ℕ} (φ : Fin n × Fin n → ℤ) : ℕ :=
  ∑ p : Fin n × Fin n, (φ p).natAbs

private def delta {n : ℕ} (a x : ZMod n) : ℤ := if x = a then 1 else 0
private def box {n : ℕ} (a b x : ZMod n) : ℤ :=
  delta (a + b) x - delta a x - delta b x + delta 0 x

private lemma box_comm {n : ℕ} (a b x : ZMod n) : box a b x = box b a x := by
  simp only [box, add_comm a b]; ring

private lemma box_zero_left {n : ℕ} (b x : ZMod n) : box 0 b x = 0 := by
  simp only [box, zero_add]; ring

private lemma box_zero_right {n : ℕ} (a x : ZMod n) : box a 0 x = 0 := by
  rw [box_comm, box_zero_left]

private lemma bR_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (r : Fin n) :
    bR (φ + ψ) r = bR φ r + bR ψ r := by
  simp [bR, Finset.sum_add_distrib]

private lemma bC_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (c : Fin n) :
    bC (φ + ψ) c = bC φ c + bC ψ c := by
  simp [bC, Finset.sum_add_distrib]

private lemma bM_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (m : ZMod n) :
    bM (φ + ψ) m = bM φ m + bM ψ m := by
  simp [bM, Finset.sum_add_distrib]

private lemma bP_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) (u : ZMod n) :
    bP (φ + ψ) u = bP φ u + bP ψ u := by
  simp [bP, Finset.sum_add_distrib]

private lemma bR_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (r : Fin n) : bR (-φ) r = -bR φ r := by
  simp [bR, Finset.sum_neg_distrib]
private lemma bC_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (c : Fin n) : bC (-φ) c = -bC φ c := by
  simp [bC, Finset.sum_neg_distrib]
private lemma bM_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (m : ZMod n) : bM (-φ) m = -bM φ m := by
  simp [bM, Finset.sum_neg_distrib]
private lemma bP_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) (u : ZMod n) : bP (-φ) u = -bP φ u := by
  simp [bP, Finset.sum_neg_distrib]

private lemma norm1_add {n : ℕ} (φ ψ : Fin n × Fin n → ℤ) :
    norm1 (φ + ψ) ≤ norm1 φ + norm1 ψ := by
  simp only [norm1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ Int.natAbs_add_le (φ p) (ψ p)

private lemma norm1_neg {n : ℕ} (φ : Fin n × Fin n → ℤ) : norm1 (-φ) = norm1 φ := by
  simp [norm1]

private lemma norm1_zero {n : ℕ} : norm1 (0 : Fin n × Fin n → ℤ) = 0 := by
  simp [norm1]

private def edge1 {n : ℕ} (p0 : Fin n × Fin n) : Fin n × Fin n → ℤ :=
  fun p ↦ if p = p0 then 1 else 0

private lemma edge1_props {n : ℕ} (p0 : Fin n × Fin n) :
    (∀ r, bR (edge1 p0) r = if r = p0.1 then 1 else 0) ∧
    (∀ c, bC (edge1 p0) c = if c = p0.2 then 1 else 0) ∧
    (∀ m, bM (edge1 p0) m = delta (dm p0) m) ∧
    (∀ u, bP (edge1 p0) u = delta (dp p0) u) ∧
    norm1 (edge1 p0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [bR, edge1]
    by_cases hr : r = p0.1
    · subst hr
      rw [if_pos rfl]
      have : ∀ c : Fin n, (if (p0.1, c) = p0 then (1 : ℤ) else 0) = if c = p0.2 then 1 else 0 := by
        intro c; by_cases hc : c = p0.2
        · subst hc; simp
        · rw [if_neg (fun h ↦ hc (congrArg Prod.snd h)), if_neg hc]
      simp [this]
    · rw [if_neg hr]
      have : ∀ c : Fin n, (if (r, c) = p0 then (1 : ℤ) else 0) = 0 := by
        intro c; rw [if_neg]; intro h; exact hr (congrArg Prod.fst h)
      simp [this]
  · intro c
    simp only [bC, edge1]
    by_cases hc : c = p0.2
    · subst hc
      rw [if_pos rfl]
      have : ∀ r : Fin n, (if (r, p0.2) = p0 then (1 : ℤ) else 0) = if r = p0.1 then 1 else 0 := by
        intro r; by_cases hr : r = p0.1
        · subst hr; simp
        · rw [if_neg (fun h ↦ hr (congrArg Prod.fst h)), if_neg hr]
      simp [this]
    · rw [if_neg hc]
      have : ∀ r : Fin n, (if (r, c) = p0 then (1 : ℤ) else 0) = 0 := by
        intro r; rw [if_neg]; intro h; exact hc (congrArg Prod.snd h)
      simp [this]
  · intro m
    simp only [bM, edge1, delta, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hm : m = dm p0
    · simp [hm]
    · simp [hm, Ne.symm hm]
  · intro u
    simp only [bP, edge1, delta, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu : u = dp p0
    · simp [hu]
    · simp [hu, Ne.symm hu]
  · simp only [norm1, edge1]
    have : ∀ p : Fin n × Fin n, (if p = p0 then (1 : ℤ) else 0).natAbs = if p = p0 then 1 else 0 := by
      intro p; split_ifs <;> rfl
    simp [this]

private lemma exists_rect {n : ℕ} [NeZero n] (hodd : Odd n) (m0 p0 dx dy : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧
      (∀ m, bM φ m = delta m0 m - delta (m0 + dx) m - delta (m0 - dy) m + delta (m0 + dx - dy) m) ∧
      (∀ u, bP φ u = delta p0 u - delta (p0 + dx) u - delta (p0 + dy) u + delta (p0 + dx + dy) u) ∧
      norm1 φ ≤ 4 := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  rcases zmod_to_fin n ((p0 - m0) * i2) with ⟨r0, hr0⟩
  rcases zmod_to_fin n ((p0 + m0) * i2) with ⟨c0, hc0⟩
  rcases zmod_to_fin n ((p0 - m0) * i2 + dy) with ⟨r1, hr1⟩
  rcases zmod_to_fin n ((p0 + m0) * i2 + dx) with ⟨c1, hc1⟩
  let φ : Fin n × Fin n → ℤ :=
    edge1 (r0, c0) + (-edge1 (r0, c1)) + (-edge1 (r1, c0)) + edge1 (r1, c1)
  have h1 := edge1_props (r0, c0)
  have h2 := edge1_props (r0, c1)
  have h3 := edge1_props (r1, c0)
  have h4 := edge1_props (r1, c1)
  have hdm00 : dm (r0, c0) = m0 := by
    simp only [dm, hr0, hc0]; linear_combination m0 * hi2
  have hdm01 : dm (r0, c1) = m0 + dx := by
    simp only [dm, hr0, hc1]; linear_combination m0 * hi2
  have hdm10 : dm (r1, c0) = m0 - dy := by
    simp only [dm, hr1, hc0]; linear_combination m0 * hi2
  have hdm11 : dm (r1, c1) = m0 + dx - dy := by
    simp only [dm, hr1, hc1]; linear_combination m0 * hi2
  have hdp00 : dp (r0, c0) = p0 := by
    simp only [dp, hr0, hc0]; linear_combination p0 * hi2
  have hdp01 : dp (r0, c1) = p0 + dx := by
    simp only [dp, hr0, hc1]; linear_combination p0 * hi2
  have hdp10 : dp (r1, c0) = p0 + dy := by
    simp only [dp, hr1, hc0]; linear_combination p0 * hi2
  have hdp11 : dp (r1, c1) = p0 + dx + dy := by
    simp only [dp, hr1, hc1]; linear_combination p0 * hi2
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    simp only [φ, bR_add, bR_neg, h1.1, h2.1, h3.1, h4.1]; ring
  · intro c
    simp only [φ, bC_add, bC_neg, h1.2.1, h2.2.1, h3.2.1, h4.2.1]; ring
  · intro m
    simp only [φ, bM_add, bM_neg, h1.2.2.1, h2.2.2.1, h3.2.2.1, h4.2.2.1,
      hdm00, hdm01, hdm10, hdm11]; ring
  · intro u
    simp only [φ, bP_add, bP_neg, h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1, h4.2.2.2.1,
      hdp00, hdp01, hdp10, hdp11]; ring
  · calc norm1 φ
        ≤ norm1 (edge1 (r0, c0) + (-edge1 (r0, c1)) + (-edge1 (r1, c0))) + norm1 (edge1 (r1, c1)) :=
          norm1_add _ _
      _ ≤ norm1 (edge1 (r0, c0) + (-edge1 (r0, c1))) + norm1 (-edge1 (r1, c0)) + norm1 (edge1 (r1, c1)) :=
          Nat.add_le_add_right (norm1_add _ _) _
      _ ≤ norm1 (edge1 (r0, c0)) + norm1 (-edge1 (r0, c1)) + norm1 (-edge1 (r1, c0)) + norm1 (edge1 (r1, c1)) :=
          Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _
      _ = 4 := by simp [norm1_neg, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2, h4.2.2.2.2]

private lemma exists_mBox {n : ℕ} [NeZero n] (hodd : Odd n) (a b : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧
      (∀ m, bM φ m = box a b m) ∧ (∀ u, bP φ u = -box a b u) ∧ norm1 φ ≤ 4 := by
  rcases exists_rect hodd b 0 a b with ⟨ψ, hR, hC, hM, hP, hN⟩
  refine ⟨-ψ, fun r ↦ by simp [bR_neg, hR], fun c ↦ by simp [bC_neg, hC], ?_, ?_, by rwa [norm1_neg]⟩
  · intro m
    simp only [bM_neg, hM, box, sub_self, add_sub_cancel_right, add_comm b a]
    ring
  · intro u
    simp only [bP_neg, hP, box, zero_add]
    ring

private lemma exists_p3Diff {n : ℕ} [NeZero n] (hodd : Odd n) (a b c : ZMod n) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c', bC φ c' = 0) ∧ (∀ m, bM φ m = 0) ∧
      (∀ u, bP φ u = box (a + b) c u - box a c u - box b c u) ∧ norm1 φ ≤ 8 := by
  rcases exists_rect hodd 0 a b c with ⟨ψ1, hR1, hC1, hM1, hP1, hN1⟩
  rcases exists_rect hodd 0 0 b c with ⟨ψ2, hR2, hC2, hM2, hP2, hN2⟩
  refine ⟨ψ1 + (-ψ2),
    fun r ↦ by simp [bR_add, bR_neg, hR1, hR2],
    fun c' ↦ by simp [bC_add, bC_neg, hC1, hC2],
    fun m ↦ by simp [bM_add, bM_neg, hM1, hM2], ?_, ?_⟩
  · intro u
    simp only [bP_add, bP_neg, hP1, hP2, box, zero_add, add_assoc]
    ring
  · calc norm1 (ψ1 + (-ψ2)) ≤ norm1 ψ1 + norm1 (-ψ2) := norm1_add _ _
      _ = norm1 ψ1 + norm1 ψ2 := by rw [norm1_neg]
      _ ≤ 8 := by omega

private lemma exists_reduce_box_P {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∀ (k : ℕ) (b : ZMod n),
      ∃ φ : Fin n × Fin n → ℤ,
        (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
        (∀ u, bP φ u = box (k : ZMod n) b u - box 1 ((k : ZMod n) * b) u) ∧
        norm1 φ ≤ 32 * (Nat.log 2 k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM], ?_, by simp [norm1_zero]⟩
      intro u; simp [bP, box_zero_left, box_zero_right]
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM], ?_, by simp [norm1_zero]⟩
      intro u; simp [bP]
    set m := k / 2
    have hm_pos : 1 ≤ m := by omega
    have hm_lt : m < k := by omega
    have hlog_step : Nat.log 2 m + 1 ≤ Nat.log 2 k := by
      have h1 : 2 ^ (Nat.log 2 m + 1) = 2 * 2 ^ (Nat.log 2 m) := by rw [pow_succ']
      have h2 : 2 ^ (Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    rcases ih m hm_lt (2 * b) with ⟨φ_ih, hR_ih, hC_ih, hM_ih, hP_ih, hN_ih⟩
    rcases exists_p3Diff hodd (m : ZMod n) (m : ZMod n) b with ⟨ψ1, hR1, hC1, hM1, hP1, hN1⟩
    rcases exists_p3Diff hodd b b (m : ZMod n) with ⟨ψ2, hR2, hC2, hM2, hP2, hN2⟩
    by_cases heven : k % 2 = 0
    · have hk_eq : (k : ZMod n) = (m : ZMod n) + (m : ZMod n) := by
        have h : k = m + m := by omega
        have hc := congrArg (Nat.cast (R := ZMod n)) h
        push_cast at hc; exact hc
      let φ := ψ1 + (-ψ2) + φ_ih
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hR1, hR2, hR_ih],
        fun c ↦ by simp [φ, bC_add, bC_neg, hC1, hC2, hC_ih],
        fun x ↦ by simp [φ, bM_add, bM_neg, hM1, hM2, hM_ih], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hP1, hP2, hP_ih, hk_eq]
        have h1 : box (b + b) (m : ZMod n) u = box (m : ZMod n) (2 * b) u := by
          rw [box_comm, two_mul]
        have h2 : box b (m : ZMod n) u = box (m : ZMod n) b u := box_comm _ _ _
        have h3 : ((m : ZMod n) + (m : ZMod n)) * b = (m : ZMod n) * (2 * b) := by ring
        rw [h1, h2, h3]
        ring
      · have : norm1 φ ≤ norm1 ψ1 + norm1 ψ2 + norm1 φ_ih := by
          calc norm1 (ψ1 + (-ψ2) + φ_ih)
              ≤ norm1 (ψ1 + (-ψ2)) + norm1 φ_ih := norm1_add _ _
            _ ≤ norm1 ψ1 + norm1 (-ψ2) + norm1 φ_ih := Nat.add_le_add_right (norm1_add _ _) _
            _ = norm1 ψ1 + norm1 ψ2 + norm1 φ_ih := by rw [norm1_neg]
        omega
    · have hk_eq : (k : ZMod n) = ((m : ZMod n) + (m : ZMod n)) + 1 := by
        have h : k = (m + m) + 1 := by omega
        have hc := congrArg (Nat.cast (R := ZMod n)) h
        push_cast at hc; exact hc
      rcases exists_p3Diff hodd ((m : ZMod n) + (m : ZMod n)) 1 b with ⟨ψ3, hR3, hC3, hM3, hP3, hN3⟩
      rcases exists_p3Diff hodd ((m : ZMod n) * (2 * b)) b 1 with ⟨ψ4, hR4, hC4, hM4, hP4, hN4⟩
      let φ := ψ3 + ψ1 + (-ψ2) + φ_ih + (-ψ4)
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hR1, hR2, hR3, hR4, hR_ih],
        fun c ↦ by simp [φ, bC_add, bC_neg, hC1, hC2, hC3, hC4, hC_ih],
        fun x ↦ by simp [φ, bM_add, bM_neg, hM1, hM2, hM3, hM4, hM_ih], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hP1, hP2, hP3, hP4, hP_ih, hk_eq]
        have h1 : box (b + b) (m : ZMod n) u = box (m : ZMod n) (2 * b) u := by
          rw [box_comm, two_mul]
        have h2 : box b (m : ZMod n) u = box (m : ZMod n) b u := box_comm _ _ _
        have h3 : box ((m : ZMod n) * (2 * b) + b) 1 u = box 1 (((m : ZMod n) + (m : ZMod n) + 1) * b) u := by
          rw [box_comm]; congr 1; ring
        have h4 : box ((m : ZMod n) * (2 * b)) 1 u = box 1 ((m : ZMod n) * (2 * b)) u := box_comm _ _ _
        have h5 : box b 1 u = box 1 b u := box_comm _ _ _
        rw [h1, h2, h3, h4, h5]
        ring
      · have : norm1 φ ≤ norm1 ψ3 + norm1 ψ1 + norm1 ψ2 + norm1 φ_ih + norm1 ψ4 := by
          calc norm1 (ψ3 + ψ1 + (-ψ2) + φ_ih + (-ψ4))
              ≤ norm1 (ψ3 + ψ1 + (-ψ2) + φ_ih) + norm1 (-ψ4) := norm1_add _ _
            _ ≤ norm1 (ψ3 + ψ1 + (-ψ2)) + norm1 φ_ih + norm1 ψ4 := by
                rw [norm1_neg]; exact Nat.add_le_add_right (norm1_add _ _) _
            _ ≤ norm1 (ψ3 + ψ1) + norm1 (-ψ2) + norm1 φ_ih + norm1 ψ4 :=
                Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _
            _ ≤ norm1 ψ3 + norm1 ψ1 + norm1 ψ2 + norm1 φ_ih + norm1 ψ4 := by
                rw [norm1_neg]
                exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _) _
        omega

private lemma exists_combine_box_P {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∀ (l : List (ZMod n × ZMod n × Bool)),
      ∃ φ : Fin n × Fin n → ℤ,
        (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧ (∀ m, bM φ m = 0) ∧
        (∀ u, bP φ u = (l.map fun t ↦ if t.2.2 then box t.1 t.2.1 u else -box t.1 t.2.1 u).sum -
          box 1 (l.map fun t ↦ if t.2.2 then t.1 * t.2.1 else -(t.1 * t.2.1)).sum u) ∧
        norm1 φ ≤ (32 * (Nat.log 2 n + 1) + 8) * l.length := by
  intro l
  induction l with
  | nil =>
    refine ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM], ?_, by simp [norm1_zero]⟩
    intro u; simp [bP, box_zero_right]
  | cons hd tl ih =>
    rcases hd with ⟨a, b, s⟩
    rcases ih with ⟨φ_tl, hR_tl, hC_tl, hM_tl, hP_tl, hN_tl⟩
    set acc : ZMod n := (tl.map fun t ↦ if t.2.2 then t.1 * t.2.1 else -(t.1 * t.2.1)).sum
    rcases exists_reduce_box_P hodd a.val b with ⟨φ_a, hRa, hCa, hMa, hPa, hNa⟩
    have ha_cast : (a.val : ZMod n) = a := ZMod.natCast_zmod_val a
    have hlog_le : Nat.log 2 a.val ≤ Nat.log 2 n := Nat.log_mono_right (ZMod.val_lt a).le
    rw [ha_cast] at hPa
    cases s with
    | true =>
      rcases exists_p3Diff hodd (a * b) acc 1 with ⟨ψ, hRψ, hCψ, hMψ, hPψ, hNψ⟩
      let φ := φ_a + φ_tl + (-ψ)
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hRa, hR_tl, hRψ],
        fun c ↦ by simp [φ, bC_add, bC_neg, hCa, hC_tl, hCψ],
        fun m ↦ by simp [φ, bM_add, bM_neg, hMa, hM_tl, hMψ], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hPa, hP_tl, hPψ, List.map_cons, List.sum_cons, ite_true]
        have h1 : box (a * b + acc) 1 u = box 1 (a * b + acc) u := box_comm _ _ _
        have h2 : box (a * b) 1 u = box 1 (a * b) u := box_comm _ _ _
        have h3 : box acc 1 u = box 1 acc u := box_comm _ _ _
        rw [h1, h2, h3]
        ring
      · have hle : norm1 φ ≤ norm1 φ_a + norm1 φ_tl + norm1 ψ := by
          calc norm1 (φ_a + φ_tl + (-ψ))
              ≤ norm1 (φ_a + φ_tl) + norm1 (-ψ) := norm1_add _ _
            _ ≤ norm1 φ_a + norm1 φ_tl + norm1 ψ := by rw [norm1_neg]; exact Nat.add_le_add_right (norm1_add _ _) _
        simp only [List.length_cons]
        nlinarith
    | false =>
      rcases exists_p3Diff hodd (acc - a * b) (a * b) 1 with ⟨ψ, hRψ, hCψ, hMψ, hPψ, hNψ⟩
      let φ := (-φ_a) + φ_tl + ψ
      refine ⟨φ,
        fun r ↦ by simp [φ, bR_add, bR_neg, hRa, hR_tl, hRψ],
        fun c ↦ by simp [φ, bC_add, bC_neg, hCa, hC_tl, hCψ],
        fun m ↦ by simp [φ, bM_add, bM_neg, hMa, hM_tl, hMψ], ?_, ?_⟩
      · intro u
        simp only [φ, bP_add, bP_neg, hPa, hP_tl, hPψ, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false]
        have h1 : box (acc - a * b + a * b) 1 u = box 1 acc u := by
          rw [sub_add_cancel, box_comm]
        have h2 : box (acc - a * b) 1 u = box 1 (-(a * b) + acc) u := by
          rw [box_comm]; congr 1; ring
        have h3 : box (a * b) 1 u = box 1 (a * b) u := box_comm _ _ _
        rw [h1, h2, h3]
        ring
      · have hle : norm1 φ ≤ norm1 φ_a + norm1 φ_tl + norm1 ψ := by
          calc norm1 ((-φ_a) + φ_tl + ψ)
              ≤ norm1 ((-φ_a) + φ_tl) + norm1 ψ := norm1_add _ _
            _ ≤ norm1 (-φ_a) + norm1 φ_tl + norm1 ψ := Nat.add_le_add_right (norm1_add _ _) _
            _ = norm1 φ_a + norm1 φ_tl + norm1 ψ := by rw [norm1_neg]
        simp only [List.length_cons]
        nlinarith

private def telescope {n : ℕ} : List (ZMod n) → List (ZMod n × ZMod n)
  | [] => []
  | x :: xs => (xs.sum, x) :: telescope xs

private lemma telescope_length {n : ℕ} (l : List (ZMod n)) :
    (telescope l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [telescope, ih]

private lemma telescope_delta_sum {n : ℕ} (l : List (ZMod n)) (u : ZMod n) :
    (l.map fun x ↦ delta x u - delta 0 u).sum =
      (delta l.sum u - delta 0 u) - ((telescope l).map fun p ↦ box p.1 p.2 u).sum := by
  induction l with
  | nil => simp [telescope]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, telescope, ih, box, add_comm xs.sum x]
    ring

private lemma telescope_quad {n : ℕ} (l : List (ZMod n)) :
    2 * ((telescope l).map fun p ↦ p.1 * p.2).sum =
      l.sum ^ 2 - (l.map fun x ↦ x ^ 2).sum := by
  induction l with
  | nil => simp [telescope]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, telescope]
    linear_combination ih

private lemma exists_mBox_list {n : ℕ} [NeZero n] (hodd : Odd n) (l : List (ZMod n × ZMod n)) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r, bR φ r = 0) ∧ (∀ c, bC φ c = 0) ∧
      (∀ m, bM φ m = (l.map fun p ↦ box p.1 p.2 m).sum) ∧
      (∀ u, bP φ u = -((l.map fun p ↦ box p.1 p.2 u).sum)) ∧
      norm1 φ ≤ 4 * l.length := by
  induction l with
  | nil =>
    exact ⟨0, fun _ ↦ by simp [bR], fun _ ↦ by simp [bC], fun _ ↦ by simp [bM],
      fun _ ↦ by simp [bP], by simp [norm1_zero]⟩
  | cons hd tl ih =>
    rcases ih with ⟨φ_tl, hR_tl, hC_tl, hM_tl, hP_tl, hN_tl⟩
    rcases exists_mBox hodd hd.1 hd.2 with ⟨φ_hd, hR_hd, hC_hd, hM_hd, hP_hd, hN_hd⟩
    refine ⟨φ_hd + φ_tl,
      fun r ↦ by simp [bR_add, hR_hd, hR_tl],
      fun c ↦ by simp [bC_add, hC_hd, hC_tl],
      fun m ↦ by simp [bM_add, hM_hd, hM_tl],
      fun u ↦ by simp [bP_add, hP_hd, hP_tl]; ring, ?_⟩
    have := norm1_add φ_hd φ_tl
    simp only [List.length_cons]
    omega

private lemma exists_zero_sum_signed_decomp {n : ℕ} [NeZero n] (hodd : Odd n)
    (SR SC : Finset (Fin n)) (SM SP : Finset (ZMod n))
    (hRC : SR.card = SC.card) (hRM : SR.card = SM.card) (hRP : SR.card = SP.card)
    (hSumM : (∑ m ∈ SM, m) = (∑ c ∈ SC, (c.val : ZMod n)) - (∑ r ∈ SR, (r.val : ZMod n)))
    (hSumP : (∑ u ∈ SP, u) = (∑ c ∈ SC, (c.val : ZMod n)) + (∑ r ∈ SR, (r.val : ZMod n)))
    (hQuad : (∑ m ∈ SM, m ^ 2) + (∑ u ∈ SP, u ^ 2) =
      2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2))) :
    ∃ φ : Fin n × Fin n → ℤ,
      (∀ r : Fin n, bR φ r = if r ∈ SR then 1 else 0) ∧
      (∀ c : Fin n, bC φ c = if c ∈ SC then 1 else 0) ∧
      (∀ m : ZMod n, bM φ m = if m ∈ SM then 1 else 0) ∧
      (∀ u : ZMod n, bP φ u = if u ∈ SP then 1 else 0) ∧
      norm1 φ ≤ 256 * SR.card * (Nat.log 2 n + 1) := by
  classical
  set t := SR.card
  let eR : Fin t ≃ {x // x ∈ SR} := (Fintype.equivFinOfCardEq (by simp [t])).symm
  let eC : Fin t ≃ {x // x ∈ SC} := (Fintype.equivFinOfCardEq (by simp [t, hRC])).symm
  let eM : Fin t ≃ {x // x ∈ SM} := (Fintype.equivFinOfCardEq (by simp [t, hRM])).symm
  let eP : Fin t ≃ {x // x ∈ SP} := (Fintype.equivFinOfCardEq (by simp [t, hRP])).symm
  let fR : Fin t → Fin n := fun i ↦ (eR i).1
  let fC : Fin t → Fin n := fun i ↦ (eC i).1
  let fM : Fin t → ZMod n := fun i ↦ (eM i).1
  let fP : Fin t → ZMod n := fun i ↦ (eP i).1
  have hsum_finset : ∀ {α β : Type} [DecidableEq α] [AddCommMonoid β]
      (S : Finset α) (e : Fin t ≃ {x // x ∈ S}) (g : α → β),
      ∑ x ∈ S, g x = ∑ i : Fin t, g (e i).1 := by
    intro α β _ _ S e g
    rw [← Finset.sum_coe_sort S g]
    exact (Equiv.sum_comp e (fun x : {x // x ∈ S} ↦ g x.1)).symm
  have hlist_sum : ∀ {β : Type} [AddCommMonoid β] (g : Fin t → β),
      ((List.finRange t).map g).sum = ∑ i : Fin t, g i := fun g ↦ by
    rw [← Fin.sum_univ_def]
  let lM : List (ZMod n) := (List.finRange t).map fM
  let lD : List (ZMod n) := (List.finRange t).map (fun i ↦ dm (fR i, fC i))
  let lP : List (ZMod n) := (List.finRange t).map fP
  let lE : List (ZMod n) := (List.finRange t).map (fun i ↦ dp (fR i, fC i))
  have hlM_sum : lM.sum = lD.sum := by
    dsimp only [lM, lD]
    rw [hlist_sum, hlist_sum]
    simp only [dm, Finset.sum_sub_distrib, fM, fR, fC]
    rw [← hsum_finset SM eM (fun m ↦ m), ← hsum_finset SC eC (fun c ↦ (c.val : ZMod n)),
      ← hsum_finset SR eR (fun r ↦ (r.val : ZMod n))]
    exact hSumM
  have hlP_sum : lP.sum = lE.sum := by
    dsimp only [lP, lE]
    rw [hlist_sum, hlist_sum]
    simp only [dp, Finset.sum_add_distrib, fP, fR, fC]
    rw [← hsum_finset SP eP (fun u ↦ u), ← hsum_finset SC eC (fun c ↦ (c.val : ZMod n)),
      ← hsum_finset SR eR (fun r ↦ (r.val : ZMod n))]
    exact hSumP
  -- Step 1: initial edges
  let φ0 : Fin n × Fin n → ℤ := fun p ↦ ∑ i : Fin t, edge1 (fR i, fC i) p
  have hφ0_R : ∀ r : Fin n, bR φ0 r = if r ∈ SR then 1 else 0 := by
    intro r
    have h1 : bR φ0 r = ∑ i : Fin t, bR (edge1 (fR i, fC i)) r := by
      simp only [bR, φ0]; rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∑ i : Fin t, bR (edge1 (fR i, fC i)) r = ∑ x ∈ SR, (if r = x then (1 : ℤ) else 0) := by
      rw [hsum_finset SR eR (fun x ↦ if r = x then (1 : ℤ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).1 r
    rw [h2, Finset.sum_ite_eq]
  have hφ0_C : ∀ c : Fin n, bC φ0 c = if c ∈ SC then 1 else 0 := by
    intro c
    have h1 : bC φ0 c = ∑ i : Fin t, bC (edge1 (fR i, fC i)) c := by
      simp only [bC, φ0]; rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∑ i : Fin t, bC (edge1 (fR i, fC i)) c = ∑ x ∈ SC, (if c = x then (1 : ℤ) else 0) := by
      rw [hsum_finset SC eC (fun x ↦ if c = x then (1 : ℤ) else 0)]
      exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).2.1 c
    rw [h2, Finset.sum_ite_eq]
  have hφ0_M : ∀ m : ZMod n, bM φ0 m = ∑ i : Fin t, delta (dm (fR i, fC i)) m := by
    intro m
    simp only [bM, φ0]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).2.2.1 m
  have hφ0_P : ∀ u : ZMod n, bP φ0 u = ∑ i : Fin t, delta (dp (fR i, fC i)) u := by
    intro u
    simp only [bP, φ0]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (edge1_props (fR i, fC i)).2.2.2.1 u
  have hφ0_N : norm1 φ0 ≤ t := by
    simp only [norm1, φ0]
    calc ∑ p : Fin n × Fin n, (∑ i : Fin t, edge1 (fR i, fC i) p).natAbs
        ≤ ∑ p : Fin n × Fin n, ∑ i : Fin t, (edge1 (fR i, fC i) p).natAbs :=
          Finset.sum_le_sum fun p _ ↦ Int.natAbs_sum_le _ _
      _ = ∑ i : Fin t, norm1 (edge1 (fR i, fC i)) := by rw [Finset.sum_comm]; rfl
      _ = t := by simp [fun i ↦ (edge1_props (fR i, fC i)).2.2.2.2]
  -- Step 2: fix M using mBox on telescope lD and telescope lM
  rcases exists_mBox_list hodd (telescope lD) with ⟨φD, hRD, hCD, hMD, hPD, hND⟩
  rcases exists_mBox_list hodd (telescope lM) with ⟨φM, hRM', hCM, hMM, hPM, hNM⟩
  -- Step 3: fix P using exists_combine_box_P
  let P_list : List (ZMod n × ZMod n × Bool) :=
    ((telescope lD).map fun p ↦ (p.1, p.2, true)) ++
    ((telescope lM).map fun p ↦ (p.1, p.2, false)) ++
    ((telescope lE).map fun p ↦ (p.1, p.2, true)) ++
    ((telescope lP).map fun p ↦ (p.1, p.2, false))
  rcases exists_combine_box_P hodd P_list with ⟨φP, hRP', hCP, hMP, hPP, hNP⟩
  have hPlist_len : P_list.length = 4 * t := by
    simp [P_list, telescope_length, lD, lM, lE, lP]; omega
  have hPlist_acc : (P_list.map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum = 0 := by
    rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
    have h2 : 2 * (P_list.map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum = 0 := by
      have hmap : ∀ (xs : List (ZMod n × ZMod n)),
          ((xs.map fun p ↦ (p.1, p.2, true)).map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum =
            (xs.map fun p ↦ p.1 * p.2).sum := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ite_true, ih]
      have hmapF : ∀ (xs : List (ZMod n × ZMod n)),
          ((xs.map fun p ↦ (p.1, p.2, false)).map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum =
            -((xs.map fun p ↦ p.1 * p.2).sum) := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false, ih]; ring
      simp only [P_list, List.map_append, List.sum_append, hmap, hmapF]
      have hqD := telescope_quad lD
      have hqM := telescope_quad lM
      have hqE := telescope_quad lE
      have hqP := telescope_quad lP
      have hsq_M : (lM.map fun x ↦ x ^ 2).sum = ∑ m ∈ SM, m ^ 2 := by
        dsimp only [lM]
        rw [List.map_map, hlist_sum]
        exact (hsum_finset SM eM (fun x ↦ x ^ 2)).symm
      have hsq_P : (lP.map fun x ↦ x ^ 2).sum = ∑ u ∈ SP, u ^ 2 := by
        dsimp only [lP]
        rw [List.map_map, hlist_sum]
        exact (hsum_finset SP eP (fun x ↦ x ^ 2)).symm
      have hsq_DE : (lD.map fun x ↦ x ^ 2).sum + (lE.map fun x ↦ x ^ 2).sum =
          2 * ((∑ r ∈ SR, (r.val : ZMod n) ^ 2) + (∑ c ∈ SC, (c.val : ZMod n) ^ 2)) := by
        dsimp only [lD, lE]
        rw [List.map_map, List.map_map, hlist_sum, hlist_sum, ← Finset.sum_add_distrib]
        rw [hsum_finset SR eR (fun r ↦ (r.val : ZMod n) ^ 2),
          hsum_finset SC eC (fun c ↦ (c.val : ZMod n) ^ 2),
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Function.comp_def, dm, dp, fR, fC]; ring
      have hsq1 : lM.sum ^ 2 = lD.sum ^ 2 := congrArg (· ^ 2) hlM_sum
      have hsq2 : lP.sum ^ 2 = lE.sum ^ 2 := congrArg (· ^ 2) hlP_sum
      rw [mul_add, mul_add, mul_add, mul_neg, mul_neg, hqD, hqM, hqE, hqP,
        ← hsq1, ← hsq2, hsq_M, hsq_P]
      linear_combination hQuad - hsq_DE
    have hmul := congrArg (fun z ↦ i2 * z) h2
    simp only [mul_zero] at hmul
    linear_combination hmul - (P_list.map fun q ↦ if q.2.2 then q.1 * q.2.1 else -(q.1 * q.2.1)).sum * hi2
  let φ := φ0 + φD + (-φM) + φP
  have hdelta_diff : ∀ (l1 l2 : List (ZMod n)) (x : ZMod n),
      l1.length = l2.length → l1.sum = l2.sum →
      (l1.map fun a ↦ delta a x).sum - (l2.map fun a ↦ delta a x).sum =
        ((telescope l2).map fun p ↦ box p.1 p.2 x).sum - ((telescope l1).map fun p ↦ box p.1 p.2 x).sum := by
    intro l1 l2 x hlen hsum
    have hsub : ∀ l : List (ZMod n),
        (l.map fun a ↦ delta a x - delta 0 x).sum = (l.map fun a ↦ delta a x).sum - (l.length : ℤ) * delta 0 x := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
    have h1 := telescope_delta_sum l1 x
    have h2 := telescope_delta_sum l2 x
    rw [hsub l1] at h1
    rw [hsub l2] at h2
    rw [hlen, hsum] at h1
    linarith
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; simp [φ, bR_add, bR_neg, hφ0_R, hRD, hRM', hRP']
  · intro c; simp [φ, bC_add, bC_neg, hφ0_C, hCD, hCM, hCP]
  · intro m
    simp only [φ, bM_add, bM_neg, hφ0_M, hMD, hMM, hMP, add_zero]
    have hSM_eq : (if m ∈ SM then (1 : ℤ) else 0) = (lM.map fun a ↦ delta a m).sum := by
      simp only [lM, List.map_map, hlist_sum, Function.comp_def, delta]
      rw [← hsum_finset SM eM (fun a ↦ if m = a then (1 : ℤ) else 0), Finset.sum_ite_eq]
    have hD_eq : (∑ i : Fin t, delta (dm (fR i, fC i)) m) = (lD.map fun a ↦ delta a m).sum := by
      simp only [lD, List.map_map, hlist_sum, Function.comp_def]
    have hdiff := hdelta_diff lM lD m (by simp [lM, lD]) hlM_sum
    linarith
  · intro u
    simp only [φ, bP_add, bP_neg, hφ0_P, hPD, hPM, hPP, hPlist_acc, box_zero_right, sub_zero]
    have hmapT : ∀ (xs : List (ZMod n × ZMod n)),
        ((xs.map fun p ↦ (p.1, p.2, true)).map fun q ↦ if q.2.2 then box q.1 q.2.1 u else -box q.1 q.2.1 u).sum =
          (xs.map fun p ↦ box p.1 p.2 u).sum := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ite_true, ih]
    have hmapF : ∀ (xs : List (ZMod n × ZMod n)),
        ((xs.map fun p ↦ (p.1, p.2, false)).map fun q ↦ if q.2.2 then box q.1 q.2.1 u else -box q.1 q.2.1 u).sum =
          -((xs.map fun p ↦ box p.1 p.2 u).sum) := by
      intro xs; induction xs with
      | nil => simp
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false, ih]; ring
    simp only [P_list, List.map_append, List.sum_append, hmapT, hmapF]
    have hSP_eq : (if u ∈ SP then (1 : ℤ) else 0) = (lP.map fun a ↦ delta a u).sum := by
      simp only [lP, List.map_map, hlist_sum, Function.comp_def, delta]
      rw [← hsum_finset SP eP (fun a ↦ if u = a then (1 : ℤ) else 0), Finset.sum_ite_eq]
    have hE_eq : (∑ i : Fin t, delta (dp (fR i, fC i)) u) = (lE.map fun a ↦ delta a u).sum := by
      simp only [lE, List.map_map, hlist_sum, Function.comp_def]
    have hdiff := hdelta_diff lP lE u (by simp [lP, lE]) hlP_sum
    linarith
  · have hlenD : (telescope lD).length = t := by simp [telescope_length, lD]
    have hlenM : (telescope lM).length = t := by simp [telescope_length, lM]
    rw [hlenD] at hND; rw [hlenM] at hNM; rw [hPlist_len] at hNP
    have hnorm : norm1 φ ≤ norm1 φ0 + norm1 φD + norm1 φM + norm1 φP := by
      calc norm1 (φ0 + φD + (-φM) + φP)
          ≤ norm1 (φ0 + φD + (-φM)) + norm1 φP := norm1_add _ _
        _ ≤ norm1 (φ0 + φD) + norm1 (-φM) + norm1 φP := Nat.add_le_add_right (norm1_add _ _) _
        _ ≤ norm1 φ0 + norm1 φD + norm1 φM + norm1 φP := by
            rw [norm1_neg]; exact Nat.add_le_add_right (Nat.add_le_add_right (norm1_add _ _) _) _
    nlinarith

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1


theorem omaChildProof0 :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H1 := by
  intro n SR SC SM SP dm dp hodd hRC hRM hRP hsumM hsumP hsq
  haveI : NeZero n := ⟨by rcases hodd with ⟨t, rfl⟩; omega⟩
  exact OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H1.exists_zero_sum_signed_decomp
    hodd SR SC SM SP hRC hRM hRP hsumM hsumP hsq

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2

open Finset
open scoped BigOperators

private lemma odd_two_mul_inv (n : ℕ) (hodd : Odd n) :
    ∃ inv2 : ZMod n, (2 : ZMod n) * inv2 = 1 := by
  rcases hodd with ⟨t, rfl⟩
  refine ⟨((t + 1 : ℕ) : ZMod (2 * t + 1)), ?_⟩
  have h : (2 : ℕ) * (t + 1) = (2 * t + 1) + 1 := by omega
  have hcast : ((2 * (t + 1) : ℕ) : ZMod (2 * t + 1)) = ((2 * t + 1 + 1 : ℕ) : ZMod (2 * t + 1)) :=
    congrArg Nat.cast h
  have hzero : ((2 * t + 1 : ℕ) : ZMod (2 * t + 1)) = 0 := ZMod.natCast_self (2 * t + 1)
  push_cast at hcast hzero ⊢
  rw [hzero, zero_add] at hcast
  exact hcast

private lemma mul_two_inj {n : ℕ} (hodd : Odd n) :
    Function.Injective (fun x : ZMod n ↦ (2 : ZMod n) * x) := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  intro x y h
  have h' := congrArg (fun z ↦ i2 * z) h
  linear_combination h' - x * hi2 + y * hi2

private lemma exists_avoid_list {n : ℕ} [NeZero n]
    (l : List (Finset (ZMod n) × (ZMod n → ZMod n)))
    (hinj : ∀ p ∈ l, Function.Injective p.2)
    (hcard : (l.map fun p ↦ p.1.card).sum < n) :
    ∃ x : ZMod n, ∀ p ∈ l, p.2 x ∉ p.1 := by
  classical
  let bad : Finset (ZMod n) :=
    l.foldr (fun p acc ↦ (univ.filter fun x : ZMod n ↦ p.2 x ∈ p.1) ∪ acc) ∅
  have hbad_le : bad.card ≤ (l.map fun p ↦ p.1.card).sum := by
    induction l with
    | nil => simp [bad]
    | cons hd tl ih =>
      simp only [bad, List.foldr_cons, List.map_cons, List.sum_cons]
      have hhd : (univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).card ≤ hd.1.card := by
        have hsub : (univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).image hd.2 ⊆ hd.1 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact (Finset.mem_filter.mp hx).2
        calc (univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).card
            = ((univ.filter fun x : ZMod n ↦ hd.2 x ∈ hd.1).image hd.2).card :=
              (Finset.card_image_of_injective _ (hinj hd (List.mem_cons_self ..))).symm
          _ ≤ hd.1.card := Finset.card_le_card hsub
      have htl := ih (fun p hp ↦ hinj p (List.mem_cons_of_mem _ hp)) (by simp at hcard; omega)
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hhd htl)
  have hne : (univ \ bad : Finset (ZMod n)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  rcases hne with ⟨x, hx⟩
  have hx_not : x ∉ bad := (Finset.mem_sdiff.mp hx).2
  refine ⟨x, ?_⟩
  have hmem : ∀ (xs : List (Finset (ZMod n) × (ZMod n → ZMod n))),
      x ∉ xs.foldr (fun p acc ↦ (univ.filter fun y : ZMod n ↦ p.2 y ∈ p.1) ∪ acc) ∅ →
      ∀ p ∈ xs, p.2 x ∉ p.1 := by
    intro xs
    induction xs with
    | nil => intro _ p hp; cases hp
    | cons hd tl ih =>
      intro hnot p hp
      simp only [List.foldr_cons, Finset.mem_union, not_or, Finset.mem_filter,
        Finset.mem_univ, true_and] at hnot
      rcases List.mem_cons.mp hp with rfl | hptl
      · exact hnot.1
      · exact ih hnot.2 p hptl
  exact hmem l hx_not

private def zmodFinEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private def dmZ {n : ℕ} (p : ZMod n × ZMod n) : ZMod n := p.2 - p.1
private def dpZ {n : ℕ} (p : ZMod n × ZMod n) : ZMod n := p.2 + p.1

private def partSum {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α) (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) : α :=
  ∑ p ∈ univ.filter (fun p ↦ proj p = v), g p

private lemma partSum_fst {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α) (r : ZMod n) :
    partSum g Prod.fst r = ∑ c : ZMod n, g (r, c) := by
  unfold partSum
  refine Finset.sum_nbij Prod.snd ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (ha.trans hb.symm) h
  · intro c _
    refine ⟨(r, c), ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases p with ⟨r', c'⟩
    simp only at hp ⊢
    rw [hp]

private lemma partSum_snd {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α) (c : ZMod n) :
    partSum g Prod.snd c = ∑ r : ZMod n, g (r, c) := by
  unfold partSum
  refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_univ _
  · intro a ha b hb h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext h (ha.trans hb.symm)
  · intro r _
    refine ⟨(r, c), ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases p with ⟨r', c'⟩
    simp only at hp ⊢
    rw [hp]

private lemma partSum_comp_equiv {n : ℕ} [NeZero n] {α : Type} [AddCommMonoid α]
    (g : ZMod n × ZMod n → α)
    (e : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n))
    (proj1 proj2 : ZMod n × ZMod n → ZMod n)
    (f : ZMod n ≃ ZMod n)
    (hcomm : ∀ p, proj2 (e p) = f (proj1 p))
    (v : ZMod n) :
    partSum (g ∘ e) proj1 v = partSum g proj2 (f v) := by
  unfold partSum
  refine Finset.sum_nbij (fun p ↦ e p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hcomm, hp]
  · intro a _ b _ h; exact e.injective h
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    apply f.injective
    rw [← hcomm, e.apply_symm_apply, hq]
  · intro _ _; rfl

private def negWt (x : ℤ) : ℕ := (-x).toNat
private def posWt (x : ℤ) : ℕ := x.toNat

private def negDeg {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) : ℕ :=
  partSum (fun p ↦ negWt (φ p)) proj v

private def partViol {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (proj : ZMod n × ZMod n → ZMod n) (FK : Finset (ZMod n)) : ℕ :=
  ∑ v : ZMod n, if v ∈ FK then negDeg φ proj v else negDeg φ proj v - 1

private def totalViol {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) : ℕ :=
  partViol φ Prod.fst (FR ∪ KR) + partViol φ Prod.snd (FC ∪ KC) +
  partViol φ dmZ (FM ∪ KM) + partViol φ dpZ (FP ∪ KP)

private def norm1Z {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ) : ℕ :=
  ∑ p : ZMod n × ZMod n, (φ p).natAbs

private lemma partViol_le_norm1 {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (proj : ZMod n × ZMod n → ZMod n) (FK : Finset (ZMod n)) :
    partViol φ proj FK ≤ norm1Z φ := by
  calc partViol φ proj FK
      ≤ ∑ v : ZMod n, negDeg φ proj v := by
        apply Finset.sum_le_sum
        intro v _
        split_ifs <;> omega
    _ = ∑ p : ZMod n × ZMod n, negWt (φ p) := by
        unfold negDeg partSum
        rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := univ) (fun _ _ ↦ Finset.mem_univ _)]
    _ ≤ norm1Z φ := by
        unfold norm1Z negWt
        apply Finset.sum_le_sum
        intro p _
        omega

private lemma totalViol_le_four_norm1 {n : ℕ} [NeZero n] (φ : ZMod n × ZMod n → ℤ)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) :
    totalViol φ FR FC FM FP KR KC KM KP ≤ 4 * norm1Z φ := by
  unfold totalViol
  have h1 := partViol_le_norm1 φ Prod.fst (FR ∪ KR)
  have h2 := partViol_le_norm1 φ Prod.snd (FC ∪ KC)
  have h3 := partViol_le_norm1 φ dmZ (FM ∪ KM)
  have h4 := partViol_le_norm1 φ dpZ (FP ∪ KP)
  omega

private lemma partViol_comp_equiv {n : ℕ} [NeZero n]
    (φ : ZMod n × ZMod n → ℤ)
    (e : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n))
    (proj1 proj2 : ZMod n × ZMod n → ZMod n)
    (f : ZMod n ≃ ZMod n)
    (hcomm : ∀ p, proj2 (e p) = f (proj1 p))
    (FK : Finset (ZMod n)) :
    partViol (φ ∘ e) proj1 (FK.map f.symm.toEmbedding) = partViol φ proj2 FK := by
  unfold partViol
  refine Fintype.sum_equiv f _ _ ?_
  intro v
  have hnd : negDeg (φ ∘ e) proj1 v = negDeg φ proj2 (f v) :=
    partSum_comp_equiv (fun p ↦ negWt (φ p)) e proj1 proj2 f hcomm v
  have hmem : v ∈ FK.map f.symm.toEmbedding ↔ f v ∈ FK := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hv; exact ⟨f v, hv, f.symm_apply_apply v⟩
  rw [hnd]
  by_cases hv : f v ∈ FK
  · rw [if_pos (hmem.mpr hv), if_pos hv]
  · rw [if_neg (mt hmem.mp hv), if_neg hv]

private def dipoleRowPos {n : ℕ} (r c1 c2 y z : ZMod n) : Fin 5 → ZMod n × ZMod n
  | ⟨0, _⟩ => (r + 2 * y - 2 * z, c1)
  | ⟨1, _⟩ => (r + y, c1 + y)
  | ⟨2, _⟩ => (r - z, c1 + z)
  | ⟨3, _⟩ => (r + y - 2 * z, c2 + y)
  | ⟨4, _⟩ => (r + 2 * y - z, c2 + z)

private def dipoleRowNeg {n : ℕ} (r c1 c2 y z : ZMod n) : Fin 5 → ZMod n × ZMod n
  | ⟨0, _⟩ => (r + 2 * y - 2 * z, c2)
  | ⟨1, _⟩ => (r + y, c2 + y)
  | ⟨2, _⟩ => (r - z, c2 + z)
  | ⟨3, _⟩ => (r + y - 2 * z, c1 + y)
  | ⟨4, _⟩ => (r + 2 * y - z, c1 + z)

private def edgeZ {n : ℕ} (p0 : ZMod n × ZMod n) : ZMod n × ZMod n → ℤ :=
  fun p ↦ if p = p0 then 1 else 0

private def dipoleRowFn {n : ℕ} (r c1 c2 y z : ZMod n) : ZMod n × ZMod n → ℤ :=
  fun p ↦ (∑ i : Fin 5, edgeZ (dipoleRowPos r c1 c2 y z i) p) -
    ∑ i : Fin 5, edgeZ (dipoleRowNeg r c1 c2 y z i) p

private lemma partSum_edgeZ {n : ℕ} [NeZero n] (p0 : ZMod n × ZMod n)
    (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) :
    partSum (edgeZ p0) proj v = if v = proj p0 then 1 else 0 := by
  unfold partSum edgeZ
  simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : v = proj p0 <;> simp [hv, Ne.symm]

private def eqOne {n : ℕ} (a b : ZMod n) : ℤ := if a = b then 1 else 0

private lemma partSum_edgeZ_eqOne {n : ℕ} [NeZero n] (p0 : ZMod n × ZMod n)
    (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n) :
    partSum (edgeZ p0) proj v = eqOne v (proj p0) := by
  exact partSum_edgeZ p0 proj v

private lemma dipoleRow_coord_sums {n : ℕ} [NeZero n] (r c1 c2 y z : ZMod n) :
    (∀ x : ZMod n, partSum (dipoleRowFn r c1 c2 y z) Prod.fst x = 0) ∧
    (∀ c : ZMod n, partSum (dipoleRowFn r c1 c2 y z) Prod.snd c =
      (if c = c1 then 1 else 0) - (if c = c2 then 1 else 0)) ∧
    (∀ m : ZMod n, partSum (dipoleRowFn r c1 c2 y z) dmZ m =
      (if m = c1 - r then 1 else 0) - (if m = c2 - r then 1 else 0)) ∧
    (∀ u : ZMod n, partSum (dipoleRowFn r c1 c2 y z) dpZ u =
      (if u = c1 + r then 1 else 0) - (if u = c2 + r then 1 else 0)) := by
  have hgen : ∀ (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n),
      partSum (dipoleRowFn r c1 c2 y z) proj v =
      (∑ i : Fin 5, eqOne v (proj (dipoleRowPos r c1 c2 y z i))) -
      (∑ i : Fin 5, eqOne v (proj (dipoleRowNeg r c1 c2 y z i))) := by
    intro proj v
    unfold partSum dipoleRowFn
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ partSum_edgeZ_eqOne _ proj v
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ partSum_edgeZ_eqOne _ proj v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg]
    ring
  · intro c
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg]
    change _ = eqOne c c1 - eqOne c c2
    ring
  · intro m
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg, dmZ]
    change _ = eqOne m (c1 - r) - eqOne m (c2 - r)
    have e0 : eqOne m (c1 - (r + 2 * y - 2 * z)) = eqOne m (c1 + z - (r + 2 * y - z)) :=
      congrArg (eqOne m) (by ring)
    have e1 : eqOne m (c1 + y - (r + y)) = eqOne m (c1 - r) := congrArg (eqOne m) (by ring)
    have e2 : eqOne m (c1 + z - (r - z)) = eqOne m (c1 + y - (r + y - 2 * z)) :=
      congrArg (eqOne m) (by ring)
    have e3 : eqOne m (c2 + y - (r + y - 2 * z)) = eqOne m (c2 + z - (r - z)) :=
      congrArg (eqOne m) (by ring)
    have e4 : eqOne m (c2 + z - (r + 2 * y - z)) = eqOne m (c2 - (r + 2 * y - 2 * z)) :=
      congrArg (eqOne m) (by ring)
    have e5 : eqOne m (c2 + y - (r + y)) = eqOne m (c2 - r) := congrArg (eqOne m) (by ring)
    rw [e0, e1, e2, e3, e4, e5]; ring
  · intro u
    rw [hgen]
    simp only [Fin.sum_univ_five, dipoleRowPos, dipoleRowNeg, dpZ]
    change _ = eqOne u (c1 + r) - eqOne u (c2 + r)
    have e0 : eqOne u (c1 + (r + 2 * y - 2 * z)) = eqOne u (c1 + y + (r + y - 2 * z)) :=
      congrArg (eqOne u) (by ring)
    have e1 : eqOne u (c1 + y + (r + y)) = eqOne u (c1 + z + (r + 2 * y - z)) :=
      congrArg (eqOne u) (by ring)
    have e2 : eqOne u (c1 + z + (r - z)) = eqOne u (c1 + r) := congrArg (eqOne u) (by ring)
    have e3 : eqOne u (c2 + y + (r + y - 2 * z)) = eqOne u (c2 + (r + 2 * y - 2 * z)) :=
      congrArg (eqOne u) (by ring)
    have e4 : eqOne u (c2 + z + (r + 2 * y - z)) = eqOne u (c2 + y + (r + y)) :=
      congrArg (eqOne u) (by ring)
    have e5 : eqOne u (c2 + z + (r - z)) = eqOne u (c2 + r) := congrArg (eqOne u) (by ring)
    rw [e0, e1, e2, e3, e4, e5]; ring

private lemma dipoleRow_norm1_le {n : ℕ} [NeZero n] (r c1 c2 y z : ZMod n) :
    norm1Z (dipoleRowFn r c1 c2 y z) ≤ 10 := by
  unfold norm1Z dipoleRowFn
  have hle : ∀ p : ZMod n × ZMod n,
      ((∑ i : Fin 5, edgeZ (dipoleRowPos r c1 c2 y z i) p) -
        ∑ i : Fin 5, edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs ≤
      (∑ i : Fin 5, (edgeZ (dipoleRowPos r c1 c2 y z i) p).natAbs) +
      (∑ i : Fin 5, (edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs) := by
    intro p
    have h1 : ∀ (a b : ℤ), (a - b).natAbs ≤ a.natAbs + b.natAbs := fun a b ↦ by omega
    have h2 : ∀ (f : Fin 5 → ℤ), (∑ i : Fin 5, f i).natAbs ≤ ∑ i : Fin 5, (f i).natAbs := by
      intro f
      exact Int.natAbs_sum_le univ f
    exact le_trans (h1 _ _) (Nat.add_le_add (h2 _) (h2 _))
  calc ∑ p, ((∑ i : Fin 5, edgeZ (dipoleRowPos r c1 c2 y z i) p) -
          ∑ i : Fin 5, edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs
      ≤ ∑ p, ((∑ i : Fin 5, (edgeZ (dipoleRowPos r c1 c2 y z i) p).natAbs) +
          (∑ i : Fin 5, (edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs)) :=
        Finset.sum_le_sum fun p _ ↦ hle p
    _ = (∑ i : Fin 5, ∑ p : ZMod n × ZMod n, (edgeZ (dipoleRowPos r c1 c2 y z i) p).natAbs) +
        (∑ i : Fin 5, ∑ p : ZMod n × ZMod n, (edgeZ (dipoleRowNeg r c1 c2 y z i) p).natAbs) := by
        rw [Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.sum_comm]
    _ = 10 := by
        have hed : ∀ q : ZMod n × ZMod n, ∑ p : ZMod n × ZMod n, (edgeZ q p).natAbs = 1 := by
          intro q
          have : ∀ p : ZMod n × ZMod n, (edgeZ q p).natAbs = if p = q then 1 else 0 := by
            intro p; unfold edgeZ; split_ifs <;> simp
          simp [this]
        simp [hed]

set_option maxHeartbeats 600000 in
private lemma step_row {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n))
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n)
    (hviol : 0 < partViol φ Prod.fst (FR ∪ KR)) :
    ∃ φ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
      (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
      (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
      (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
      norm1Z φ' ≤ norm1Z φ + 8 ∧
      totalViol φ' FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
  classical
  -- Find a row r with positive violation
  have hex_r : ∃ r : ZMod n, 0 < (if r ∈ FR ∪ KR then negDeg φ Prod.fst r else negDeg φ Prod.fst r - 1) := by
    by_contra hall
    push Not at hall
    have hzero : partViol φ Prod.fst (FR ∪ KR) = 0 := by
      unfold partViol
      exact Finset.sum_eq_zero fun r _ ↦ Nat.eq_zero_of_le_zero (hall r)
    omega
  rcases hex_r with ⟨r, hr_viol⟩
  have hr_nd : 0 < negDeg φ Prod.fst r := by split_ifs at hr_viol <;> omega
  -- Find c1 with φ (r, c1) < 0
  have hex_c1 : ∃ c1 : ZMod n, φ (r, c1) < 0 := by
    by_contra hall
    push Not at hall
    have hzero : negDeg φ Prod.fst r = 0 := by
      unfold negDeg
      rw [partSum_fst]
      exact Finset.sum_eq_zero fun c _ ↦ by unfold negWt; have := hall c; omega
    omega
  rcases hex_c1 with ⟨c1, hc1⟩
  -- Find c2 with φ (r, c2) > 0
  have hex_c2 : ∃ c2 : ZMod n, 0 < φ (r, c2) := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ c : ZMod n, φ (r, c) < 0 := by
      have hle : ∑ c : ZMod n, φ (r, c) ≤ φ (r, c1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c1)]
        have hrest : ∑ c ∈ univ.erase c1, φ (r, c) ≤ 0 :=
          Finset.sum_nonpos fun c _ ↦ hall c
        omega
      omega
    have hr_sum := hR r
    rw [partSum_fst] at hr_sum
    split_ifs at hr_sum <;> omega
  rcases hex_c2 with ⟨c2, hc2⟩
  have hc12 : c1 ≠ c2 := fun h ↦ by subst h; omega
  -- Define used vertex sets
  let supp : Finset (ZMod n × ZMod n) := univ.filter fun p ↦ φ p ≠ 0
  have hsupp_le : supp.card ≤ norm1Z φ := by
    calc supp.card
        = ∑ p ∈ supp, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ supp, (φ p).natAbs := by
          apply Finset.sum_le_sum
          intro p hp
          have hne : φ p ≠ 0 := (Finset.mem_filter.mp hp).2
          omega
      _ ≤ ∑ p : ZMod n × ZMod n, (φ p).natAbs :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  let UR : Finset (ZMod n) := FR ∪ KR ∪ supp.image Prod.fst
  let UC : Finset (ZMod n) := FC ∪ KC ∪ supp.image Prod.snd
  let UM : Finset (ZMod n) := FM ∪ KM ∪ supp.image dmZ
  let UP : Finset (ZMod n) := FP ∪ KP ∪ supp.image dpZ
  have hUR_card : UR.card ≤ FR.card + KR.card + norm1Z φ := by
    calc UR.card ≤ (FR ∪ KR).card + (supp.image Prod.fst).card := Finset.card_union_le _ _
      _ ≤ FR.card + KR.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FR.card + KR.card + norm1Z φ := by omega
  have hUC_card : UC.card ≤ FC.card + KC.card + norm1Z φ := by
    calc UC.card ≤ (FC ∪ KC).card + (supp.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ FC.card + KC.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FC.card + KC.card + norm1Z φ := by omega
  have hUM_card : UM.card ≤ FM.card + KM.card + norm1Z φ := by
    calc UM.card ≤ (FM ∪ KM).card + (supp.image dmZ).card := Finset.card_union_le _ _
      _ ≤ FM.card + KM.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FM.card + KM.card + norm1Z φ := by omega
  have hUP_card : UP.card ≤ FP.card + KP.card + norm1Z φ := by
    calc UP.card ≤ (FP ∪ KP).card + (supp.image dpZ).card := Finset.card_union_le _ _
      _ ≤ FP.card + KP.card + supp.card := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le
      _ ≤ FP.card + KP.card + norm1Z φ := by omega
  have hr_in_UR : r ∈ UR := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hc1_in_UC : c1 ∈ UC := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hm1_in_UM : c1 - r ∈ UM := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have hp1_in_UP : c1 + r ∈ UP := by
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨(r, c1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
  have h2inj := mul_two_inj hodd
  have hadd_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a + x) := fun a x y h ↦ by linear_combination h
  have hsub_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a - x) := fun a x y h ↦ by linear_combination -h
  have ha2p_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a + 2 * x) := fun a x y h ↦
    h2inj (by linear_combination h)
  have ha2m_inj : ∀ a : ZMod n, Function.Injective (fun x : ZMod n ↦ a - 2 * x) := fun a x y h ↦
    h2inj (by linear_combination -h)
  -- Pick y
  let bad2y : Finset (ZMod n) := {0, c1 - c2, c2 - c1}
  have hbad2y_card : bad2y.card ≤ 3 := by
    calc bad2y.card ≤ ({c1 - c2, c2 - c1} : Finset (ZMod n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c2 - c1} : Finset (ZMod n)).card + 1 + 1 := by
          have := Finset.card_insert_le (c1 - c2) ({c2 - c1} : Finset (ZMod n)); omega
      _ ≤ 3 := by simp
  let ly : List (Finset (ZMod n) × (ZMod n → ZMod n)) :=
    [ (UR, fun y ↦ r + y),
      (UC, fun y ↦ c1 + y),
      (UC, fun y ↦ c2 + y),
      (UP, fun y ↦ (c1 + r) + 2 * y),
      (UP, fun y ↦ (c2 + r) + 2 * y),
      (bad2y, fun y ↦ 2 * y) ]
  have hly_inj : ∀ p ∈ ly, Function.Injective p.2 := by
    intro p hp
    simp only [ly, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hadd_inj r
    · exact hadd_inj c1
    · exact hadd_inj c2
    · exact ha2p_inj (c1 + r)
    · exact ha2p_inj (c2 + r)
    · exact h2inj
  have hly_card : (ly.map fun p ↦ p.1.card).sum < n := by
    simp only [ly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  rcases exists_avoid_list ly hly_inj hly_card with ⟨y, hy⟩
  have hyR1 : r + y ∉ UR := hy (UR, fun y ↦ r + y) (by simp [ly])
  have hyC1 : c1 + y ∉ UC := hy (UC, fun y ↦ c1 + y) (by simp [ly])
  have hyC2 : c2 + y ∉ UC := hy (UC, fun y ↦ c2 + y) (by simp [ly])
  have hyP1 : c1 + r + 2 * y ∉ UP := hy (UP, fun y ↦ (c1 + r) + 2 * y) (by simp [ly])
  have hyP2 : c2 + r + 2 * y ∉ UP := hy (UP, fun y ↦ (c2 + r) + 2 * y) (by simp [ly])
  have hy2 : 2 * y ∉ bad2y := hy (bad2y, fun y ↦ 2 * y) (by simp [ly])
  have h2y_ne0 : 2 * y ≠ 0 := fun h ↦ hy2 (by simp [bad2y, h])
  have hy_ne0 : y ≠ 0 := fun h ↦ h2y_ne0 (by rw [h]; ring)
  have h2y_ne12 : 2 * y ≠ c1 - c2 := fun h ↦ hy2 (by simp [bad2y, h])
  have h2y_ne21 : 2 * y ≠ c2 - c1 := fun h ↦ hy2 (by simp [bad2y, h])
  -- Pick z
  let bad1z : Finset (ZMod n) := {0, y, -y, 2 * y, c2 - c1 + y, c1 - c2 + y}
  have hbad1z_card : bad1z.card ≤ 6 := by
    have h1 := Finset.card_insert_le (0 : ZMod n) {y, -y, 2 * y, c2 - c1 + y, c1 - c2 + y}
    have h2 := Finset.card_insert_le y {-y, 2 * y, c2 - c1 + y, c1 - c2 + y}
    have h3 := Finset.card_insert_le (-y) {2 * y, c2 - c1 + y, c1 - c2 + y}
    have h4 := Finset.card_insert_le (2 * y) {c2 - c1 + y, c1 - c2 + y}
    have h5 := Finset.card_insert_le (c2 - c1 + y) ({c1 - c2 + y} : Finset (ZMod n))
    simp only [Finset.card_singleton] at h5
    dsimp only [bad1z]; omega
  let bad2z : Finset (ZMod n) := {0, y, c1 - c2, c2 - c1}
  have hbad2z_card : bad2z.card ≤ 4 := by
    have h1 := Finset.card_insert_le (0 : ZMod n) {y, c1 - c2, c2 - c1}
    have h2 := Finset.card_insert_le y {c1 - c2, c2 - c1}
    have h3 := Finset.card_insert_le (c1 - c2) ({c2 - c1} : Finset (ZMod n))
    simp only [Finset.card_singleton] at h3
    dsimp only [bad2z]; omega
  let lz : List (Finset (ZMod n) × (ZMod n → ZMod n)) :=
    [ (UR, fun z ↦ (r + 2 * y) - 2 * z),
      (UR, fun z ↦ r - z),
      (UR, fun z ↦ (r + y) - 2 * z),
      (UR, fun z ↦ (r + 2 * y) - z),
      (UC, fun z ↦ c1 + z),
      (UC, fun z ↦ c2 + z),
      (UM, fun z ↦ (c1 - r - 2 * y) + 2 * z),
      (UM, fun z ↦ (c1 - r) + 2 * z),
      (UM, fun z ↦ (c2 - r) + 2 * z),
      (UM, fun z ↦ (c2 - r - 2 * y) + 2 * z),
      (UP, fun z ↦ (c1 + r + 2 * y) - 2 * z),
      (UP, fun z ↦ (c2 + r + 2 * y) - 2 * z),
      (bad1z, id),
      (bad2z, fun z ↦ 2 * z) ]
  have hlz_inj : ∀ p ∈ lz, Function.Injective p.2 := by
    intro p hp
    simp only [lz, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha2m_inj _
    · exact hsub_inj _
    · exact ha2m_inj _
    · exact hsub_inj _
    · exact hadd_inj _
    · exact hadd_inj _
    · exact ha2p_inj _
    · exact ha2p_inj _
    · exact ha2p_inj _
    · exact ha2p_inj _
    · exact ha2m_inj _
    · exact ha2m_inj _
    · exact Function.injective_id
    · exact h2inj
  have hlz_card : (lz.map fun p ↦ p.1.card).sum < n := by
    simp only [lz, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  rcases exists_avoid_list lz hlz_inj hlz_card with ⟨z, hz⟩
  have hzR0 : r + 2 * y - 2 * z ∉ UR := hz (UR, fun z ↦ (r + 2 * y) - 2 * z) (by simp [lz])
  have hzR2 : r - z ∉ UR := hz (UR, fun z ↦ r - z) (by simp [lz])
  have hzR3 : r + y - 2 * z ∉ UR := hz (UR, fun z ↦ (r + y) - 2 * z) (by simp [lz])
  have hzR4 : r + 2 * y - z ∉ UR := hz (UR, fun z ↦ (r + 2 * y) - z) (by simp [lz])
  have hzC2 : c1 + z ∉ UC := hz (UC, fun z ↦ c1 + z) (by simp [lz])
  have hzC4 : c2 + z ∉ UC := hz (UC, fun z ↦ c2 + z) (by simp [lz])
  have hzM0 : c1 - r - 2 * y + 2 * z ∉ UM := hz (UM, fun z ↦ (c1 - r - 2 * y) + 2 * z) (by simp [lz])
  have hzM2 : c1 - r + 2 * z ∉ UM := hz (UM, fun z ↦ (c1 - r) + 2 * z) (by simp [lz])
  have hzM3 : c2 - r + 2 * z ∉ UM := hz (UM, fun z ↦ (c2 - r) + 2 * z) (by simp [lz])
  have hzM4 : c2 - r - 2 * y + 2 * z ∉ UM := hz (UM, fun z ↦ (c2 - r - 2 * y) + 2 * z) (by simp [lz])
  have hzP0 : c1 + r + 2 * y - 2 * z ∉ UP := hz (UP, fun z ↦ (c1 + r + 2 * y) - 2 * z) (by simp [lz])
  have hzP3 : c2 + r + 2 * y - 2 * z ∉ UP := hz (UP, fun z ↦ (c2 + r + 2 * y) - 2 * z) (by simp [lz])
  have hz1 : z ∉ bad1z := hz (bad1z, id) (by simp [lz])
  have hz2 : 2 * z ∉ bad2z := hz (bad2z, fun z ↦ 2 * z) (by simp [lz])
  have hz_ne0 : z ≠ 0 := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ney : z ≠ y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_neny : z ≠ -y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ne2y : z ≠ 2 * y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ne21y : z ≠ c2 - c1 + y := fun h ↦ hz1 (by simp [bad1z, h])
  have hz_ne12y : z ≠ c1 - c2 + y := fun h ↦ hz1 (by simp [bad1z, h])
  have h2z_ne0 : 2 * z ≠ 0 := fun h ↦ hz2 (by simp [bad2z, h])
  have h2z_ney : 2 * z ≠ y := fun h ↦ hz2 (by simp [bad2z, h])
  have h2z_ne12 : 2 * z ≠ c1 - c2 := fun h ↦ hz2 (by simp [bad2z, h])
  have h2z_ne21 : 2 * z ≠ c2 - c1 := fun h ↦ hz2 (by simp [bad2z, h])
  -- Abbreviations for the 5 positive and 5 negative dipole edges
  let ep := dipoleRowPos r c1 c2 y z
  let en := dipoleRowNeg r c1 c2 y z
  -- Check fresh membership and pairwise distinctness of ep coordinates
  have hep_R_not : ∀ i : Fin 5, (ep i).1 ∉ UR := by
    intro i; fin_cases i
    · exact hzR0
    · exact hyR1
    · exact hzR2
    · exact hzR3
    · exact hzR4
  have hep_R_inj : Function.Injective (fun i : Fin 5 ↦ (ep i).1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ep, dipoleRowPos] at hij
    · rfl
    · exact absurd (by linear_combination -hij : 2 * z = y) h2z_ney
    · exact absurd (by linear_combination -hij : z = 2 * y) hz_ne2y
    · exact absurd (by linear_combination hij : y = 0) hy_ne0
    · exact absurd (by linear_combination -hij : z = 0) hz_ne0
    · exact absurd (by linear_combination hij : 2 * z = y) h2z_ney
    · rfl
    · exact absurd (by linear_combination hij : z = -y) hz_neny
    · exact absurd (by linear_combination hij : 2 * z = 0) h2z_ne0
    · exact absurd (by linear_combination hij : z = y) hz_ney
    · exact absurd (by linear_combination hij : z = 2 * y) hz_ne2y
    · exact absurd (by linear_combination -hij : z = -y) hz_neny
    · rfl
    · exact absurd (by linear_combination hij : z = y) hz_ney
    · exact absurd (by linear_combination -hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination -hij : y = 0) hy_ne0
    · exact absurd (by linear_combination -hij : 2 * z = 0) h2z_ne0
    · exact absurd (by linear_combination -hij : z = y) hz_ney
    · rfl
    · exact absurd (by linear_combination -hij : z = -y) hz_neny
    · exact absurd (by linear_combination hij : z = 0) hz_ne0
    · exact absurd (by linear_combination -hij : z = y) hz_ney
    · exact absurd (by linear_combination hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination hij : z = -y) hz_neny
    · rfl
  have hep_C_not : ∀ i : Fin 5, i ≠ 0 → (ep i).2 ∉ UC := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · exact hyC1
    · exact hzC2
    · exact hyC2
    · exact hzC4
  have hep_C_inj : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (ep i).2 = (ep j).2 → i = j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · rfl
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination -hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne12y (by linear_combination -hij)
    · exact absurd rfl hj
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination hij)
    · rfl
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne21y (by linear_combination hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination hij)
    · exact absurd rfl hj
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination -hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne21y (by linear_combination -hij)
    · rfl
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination -hij)
    · exact absurd rfl hj
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ne12y (by linear_combination hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hc12 (by linear_combination -hij)
    · exfalso; simp only [ep, dipoleRowPos] at hij; exact hz_ney (by linear_combination hij)
    · rfl
  have hep_M_not : ∀ i : Fin 5, i ≠ 1 → dmZ (ep i) ∉ UM := by
    intro i hi; fin_cases i
    · exact (by convert hzM0 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
    · exact absurd rfl hi
    · exact (by convert hzM2 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
    · exact (by convert hzM3 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
    · exact (by convert hzM4 using 1; simp [ep, dipoleRowPos, dmZ]; ring)
  have hep_M_inj : ∀ i j : Fin 5, i ≠ 1 → j ≠ 1 → dmZ (ep i) = dmZ (ep j) → i = j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp only [ep, dipoleRowPos, dmZ] at hij
    · rfl
    · exact absurd rfl hj
    · exact absurd (by linear_combination -hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination -hij : 2 * y = c1 - c2) h2y_ne12
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd (by linear_combination hij : 2 * y = 0) h2y_ne0
    · exact absurd rfl hj
    · rfl
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd (by linear_combination hij : 2 * y = c2 - c1) h2y_ne21
    · exact absurd (by linear_combination hij : 2 * y = c1 - c2) h2y_ne12
    · exact absurd rfl hj
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · rfl
    · exact absurd (by linear_combination hij : 2 * y = 0) h2y_ne0
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · exact absurd rfl hj
    · exact absurd (by linear_combination -hij : 2 * y = c2 - c1) h2y_ne21
    · exact absurd (by linear_combination -hij : 2 * y = 0) h2y_ne0
    · rfl
  have hep_P_not : ∀ i : Fin 5, i ≠ 2 → dpZ (ep i) ∉ UP := by
    intro i hi; fin_cases i
    · exact (by convert hzP0 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
    · exact (by convert hyP1 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
    · exact absurd rfl hi
    · exact (by convert hzP3 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
    · exact (by convert hyP2 using 1; simp [ep, dipoleRowPos, dpZ]; ring)
  have hep_P_inj : ∀ i j : Fin 5, i ≠ 2 → j ≠ 2 → dpZ (ep i) = dpZ (ep j) → i = j := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> simp only [ep, dipoleRowPos, dpZ] at hij
    · rfl
    · exact absurd (by linear_combination -hij : 2 * z = 0) h2z_ne0
    · exact absurd rfl hj
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd (by linear_combination -hij : 2 * z = c1 - c2) h2z_ne12
    · exact absurd (by linear_combination hij : 2 * z = 0) h2z_ne0
    · rfl
    · exact absurd rfl hj
    · exact absurd (by linear_combination hij : 2 * z = c2 - c1) h2z_ne21
    · exact absurd (by linear_combination hij : c1 = c2) hc12
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · exact absurd (by linear_combination -hij : 2 * z = c2 - c1) h2z_ne21
    · exact absurd rfl hj
    · rfl
    · exact absurd (by linear_combination -hij : 2 * z = 0) h2z_ne0
    · exact absurd (by linear_combination hij : 2 * z = c1 - c2) h2z_ne12
    · exact absurd (by linear_combination -hij : c1 = c2) hc12
    · exact absurd rfl hj
    · exact absurd (by linear_combination hij : 2 * z = 0) h2z_ne0
    · rfl
  -- Define φ'
  let φ' : ZMod n × ZMod n → ℤ :=
    fun p ↦ φ p + edgeZ (r, c1) p - edgeZ (r, c2) p - dipoleRowFn r c1 c2 y z p
  have hsums := dipoleRow_coord_sums r c1 c2 y z
  -- Verify boundary of φ'
  have hR' : ∀ x, partSum φ' Prod.fst x = if x ∈ KR then 1 else 0 := by
    intro x
    have hlin : partSum φ' Prod.fst x =
        partSum φ Prod.fst x + partSum (edgeZ (r, c1)) Prod.fst x -
        partSum (edgeZ (r, c2)) Prod.fst x - partSum (dipoleRowFn r c1 c2 y z) Prod.fst x := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hR x, partSum_edgeZ, partSum_edgeZ, hsums.1 x]
    simp only [add_sub_cancel_right, sub_zero]
  have hC' : ∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0 := by
    intro c
    have hlin : partSum φ' Prod.snd c =
        partSum φ Prod.snd c + partSum (edgeZ (r, c1)) Prod.snd c -
        partSum (edgeZ (r, c2)) Prod.snd c - partSum (dipoleRowFn r c1 c2 y z) Prod.snd c := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hC c, partSum_edgeZ, partSum_edgeZ, hsums.2.1 c]
    by_cases h1 : c = c1 <;> by_cases h2 : c = c2 <;> simp [h1, h2]
  have hM' : ∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0 := by
    intro m
    have hlin : partSum φ' dmZ m =
        partSum φ dmZ m + partSum (edgeZ (r, c1)) dmZ m -
        partSum (edgeZ (r, c2)) dmZ m - partSum (dipoleRowFn r c1 c2 y z) dmZ m := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hM m, partSum_edgeZ, partSum_edgeZ, hsums.2.2.1 m]
    by_cases h1 : m = c1 - r <;> by_cases h2 : m = c2 - r <;> simp [dmZ, h1, h2]
  have hP' : ∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0 := by
    intro u
    have hlin : partSum φ' dpZ u =
        partSum φ dpZ u + partSum (edgeZ (r, c1)) dpZ u -
        partSum (edgeZ (r, c2)) dpZ u - partSum (dipoleRowFn r c1 c2 y z) dpZ u := by
      unfold partSum φ'
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hlin, hP u, partSum_edgeZ, partSum_edgeZ, hsums.2.2.2 u]
    by_cases h1 : u = c1 + r <;> by_cases h2 : u = c2 + r <;> simp [dpZ, h1, h2]
  -- Helper: en i has same first coord as ep i, so neither hits row r, and ep i ≠ en j
  have hen_fst : ∀ i : Fin 5, (en i).1 = (ep i).1 := by
    intro i; fin_cases i <;> rfl
  have hep_ne_r : ∀ i : Fin 5, (ep i).1 ≠ r := fun i h ↦ hep_R_not i (h ▸ hr_in_UR)
  have hen_ne_r : ∀ i : Fin 5, (en i).1 ≠ r := fun i h ↦ hep_ne_r i (hen_fst i ▸ h)
  have hep_ne_en : ∀ i j : Fin 5, ep i ≠ en j := by
    intro i j hij
    have hf : (ep i).1 = (ep j).1 := by rw [← hen_fst j]; exact congrArg Prod.fst hij
    have hij' : i = j := hep_R_inj hf
    subst hij'
    have hs := congrArg Prod.snd hij
    fin_cases i <;> simp only [ep, en, dipoleRowPos, dipoleRowNeg] at hs
    · exact hc12 hs
    · exact hc12 (by linear_combination hs)
    · exact hc12 (by linear_combination hs)
    · exact hc12 (by linear_combination -hs)
    · exact hc12 (by linear_combination -hs)
  have hdip_rc1 : dipoleRowFn r c1 c2 y z (r, c1) = 0 := by
    unfold dipoleRowFn edgeZ
    have h1 : ∀ i : Fin 5, (if (r, c1) = dipoleRowPos r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hep_ne_r i (congrArg Prod.fst h).symm)
    have h2 : ∀ i : Fin 5, (if (r, c1) = dipoleRowNeg r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hen_ne_r i (congrArg Prod.fst h).symm)
    simp [h1, h2]
  have hdip_rc2 : dipoleRowFn r c1 c2 y z (r, c2) = 0 := by
    unfold dipoleRowFn edgeZ
    have h1 : ∀ i : Fin 5, (if (r, c2) = dipoleRowPos r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hep_ne_r i (congrArg Prod.fst h).symm)
    have h2 : ∀ i : Fin 5, (if (r, c2) = dipoleRowNeg r c1 c2 y z i then (1 : ℤ) else 0) = 0 := fun i ↦
      if_neg (fun h ↦ hen_ne_r i (congrArg Prod.fst h).symm)
    simp [h1, h2]
  have hφ'_rc1 : φ' (r, c1) = φ (r, c1) + 1 := by
    have hne : (r, c1) ≠ (r, c2) := fun h ↦ hc12 (congrArg Prod.snd h)
    simp [φ', edgeZ, hne, hdip_rc1]
  have hφ'_rc2 : φ' (r, c2) = φ (r, c2) - 1 := by
    have hne : (r, c2) ≠ (r, c1) := fun h ↦ hc12 (congrArg Prod.snd h).symm
    simp [φ', edgeZ, hne, hdip_rc2]
  -- Norm bound: norm1Z φ' ≤ norm1Z φ + 8
  have hnorm' : norm1Z φ' ≤ norm1Z φ + 8 := by
    have hpt : ∀ p : ZMod n × ZMod n,
        (φ' p).natAbs + (if p = (r, c1) then 1 else 0) + (if p = (r, c2) then 1 else 0) ≤
        (φ p).natAbs + (dipoleRowFn r c1 c2 y z p).natAbs := by
      intro p
      by_cases h1 : p = (r, c1)
      · subst h1
        have hne : (r, c1) ≠ (r, c2) := fun h ↦ hc12 (congrArg Prod.snd h)
        rw [if_pos rfl, if_neg hne, hφ'_rc1, hdip_rc1]
        omega
      · by_cases h2 : p = (r, c2)
        · subst h2
          rw [if_neg h1, if_pos rfl, hφ'_rc2, hdip_rc2]
          omega
        · rw [if_neg h1, if_neg h2]
          have hval : φ' p = φ p - dipoleRowFn r c1 c2 y z p := by
            simp [φ', edgeZ, h1, h2]
          rw [hval]
          omega
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ (univ : Finset (ZMod n × ZMod n))) ↦ hpt p
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    have hd10 := dipoleRow_norm1_le r c1 c2 y z
    unfold norm1Z at hd10 ⊢
    omega
  -- Pointwise negWt inequality
  have hneg_pt : ∀ p : ZMod n × ZMod n,
      negWt (φ' p) + (if p = (r, c1) then 1 else 0) ≤
      negWt (φ p) + ∑ i : Fin 5, (if p = ep i then 1 else 0) := by
    intro p
    by_cases h1 : p = (r, c1)
    · subst h1
      rw [if_pos rfl, hφ'_rc1]
      unfold negWt
      omega
    · by_cases h2 : p = (r, c2)
      · subst h2
        rw [if_neg h1, hφ'_rc2]
        unfold negWt
        omega
      · by_cases h3 : ∃ k : Fin 5, p = ep k
        · rcases h3 with ⟨k, rfl⟩
          rw [if_neg h1]
          have hφ0 : φ (ep k) = 0 := by
            by_contra hne
            have hmem : (ep k).1 ∈ UR := Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨ep k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
            exact hep_R_not k hmem
          have hdipk : dipoleRowFn r c1 c2 y z (ep k) = 1 := by
            unfold dipoleRowFn edgeZ
            have hp : ∑ i : Fin 5, (if ep k = ep i then (1 : ℤ) else 0) = 1 := by
              have : ∀ i : Fin 5, (if ep k = ep i then (1 : ℤ) else 0) = if i = k then 1 else 0 := by
                intro i
                by_cases hik : i = k
                · subst hik; simp
                · rw [if_neg (fun h ↦ hik (hep_R_inj (congrArg Prod.fst h)).symm), if_neg hik]
              simp [this]
            have hn : ∑ i : Fin 5, (if ep k = en i then (1 : ℤ) else 0) = 0 := by
              have : ∀ i : Fin 5, (if ep k = en i then (1 : ℤ) else 0) = 0 := fun i ↦
                if_neg (hep_ne_en k i)
              simp [this]
            rw [hp, hn]; ring
          have hval : φ' (ep k) = -1 := by
            simp [φ', edgeZ, h1, h2, hφ0, hdipk]
          have hsum1 : ∑ i : Fin 5, (if ep k = ep i then (1 : ℕ) else 0) ≥ 1 := by
            calc 1 = (if ep k = ep k then 1 else 0) := by simp
              _ ≤ ∑ i : Fin 5, (if ep k = ep i then 1 else 0) :=
                Finset.single_le_sum (f := fun i : Fin 5 ↦ if ep k = ep i then (1 : ℕ) else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
          rw [hval]; unfold negWt; omega
        · push Not at h3
          rw [if_neg h1]
          have hdip_le : dipoleRowFn r c1 c2 y z p ≤ 0 := by
            unfold dipoleRowFn edgeZ
            have hp : ∑ i : Fin 5, (if p = dipoleRowPos r c1 c2 y z i then (1 : ℤ) else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ if_neg (h3 i)
            have hn : 0 ≤ ∑ i : Fin 5, (if p = dipoleRowNeg r c1 c2 y z i then (1 : ℤ) else 0) :=
              Finset.sum_nonneg fun i _ ↦ by split_ifs <;> omega
            omega
          have hge : φ p ≤ φ' p := by
            have : φ' p = φ p - dipoleRowFn r c1 c2 y z p := by simp [φ', edgeZ, h1, h2]
            omega
          unfold negWt; omega
  -- Helper: summing hneg_pt over a fiber of proj
  have hneg_fiber : ∀ (proj : ZMod n × ZMod n → ZMod n) (v : ZMod n),
      negDeg φ' proj v + (if proj (r, c1) = v then 1 else 0) ≤
      negDeg φ proj v + ∑ i : Fin 5, (if proj (ep i) = v then 1 else 0) := by
    intro proj v
    unfold negDeg partSum
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ univ.filter (fun p ↦ proj p = v)) ↦ hneg_pt p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hL : ∑ p ∈ univ.filter (fun p ↦ proj p = v), (if p = (r, c1) then (1 : ℕ) else 0) =
        if proj (r, c1) = v then 1 else 0 := by
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    have hR_sum : ∑ p ∈ univ.filter (fun p ↦ proj p = v), ∑ i : Fin 5, (if p = ep i then (1 : ℕ) else 0) =
        ∑ i : Fin 5, (if proj (ep i) = v then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hL, hR_sum] at hsum
    exact hsum
  -- Violation decrease in R
  have hviol_R : partViol φ' Prod.fst (FR ∪ KR) + 1 ≤ partViol φ Prod.fst (FR ∪ KR) := by
    unfold partViol
    have hle_all : ∀ v : ZMod n,
        (if v ∈ FR ∪ KR then negDeg φ' Prod.fst v else negDeg φ' Prod.fst v - 1) +
        (if v = r then 1 else 0) ≤
        (if v ∈ FR ∪ KR then negDeg φ Prod.fst v else negDeg φ Prod.fst v - 1) := by
      intro v
      have hfib := hneg_fiber Prod.fst v
      by_cases hvr : v = r
      · subst hvr
        have hzero : ∑ i : Fin 5, (if (ep i).1 = v then (1 : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ if_neg (hep_ne_r i)
        rw [if_pos rfl, hzero, add_zero] at hfib
        rw [if_pos rfl]
        split_ifs at hr_viol ⊢ <;> omega
      · rw [if_neg hvr, add_zero]
        by_cases hex : ∃ k : Fin 5, (ep k).1 = v
        · rcases hex with ⟨k, rfl⟩
          have hnotUR : (ep k).1 ∉ UR := hep_R_not k
          have hnotFK : (ep k).1 ∉ FR ∪ KR := fun h ↦ hnotUR (Finset.mem_union_left _ h)
          have hnd0 : negDeg φ Prod.fst (ep k).1 = 0 := by
            unfold negDeg partSum
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            have hpf : p.1 = (ep k).1 := (Finset.mem_filter.mp hp).2
            have hp0 : φ p = 0 := by
              by_contra hne
              have : (ep k).1 ∈ UR := Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hpf⟩)
              exact hnotUR this
            simp [negWt, hp0]
          have hsum1 : ∑ i : Fin 5, (if (ep i).1 = (ep k).1 then (1 : ℕ) else 0) = 1 := by
            have : ∀ i : Fin 5, (if (ep i).1 = (ep k).1 then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
              intro i; by_cases hik : i = k
              · subst hik; simp
              · rw [if_neg (fun h ↦ hik (hep_R_inj h)), if_neg hik]
            simp [this]
          rw [hnd0, hsum1] at hfib
          rw [if_neg hnotFK, if_neg hnotFK]
          omega
        · push Not at hex
          have hzero : ∑ i : Fin 5, (if (ep i).1 = v then (1 : ℕ) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ if_neg (hex i)
          rw [hzero, add_zero] at hfib
          split_ifs <;> omega
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset (ZMod n))) ↦ hle_all v
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  -- Generic non-increase for C, M, P
  have hviol_other : ∀ (proj : ZMod n × ZMod n → ZMod n) (FK U : Finset (ZMod n)) (k0 : Fin 5),
      FK ⊆ U →
      (∀ p, φ p ≠ 0 → proj p ∈ U) →
      proj (ep k0) = proj (r, c1) →
      proj (r, c1) ∈ U →
      (∀ i : Fin 5, i ≠ k0 → proj (ep i) ∉ U) →
      (∀ i j : Fin 5, i ≠ k0 → j ≠ k0 → proj (ep i) = proj (ep j) → i = j) →
      partViol φ' proj FK ≤ partViol φ proj FK := by
    intro proj FK U k0 hFKU hsuppU hk0 hrc1U hnotU hinjU
    unfold partViol
    apply Finset.sum_le_sum
    intro v _
    have hfib := hneg_fiber proj v
    by_cases hv0 : proj (r, c1) = v
    · have hsum1 : ∑ i : Fin 5, (if proj (ep i) = v then (1 : ℕ) else 0) = 1 := by
        have : ∀ i : Fin 5, (if proj (ep i) = v then (1 : ℕ) else 0) = if i = k0 then 1 else 0 := by
          intro i; by_cases hik : i = k0
          · subst hik; rw [if_pos (hk0.trans hv0), if_pos rfl]
          · rw [if_neg (fun h : proj (ep i) = v ↦ hnotU i hik (h.symm ▸ hv0 ▸ hrc1U)), if_neg hik]
        simp [this]
      rw [if_pos hv0, hsum1] at hfib
      split_ifs <;> omega
    · rw [if_neg hv0, add_zero] at hfib
      by_cases hex : ∃ k : Fin 5, k ≠ k0 ∧ proj (ep k) = v
      · rcases hex with ⟨k, hkk0, rfl⟩
        have hnotU_k : proj (ep k) ∉ U := hnotU k hkk0
        have hnotFK : proj (ep k) ∉ FK := fun h ↦ hnotU_k (hFKU h)
        have hnd0 : negDeg φ proj (proj (ep k)) = 0 := by
          unfold negDeg partSum
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hpf : proj p = proj (ep k) := (Finset.mem_filter.mp hp).2
          have hp0 : φ p = 0 := by
            by_contra hne
            exact hnotU_k (hpf ▸ hsuppU p hne)
          simp [negWt, hp0]
        have hsum1 : ∑ i : Fin 5, (if proj (ep i) = proj (ep k) then (1 : ℕ) else 0) = 1 := by
          have : ∀ i : Fin 5, (if proj (ep i) = proj (ep k) then (1 : ℕ) else 0) = if i = k then 1 else 0 := by
            intro i; by_cases hik : i = k
            · subst hik; simp
            · rw [if_neg ?_, if_neg hik]
              intro heq
              by_cases hik0 : i = k0
              · subst hik0; exact hnotU_k (heq ▸ hk0.symm ▸ hrc1U)
              · exact hik (hinjU i k hik0 hkk0 heq)
          simp [this]
        rw [hnd0, hsum1] at hfib
        rw [if_neg hnotFK, if_neg hnotFK]
        omega
      · push Not at hex
        have hzero : ∑ i : Fin 5, (if proj (ep i) = v then (1 : ℕ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ if_neg ?_
          intro heq
          by_cases hik0 : i = k0
          · subst hik0; exact hv0 (hk0.symm.trans heq)
          · exact hex i hik0 heq
        rw [hzero, add_zero] at hfib
        split_ifs <;> omega
  have hviol_C : partViol φ' Prod.snd (FC ∪ KC) ≤ partViol φ Prod.snd (FC ∪ KC) :=
    hviol_other Prod.snd (FC ∪ KC) UC 0 Finset.subset_union_left
      (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩))
      rfl hc1_in_UC hep_C_not hep_C_inj
  have hviol_M : partViol φ' dmZ (FM ∪ KM) ≤ partViol φ dmZ (FM ∪ KM) :=
    hviol_other dmZ (FM ∪ KM) UM 1 Finset.subset_union_left
      (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩))
      (by simp [ep, dipoleRowPos, dmZ]) hm1_in_UM hep_M_not hep_M_inj
  have hviol_P : partViol φ' dpZ (FP ∪ KP) ≤ partViol φ dpZ (FP ∪ KP) :=
    hviol_other dpZ (FP ∪ KP) UP 2 Finset.subset_union_left
      (fun p hp ↦ Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩))
      (by simp [ep, dipoleRowPos, dpZ]) hp1_in_UP hep_P_not hep_P_inj
  refine ⟨φ', hR', hC', hM', hP', hnorm', ?_⟩
  unfold totalViol
  omega

-- Symmetry equivalences: swapRC and diagT
private def swapRCEquiv (n : ℕ) : (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) :=
  Equiv.prodComm (ZMod n) (ZMod n)

private def negEquiv (n : ℕ) : ZMod n ≃ ZMod n := Equiv.neg (ZMod n)

private def diagTEquiv (n : ℕ) (i2 : ZMod n) (hi2 : (2 : ZMod n) * i2 = 1) :
    (ZMod n × ZMod n) ≃ (ZMod n × ZMod n) where
  toFun p := ((p.2 - p.1) * i2, (p.2 + p.1) * i2)
  invFun q := (q.2 - q.1, q.2 + q.1)
  left_inv p := by
    ext
    · linear_combination p.1 * hi2
    · linear_combination p.2 * hi2
  right_inv q := by
    ext
    · linear_combination q.1 * hi2
    · linear_combination q.2 * hi2

private def mulInv2Equiv (n : ℕ) (i2 : ZMod n) (hi2 : (2 : ZMod n) * i2 = 1) :
    ZMod n ≃ ZMod n where
  toFun x := x * i2
  invFun y := 2 * y
  left_inv x := by linear_combination x * hi2
  right_inv y := by linear_combination y * hi2

private lemma step_col {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n))
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n)
    (hviol : 0 < partViol φ Prod.snd (FC ∪ KC)) :
    ∃ φ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
      (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
      (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
      (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
      norm1Z φ' ≤ norm1Z φ + 8 ∧
      totalViol φ' FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
  let e := swapRCEquiv n
  let nf := negEquiv n
  let ψ := φ ∘ e
  let FM' := FM.map nf.symm.toEmbedding
  let KM' := KM.map nf.symm.toEmbedding
  have h1 : ∀ p, (e p).2 = p.1 := fun _ ↦ rfl
  have h2 : ∀ p, (e p).1 = p.2 := fun _ ↦ rfl
  have h3 : ∀ p, dmZ (e p) = nf (dmZ p) := fun p ↦ by simp [e, swapRCEquiv, nf, negEquiv, dmZ]
  have h4 : ∀ p, dpZ (e p) = dpZ p := fun p ↦ by simp [e, swapRCEquiv, dpZ, add_comm]
  have hmem_nf : ∀ (S : Finset (ZMod n)) (x : ZMod n), x ∈ S.map nf.symm.toEmbedding ↔ nf x ∈ S := by
    intro S x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hx; exact ⟨nf x, hx, nf.symm_apply_apply x⟩
  have hψR : ∀ r, partSum ψ Prod.fst r = if r ∈ KC then 1 else 0 := fun r ↦ by
    rw [partSum_comp_equiv φ e Prod.fst Prod.snd (Equiv.refl _) h1 r]; exact hC r
  have hψC : ∀ c, partSum ψ Prod.snd c = if c ∈ KR then 1 else 0 := fun c ↦ by
    rw [partSum_comp_equiv φ e Prod.snd Prod.fst (Equiv.refl _) h2 c]; exact hR c
  have hψM : ∀ m, partSum ψ dmZ m = if m ∈ KM' then 1 else 0 := fun m ↦ by
    rw [partSum_comp_equiv φ e dmZ dmZ nf h3 m, hM (nf m)]
    by_cases hm : nf m ∈ KM
    · rw [if_pos hm, if_pos ((hmem_nf KM m).mpr hm)]
    · rw [if_neg hm, if_neg (mt (hmem_nf KM m).mp hm)]
  have hψP : ∀ u, partSum ψ dpZ u = if u ∈ KP then 1 else 0 := fun u ↦ by
    rw [partSum_comp_equiv φ e dpZ dpZ (Equiv.refl _) h4 u]; exact hP u
  have hnorm_ψ : norm1Z ψ = norm1Z φ := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hroom_ψ : 4 * (FC.card + FR.card + FM'.card + FP.card +
      KC.card + KR.card + KM'.card + KP.card) + 12 * norm1Z ψ + 20 < n := by
    have hFM' : FM'.card = FM.card := Finset.card_map _
    have hKM' : KM'.card = KM.card := Finset.card_map _
    omega
  have hviol_ψ : 0 < partViol ψ Prod.fst (FC ∪ KC) := by
    have heq := partViol_comp_equiv φ e Prod.fst Prod.snd (Equiv.refl _) h1 (FC ∪ KC)
    have hmap : (FC ∪ KC).map (Equiv.refl (ZMod n)).symm.toEmbedding = FC ∪ KC := by
      ext x; simp
    rw [hmap] at heq
    rw [show ψ = φ ∘ e from rfl, heq]; exact hviol
  rcases step_row hodd FC FR FM' FP KC KR KM' KP ψ hψR hψC hψM hψP hroom_ψ hviol_ψ with
    ⟨ψ', hψ'R, hψ'C, hψ'M, hψ'P, hnorm', htv'⟩
  let φ' := ψ' ∘ e.symm
  have hφ'_comp : φ' ∘ e = ψ' := by funext p; simp [φ']
  refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have := partSum_comp_equiv φ' e Prod.snd Prod.fst (Equiv.refl _) h2 r
    rw [hφ'_comp, hψ'C r] at this; exact this.symm
  · intro c
    have := partSum_comp_equiv φ' e Prod.fst Prod.snd (Equiv.refl _) h1 c
    rw [hφ'_comp, hψ'R c] at this; exact this.symm
  · intro m
    have := partSum_comp_equiv φ' e dmZ dmZ nf h3 (nf.symm m)
    rw [hφ'_comp, hψ'M, nf.apply_symm_apply] at this
    rw [← this]
    by_cases hm : m ∈ KM
    · rw [if_pos hm, if_pos ((hmem_nf KM (nf.symm m)).mpr (by simpa using hm))]
    · rw [if_neg hm, if_neg (mt (hmem_nf KM (nf.symm m)).mp (by simpa using hm))]
  · intro u
    have := partSum_comp_equiv φ' e dpZ dpZ (Equiv.refl _) h4 u
    rw [hφ'_comp, hψ'P u] at this; exact this.symm
  · have h1' : norm1Z ψ' = norm1Z φ' := Fintype.sum_equiv e _ _ (fun p ↦ by simp [φ'])
    omega
  · have htv_eq : ∀ (g : ZMod n × ZMod n → ℤ),
        totalViol (g ∘ e) FC FR FM' FP KC KR KM' KP = totalViol g FR FC FM FP KR KC KM KP := by
      intro g
      unfold totalViol
      have e1 : partViol (g ∘ e) Prod.fst (FC ∪ KC) = partViol g Prod.snd (FC ∪ KC) := by
        simpa using partViol_comp_equiv g e Prod.fst Prod.snd (Equiv.refl _) h1 (FC ∪ KC)
      have e2 : partViol (g ∘ e) Prod.snd (FR ∪ KR) = partViol g Prod.fst (FR ∪ KR) := by
        simpa using partViol_comp_equiv g e Prod.snd Prod.fst (Equiv.refl _) h2 (FR ∪ KR)
      have e3 : partViol (g ∘ e) dmZ (FM' ∪ KM') = partViol g dmZ (FM ∪ KM) := by
        have hmap : FM' ∪ KM' = (FM ∪ KM).map nf.symm.toEmbedding := by
          ext x; simp [FM', KM']
        rw [hmap]
        exact partViol_comp_equiv g e dmZ dmZ nf h3 (FM ∪ KM)
      have e4 : partViol (g ∘ e) dpZ (FP ∪ KP) = partViol g dpZ (FP ∪ KP) := by
        simpa using partViol_comp_equiv g e dpZ dpZ (Equiv.refl _) h4 (FP ∪ KP)
      omega
    have hL := htv_eq φ'
    rw [hφ'_comp] at hL
    have hR_eq := htv_eq φ
    rw [← hL, ← hR_eq]; exact htv'

private lemma step_diag {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n))
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n)
    (hviol : 0 < partViol φ dmZ (FM ∪ KM) ∨ 0 < partViol φ dpZ (FP ∪ KP)) :
    ∃ φ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
      (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
      (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
      (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
      norm1Z φ' ≤ norm1Z φ + 8 ∧
      totalViol φ' FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
  rcases odd_two_mul_inv n hodd with ⟨i2, hi2⟩
  let e := diagTEquiv n i2 hi2
  let f2 := mulInv2Equiv n i2 hi2
  let ψ := φ ∘ e
  let FR' := FR.map f2.symm.toEmbedding
  let KR' := KR.map f2.symm.toEmbedding
  let FC' := FC.map f2.symm.toEmbedding
  let KC' := KC.map f2.symm.toEmbedding
  have h1 : ∀ p, dmZ (e p) = p.1 := fun p ↦ by simp [e, diagTEquiv, dmZ]; linear_combination p.1 * hi2
  have h2 : ∀ p, dpZ (e p) = p.2 := fun p ↦ by simp [e, diagTEquiv, dpZ]; linear_combination p.2 * hi2
  have h3 : ∀ p, (e p).1 = f2 (dmZ p) := fun p ↦ rfl
  have h4 : ∀ p, (e p).2 = f2 (dpZ p) := fun p ↦ rfl
  have hmem_f2 : ∀ (S : Finset (ZMod n)) (x : ZMod n), x ∈ S.map f2.symm.toEmbedding ↔ f2 x ∈ S := by
    intro S x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hx; exact ⟨f2 x, hx, f2.symm_apply_apply x⟩
  have hψR : ∀ r, partSum ψ Prod.fst r = if r ∈ KM then 1 else 0 := fun r ↦ by
    rw [partSum_comp_equiv φ e Prod.fst dmZ (Equiv.refl _) h1 r]; exact hM r
  have hψC : ∀ c, partSum ψ Prod.snd c = if c ∈ KP then 1 else 0 := fun c ↦ by
    rw [partSum_comp_equiv φ e Prod.snd dpZ (Equiv.refl _) h2 c]; exact hP c
  have hψM : ∀ m, partSum ψ dmZ m = if m ∈ KR' then 1 else 0 := fun m ↦ by
    rw [partSum_comp_equiv φ e dmZ Prod.fst f2 h3 m, hR (f2 m)]
    by_cases hm : f2 m ∈ KR
    · rw [if_pos hm, if_pos ((hmem_f2 KR m).mpr hm)]
    · rw [if_neg hm, if_neg (mt (hmem_f2 KR m).mp hm)]
  have hψP : ∀ u, partSum ψ dpZ u = if u ∈ KC' then 1 else 0 := fun u ↦ by
    rw [partSum_comp_equiv φ e dpZ Prod.snd f2 h4 u, hC (f2 u)]
    by_cases hu : f2 u ∈ KC
    · rw [if_pos hu, if_pos ((hmem_f2 KC u).mpr hu)]
    · rw [if_neg hu, if_neg (mt (hmem_f2 KC u).mp hu)]
  have hnorm_ψ : norm1Z ψ = norm1Z φ := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  have hroom_ψ : 4 * (FM.card + FP.card + FR'.card + FC'.card +
      KM.card + KP.card + KR'.card + KC'.card) + 12 * norm1Z ψ + 20 < n := by
    have hFR' : FR'.card = FR.card := Finset.card_map _
    have hFC' : FC'.card = FC.card := Finset.card_map _
    have hKR' : KR'.card = KR.card := Finset.card_map _
    have hKC' : KC'.card = KC.card := Finset.card_map _
    omega
  have hstep : ∃ ψ' : ZMod n × ZMod n → ℤ,
      (∀ r, partSum ψ' Prod.fst r = if r ∈ KM then 1 else 0) ∧
      (∀ c, partSum ψ' Prod.snd c = if c ∈ KP then 1 else 0) ∧
      (∀ m, partSum ψ' dmZ m = if m ∈ KR' then 1 else 0) ∧
      (∀ u, partSum ψ' dpZ u = if u ∈ KC' then 1 else 0) ∧
      norm1Z ψ' ≤ norm1Z ψ + 8 ∧
      totalViol ψ' FM FP FR' FC' KM KP KR' KC' + 1 ≤ totalViol ψ FM FP FR' FC' KM KP KR' KC' := by
    rcases hviol with hvM | hvP
    · have hψv : 0 < partViol ψ Prod.fst (FM ∪ KM) := by
        have heq := partViol_comp_equiv φ e Prod.fst dmZ (Equiv.refl _) h1 (FM ∪ KM)
        have hmap : (FM ∪ KM).map (Equiv.refl (ZMod n)).symm.toEmbedding = FM ∪ KM := by ext x; simp
        rw [hmap] at heq; rw [show ψ = φ ∘ e from rfl, heq]; exact hvM
      exact step_row hodd FM FP FR' FC' KM KP KR' KC' ψ hψR hψC hψM hψP hroom_ψ hψv
    · have hψv : 0 < partViol ψ Prod.snd (FP ∪ KP) := by
        have heq := partViol_comp_equiv φ e Prod.snd dpZ (Equiv.refl _) h2 (FP ∪ KP)
        have hmap : (FP ∪ KP).map (Equiv.refl (ZMod n)).symm.toEmbedding = FP ∪ KP := by ext x; simp
        rw [hmap] at heq; rw [show ψ = φ ∘ e from rfl, heq]; exact hvP
      exact step_col hodd FM FP FR' FC' KM KP KR' KC' ψ hψR hψC hψM hψP hroom_ψ hψv
  rcases hstep with ⟨ψ', hψ'R, hψ'C, hψ'M, hψ'P, hnorm', htv'⟩
  let φ' := ψ' ∘ e.symm
  have hφ'_comp : φ' ∘ e = ψ' := by funext p; simp [φ']
  refine ⟨φ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have := partSum_comp_equiv φ' e dmZ Prod.fst f2 h3 (f2.symm r)
    rw [hφ'_comp, hψ'M, f2.apply_symm_apply] at this
    rw [← this]
    by_cases hr : r ∈ KR
    · rw [if_pos hr, if_pos ((hmem_f2 KR (f2.symm r)).mpr (by simpa using hr))]
    · rw [if_neg hr, if_neg (mt (hmem_f2 KR (f2.symm r)).mp (by simpa using hr))]
  · intro c
    have := partSum_comp_equiv φ' e dpZ Prod.snd f2 h4 (f2.symm c)
    rw [hφ'_comp, hψ'P, f2.apply_symm_apply] at this
    rw [← this]
    by_cases hc : c ∈ KC
    · rw [if_pos hc, if_pos ((hmem_f2 KC (f2.symm c)).mpr (by simpa using hc))]
    · rw [if_neg hc, if_neg (mt (hmem_f2 KC (f2.symm c)).mp (by simpa using hc))]
  · intro m
    have := partSum_comp_equiv φ' e Prod.fst dmZ (Equiv.refl _) h1 m
    rw [hφ'_comp, hψ'R m] at this; exact this.symm
  · intro u
    have := partSum_comp_equiv φ' e Prod.snd dpZ (Equiv.refl _) h2 u
    rw [hφ'_comp, hψ'C u] at this; exact this.symm
  · have h1' : norm1Z ψ' = norm1Z φ' := Fintype.sum_equiv e _ _ (fun p ↦ by simp [φ'])
    omega
  · have htv_eq : ∀ (g : ZMod n × ZMod n → ℤ),
        totalViol (g ∘ e) FM FP FR' FC' KM KP KR' KC' = totalViol g FR FC FM FP KR KC KM KP := by
      intro g
      unfold totalViol
      have e1 : partViol (g ∘ e) Prod.fst (FM ∪ KM) = partViol g dmZ (FM ∪ KM) := by
        simpa using partViol_comp_equiv g e Prod.fst dmZ (Equiv.refl _) h1 (FM ∪ KM)
      have e2 : partViol (g ∘ e) Prod.snd (FP ∪ KP) = partViol g dpZ (FP ∪ KP) := by
        simpa using partViol_comp_equiv g e Prod.snd dpZ (Equiv.refl _) h2 (FP ∪ KP)
      have e3 : partViol (g ∘ e) dmZ (FR' ∪ KR') = partViol g Prod.fst (FR ∪ KR) := by
        have hmap : FR' ∪ KR' = (FR ∪ KR).map f2.symm.toEmbedding := by
          ext x; simp [FR', KR']
        rw [hmap]
        exact partViol_comp_equiv g e dmZ Prod.fst f2 h3 (FR ∪ KR)
      have e4 : partViol (g ∘ e) dpZ (FC' ∪ KC') = partViol g Prod.snd (FC ∪ KC) := by
        have hmap : FC' ∪ KC' = (FC ∪ KC).map f2.symm.toEmbedding := by
          ext x; simp [FC', KC']
        rw [hmap]
        exact partViol_comp_equiv g e dpZ Prod.snd f2 h4 (FC ∪ KC)
      omega
    have hL := htv_eq φ'
    rw [hφ'_comp] at hL
    have hR_eq := htv_eq φ
    rw [← hL, ← hR_eq]; exact htv'

private lemma elim_violations {n : ℕ} [NeZero n] (hodd : Odd n)
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) (N : ℕ)
    (hroomN : 40 * (FR.card + FC.card + FM.card + FP.card +
        KR.card + KC.card + KM.card + KP.card + 33 * N) + 200 < n) :
    ∀ k : ℕ, ∀ φ : ZMod n × ZMod n → ℤ,
      (∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0) →
      (∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0) →
      (∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0) →
      (∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0) →
      totalViol φ FR FC FM FP KR KC KM KP ≤ k →
      norm1Z φ + 8 * k ≤ 33 * N →
      ∃ φ' : ZMod n × ZMod n → ℤ,
        (∀ r, partSum φ' Prod.fst r = if r ∈ KR then 1 else 0) ∧
        (∀ c, partSum φ' Prod.snd c = if c ∈ KC then 1 else 0) ∧
        (∀ m, partSum φ' dmZ m = if m ∈ KM then 1 else 0) ∧
        (∀ u, partSum φ' dpZ u = if u ∈ KP then 1 else 0) ∧
        totalViol φ' FR FC FM FP KR KC KM KP = 0 ∧
        norm1Z φ' ≤ 33 * N := by
  intro k
  induction k with
  | zero =>
    intro φ hR hC hM hP hv hn
    exact ⟨φ, hR, hC, hM, hP, Nat.eq_zero_of_le_zero hv, by omega⟩
  | succ k ih =>
    intro φ hR hC hM hP hv hn
    by_cases h0 : totalViol φ FR FC FM FP KR KC KM KP = 0
    · exact ⟨φ, hR, hC, hM, hP, h0, by omega⟩
    · have hroom : 4 * (FR.card + FC.card + FM.card + FP.card +
          KR.card + KC.card + KM.card + KP.card) + 12 * norm1Z φ + 20 < n := by omega
      have hstep : ∃ φ1 : ZMod n × ZMod n → ℤ,
          (∀ r, partSum φ1 Prod.fst r = if r ∈ KR then 1 else 0) ∧
          (∀ c, partSum φ1 Prod.snd c = if c ∈ KC then 1 else 0) ∧
          (∀ m, partSum φ1 dmZ m = if m ∈ KM then 1 else 0) ∧
          (∀ u, partSum φ1 dpZ u = if u ∈ KP then 1 else 0) ∧
          norm1Z φ1 ≤ norm1Z φ + 8 ∧
          totalViol φ1 FR FC FM FP KR KC KM KP + 1 ≤ totalViol φ FR FC FM FP KR KC KM KP := by
        by_cases h1 : 0 < partViol φ Prod.fst (FR ∪ KR)
        · exact step_row hodd FR FC FM FP KR KC KM KP φ hR hC hM hP hroom h1
        · by_cases h2 : 0 < partViol φ Prod.snd (FC ∪ KC)
          · exact step_col hodd FR FC FM FP KR KC KM KP φ hR hC hM hP hroom h2
          · have h34 : 0 < partViol φ dmZ (FM ∪ KM) ∨ 0 < partViol φ dpZ (FP ∪ KP) := by
              unfold totalViol at h0; omega
            exact step_diag hodd FR FC FM FP KR KC KM KP φ hR hC hM hP hroom h34
      rcases hstep with ⟨φ1, hR1, hC1, hM1, hP1, hn1, hv1⟩
      exact ih φ1 hR1 hC1 hM1 hP1 (by omega) (by omega)

-- Extract M0 and M1 matchings from a zero-violation φ'
private lemma extract_matchings_Z {n : ℕ} [NeZero n]
    (FR FC FM FP KR KC KM KP : Finset (ZMod n)) (N : ℕ)
    (φ : ZMod n × ZMod n → ℤ)
    (hR : ∀ r, partSum φ Prod.fst r = if r ∈ KR then 1 else 0)
    (hC : ∀ c, partSum φ Prod.snd c = if c ∈ KC then 1 else 0)
    (hM : ∀ m, partSum φ dmZ m = if m ∈ KM then 1 else 0)
    (hP : ∀ u, partSum φ dpZ u = if u ∈ KP then 1 else 0)
    (hv0 : totalViol φ FR FC FM FP KR KC KM KP = 0)
    (hnorm : norm1Z φ ≤ 33 * N) :
    ∃ (WR WC WM WP : Finset (ZMod n)) (M0 M1 : Finset (ZMod n × ZMod n)),
      WR.card ≤ 33 * N ∧ WC.card = WR.card ∧ WM.card = WR.card ∧ WP.card = WR.card ∧
      Disjoint WR (FR ∪ KR) ∧ Disjoint WC (FC ∪ KC) ∧ Disjoint WM (FM ∪ KM) ∧ Disjoint WP (FP ∪ KP) ∧
      (∀ p ∈ M0, ∀ q ∈ M0, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dmZ p ≠ dmZ q ∧ dpZ p ≠ dpZ q) ∧
      M0.image Prod.fst = WR ∧ M0.image Prod.snd = WC ∧ M0.image dmZ = WM ∧ M0.image dpZ = WP ∧
      (∀ p ∈ M1, ∀ q ∈ M1, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dmZ p ≠ dmZ q ∧ dpZ p ≠ dpZ q) ∧
      M1.image Prod.fst = WR ∪ KR ∧ M1.image Prod.snd = WC ∪ KC ∧
      M1.image dmZ = WM ∪ KM ∧ M1.image dpZ = WP ∪ KP := by
  classical
  have hpart0 : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      partViol φ proj (F ∪ K) = 0 →
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) ∧ (∀ v, negDeg φ proj v ≤ 1) := by
    intro proj F K hp0
    have hzero : ∀ v : ZMod n, (if v ∈ F ∪ K then negDeg φ proj v else negDeg φ proj v - 1) = 0 := by
      intro v
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans (le_of_eq hp0))
    constructor
    · intro v hv; have := hzero v; rw [if_pos hv] at this; exact this
    · intro v; have := hzero v; split_ifs at this <;> omega
  have hR0 : partViol φ Prod.fst (FR ∪ KR) = 0 := by unfold totalViol at hv0; omega
  have hC0 : partViol φ Prod.snd (FC ∪ KC) = 0 := by unfold totalViol at hv0; omega
  have hM0_v : partViol φ dmZ (FM ∪ KM) = 0 := by unfold totalViol at hv0; omega
  have hP0 : partViol φ dpZ (FP ∪ KP) = 0 := by unfold totalViol at hv0; omega
  have hndR := hpart0 Prod.fst FR KR hR0
  have hndC := hpart0 Prod.snd FC KC hC0
  have hndM := hpart0 dmZ FM KM hM0_v
  have hndP := hpart0 dpZ FP KP hP0
  -- Relate posDeg and negDeg
  have hpart_bal : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      (∀ v, partSum φ proj v = if v ∈ K then 1 else 0) →
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) →
      (∀ v, negDeg φ proj v ≤ 1) →
      ∀ v, partSum (fun p ↦ posWt (φ p)) proj v =
        negDeg φ proj v + (if v ∈ K then 1 else 0) := by
    intro proj F K hsum _ _ v
    have hcast : ((partSum (fun p ↦ posWt (φ p)) proj v : ℕ) : ℤ) - ((negDeg φ proj v : ℕ) : ℤ) =
        partSum φ proj v := by
      unfold negDeg partSum
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      unfold posWt negWt; omega
    have hK := hsum v
    rw [← hcast] at hK
    by_cases hv : v ∈ K
    · rw [if_pos hv] at hK ⊢
      have hz : ((partSum (fun p ↦ posWt (φ p)) proj v : ℕ) : ℤ) = ((negDeg φ proj v + 1 : ℕ) : ℤ) := by
        push_cast; linear_combination hK
      exact Int.ofNat.inj hz
    · rw [if_neg hv] at hK ⊢
      have hz : ((partSum (fun p ↦ posWt (φ p)) proj v : ℕ) : ℤ) = ((negDeg φ proj v : ℕ) : ℤ) := by
        linear_combination hK
      rw [add_zero]; exact Int.ofNat.inj hz
  -- Define M0 and M1
  let M0 : Finset (ZMod n × ZMod n) := univ.filter fun p ↦ φ p < 0
  let M1 : Finset (ZMod n × ZMod n) := univ.filter fun p ↦ 0 < φ p
  -- Generic matching + image lemma for M0 and M1
  have hM0_prop : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) →
      (∀ v, negDeg φ proj v ≤ 1) →
      (∀ p ∈ M0, ∀ q ∈ M0, p ≠ q → proj p ≠ proj q) ∧
      Disjoint (M0.image proj) (F ∪ K) ∧
      (∀ v, v ∈ M0.image proj ↔ negDeg φ proj v = 1) := by
    intro proj F K hFK hle1
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq hpq hproj
      have hp_neg : 1 ≤ negWt (φ p) := by
        have := (Finset.mem_filter.mp hp).2; unfold negWt; omega
      have hq_neg : 1 ≤ negWt (φ q) := by
        have := (Finset.mem_filter.mp hq).2; unfold negWt; omega
      have h2 : 2 ≤ negDeg φ proj (proj p) := by
        unfold negDeg partSum
        have hsub : ({p, q} : Finset (ZMod n × ZMod n)) ⊆ univ.filter (fun x ↦ proj x = proj p) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hproj]
        calc 2 ≤ negWt (φ p) + negWt (φ q) := by omega
          _ = ∑ x ∈ ({p, q} : Finset (ZMod n × ZMod n)), negWt (φ x) := by
              rw [Finset.sum_pair hpq]
          _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), negWt (φ x) :=
              Finset.sum_le_sum_of_subset hsub
      have := hle1 (proj p); omega
    · rw [Finset.disjoint_left]
      intro v hv hvFK
      rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
      have hp_neg : 1 ≤ negWt (φ p) := by
        have := (Finset.mem_filter.mp hp).2; unfold negWt; omega
      have h1 : 1 ≤ negDeg φ proj (proj p) := by
        unfold negDeg partSum
        calc 1 ≤ negWt (φ p) := hp_neg
          _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), negWt (φ x) :=
            Finset.single_le_sum (f := fun x ↦ negWt (φ x)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
      have := hFK (proj p) hvFK; omega
    · intro v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        have hp_neg : 1 ≤ negWt (φ p) := by
          have := (Finset.mem_filter.mp hp).2; unfold negWt; omega
        have h1 : 1 ≤ negDeg φ proj (proj p) := by
          unfold negDeg partSum
          calc 1 ≤ negWt (φ p) := hp_neg
            _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), negWt (φ x) :=
              Finset.single_le_sum (f := fun x ↦ negWt (φ x)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        have := hle1 (proj p); omega
      · intro h1
        have hex : ∃ p ∈ univ.filter (fun x ↦ proj x = v), 0 < negWt (φ p) := by
          by_contra hall
          push Not at hall
          have h0 : negDeg φ proj v = 0 := by
            unfold negDeg partSum
            exact Finset.sum_eq_zero fun p hp ↦ Nat.eq_zero_of_le_zero (hall p hp)
          omega
        rcases hex with ⟨p, hp, hpos⟩
        refine Finset.mem_image.mpr ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
        simp only [M0, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold negWt at hpos; omega
  have hM1_prop : ∀ (proj : ZMod n × ZMod n → ZMod n) (F K : Finset (ZMod n)),
      (∀ v, partSum φ proj v = if v ∈ K then 1 else 0) →
      (∀ v ∈ F ∪ K, negDeg φ proj v = 0) →
      (∀ v, negDeg φ proj v ≤ 1) →
      (∀ p ∈ M1, ∀ q ∈ M1, p ≠ q → proj p ≠ proj q) ∧
      M1.image proj = M0.image proj ∪ K := by
    intro proj F K hsum hFK hle1
    have hbal := hpart_bal proj F K hsum hFK hle1
    have hpos_le1 : ∀ v, partSum (fun p ↦ posWt (φ p)) proj v ≤ 1 := by
      intro v
      have hb := hbal v
      by_cases hv : v ∈ K
      · have h0 := hFK v (Finset.mem_union_right _ hv); rw [if_pos hv, h0] at hb; omega
      · have h1 := hle1 v; rw [if_neg hv] at hb; omega
    have hM0_char := (hM0_prop proj F K hFK hle1).2.2
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq hproj
      have hp_pos : 1 ≤ posWt (φ p) := by
        have := (Finset.mem_filter.mp hp).2; unfold posWt; omega
      have hq_pos : 1 ≤ posWt (φ q) := by
        have := (Finset.mem_filter.mp hq).2; unfold posWt; omega
      have h2 : 2 ≤ partSum (fun x ↦ posWt (φ x)) proj (proj p) := by
        unfold partSum
        have hsub : ({p, q} : Finset (ZMod n × ZMod n)) ⊆ univ.filter (fun x ↦ proj x = proj p) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · simp [hproj]
        calc 2 ≤ posWt (φ p) + posWt (φ q) := by omega
          _ = ∑ x ∈ ({p, q} : Finset (ZMod n × ZMod n)), posWt (φ x) := by
              rw [Finset.sum_pair hpq]
          _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), posWt (φ x) :=
              Finset.sum_le_sum_of_subset hsub
      have := hpos_le1 (proj p); omega
    · ext v
      rw [Finset.mem_union, hM0_char v]
      have hb := hbal v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        have hp_pos : 1 ≤ posWt (φ p) := by
          have := (Finset.mem_filter.mp hp).2; unfold posWt; omega
        have h1 : 1 ≤ partSum (fun x ↦ posWt (φ x)) proj (proj p) := by
          unfold partSum
          calc 1 ≤ posWt (φ p) := hp_pos
            _ ≤ ∑ x ∈ univ.filter (fun x ↦ proj x = proj p), posWt (φ x) :=
              Finset.single_le_sum (f := fun x ↦ posWt (φ x)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩)
        by_cases hvK : proj p ∈ K
        · exact Or.inr hvK
        · rw [if_neg hvK] at hb
          have := hle1 (proj p)
          exact Or.inl (by omega)
      · intro hv
        have hpos1 : 1 ≤ partSum (fun x ↦ posWt (φ x)) proj v := by
          rcases hv with hnd1 | hvK
          · rw [hnd1] at hb; split_ifs at hb <;> omega
          · rw [if_pos hvK] at hb; omega
        have hex : ∃ p ∈ univ.filter (fun x ↦ proj x = v), 0 < posWt (φ p) := by
          by_contra hall
          push Not at hall
          have h0 : partSum (fun x ↦ posWt (φ x)) proj v = 0 := by
            unfold partSum
            exact Finset.sum_eq_zero fun p hp ↦ Nat.eq_zero_of_le_zero (hall p hp)
          omega
        rcases hex with ⟨p, hp, hpos⟩
        refine Finset.mem_image.mpr ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
        simp only [M1, Finset.mem_filter, Finset.mem_univ, true_and]
        unfold posWt at hpos; omega
  have hM0R := hM0_prop Prod.fst FR KR hndR.1 hndR.2
  have hM0C := hM0_prop Prod.snd FC KC hndC.1 hndC.2
  have hM0M := hM0_prop dmZ FM KM hndM.1 hndM.2
  have hM0P := hM0_prop dpZ FP KP hndP.1 hndP.2
  have hM1R := hM1_prop Prod.fst FR KR hR hndR.1 hndR.2
  have hM1C := hM1_prop Prod.snd FC KC hC hndC.1 hndC.2
  have hM1M := hM1_prop dmZ FM KM hM hndM.1 hndM.2
  have hM1P := hM1_prop dpZ FP KP hP hndP.1 hndP.2
  have hcard_eq : ∀ (proj : ZMod n × ZMod n → ZMod n),
      (∀ p ∈ M0, ∀ q ∈ M0, p ≠ q → proj p ≠ proj q) → (M0.image proj).card = M0.card := by
    intro proj hinj
    exact Finset.card_image_of_injOn fun p hp q hq h ↦ by
      by_contra hne; exact hinj p hp q hq hne h
  have hM0_card_le : M0.card ≤ 33 * N := by
    calc M0.card = ∑ p ∈ M0, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ M0, (φ p).natAbs := by
          apply Finset.sum_le_sum
          intro p hp
          have := (Finset.mem_filter.mp hp).2
          omega
      _ ≤ norm1Z φ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ ≤ 33 * N := hnorm
  refine ⟨M0.image Prod.fst, M0.image Prod.snd, M0.image dmZ, M0.image dpZ, M0, M1,
    ?_, ?_, ?_, ?_, hM0R.2.1, hM0C.2.1, hM0M.2.1, hM0P.2.1,
    fun p hp q hq hne ↦ ⟨hM0R.1 p hp q hq hne, hM0C.1 p hp q hq hne,
      hM0M.1 p hp q hq hne, hM0P.1 p hp q hq hne⟩,
    rfl, rfl, rfl, rfl,
    fun p hp q hq hne ↦ ⟨hM1R.1 p hp q hq hne, hM1C.1 p hp q hq hne,
      hM1M.1 p hp q hq hne, hM1P.1 p hp q hq hne⟩,
    hM1R.2, hM1C.2, hM1M.2, hM1P.2⟩
  · rw [hcard_eq Prod.fst hM0R.1]; exact hM0_card_le
  · rw [hcard_eq Prod.snd hM0C.1, hcard_eq Prod.fst hM0R.1]
  · rw [hcard_eq dmZ hM0M.1, hcard_eq Prod.fst hM0R.1]
  · rw [hcard_eq dpZ hM0P.1, hcard_eq Prod.fst hM0R.1]

-- Final H2 theorem matching H2Spec verbatim
theorem dipole_elim_H2 :
    ∀ (n N : ℕ) (FR FC KR KC : Finset (Fin n)) (FM FP KM KP : Finset (ZMod n)) (φ : Fin n × Fin n → ℤ),
      let dm (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) - (p.1.val : ZMod n)
      let dp (p : Fin n × Fin n) : ZMod n := (p.2.val : ZMod n) + (p.1.val : ZMod n)
      let isM (M : Finset (Fin n × Fin n)) :=
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q
      Odd n →
      (∀ r, ∑ c, φ (r, c) = if r ∈ KR then 1 else 0) →
      (∀ c, ∑ r, φ (r, c) = if c ∈ KC then 1 else 0) →
      (∀ m, ∑ p ∈ univ.filter (fun p ↦ dm p = m), φ p = if m ∈ KM then 1 else 0) →
      (∀ u, ∑ p ∈ univ.filter (fun p ↦ dp p = u), φ p = if u ∈ KP then 1 else 0) →
      ∑ p, (φ p).natAbs ≤ N →
      40 * (FR.card + FC.card + FM.card + FP.card + KR.card + KC.card + KM.card + KP.card + 33 * N) + 200 < n →
      ∃ (WR WC : Finset (Fin n)) (WM WP : Finset (ZMod n)) (M0 M1 : Finset (Fin n × Fin n)),
        WR.card ≤ 33 * N ∧ WC.card = WR.card ∧ WM.card = WR.card ∧ WP.card = WR.card ∧
        Disjoint WR (FR ∪ KR) ∧ Disjoint WC (FC ∪ KC) ∧ Disjoint WM (FM ∪ KM) ∧ Disjoint WP (FP ∪ KP) ∧
        isM M0 ∧ M0.image Prod.fst = WR ∧ M0.image Prod.snd = WC ∧ M0.image dm = WM ∧ M0.image dp = WP ∧
        isM M1 ∧ M1.image Prod.fst = WR ∪ KR ∧ M1.image Prod.snd = WC ∪ KC ∧
        M1.image dm = WM ∪ KM ∧ M1.image dp = WP ∪ KP := by
  intro n N FR FC KR KC FM FP KM KP φ dm dp isM hodd hR hC hM hP hnorm hroom
  have : NeZero n := ⟨by rcases hodd with ⟨t, rfl⟩; omega⟩
  let eqF := zmodFinEquiv n
  let eqP : (Fin n × Fin n) ≃ (ZMod n × ZMod n) := Equiv.prodCongr eqF eqF
  let φZ : ZMod n × ZMod n → ℤ := fun p ↦ φ (eqP.symm p)
  let FRZ := FR.map eqF.toEmbedding
  let FCZ := FC.map eqF.toEmbedding
  let KRZ := KR.map eqF.toEmbedding
  let KCZ := KC.map eqF.toEmbedding
  have hdm_eq : ∀ p : Fin n × Fin n, dmZ (eqP p) = dm p := fun _ ↦ rfl
  have hdp_eq : ∀ p : Fin n × Fin n, dpZ (eqP p) = dp p := fun _ ↦ rfl
  have hRZ : ∀ r, partSum φZ Prod.fst r = if r ∈ KRZ then 1 else 0 := by
    intro r
    rw [partSum_fst]
    have hsum : ∑ c : ZMod n, φZ (r, c) = ∑ c : Fin n, φ (eqF.symm r, c) := by
      refine (Fintype.sum_equiv eqF _ _ ?_).symm
      intro c; simp [φZ, eqP]
    rw [hsum, hR (eqF.symm r)]
    have hmem : eqF.symm r ∈ KR ↔ r ∈ KRZ := by
      simp only [KRZ, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨eqF.symm r, h, eqF.apply_symm_apply r⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    by_cases hr : r ∈ KRZ
    · rw [if_pos (hmem.mpr hr), if_pos hr]
    · rw [if_neg (mt hmem.mp hr), if_neg hr]
  have hCZ : ∀ c, partSum φZ Prod.snd c = if c ∈ KCZ then 1 else 0 := by
    intro c
    rw [partSum_snd]
    have hsum : ∑ r : ZMod n, φZ (r, c) = ∑ r : Fin n, φ (r, eqF.symm c) := by
      refine (Fintype.sum_equiv eqF _ _ ?_).symm
      intro r; simp [φZ, eqP]
    rw [hsum, hC (eqF.symm c)]
    have hmem : eqF.symm c ∈ KC ↔ c ∈ KCZ := by
      simp only [KCZ, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · intro h; exact ⟨eqF.symm c, h, eqF.apply_symm_apply c⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    by_cases hc : c ∈ KCZ
    · rw [if_pos (hmem.mpr hc), if_pos hc]
    · rw [if_neg (mt hmem.mp hc), if_neg hc]
  have hMZ : ∀ m, partSum φZ dmZ m = if m ∈ KM then 1 else 0 := by
    intro m
    unfold partSum
    have hsum : ∑ p ∈ univ.filter (fun p ↦ dmZ p = m), φZ p =
        ∑ q ∈ univ.filter (fun q ↦ dm q = m), φ q := by
      refine Finset.sum_nbij (fun p ↦ eqP.symm p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hdm_eq, eqP.apply_symm_apply, hp]
      · intro a _ b _ h; exact eqP.symm.injective h
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨eqP q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdm_eq, hq]⟩), eqP.symm_apply_apply q⟩
      · intro _ _; rfl
    rw [hsum, hM m]
  have hPZ : ∀ u, partSum φZ dpZ u = if u ∈ KP then 1 else 0 := by
    intro u
    unfold partSum
    have hsum : ∑ p ∈ univ.filter (fun p ↦ dpZ p = u), φZ p =
        ∑ q ∈ univ.filter (fun q ↦ dp q = u), φ q := by
      refine Finset.sum_nbij (fun p ↦ eqP.symm p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hdp_eq, eqP.apply_symm_apply, hp]
      · intro a _ b _ h; exact eqP.symm.injective h
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨eqP q, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hdp_eq, hq]⟩), eqP.symm_apply_apply q⟩
      · intro _ _; rfl
    rw [hsum, hP u]
  have hnormZ : norm1Z φZ ≤ N := by
    have heq : norm1Z φZ = ∑ p : Fin n × Fin n, (φ p).natAbs :=
      (Fintype.sum_equiv eqP _ _ (fun p ↦ by simp [φZ])).symm
    omega
  have hroomZ : 40 * (FRZ.card + FCZ.card + FM.card + FP.card +
      KRZ.card + KCZ.card + KM.card + KP.card + 33 * N) + 200 < n := by
    have h1 : FRZ.card = FR.card := Finset.card_map _
    have h2 : FCZ.card = FC.card := Finset.card_map _
    have h3 : KRZ.card = KR.card := Finset.card_map _
    have h4 : KCZ.card = KC.card := Finset.card_map _
    omega
  have htv_le : totalViol φZ FRZ FCZ FM FP KRZ KCZ KM KP ≤ 4 * N := by
    have := totalViol_le_four_norm1 φZ FRZ FCZ FM FP KRZ KCZ KM KP; omega
  rcases elim_violations hodd FRZ FCZ FM FP KRZ KCZ KM KP N hroomZ (4 * N) φZ
      hRZ hCZ hMZ hPZ htv_le (by omega) with ⟨φZ', hRZ', hCZ', hMZ', hPZ', hv0', hnorm'⟩
  rcases extract_matchings_Z FRZ FCZ FM FP KRZ KCZ KM KP N φZ' hRZ' hCZ' hMZ' hPZ' hv0' hnorm' with
    ⟨WRZ, WCZ, WM, WP, M0Z, M1Z, hWRc, hWCc, hWMc, hWPc,
     hdisR, hdisC, hdisM, hdisP,
     hM0_m, hM0R, hM0C, hM0M, hM0P,
     hM1_m, hM1R, hM1C, hM1M, hM1P⟩
  let WR := WRZ.map eqF.symm.toEmbedding
  let WC := WCZ.map eqF.symm.toEmbedding
  let M0 := M0Z.map eqP.symm.toEmbedding
  let M1 := M1Z.map eqP.symm.toEmbedding
  have himg_fst : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image Prod.fst = (S.image Prod.fst).map eqF.symm.toEmbedding := by
    intro S; ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q.1, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, rfl⟩
  have himg_snd : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image Prod.snd = (S.image Prod.snd).map eqF.symm.toEmbedding := by
    intro S; ext x
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q.2, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨c, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, rfl⟩
  have himg_dm : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image dm = S.image dmZ := by
    intro S; ext m
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by rw [← hdm_eq, eqP.apply_symm_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, by rw [← hdm_eq, eqP.apply_symm_apply]⟩
  have himg_dp : ∀ S : Finset (ZMod n × ZMod n),
      (S.map eqP.symm.toEmbedding).image dp = S.image dpZ := by
    intro S; ext u
    simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, by rw [← hdp_eq, eqP.apply_symm_apply]⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨eqP.symm q, ⟨q, hq, rfl⟩, by rw [← hdp_eq, eqP.apply_symm_apply]⟩
  have hpull_isM : ∀ S : Finset (ZMod n × ZMod n),
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dmZ p ≠ dmZ q ∧ dpZ p ≠ dpZ q) →
      isM (S.map eqP.symm.toEmbedding) := by
    intro S hS p hp q hq hpq
    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    have hne' : p' ≠ q' := fun h ↦ hpq (by rw [h])
    have h4 := hS p' hp' q' hq' hne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact h4.1 (eqF.symm.injective h)
    · intro h; exact h4.2.1 (eqF.symm.injective h)
    · intro h; exact h4.2.2.1 (by rw [← eqP.apply_symm_apply p', ← eqP.apply_symm_apply q', hdm_eq, hdm_eq]; exact h)
    · intro h; exact h4.2.2.2 (by rw [← eqP.apply_symm_apply p', ← eqP.apply_symm_apply q', hdp_eq, hdp_eq]; exact h)
  have hmap_union : ∀ (A : Finset (ZMod n)) (B : Finset (Fin n)),
      (A ∪ B.map eqF.toEmbedding).map eqF.symm.toEmbedding = A.map eqF.symm.toEmbedding ∪ B := by
    intro A B; ext x
    simp only [Finset.mem_map, Finset.mem_union, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨z, hz | ⟨y, hy, rfl⟩, rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr (by simpa using hy)
    · rintro (⟨z, hz, rfl⟩ | hx)
      · exact ⟨z, Or.inl hz, rfl⟩
      · exact ⟨eqF x, Or.inr ⟨x, hx, rfl⟩, eqF.symm_apply_apply x⟩
  refine ⟨WR, WC, WM, WP, M0, M1, ?_, ?_, ?_, ?_, ?_, ?_, hdisM, hdisP,
    hpull_isM M0Z hM0_m, ?_, ?_, ?_, ?_,
    hpull_isM M1Z hM1_m, ?_, ?_, ?_, ?_⟩
  · simpa [WR] using hWRc
  · simp [WR, WC, hWCc]
  · simp [WR, hWMc]
  · simp [WR, hWPc]
  · rw [Finset.disjoint_left]
    intro x hx hxFK
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    have hzFK : z ∈ FRZ ∪ KRZ := by
      rcases Finset.mem_union.mp hxFK with h | h
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
    exact Finset.disjoint_left.mp hdisR hz hzFK
  · rw [Finset.disjoint_left]
    intro x hx hxFK
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    have hzFK : z ∈ FCZ ∪ KCZ := by
      rcases Finset.mem_union.mp hxFK with h | h
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨eqF.symm z, h, eqF.apply_symm_apply z⟩)
    exact Finset.disjoint_left.mp hdisC hz hzFK
  · rw [himg_fst, hM0R]
  · rw [himg_snd, hM0C]
  · rw [himg_dm, hM0M]
  · rw [himg_dp, hM0P]
  · rw [himg_fst, hM1R]; exact hmap_union WRZ KR
  · rw [himg_snd, hM1C]; exact hmap_union WCZ KC
  · rw [himg_dm, hM1M]
  · rw [himg_dp, hM1P]

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2


theorem omaChildProof1 :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2.dipole_elim_H2

end

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2 :=
  OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.main _root_.omaChildProof0 _root_.omaChildProof1
