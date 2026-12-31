-- Credit: @GusEllerm
import OMAReductions.R_mo_143656_R3

open Finset

namespace Mo143656H1

variable {n : ℕ}

private def adj (K : Fin 3 → Fin n → Fin n) (v w : Fin n) : Prop :=
  v ≠ w ∧ ∃ i : Fin 3, K i v = K i w

private instance (K : Fin 3 → Fin n → Fin n) : DecidableRel (adj K) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ ∃ _i : Fin 3, _))

private lemma adj_symm (K : Fin 3 → Fin n → Fin n) {v w : Fin n} (h : adj K v w) :
    adj K w v :=
  ⟨h.1.symm, h.2.imp fun _ hi => hi.symm⟩

private lemma adj_irrefl (K : Fin 3 → Fin n → Fin n) (v : Fin n) : ¬ adj K v v :=
  fun h => h.1 rfl

private def nbrs (K : Fin 3 → Fin n → Fin n) (S : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  S.filter (fun w => adj K v w)

private def Proper (K : Fin 3 → Fin n → Fin n) (S : Finset (Fin n)) (c : Fin n → Fin 4) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, adj K v w → c v ≠ c w

private lemma exists_unused_color {s : Finset (Fin 4)} (hs : s.card < 4) :
    ∃ k : Fin 4, k ∉ s := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset (Fin 4)) ⊆ s := fun x _ => h x
  have hc := card_le_card hsub
  simp at hc
  omega

private lemma layer_deg_sum (S : Finset (Fin n)) (f : Fin n → Fin n)
    (h3 : ∀ v, (univ.filter (fun w => f w = f v)).card ≤ 3)
    (huniq : ∀ v w, 3 ≤ (univ.filter (fun u => f u = f v)).card →
      3 ≤ (univ.filter (fun u => f u = f w)).card → f v = f w)
    (hS3 : 3 ≤ S.card) :
    ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ f v = f w)).card ≤ 6 + 2 * ((S.card - 3) / 2) := by
  have hfib : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ f v = f w)).card =
      (S.filter (fun w => f w = f v)).card - 1 := by
    intro v hv
    have hset : S.filter (fun w => v ≠ w ∧ f v = f w) = (S.filter (fun w => f w = f v)).erase v := by
      ext w; simp [and_left_comm, eq_comm]
    have hv' : v ∈ S.filter (fun w => f w = f v) := mem_filter.mpr ⟨hv, rfl⟩
    rw [hset, card_erase_of_mem hv']
  rw [sum_congr rfl hfib]
  have hgroup : ∑ v ∈ S, ((S.filter (fun w => f w = f v)).card - 1) =
      ∑ a ∈ S.image f, (S.filter (fun w => f w = a)).card * ((S.filter (fun w => f w = a)).card - 1) := by
    rw [← sum_fiberwise_of_maps_to (g := f) (fun v hv => mem_image_of_mem f hv)]
    refine sum_congr rfl fun a _ => ?_
    have hconst : ∀ v ∈ S.filter (fun w => f w = a),
        (S.filter (fun w => f w = f v)).card - 1 = (S.filter (fun w => f w = a)).card - 1 := by
      intro v hv; rw [(mem_filter.mp hv).2]
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
  rw [hgroup]
  have hsum_card : ∑ a ∈ S.image f, (S.filter (fun w => f w = a)).card = S.card := by
    simpa using card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
      (fun v hv => mem_image_of_mem f hv) |>.symm
  have hle3 : ∀ a ∈ S.image f, (S.filter (fun w => f w = a)).card ≤ 3 := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := mem_image.mp ha
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (h3 v)
  by_cases hex : ∃ a₀ ∈ S.image f, (S.filter (fun w => f w = a₀)).card = 3
  · obtain ⟨a₀, ha₀, hc₀⟩ := hex
    obtain ⟨v₀, _, rfl⟩ := mem_image.mp ha₀
    have hother : ∀ a ∈ (S.image f).erase (f v₀), (S.filter (fun w => f w = a)).card ≤ 2 := by
      intro a ha
      have hne : a ≠ f v₀ := (mem_erase.mp ha).1
      have him : a ∈ S.image f := (mem_erase.mp ha).2
      obtain ⟨v, _, rfl⟩ := mem_image.mp him
      by_contra hgt
      push Not at hgt
      have h1 : 3 ≤ (univ.filter (fun u => f u = f v)).card :=
        le_trans hgt (card_le_card (filter_subset_filter _ (subset_univ S)))
      have h2 : 3 ≤ (univ.filter (fun u => f u = f v₀)).card :=
        le_trans (by omega) (card_le_card (filter_subset_filter _ (subset_univ S)))
      exact hne (huniq v v₀ h1 h2)
    have hterm : ∀ a ∈ (S.image f).erase (f v₀),
        (S.filter (fun w => f w = a)).card * ((S.filter (fun w => f w = a)).card - 1) =
        2 * ((S.filter (fun w => f w = a)).card / 2) := by
      intro a ha
      have := hother a ha
      interval_cases (S.filter (fun w => f w = a)).card <;> decide
    have hrest_sum : ∑ a ∈ (S.image f).erase (f v₀), (S.filter (fun w => f w = a)).card = S.card - 3 := by
      have hadd := add_sum_erase (S.image f) (fun a => (S.filter (fun w => f w = a)).card) ha₀
      rw [hc₀, hsum_card] at hadd
      omega
    have hsplit := add_sum_erase (S.image f)
      (fun a => (S.filter (fun w => f w = a)).card * ((S.filter (fun w => f w = a)).card - 1)) ha₀
    rw [← hsplit, hc₀, sum_congr rfl hterm, ← mul_sum]
    have hle_rest : 2 * ∑ a ∈ (S.image f).erase (f v₀), (S.filter (fun w => f w = a)).card / 2 ≤
        ∑ a ∈ (S.image f).erase (f v₀), (S.filter (fun w => f w = a)).card := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => Nat.mul_div_le _ 2
    rw [hrest_sum] at hle_rest
    omega
  · push Not at hex
    have hle2 : ∀ a ∈ S.image f, (S.filter (fun w => f w = a)).card ≤ 2 := by
      intro a ha
      have h1 := hle3 a ha
      have h2 := hex a ha
      omega
    have hterm : ∀ a ∈ S.image f,
        (S.filter (fun w => f w = a)).card * ((S.filter (fun w => f w = a)).card - 1) ≤
        (S.filter (fun w => f w = a)).card := by
      intro a ha
      have := hle2 a ha
      interval_cases (S.filter (fun w => f w = a)).card <;> decide
    have hle := (sum_le_sum hterm).trans hsum_card.le
    omega

private lemma total_deg_sum (K : Fin 3 → Fin n → Fin n) (S : Finset (Fin n))
    (hK : ∀ i, (∀ v, (univ.filter (fun w => K i w = K i v)).card ≤ 3) ∧
      (∀ v w, 3 ≤ (univ.filter (fun u => K i u = K i v)).card →
        3 ≤ (univ.filter (fun u => K i u = K i w)).card → K i v = K i w))
    (hS3 : 3 ≤ S.card) :
    ∑ v ∈ S, (nbrs K S v).card ≤ 3 * (6 + 2 * ((S.card - 3) / 2)) := by
  have hle : ∀ v ∈ S, (nbrs K S v).card ≤ ∑ i : Fin 3, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card := by
    intro v _
    have hsub : nbrs K S v ⊆ (univ : Finset (Fin 3)).biUnion (fun i => S.filter (fun w => v ≠ w ∧ K i v = K i w)) := by
      intro w hw
      obtain ⟨hwS, hne, i, hi⟩ := mem_filter.mp hw
      exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hwS, hne, hi⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  calc ∑ v ∈ S, (nbrs K S v).card
      ≤ ∑ v ∈ S, ∑ i : Fin 3, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card := sum_le_sum hle
    _ = ∑ i : Fin 3, ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card := sum_comm
    _ ≤ ∑ _i : Fin 3, (6 + 2 * ((S.card - 3) / 2)) :=
        sum_le_sum fun i _ => layer_deg_sum S (K i) (hK i).1 (hK i).2 hS3
    _ = 3 * (6 + 2 * ((S.card - 3) / 2)) := by simp

private lemma no_K5 (K : Fin 3 → Fin n → Fin n)
    (hinj : Function.Injective (fun v i => K i v))
    (hK : ∀ i, (∀ v, (univ.filter (fun w => K i w = K i v)).card ≤ 3) ∧
      (∀ v w, 3 ≤ (univ.filter (fun u => K i u = K i v)).card →
        3 ≤ (univ.filter (fun u => K i u = K i w)).card → K i v = K i w))
    (S : Finset (Fin n)) (hS : S.card = 5)
    (hclique : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → adj K v w) : False := by
  have hlayer_le8 : ∀ i : Fin 3, ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card ≤ 8 := by
    intro i
    have h := layer_deg_sum S (K i) (hK i).1 (hK i).2 (by omega)
    rw [hS] at h; omega
  have hsum20 : 20 ≤ ∑ i : Fin 3, ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card := by
    have h1 : ∀ v ∈ S, 4 ≤ (nbrs K S v).card := by
      intro v hv
      have heq : nbrs K S v = S.erase v := by
        ext w; simp only [nbrs, mem_filter, mem_erase]
        exact ⟨fun ⟨hw, hne, _⟩ => ⟨hne.symm, hw⟩, fun ⟨hne, hw⟩ => ⟨hw, hclique v hv w hw hne.symm⟩⟩
      rw [heq, card_erase_of_mem hv, hS]
    have h2 : 20 ≤ ∑ v ∈ S, (nbrs K S v).card := by
      calc 20 = ∑ _v ∈ S, 4 := by simp [hS]
        _ ≤ ∑ v ∈ S, (nbrs K S v).card := sum_le_sum h1
    have h3 : ∑ v ∈ S, (nbrs K S v).card ≤ ∑ i : Fin 3, ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      have hsub : nbrs K S v ⊆ (univ : Finset (Fin 3)).biUnion (fun i => S.filter (fun w => v ≠ w ∧ K i v = K i w)) := by
        intro w hw
        obtain ⟨hwS, hne, i, hi⟩ := mem_filter.mp hw
        exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hwS, hne, hi⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    exact h2.trans h3
  have hex_i0 : ∃ i₀ : Fin 3, 7 ≤ ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i₀ v = K i₀ w)).card := by
    by_contra h
    push Not at h
    have hle18 : ∑ i : Fin 3, ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i v = K i w)).card ≤ 18 := by
      calc _ ≤ ∑ _i : Fin 3, 6 := sum_le_sum fun i _ => Nat.le_of_lt_succ (h i)
        _ = 18 := by simp
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have hex_t : ∃ a₀ ∈ S.image (K i₀), (S.filter (fun w => K i₀ w = a₀)).card = 3 := by
    by_contra h
    push Not at h
    have hle2 : ∀ a ∈ S.image (K i₀), (S.filter (fun w => K i₀ w = a)).card ≤ 2 := by
      intro a ha
      obtain ⟨v, _, rfl⟩ := mem_image.mp ha
      have h3 := (card_le_card (filter_subset_filter _ (subset_univ S))).trans ((hK i₀).1 v)
      have hne := h (K i₀ v) ha
      omega
    have hle5 : ∑ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i₀ v = K i₀ w)).card ≤ 5 := by
      have hfib : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ K i₀ v = K i₀ w)).card ≤ 1 := by
        intro v hv
        have hset : S.filter (fun w => v ≠ w ∧ K i₀ v = K i₀ w) = (S.filter (fun w => K i₀ w = K i₀ v)).erase v := by
          ext w; simp [and_left_comm, eq_comm]
        have hv' : v ∈ S.filter (fun w => K i₀ w = K i₀ v) := mem_filter.mpr ⟨hv, rfl⟩
        rw [hset, card_erase_of_mem hv']
        have := hle2 (K i₀ v) (mem_image_of_mem _ hv)
        omega
      calc _ ≤ ∑ _v ∈ S, 1 := sum_le_sum hfib
        _ = 5 := by simp [hS]
    omega
  obtain ⟨a₀, _, hTcard⟩ := hex_t
  set T := S.filter (fun w => K i₀ w = a₀)
  set P := S \ T
  have hTsub : T ⊆ S := filter_subset _ _
  have hPcard : P.card = 2 := by rw [card_sdiff_of_subset hTsub, hS, hTcard]
  obtain ⟨p, q, hpq, hPeq⟩ := card_eq_two.mp hPcard
  have hpP : p ∈ P := by rw [hPeq]; simp
  have hqP : q ∈ P := by rw [hPeq]; simp
  have hpS : p ∈ S := (mem_sdiff.mp hpP).1
  have hqS : q ∈ S := (mem_sdiff.mp hqP).1
  have hpT : K i₀ p ≠ a₀ := fun h => (mem_sdiff.mp hpP).2 (mem_filter.mpr ⟨hpS, h⟩)
  have hqT : K i₀ q ≠ a₀ := fun h => (mem_sdiff.mp hqP).2 (mem_filter.mpr ⟨hqS, h⟩)
  -- The other two coordinates i₁, i₂ ≠ i₀
  have hother2 : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₁ ≠ i₂ ∧ ∀ i : Fin 3, i = i₀ ∨ i = i₁ ∨ i = i₂ := by
    fin_cases i₀
    · exact ⟨1, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, fun i => by fin_cases i <;> decide⟩
  obtain ⟨i₁, i₂, h10, h20, h12, hall⟩ := hother2
  -- For any j ≠ i₀, cross-pairs covered by j have count ≤ 3, with equality forcing K j p ≠ K j q
  let A (j : Fin 3) := T.filter (fun y => K j y = K j p)
  let B (j : Fin 3) := T.filter (fun y => K j y = K j q)
  have hcross_le : ∀ j : Fin 3, (A j).card + (B j).card ≤ 3 ∧
      ((A j).card + (B j).card = 3 → K j p ≠ K j q ∧ Disjoint (A j) (B j) ∧ A j ∪ B j = T) := by
    intro j
    by_cases heq : K j p = K j q
    · have hAB : A j = B j := by simp only [A, B, heq]
      have hsub : insert p (insert q (A j)) ⊆ univ.filter (fun w => K j w = K j p) := by
        intro w hw
        simp only [mem_insert, mem_filter, mem_univ, true_and] at hw ⊢
        rcases hw with rfl | rfl | hw
        · rfl
        · exact heq.symm
        · exact (mem_filter.mp hw).2
      have hpA : p ∉ A j := fun h => hpT (mem_filter.mp (mem_filter.mp h).1).2
      have hqA : q ∉ A j := fun h => hqT (mem_filter.mp (mem_filter.mp h).1).2
      have hle3 := (card_le_card hsub).trans ((hK j).1 p)
      rw [card_insert_of_notMem (by simp [hpq, hpA]), card_insert_of_notMem hqA] at hle3
      rw [hAB] at *
      exact ⟨by omega, fun h => by omega⟩
    · have hdisj : Disjoint (A j) (B j) := by
        rw [disjoint_left]
        intro y hyA hyB
        exact heq ((mem_filter.mp hyA).2.symm.trans (mem_filter.mp hyB).2)
      have hsub : A j ∪ B j ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
      have hle : (A j).card + (B j).card ≤ 3 := by
        rw [← card_union_of_disjoint hdisj]
        exact (card_le_card hsub).trans hTcard.le
      refine ⟨hle, fun h3 => ⟨heq, hdisj, ?_⟩⟩
      exact eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdisj, h3, hTcard])
  -- Every y ∈ T is adjacent to p and q in i₁ or i₂
  have hcov_p : T ⊆ A i₁ ∪ A i₂ := by
    intro y hy
    have hyS : y ∈ S := hTsub hy
    have hpy : p ≠ y := fun h => hpT (h ▸ (mem_filter.mp hy).2)
    obtain ⟨_, i, hi⟩ := hclique p hpS y hyS hpy
    rcases hall i with rfl | rfl | rfl
    · exact absurd (hi.trans (mem_filter.mp hy).2) hpT
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hi.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, hi.symm⟩)
  have hcov_q : T ⊆ B i₁ ∪ B i₂ := by
    intro y hy
    have hyS : y ∈ S := hTsub hy
    have hqy : q ≠ y := fun h => hqT (h ▸ (mem_filter.mp hy).2)
    obtain ⟨_, i, hi⟩ := hclique q hqS y hyS hqy
    rcases hall i with rfl | rfl | rfl
    · exact absurd (hi.trans (mem_filter.mp hy).2) hqT
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hi.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, hi.symm⟩)
  have hp3 : 3 ≤ (A i₁).card + (A i₂).card := by
    rw [← hTcard]; exact (card_le_card hcov_p).trans (card_union_le _ _)
  have hq3 : 3 ≤ (B i₁).card + (B i₂).card := by
    rw [← hTcard]; exact (card_le_card hcov_q).trans (card_union_le _ _)
  have h1le := (hcross_le i₁).1
  have h2le := (hcross_le i₂).1
  have h1eq : (A i₁).card + (B i₁).card = 3 := by omega
  have h2eq : (A i₂).card + (B i₂).card = 3 := by omega
  obtain ⟨_, hdisj1, hunion1⟩ := (hcross_le i₁).2 h1eq
  obtain ⟨_, hdisj2, hunion2⟩ := (hcross_le i₂).2 h2eq
  -- Also A i₁ and A i₂ must be disjoint (since |A i₁| + |A i₂| = 3 = |T| and T ⊆ A i₁ ∪ A i₂)!
  have hp_eq : (A i₁).card + (A i₂).card = 3 := by omega
  have hq_eq : (B i₁).card + (B i₂).card = 3 := by omega
  have hA1_eq_B2 : A i₁ = B i₂ := by
    have hA_disj : Disjoint (A i₁) (A i₂) := by
      have hu : (A i₁ ∪ A i₂).card = 3 := le_antisymm
        ((card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hTcard.le)
        (hTcard ▸ card_le_card hcov_p)
      have hint := card_union_add_card_inter (A i₁) (A i₂)
      have h0 : (A i₁ ∩ A i₂).card = 0 := by omega
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    ext y
    constructor
    · intro hy
      have hyT : y ∈ T := (mem_filter.mp hy).1
      have hny : y ∉ A i₂ := disjoint_left.mp hA_disj hy
      have hyu : y ∈ A i₂ ∪ B i₂ := hunion2.symm ▸ hyT
      exact (mem_union.mp hyu).resolve_left hny
    · intro hy
      have hyT : y ∈ T := (mem_filter.mp hy).1
      have hB_disj : Disjoint (B i₁) (B i₂) := by
        have hu : (B i₁ ∪ B i₂).card = 3 := le_antisymm
          ((card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hTcard.le)
          (hTcard ▸ card_le_card hcov_q)
        have hint := card_union_add_card_inter (B i₁) (B i₂)
        have h0 : (B i₁ ∩ B i₂).card = 0 := by omega
        exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
      have hny : y ∉ B i₁ := disjoint_right.mp hB_disj hy
      have hyu : y ∈ A i₁ ∪ B i₁ := hunion1.symm ▸ hyT
      exact (mem_union.mp hyu).resolve_right hny
  have hB1_eq_A2 : B i₁ = A i₂ := by
    have hdisj_sub : A i₁ ∪ B i₁ = A i₂ ∪ B i₂ := hunion1.trans hunion2.symm
    ext y
    constructor
    · intro hy
      have hyT : y ∈ T := (mem_filter.mp hy).1
      have hny : y ∉ B i₂ := by rw [← hA1_eq_B2]; exact disjoint_right.mp hdisj1 hy
      exact (mem_union.mp (hunion2.symm ▸ hyT)).resolve_right hny
    · intro hy
      have hyT : y ∈ T := (mem_filter.mp hy).1
      have hny : y ∉ A i₁ := by rw [hA1_eq_B2]; exact disjoint_left.mp hdisj2 hy
      exact (mem_union.mp (hunion1.symm ▸ hyT)).resolve_left hny
  -- Either |A i₁| ≥ 2 or |B i₁| ≥ 2; pick two distinct elements in that set
  have hex_pair : ∃ y₁ ∈ T, ∃ y₂ ∈ T, y₁ ≠ y₂ ∧ K i₁ y₁ = K i₁ y₂ ∧ K i₂ y₁ = K i₂ y₂ := by
    by_cases hA2 : 2 ≤ (A i₁).card
    · obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.mp (by omega : 1 < (A i₁).card)
      refine ⟨y₁, (mem_filter.mp hy₁).1, y₂, (mem_filter.mp hy₂).1, hne, ?_, ?_⟩
      · exact (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm
      · rw [hA1_eq_B2] at hy₁ hy₂
        exact (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm
    · have hB2 : 2 ≤ (B i₁).card := by omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.mp (by omega : 1 < (B i₁).card)
      refine ⟨y₁, (mem_filter.mp hy₁).1, y₂, (mem_filter.mp hy₂).1, hne, ?_, ?_⟩
      · exact (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm
      · rw [hB1_eq_A2] at hy₁ hy₂
        exact (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm
  obtain ⟨y₁, hy₁, y₂, hy₂, hne, hk1, hk2⟩ := hex_pair
  have hk0 : K i₀ y₁ = K i₀ y₂ := (mem_filter.mp hy₁).2.trans (mem_filter.mp hy₂).2.symm
  have hall_eq : (fun i => K i y₁) = (fun i => K i y₂) := by
    funext i
    rcases hall i with rfl | rfl | rfl
    · exact hk0
    · exact hk1
    · exact hk2
  exact hne (hinj hall_eq)

private lemma color_of_3_matching {K : Fin 3 → Fin n → Fin n} {S : Finset (Fin n)}
    {a₁ b₁ a₂ b₂ a₃ b₃ : Fin n}
    (h1 : ¬ adj K a₁ b₁) (h2 : ¬ adj K a₂ b₂) (h3 : ¬ adj K a₃ b₃)
    (hrem : (S \ {a₁, b₁, a₂, b₂, a₃, b₃}).card ≤ 1) :
    ∃ c : Fin n → Fin 4, Proper K S c := by
  let c : Fin n → Fin 4 := fun x =>
    if x = a₁ ∨ x = b₁ then 0
    else if x = a₂ ∨ x = b₂ then 1
    else if x = a₃ ∨ x = b₃ then 2
    else 3
  refine ⟨c, fun v hv w hw hadj hce => ?_⟩
  have hne : v ≠ w := hadj.1
  dsimp only [c] at hce
  by_cases hv1 : v = a₁ ∨ v = b₁
  · by_cases hw1 : w = a₁ ∨ w = b₁
    · rcases hv1 with rfl | rfl <;> rcases hw1 with rfl | rfl
      · exact hne rfl
      · exact h1 hadj
      · exact h1 (adj_symm K hadj)
      · exact hne rfl
    · simp only [hv1, hw1, ↓reduceIte] at hce
      split_ifs at hce <;> exact absurd hce (by decide)
  · by_cases hw1 : w = a₁ ∨ w = b₁
    · simp only [hv1, hw1, ↓reduceIte] at hce
      split_ifs at hce <;> exact absurd hce (by decide)
    · simp only [hv1, hw1, ↓reduceIte] at hce
      by_cases hv2 : v = a₂ ∨ v = b₂
      · by_cases hw2 : w = a₂ ∨ w = b₂
        · rcases hv2 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact hne rfl
          · exact h2 hadj
          · exact h2 (adj_symm K hadj)
          · exact hne rfl
        · simp only [hv2, hw2, ↓reduceIte] at hce
          split_ifs at hce <;> exact absurd hce (by decide)
      · by_cases hw2 : w = a₂ ∨ w = b₂
        · simp only [hv2, hw2, ↓reduceIte] at hce
          split_ifs at hce <;> exact absurd hce (by decide)
        · simp only [hv2, hw2, ↓reduceIte] at hce
          by_cases hv3 : v = a₃ ∨ v = b₃
          · by_cases hw3 : w = a₃ ∨ w = b₃
            · rcases hv3 with rfl | rfl <;> rcases hw3 with rfl | rfl
              · exact hne rfl
              · exact h3 hadj
              · exact h3 (adj_symm K hadj)
              · exact hne rfl
            · simp only [hv3, hw3, ↓reduceIte] at hce
              exact absurd hce (by decide)
          · by_cases hw3 : w = a₃ ∨ w = b₃
            · simp only [hv3, hw3, ↓reduceIte] at hce
              exact absurd hce (by decide)
            · have hv' : v ∈ S \ {a₁, b₁, a₂, b₂, a₃, b₃} := mem_sdiff.mpr ⟨hv, by simp [hv1, hv2, hv3]⟩
              have hw' : w ∈ S \ {a₁, b₁, a₂, b₂, a₃, b₃} := mem_sdiff.mpr ⟨hw, by simp [hw1, hw2, hw3]⟩
              exact hne (card_le_one.mp hrem v hv' w hw')

private lemma color_card6 (K : Fin 3 → Fin n → Fin n)
    (hK : ∀ i, (∀ v, (univ.filter (fun w => K i w = K i v)).card ≤ 3) ∧
      (∀ v w, 3 ≤ (univ.filter (fun u => K i u = K i v)).card →
        3 ≤ (univ.filter (fun u => K i u = K i w)).card → K i v = K i w))
    (S : Finset (Fin n)) (hS : S.card = 6)
    (hdeg : ∀ v ∈ S, 4 ≤ (nbrs K S v).card) :
    ∃ c : Fin n → Fin 4, Proper K S c := by
  have hsum := total_deg_sum K S hK (by omega)
  rw [hS] at hsum
  have h4 : ∀ v ∈ S, (nbrs K S v).card = 4 := by
    intro v hv
    by_contra hne
    have hge5 : 5 ≤ (nbrs K S v).card := by have := hdeg v hv; omega
    have hge25 : 25 ≤ ∑ w ∈ S, (nbrs K S w).card := by
      rw [← add_sum_erase S (fun w => (nbrs K S w).card) hv]
      have hrest : 20 ≤ ∑ w ∈ S.erase v, (nbrs K S w).card := by
        calc 20 = ∑ _w ∈ S.erase v, 4 := by simp [card_erase_of_mem hv, hS]
          _ ≤ ∑ w ∈ S.erase v, (nbrs K S w).card := sum_le_sum fun w hw => hdeg w (mem_of_mem_erase hw)
      omega
    omega
  have hnon1 : ∀ v ∈ S, (S.filter (fun w => v ≠ w ∧ ¬ adj K v w)).card = 1 := by
    intro v hv
    have hpart := card_filter_add_card_filter_not (s := S.erase v) (p := fun w => adj K v w)
    have hf1 : (S.erase v).filter (fun w => adj K v w) = nbrs K S v := by
      ext w; simp only [nbrs, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hwS⟩, h⟩ => ⟨hwS, h⟩, fun ⟨hwS, h⟩ => ⟨⟨h.1.symm, hwS⟩, h⟩⟩
    have hf2 : (S.erase v).filter (fun w => ¬ adj K v w) = S.filter (fun w => v ≠ w ∧ ¬ adj K v w) := by
      ext w; simp [and_left_comm, ne_comm, and_assoc]
    rw [hf1, hf2, h4 v hv, card_erase_of_mem hv, hS] at hpart
    omega
  have hpair : ∀ T ⊆ S, T.card = 6 ∨ T.card = 4 ∨ T.card = 2 →
      (∀ v ∈ T, ∀ w ∈ S, v ≠ w → ¬ adj K v w → w ∈ T) →
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ¬ adj K a b := by
    intro T hTS hTc hcl
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [hnon1 a (hTS ha)]; omega)
    obtain ⟨hbS, hab, hna⟩ := mem_filter.mp hb
    exact ⟨a, ha, b, hcl a ha b hbS hab hna, hab, hna⟩
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁, hna₁⟩ := hpair S Subset.rfl (Or.inl hS) (fun _ _ _ hw _ _ => hw)
  set S₁ := (S.erase a₁).erase b₁
  have hS₁c : S₁.card = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab₁.symm, hb₁⟩), card_erase_of_mem ha₁, hS]
  have hS₁sub : S₁ ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hS₁cl : ∀ v ∈ S₁, ∀ w ∈ S, v ≠ w → ¬ adj K v w → w ∈ S₁ := by
    intro v hv w hwS hvw hna
    have hva : v ≠ a₁ := (mem_erase.mp (mem_erase.mp hv).2).1
    have hvb : v ≠ b₁ := (mem_erase.mp hv).1
    refine mem_erase.mpr ⟨fun h => ?_, mem_erase.mpr ⟨fun h => ?_, hwS⟩⟩
    · subst w
      have hu1 := card_le_one.mp (hnon1 b₁ hb₁).le a₁
        (mem_filter.mpr ⟨ha₁, hab₁.symm, fun h => hna₁ (adj_symm K h)⟩) v
        (mem_filter.mpr ⟨hS₁sub hv, hvb.symm, fun h => hna (adj_symm K h)⟩)
      exact hva hu1.symm
    · subst w
      have hu1 := card_le_one.mp (hnon1 a₁ ha₁).le b₁
        (mem_filter.mpr ⟨hb₁, hab₁, hna₁⟩) v
        (mem_filter.mpr ⟨hS₁sub hv, hva.symm, fun h => hna (adj_symm K h)⟩)
      exact hvb hu1.symm
  obtain ⟨a₂, ha₂, b₂, hb₂, hab₂, hna₂⟩ := hpair S₁ hS₁sub (Or.inr (Or.inl hS₁c)) hS₁cl
  set S₂ := (S₁.erase a₂).erase b₂
  have hS₂c : S₂.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab₂.symm, hb₂⟩), card_erase_of_mem ha₂, hS₁c]
  have hS₂sub : S₂ ⊆ S := ((erase_subset _ _).trans (erase_subset _ _)).trans hS₁sub
  have hS₂cl : ∀ v ∈ S₂, ∀ w ∈ S, v ≠ w → ¬ adj K v w → w ∈ S₂ := by
    intro v hv w hwS hvw hna
    have hv1 : v ∈ S₁ := ((erase_subset _ _).trans (erase_subset _ _)) hv
    have hw1 : w ∈ S₁ := hS₁cl v hv1 w hwS hvw hna
    have hva : v ≠ a₂ := (mem_erase.mp (mem_erase.mp hv).2).1
    have hvb : v ≠ b₂ := (mem_erase.mp hv).1
    refine mem_erase.mpr ⟨fun h => ?_, mem_erase.mpr ⟨fun h => ?_, hw1⟩⟩
    · subst w
      have hu1 := card_le_one.mp (hnon1 b₂ (hS₁sub hb₂)).le a₂
        (mem_filter.mpr ⟨hS₁sub ha₂, hab₂.symm, fun h => hna₂ (adj_symm K h)⟩) v
        (mem_filter.mpr ⟨hS₁sub hv1, hvb.symm, fun h => hna (adj_symm K h)⟩)
      exact hva hu1.symm
    · subst w
      have hu1 := card_le_one.mp (hnon1 a₂ (hS₁sub ha₂)).le b₂
        (mem_filter.mpr ⟨hS₁sub hb₂, hab₂, hna₂⟩) v
        (mem_filter.mpr ⟨hS₁sub hv1, hva.symm, fun h => hna (adj_symm K h)⟩)
      exact hvb hu1.symm
  obtain ⟨a₃, ha₃, b₃, hb₃, hab₃, hna₃⟩ := hpair S₂ hS₂sub (Or.inr (Or.inr hS₂c)) hS₂cl
  refine color_of_3_matching hna₁ hna₂ hna₃ ?_
  have hsub : S \ {a₁, b₁, a₂, b₂, a₃, b₃} ⊆ (S₂.erase a₃).erase b₃ := by
    intro x hx
    obtain ⟨hxS, hxnot⟩ := mem_sdiff.mp hx
    simp only [mem_insert, mem_singleton, not_or] at hxnot
    rcases hxnot with ⟨h1, h2, h3, h4, h5, h6⟩
    exact mem_erase.mpr ⟨h6, mem_erase.mpr ⟨h5, mem_erase.mpr ⟨h4, mem_erase.mpr ⟨h3,
      mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxS⟩⟩⟩⟩⟩⟩
  have h0 : ((S₂.erase a₃).erase b₃).card = 0 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab₃.symm, hb₃⟩), card_erase_of_mem ha₃, hS₂c]
  exact (card_le_card hsub).trans (by omega)

private lemma color_card7 (K : Fin 3 → Fin n → Fin n)
    (hK : ∀ i, (∀ v, (univ.filter (fun w => K i w = K i v)).card ≤ 3) ∧
      (∀ v w, 3 ≤ (univ.filter (fun u => K i u = K i v)).card →
        3 ≤ (univ.filter (fun u => K i u = K i w)).card → K i v = K i w))
    (S : Finset (Fin n)) (hS : S.card = 7)
    (hdeg : ∀ v ∈ S, 4 ≤ (nbrs K S v).card) :
    ∃ c : Fin n → Fin 4, Proper K S c := by
  let H (T : Finset (Fin n)) (v : Fin n) := T.filter (fun w => v ≠ w ∧ ¬ adj K v w)
  have hH_le2 : ∀ T ⊆ S, ∀ v ∈ T, (H T v).card ≤ 2 := by
    intro T hTS v hv
    have hsub : H T v ⊆ H S v := filter_subset_filter _ hTS
    have hpart := card_filter_add_card_filter_not (s := S.erase v) (p := fun w => adj K v w)
    have hf1 : (S.erase v).filter (fun w => adj K v w) = nbrs K S v := by
      ext w; simp only [nbrs, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hwS⟩, h⟩ => ⟨hwS, h⟩, fun ⟨hwS, h⟩ => ⟨⟨h.1.symm, hwS⟩, h⟩⟩
    have hf2 : (S.erase v).filter (fun w => ¬ adj K v w) = H S v := by
      ext w; simp [H, and_left_comm, ne_comm, and_assoc]
    rw [hf1, hf2, card_erase_of_mem (hTS hv), hS] at hpart
    have := hdeg v (hTS hv)
    exact (card_le_card hsub).trans (by omega)
  have hH_sum : 12 ≤ ∑ v ∈ S, (H S v).card := by
    have htot := total_deg_sum K S hK (by omega)
    rw [hS] at htot
    have hper : ∀ v ∈ S, (nbrs K S v).card + (H S v).card = 6 := by
      intro v hv
      have hpart := card_filter_add_card_filter_not (s := S.erase v) (p := fun w => adj K v w)
      have hf1 : (S.erase v).filter (fun w => adj K v w) = nbrs K S v := by
        ext w; simp only [nbrs, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hwS⟩, h⟩ => ⟨hwS, h⟩, fun ⟨hwS, h⟩ => ⟨⟨h.1.symm, hwS⟩, h⟩⟩
      have hf2 : (S.erase v).filter (fun w => ¬ adj K v w) = H S v := by
        ext w; simp [H, and_left_comm, ne_comm, and_assoc]
      rw [hf1, hf2, card_erase_of_mem hv, hS] at hpart
      exact hpart
    have hadd : ∑ v ∈ S, (nbrs K S v).card + ∑ v ∈ S, (H S v).card = 42 := by
      rw [← sum_add_distrib, sum_congr rfl hper]; simp [hS]
    omega
  -- Helper: removing an edge {a, b} drops ∑_{v ∈ T} |H T v| by at most 2 * (|H T a| + |H T b| - 1)
  have hdrop : ∀ (T : Finset (Fin n)) (a b : Fin n), a ∈ T → b ∈ T → a ≠ b → ¬ adj K a b →
      ∑ v ∈ T, (H T v).card ≤
      ∑ v ∈ (T.erase a).erase b, (H ((T.erase a).erase b) v).card + 2 * ((H T a).card + (H T b).card - 1) := by
    intro T a b ha hb hab hna
    set T' := (T.erase a).erase b
    have hba : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have hsplit : ∑ v ∈ T, (H T v).card =
        (H T a).card + (H T b).card + ∑ v ∈ T', (H T v).card := by
      rw [← add_sum_erase T (fun v => (H T v).card) ha,
          ← add_sum_erase (T.erase a) (fun v => (H T v).card) hba, add_assoc]
    have hdiff : ∑ v ∈ T', (H T v).card ≤
        ∑ v ∈ T', (H T' v).card + ((H T a).card - 1) + ((H T b).card - 1) := by
      have hper : ∀ v ∈ T', (H T v).card ≤ (H T' v).card +
          (if v ∈ H T a then 1 else 0) + (if v ∈ H T b then 1 else 0) := by
        intro v hv
        have hsub : H T v ⊆ H T' v ∪ (if v ∈ H T a then {a} else ∅) ∪ (if v ∈ H T b then {b} else ∅) := by
          intro w hw
          obtain ⟨hwT, hvw, hnw⟩ := mem_filter.mp hw
          by_cases hwa : w = a
          · subst hwa
            have hva : v ∈ H T w := mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hv), hvw.symm, fun h => hnw (adj_symm K h)⟩
            simp [hva]
          · by_cases hwb : w = b
            · subst hwb
              have hvb : v ∈ H T w := mem_filter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hv), hvw.symm, fun h => hnw (adj_symm K h)⟩
              simp [hvb]
            · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, hwT⟩⟩, hvw, hnw⟩))
        refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
        have h1 := card_union_le (H T' v) (if v ∈ H T a then {a} else ∅)
        have h2 : (if v ∈ H T a then ({a} : Finset (Fin n)) else ∅).card = if v ∈ H T a then 1 else 0 := by
          split_ifs <;> simp
        have h3 : (if v ∈ H T b then ({b} : Finset (Fin n)) else ∅).card = if v ∈ H T b then 1 else 0 := by
          split_ifs <;> simp
        omega
      have hsum_per := sum_le_sum hper
      simp only [sum_add_distrib, sum_ite_mem] at hsum_per
      have hTa : (T' ∩ H T a).card ≤ (H T a).card - 1 := by
        have hsub : T' ∩ H T a ⊆ (H T a).erase b := by
          intro v hv
          obtain ⟨hvT', hvH⟩ := mem_inter.mp hv
          exact mem_erase.mpr ⟨(mem_erase.mp hvT').1, hvH⟩
        have hbHa : b ∈ H T a := mem_filter.mpr ⟨hb, hab, hna⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hbHa])
      have hTb : (T' ∩ H T b).card ≤ (H T b).card - 1 := by
        have hsub : T' ∩ H T b ⊆ (H T b).erase a := by
          intro v hv
          obtain ⟨hvT', hvH⟩ := mem_inter.mp hv
          exact mem_erase.mpr ⟨(mem_erase.mp (mem_erase.mp hvT').2).1, hvH⟩
        have haHb : a ∈ H T b := mem_filter.mpr ⟨ha, hab.symm, fun h => hna (adj_symm K h)⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem haHb])
      simp only [sum_const, smul_eq_mul, mul_one] at hsum_per
      omega
    have hpos_a : 1 ≤ (H T a).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hab, hna⟩⟩
    have hpos_b : 1 ≤ (H T b).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hab.symm, fun h => hna (adj_symm K h)⟩⟩
    omega
  -- Case 1: H S has a triangle {a, b, c}
  by_cases htri : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ adj K a b ∧ ¬ adj K b c ∧ ¬ adj K a c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, hnab, hnbc, hnac⟩ := htri
    set R := ((S.erase a).erase b).erase c
    have hno_cross : ∀ v ∈ R, H R v = H S v := by
      intro v hv
      have hvc : v ≠ c := (mem_erase.mp hv).1
      have hvb : v ≠ b := (mem_erase.mp (mem_erase.mp hv).2).1
      have hva : v ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp hv).2).2).1
      have hvS : v ∈ S := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv))
      ext w
      simp only [H, mem_filter, mem_erase, R]
      refine ⟨fun ⟨⟨_, _, _, hwS⟩, h⟩ => ⟨hwS, h⟩, fun ⟨hwS, hvw, hnw⟩ => ⟨⟨?_, ?_, ?_, hwS⟩, hvw, hnw⟩⟩
      · rintro rfl
        have hsub : ({a, b, v} : Finset (Fin n)) ⊆ H S w := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ha, hac.symm, fun h => hnac (adj_symm K h)⟩
          · exact mem_filter.mpr ⟨hb, hbc.symm, fun h => hnbc (adj_symm K h)⟩
          · exact mem_filter.mpr ⟨hvS, hvw.symm, fun h => hnw (adj_symm K h)⟩
        have h3 : 3 ≤ (H S w).card := by
          have := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hab, hva.symm]), card_insert_of_notMem (by simp [hvb.symm]), card_singleton] at this
          exact this
        have := hH_le2 S Subset.rfl w hc; omega
      · rintro rfl
        have hsub : ({a, c, v} : Finset (Fin n)) ⊆ H S w := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ha, hab.symm, fun h => hnab (adj_symm K h)⟩
          · exact mem_filter.mpr ⟨hc, hbc, hnbc⟩
          · exact mem_filter.mpr ⟨hvS, hvw.symm, fun h => hnw (adj_symm K h)⟩
        have h3 : 3 ≤ (H S w).card := by
          have := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hac, hva.symm]), card_insert_of_notMem (by simp [hvc.symm]), card_singleton] at this
          exact this
        have := hH_le2 S Subset.rfl w hb; omega
      · rintro rfl
        have hsub : ({b, c, v} : Finset (Fin n)) ⊆ H S w := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hb, hab, hnab⟩
          · exact mem_filter.mpr ⟨hc, hac, hnac⟩
          · exact mem_filter.mpr ⟨hvS, hvw.symm, fun h => hnw (adj_symm K h)⟩
        have h3 : 3 ≤ (H S w).card := by
          have := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hbc, hvb.symm]), card_insert_of_notMem (by simp [hvc.symm]), card_singleton] at this
          exact this
        have := hH_le2 S Subset.rfl w ha; omega
    have hRsum : 6 ≤ ∑ v ∈ R, (H R v).card := by
      have hsplit : ∑ v ∈ S, (H S v).card =
          (H S a).card + (H S b).card + (H S c).card + ∑ v ∈ R, (H S v).card := by
        rw [← add_sum_erase S (fun v => (H S v).card) ha,
            ← add_sum_erase (S.erase a) (fun v => (H S v).card) (mem_erase.mpr ⟨hab.symm, hb⟩),
            ← add_sum_erase ((S.erase a).erase b) (fun v => (H S v).card) (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hc⟩⟩)]
        ring
      have ha2 := hH_le2 S Subset.rfl a ha
      have hb2 := hH_le2 S Subset.rfl b hb
      have hc2 := hH_le2 S Subset.rfl c hc
      rw [sum_congr rfl fun v hv => congrArg Finset.card (hno_cross v hv)]
      omega
    have hex_d : ∃ d ∈ R, 0 < (H R d).card := by
      by_contra h; push Not at h
      have h0 : ∑ v ∈ R, (H R v).card = 0 := sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
      omega
    obtain ⟨d, hd, hdpos⟩ := hex_d
    obtain ⟨e, he⟩ := card_pos.mp hdpos
    obtain ⟨heR, hde, hnde⟩ := mem_filter.mp he
    have hRcard : R.card = 4 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, hc⟩⟩),
          card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hS]
    set R2 := (R.erase d).erase e
    have hR2card : R2.card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hde.symm, heR⟩), card_erase_of_mem hd, hRcard]
    obtain ⟨f, g, hfg, hR2eq⟩ := card_eq_two.mp hR2card
    let col : Fin n → Fin 4 := fun x =>
      if x = a ∨ x = b ∨ x = c then 0
      else if x = d ∨ x = e then 1
      else if x = f then 2
      else 3
    refine ⟨col, fun v hv w hw hadj hce => ?_⟩
    have hne : v ≠ w := hadj.1
    dsimp only [col] at hce
    by_cases hv1 : v = a ∨ v = b ∨ v = c
    · by_cases hw1 : w = a ∨ w = b ∨ w = c
      · rcases hv1 with rfl | rfl | rfl <;> rcases hw1 with rfl | rfl | rfl
        · exact hne rfl
        · exact hnab hadj
        · exact hnac hadj
        · exact hnab (adj_symm K hadj)
        · exact hne rfl
        · exact hnbc hadj
        · exact hnac (adj_symm K hadj)
        · exact hnbc (adj_symm K hadj)
        · exact hne rfl
      · simp only [hv1, hw1, ↓reduceIte] at hce
        split_ifs at hce <;> exact absurd hce (by decide)
    · by_cases hw1 : w = a ∨ w = b ∨ w = c
      · simp only [hv1, hw1, ↓reduceIte] at hce
        split_ifs at hce <;> exact absurd hce (by decide)
      · simp only [hv1, hw1, ↓reduceIte] at hce
        by_cases hv2 : v = d ∨ v = e
        · by_cases hw2 : w = d ∨ w = e
          · rcases hv2 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact hne rfl
            · exact hnde hadj
            · exact hnde (adj_symm K hadj)
            · exact hne rfl
          · simp only [hv2, hw2, ↓reduceIte] at hce
            split_ifs at hce <;> exact absurd hce (by decide)
        · by_cases hw2 : w = d ∨ w = e
          · simp only [hv2, hw2, ↓reduceIte] at hce
            split_ifs at hce <;> exact absurd hce (by decide)
          · simp only [hv2, hw2, ↓reduceIte] at hce
            by_cases hv3 : v = f
            · by_cases hw3 : w = f
              · exact hne (hv3.trans hw3.symm)
              · simp only [hv3, hw3, ↓reduceIte] at hce
                exact absurd hce (by decide)
            · by_cases hw3 : w = f
              · simp only [hv3, hw3, ↓reduceIte] at hce
                exact absurd hce (by decide)
              · have hvR2 : v ∈ R2 := by
                  simp only [not_or] at hv1 hv2
                  exact mem_erase.mpr ⟨hv2.2, mem_erase.mpr ⟨hv2.1, mem_erase.mpr ⟨hv1.2.2, mem_erase.mpr ⟨hv1.2.1, mem_erase.mpr ⟨hv1.1, hv⟩⟩⟩⟩⟩
                have hwR2 : w ∈ R2 := by
                  simp only [not_or] at hw1 hw2
                  exact mem_erase.mpr ⟨hw2.2, mem_erase.mpr ⟨hw2.1, mem_erase.mpr ⟨hw1.2.2, mem_erase.mpr ⟨hw1.2.1, mem_erase.mpr ⟨hw1.1, hw⟩⟩⟩⟩⟩
                rw [hR2eq] at hvR2 hwR2
                simp only [mem_insert, mem_singleton] at hvR2 hwR2
                have hv_g : v = g := hvR2.resolve_left hv3
                have hw_g : w = g := hwR2.resolve_left hw3
                exact hne (hv_g.trans hw_g.symm)
  -- Case 2: H S is triangle-free! Find 3 disjoint non-edges via degree-sum peeling!
  · have hstep1 : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ adj K a b ∧
        6 ≤ ∑ v ∈ (S.erase a).erase b, (H ((S.erase a).erase b) v).card := by
      by_cases h1 : ∃ a ∈ S, (H S a).card = 1
      · obtain ⟨a, ha, ha1⟩ := h1
        obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (H S a).card)
        obtain ⟨hbS, hab, hnab⟩ := mem_filter.mp hb
        have hd := hdrop S a b ha hbS hab hnab
        have hb2 := hH_le2 S Subset.rfl b hbS
        exact ⟨a, ha, b, hbS, hab, hnab, by omega⟩
      · have hex_a : ∃ a ∈ S, 0 < (H S a).card := by
          by_contra h; push Not at h
          have h0 : ∑ v ∈ S, (H S v).card = 0 := sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
          omega
        obtain ⟨a, ha, hap⟩ := hex_a
        obtain ⟨b, hb⟩ := card_pos.mp hap
        obtain ⟨hbS, hab, hnab⟩ := mem_filter.mp hb
        have hd := hdrop S a b ha hbS hab hnab
        have ha2 := hH_le2 S Subset.rfl a ha
        have hb2 := hH_le2 S Subset.rfl b hbS
        exact ⟨a, ha, b, hbS, hab, hnab, by omega⟩
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁, hna₁, hS₁sum⟩ := hstep1
    set S₁ := (S.erase a₁).erase b₁
    have hS₁sub : S₁ ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hstep2 : ∃ a₂ ∈ S₁, ∃ b₂ ∈ S₁, a₂ ≠ b₂ ∧ ¬ adj K a₂ b₂ ∧
        2 ≤ ∑ v ∈ (S₁.erase a₂).erase b₂, (H ((S₁.erase a₂).erase b₂) v).card := by
      by_cases h1 : ∃ a₂ ∈ S₁, (H S₁ a₂).card = 1
      · obtain ⟨a₂, ha₂, ha₂1⟩ := h1
        obtain ⟨b₂, hb₂⟩ := card_pos.mp (by omega : 0 < (H S₁ a₂).card)
        obtain ⟨hb₂S₁, hab₂, hna₂⟩ := mem_filter.mp hb₂
        have hd := hdrop S₁ a₂ b₂ ha₂ hb₂S₁ hab₂ hna₂
        have hb₂2 := hH_le2 S₁ hS₁sub b₂ hb₂S₁
        exact ⟨a₂, ha₂, b₂, hb₂S₁, hab₂, hna₂, by omega⟩
      · push Not at h1
        -- No degree-1 vertices in S₁; if ∑ = 6 then only 3 vertices of deg 2 → triangle!
        have hS₁ge8 : 8 ≤ ∑ v ∈ S₁, (H S₁ v).card := by
          set D2 := S₁.filter (fun v => (H S₁ v).card = 2)
          have hsumD : ∑ v ∈ S₁, (H S₁ v).card = 2 * D2.card := by
            have hper : ∀ v ∈ S₁, (H S₁ v).card = if v ∈ D2 then 2 else 0 := by
              intro v hv
              have hle := hH_le2 S₁ hS₁sub v hv
              have hne1 := h1 v hv
              by_cases h2 : (H S₁ v).card = 2
              · simp [D2, hv, h2]
              · have h0 : (H S₁ v).card = 0 := by omega
                simp [D2, hv, h0]
            rw [sum_congr rfl hper, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _), sum_const, smul_eq_mul, mul_comm]
          have hDge3 : 3 ≤ D2.card := by omega
          by_contra hlt8
          have hD3 : D2.card = 3 := by omega
          obtain ⟨x, y, z, hxy, hxz, hyz, hDeq⟩ := card_eq_three.mp hD3
          have hxD : x ∈ D2 := by rw [hDeq]; simp
          have hyD : y ∈ D2 := by rw [hDeq]; simp
          have hzD : z ∈ D2 := by rw [hDeq]; simp
          have hHsubD : ∀ u ∈ D2, H S₁ u ⊆ D2.erase u := by
            intro u hu w hw
            obtain ⟨hwS₁, huw, hnuw⟩ := mem_filter.mp hw
            have hwp : 0 < (H S₁ w).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨(mem_filter.mp hu).1, huw.symm, fun h => hnuw (adj_symm K h)⟩⟩
            have hwle := hH_le2 S₁ hS₁sub w hwS₁
            have hwne1 := h1 w hwS₁
            exact mem_erase.mpr ⟨huw.symm, mem_filter.mpr ⟨hwS₁, by omega⟩⟩
          have hHeq : ∀ u ∈ D2, H S₁ u = D2.erase u := by
            intro u hu
            exact eq_of_subset_of_card_le (hHsubD u hu) (by rw [card_erase_of_mem hu, hD3, (mem_filter.mp hu).2])
          have hxy_m : y ∈ H S₁ x := by rw [hHeq x hxD]; exact mem_erase.mpr ⟨hxy.symm, hyD⟩
          have hyz_m : z ∈ H S₁ y := by rw [hHeq y hyD]; exact mem_erase.mpr ⟨hyz.symm, hzD⟩
          have hxz_m : z ∈ H S₁ x := by rw [hHeq x hxD]; exact mem_erase.mpr ⟨hxz.symm, hzD⟩
          have hxy_na : ¬ adj K x y := (mem_filter.mp hxy_m).2.2
          have hyz_na : ¬ adj K y z := (mem_filter.mp hyz_m).2.2
          have hxz_na : ¬ adj K x z := (mem_filter.mp hxz_m).2.2
          exact htri ⟨x, hS₁sub (mem_filter.mp hxD).1, y, hS₁sub (mem_filter.mp hyD).1,
            z, hS₁sub (mem_filter.mp hzD).1, hxy, hyz, hxz, hxy_na, hyz_na, hxz_na⟩
        have hex_a₂ : ∃ a₂ ∈ S₁, 0 < (H S₁ a₂).card := by
          by_contra h; push Not at h
          have h0 : ∑ v ∈ S₁, (H S₁ v).card = 0 := sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
          omega
        obtain ⟨a₂, ha₂, ha₂p⟩ := hex_a₂
        obtain ⟨b₂, hb₂⟩ := card_pos.mp ha₂p
        obtain ⟨hb₂S₁, hab₂, hna₂⟩ := mem_filter.mp hb₂
        have hd := hdrop S₁ a₂ b₂ ha₂ hb₂S₁ hab₂ hna₂
        have ha₂2 := hH_le2 S₁ hS₁sub a₂ ha₂
        have hb₂2 := hH_le2 S₁ hS₁sub b₂ hb₂S₁
        exact ⟨a₂, ha₂, b₂, hb₂S₁, hab₂, hna₂, by omega⟩
    obtain ⟨a₂, ha₂, b₂, hb₂, hab₂, hna₂, hS₂sum⟩ := hstep2
    set S₂ := (S₁.erase a₂).erase b₂
    have hex_a₃ : ∃ a₃ ∈ S₂, 0 < (H S₂ a₃).card := by
      by_contra h; push Not at h
      have h0 : ∑ v ∈ S₂, (H S₂ v).card = 0 := sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
      omega
    obtain ⟨a₃, ha₃, ha₃p⟩ := hex_a₃
    obtain ⟨b₃, hb₃⟩ := card_pos.mp ha₃p
    obtain ⟨hb₃S₂, hab₃, hna₃⟩ := mem_filter.mp hb₃
    refine color_of_3_matching hna₁ hna₂ hna₃ ?_
    have hsub : S \ {a₁, b₁, a₂, b₂, a₃, b₃} ⊆ (S₂.erase a₃).erase b₃ := by
      intro x hx
      obtain ⟨hxS, hxnot⟩ := mem_sdiff.mp hx
      simp only [mem_insert, mem_singleton, not_or] at hxnot
      rcases hxnot with ⟨h1, h2, h3, h4, h5, h6⟩
      exact mem_erase.mpr ⟨h6, mem_erase.mpr ⟨h5, mem_erase.mpr ⟨h4, mem_erase.mpr ⟨h3,
        mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hxS⟩⟩⟩⟩⟩⟩
    have hS₁c : S₁.card = 5 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab₁.symm, hb₁⟩), card_erase_of_mem ha₁, hS]
    have hS₂c : S₂.card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab₂.symm, hb₂⟩), card_erase_of_mem ha₂, hS₁c]
    have hS₃c : ((S₂.erase a₃).erase b₃).card = 1 := by
      have hb₃' : b₃ ∈ S₂.erase a₃ := mem_erase.mpr ⟨hab₃.symm, hb₃S₂⟩
      rw [card_erase_of_mem hb₃', card_erase_of_mem ha₃, hS₂c]
    exact (card_le_card hsub).trans hS₃c.le

private def Conn (K : Fin 3 → Fin n → Fin n) (T : Finset (Fin n)) : Prop :=
  ∀ A B : Finset (Fin n), A.Nonempty → B.Nonempty → Disjoint A B → A ∪ B = T →
    ∃ a ∈ A, ∃ b ∈ B, adj K a b

private lemma conn_singleton (K : Fin 3 → Fin n → Fin n) (x : Fin n) : Conn K {x} := by
  intro A B hA hB hdisj hunion
  have hcard : A.card + B.card = 1 := by rw [← card_union_of_disjoint hdisj, hunion, card_singleton]
  have := card_pos.mpr hA
  have := card_pos.mpr hB
  omega

private lemma conn_insert (K : Fin 3 → Fin n → Fin n) {T : Finset (Fin n)} (hT : Conn K T)
    {y w : Fin n} (hy : y ∈ T) (hw : w ∉ T) (hadj : adj K y w) :
    Conn K (insert w T) := by
  intro A B hA hB hdisj hunion
  have hw_mem : w ∈ A ∪ B := by rw [hunion]; exact mem_insert_self w T
  have case_in : ∀ (X Y : Finset (Fin n)), w ∈ X → X.Nonempty → Y.Nonempty →
      Disjoint X Y → X ∪ Y = insert w T → ∃ a ∈ X, ∃ b ∈ Y, adj K a b := by
    intro X Y hwX _ hY hXY hXYu
    by_cases hyY : y ∈ Y
    · exact ⟨w, hwX, y, hyY, adj_symm K hadj⟩
    · have hwY : w ∉ Y := disjoint_left.mp hXY hwX
      have hyX : y ∈ X := by
        have : y ∈ X ∪ Y := by rw [hXYu]; exact mem_insert_of_mem hy
        exact (mem_union.mp this).resolve_right hyY
      have hX'ne : (X.erase w).Nonempty := ⟨y, mem_erase.mpr ⟨hadj.1, hyX⟩⟩
      have hdisj' : Disjoint (X.erase w) Y := hXY.mono_left (erase_subset _ _)
      have hunion' : X.erase w ∪ Y = T := by
        ext z
        simp only [mem_union, mem_erase]
        constructor
        · rintro (⟨hzw, hzX⟩ | hzY)
          · have : z ∈ insert w T := hXYu ▸ mem_union_left Y hzX
            exact (mem_insert.mp this).resolve_left hzw
          · have hzw : z ≠ w := fun h => hwY (h ▸ hzY)
            have : z ∈ insert w T := hXYu ▸ mem_union_right X hzY
            exact (mem_insert.mp this).resolve_left hzw
        · intro hzT
          have hzw : z ≠ w := fun h => hw (h ▸ hzT)
          have : z ∈ X ∪ Y := hXYu.symm ▸ mem_insert_of_mem hzT
          rcases mem_union.mp this with hzX | hzY
          · exact Or.inl ⟨hzw, hzX⟩
          · exact Or.inr hzY
      obtain ⟨a, ha, b, hb, hab⟩ := hT (X.erase w) Y hX'ne hY hdisj' hunion'
      exact ⟨a, mem_of_mem_erase ha, b, hb, hab⟩
  rcases mem_union.mp hw_mem with hwA | hwB
  · exact case_in A B hwA hA hB hdisj hunion
  · obtain ⟨b, hb, a, ha, hba⟩ := case_in B A hwB hB hA hdisj.symm (union_comm B A ▸ hunion)
    exact ⟨a, ha, b, hb, adj_symm K hba⟩

private lemma color_card9 (K : Fin 3 → Fin n → Fin n)
    (hinj : Function.Injective (fun v i => K i v))
    (hK : ∀ i, (∀ v, (univ.filter (fun w => K i w = K i v)).card ≤ 3) ∧
      (∀ v w, 3 ≤ (univ.filter (fun u => K i u = K i v)).card →
        3 ≤ (univ.filter (fun u => K i u = K i w)).card → K i v = K i w))
    (S : Finset (Fin n)) (hS : S.card = 9)
    (hdeg : ∀ v ∈ S, 4 ≤ (nbrs K S v).card) :
    ∃ c : Fin n → Fin 4, Proper K S c := by
  have hsum := total_deg_sum K S hK (by omega)
  rw [hS] at hsum
  have h4 : ∀ v ∈ S, (nbrs K S v).card = 4 := by
    intro v hv
    by_contra hne
    have hge5 : 5 ≤ (nbrs K S v).card := by have := hdeg v hv; omega
    have hge37 : 37 ≤ ∑ w ∈ S, (nbrs K S w).card := by
      rw [← add_sum_erase S (fun w => (nbrs K S w).card) hv]
      have hrest : 32 ≤ ∑ w ∈ S.erase v, (nbrs K S w).card := by
        calc 32 = ∑ _w ∈ S.erase v, 4 := by simp [card_erase_of_mem hv, hS]
          _ ≤ ∑ w ∈ S.erase v, (nbrs K S w).card := sum_le_sum fun w hw => hdeg w (mem_of_mem_erase hw)
      omega
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
  -- N(x) has size 4 and cannot be a clique (else {x} ∪ N(x) is a K5)
  have hex_uv : ∃ u ∈ nbrs K S x, ∃ v ∈ nbrs K S x, u ≠ v ∧ ¬ adj K u v := by
    by_contra h
    push Not at h
    set C := insert x (nbrs K S x)
    have hxN : x ∉ nbrs K S x := fun hx' => (mem_filter.mp hx').2.1 rfl
    have hCcard : C.card = 5 := by rw [card_insert_of_notMem hxN, h4 x hx]
    apply no_K5 K hinj hK C hCcard
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haN <;> rcases mem_insert.mp hb with rfl | hbN
    · exact absurd rfl hab
    · exact (mem_filter.mp hbN).2
    · exact adj_symm K (mem_filter.mp haN).2
    · exact h a haN b hbN hab
  obtain ⟨u, huN, v, hvN, huv, hnuv⟩ := hex_uv
  have huS : u ∈ S := (mem_filter.mp huN).1
  have hvS : v ∈ S := (mem_filter.mp hvN).1
  have hxu : adj K x u := (mem_filter.mp huN).2
  have hxv : adj K x v := (mem_filter.mp hvN).2
  set R := (S.erase u).erase v
  have hRsub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hRcard : R.card = 7 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvS⟩), card_erase_of_mem huS, hS]
  have hxR : x ∈ R := mem_erase.mpr ⟨hxv.1, mem_erase.mpr ⟨hxu.1, hx⟩⟩
  -- Prove G[R] is connected by degree counting
  have hRconn : Conn K R := by
    intro A B hA hB hdisj hunion
    by_contra hno
    push Not at hno
    have hAB_card : A.card + B.card = 7 := by rw [← card_union_of_disjoint hdisj, hunion, hRcard]
    have haux : ∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → Disjoint X Y → X ∪ Y = R →
        (∀ a ∈ X, ∀ b ∈ Y, ¬ adj K a b) → X.card ≤ 3 → False := by
      intro X Y hX _ hXY hXYu hnoXY hX3
      have hXsub : X ⊆ S := (subset_union_left.trans hXYu.le).trans hRsub
      have hYsub : Y ⊆ S := (subset_union_right.trans hXYu.le).trans hRsub
      have hnbr_X : ∀ a ∈ X, nbrs K S a ⊆ X.erase a ∪ {u, v} := by
        intro a ha w hw
        obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
        by_cases hwu : w = u
        · simp [hwu]
        · by_cases hwv : w = v
          · simp [hwv]
          · have hwR : w ∈ X ∪ Y := hXYu.symm ▸ mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hwS⟩⟩
            rcases mem_union.mp hwR with hwX | hwY
            · exact mem_union_left _ (mem_erase.mpr ⟨hadj.1.symm, hwX⟩)
            · exact absurd hadj (hnoXY a ha w hwY)
      have hXge3 : 3 ≤ X.card := by
        obtain ⟨a, ha⟩ := hX
        have hle := (h4 a (hXsub ha)).symm.le.trans (card_le_card (hnbr_X a ha))
        have hu2 : (X.erase a ∪ {u, v}).card ≤ (X.card - 1) + 2 := by
          refine (card_union_le _ _).trans ?_
          rw [card_erase_of_mem ha]
          have : ({u, v} : Finset (Fin n)).card ≤ 2 := card_le_two
          omega
        omega
      have hXeq3 : X.card = 3 := by omega
      have hYeq4 : Y.card = 4 := by
        have := card_union_of_disjoint hXY; rw [hXYu, hRcard] at this; omega
      -- Every a ∈ X has u ∈ nbrs K S a and v ∈ nbrs K S a
      have huX : X ⊆ nbrs K S u := by
        intro a ha
        have hle := card_le_card (hnbr_X a ha)
        have haS := hXsub ha
        have h4a := h4 a haS
        have hu_mem : u ∈ nbrs K S a := by
          by_contra hnu
          have hsub' : nbrs K S a ⊆ X.erase a ∪ {v} := by
            intro w hw
            have := hnbr_X a ha hw
            simp only [mem_union, mem_insert, mem_singleton] at this ⊢
            rcases this with h | rfl | rfl
            · exact Or.inl h
            · exact absurd hw hnu
            · exact Or.inr rfl
          have hle' := (card_le_card hsub').trans (card_union_le _ _)
          rw [card_erase_of_mem ha, card_singleton, hXeq3, h4a] at hle'
          omega
        exact mem_filter.mpr ⟨haS, adj_symm K (mem_filter.mp hu_mem).2⟩
      have hvX : X ⊆ nbrs K S v := by
        intro a ha
        have haS := hXsub ha
        have h4a := h4 a haS
        have hv_mem : v ∈ nbrs K S a := by
          by_contra hnv
          have hsub' : nbrs K S a ⊆ X.erase a ∪ {u} := by
            intro w hw
            have := hnbr_X a ha hw
            simp only [mem_union, mem_insert, mem_singleton] at this ⊢
            rcases this with h | rfl | rfl
            · exact Or.inl h
            · exact Or.inr rfl
            · exact absurd hw hnv
          have hle' := (card_le_card hsub').trans (card_union_le _ _)
          rw [card_erase_of_mem ha, card_singleton, hXeq3, h4a] at hle'
          omega
        exact mem_filter.mpr ⟨haS, adj_symm K (mem_filter.mp hv_mem).2⟩
      -- So u and v each have at most 1 neighbor in Y
      have huY : (Y ∩ nbrs K S u).card ≤ 1 := by
        have hsub : X ∪ (Y ∩ nbrs K S u) ⊆ nbrs K S u := union_subset huX inter_subset_right
        have hd : Disjoint X (Y ∩ nbrs K S u) := hXY.mono_right inter_subset_left
        have hle := (card_le_card hsub).trans (h4 u huS).le
        rw [card_union_of_disjoint hd, hXeq3] at hle
        omega
      have hvY : (Y ∩ nbrs K S v).card ≤ 1 := by
        have hsub : X ∪ (Y ∩ nbrs K S v) ⊆ nbrs K S v := union_subset hvX inter_subset_right
        have hd : Disjoint X (Y ∩ nbrs K S v) := hXY.mono_right inter_subset_left
        have hle := (card_le_card hsub).trans (h4 v hvS).le
        rw [card_union_of_disjoint hd, hXeq3] at hle
        omega
      -- Sum degrees of Y: 16 = ∑_{b ∈ Y} |nbrs K S b| ≤ 4*3 + |Y ∩ N(u)| + |Y ∩ N(v)| ≤ 14
      have hYsum : ∑ b ∈ Y, (nbrs K S b).card ≤ 14 := by
        have hper : ∀ b ∈ Y, (nbrs K S b).card ≤ 3 + (if b ∈ nbrs K S u then 1 else 0) + (if b ∈ nbrs K S v then 1 else 0) := by
          intro b hb
          have hsub : nbrs K S b ⊆ Y.erase b ∪ (if b ∈ nbrs K S u then {u} else ∅) ∪ (if b ∈ nbrs K S v then {v} else ∅) := by
            intro w hw
            obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
            by_cases hwu : w = u
            · subst hwu
              have : b ∈ nbrs K S w := mem_filter.mpr ⟨hYsub hb, adj_symm K hadj⟩
              simp [this]
            · by_cases hwv : w = v
              · subst hwv
                have : b ∈ nbrs K S w := mem_filter.mpr ⟨hYsub hb, adj_symm K hadj⟩
                simp [this]
              · have hwR : w ∈ X ∪ Y := hXYu.symm ▸ mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, hwS⟩⟩
                rcases mem_union.mp hwR with hwX | hwY
                · exact absurd (adj_symm K hadj) (hnoXY w hwX b hb)
                · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hadj.1.symm, hwY⟩))
          refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
          have h1 := card_union_le (Y.erase b) (if b ∈ nbrs K S u then {u} else ∅)
          rw [card_erase_of_mem hb, hYeq4] at h1
          have h2 : (if b ∈ nbrs K S u then ({u} : Finset (Fin n)) else ∅).card = if b ∈ nbrs K S u then 1 else 0 := by
            split_ifs <;> simp
          have h3 : (if b ∈ nbrs K S v then ({v} : Finset (Fin n)) else ∅).card = if b ∈ nbrs K S v then 1 else 0 := by
            split_ifs <;> simp
          omega
        have hle := sum_le_sum hper
        simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_mem, mul_one, hYeq4] at hle
        omega
      have hY16 : ∑ b ∈ Y, (nbrs K S b).card = 16 := by
        rw [sum_congr rfl fun b hb => h4 b (hYsub hb)]; simp [hYeq4]
      omega
    by_cases hA3 : A.card ≤ 3
    · exact haux A B hA hB hdisj hunion hno hA3
    · exact haux B A hB hA hdisj.symm (union_comm B A ▸ hunion) (fun b hb a ha h => hno a ha b hb (adj_symm K h)) (by omega)
  -- Inductive coloring extension along connected subsets T ⊆ R containing x
  have hext : ∀ m : ℕ, ∀ T ⊆ R, T.card = m → x ∈ T → Conn K T →
      ∀ c : Fin n → Fin 4, Proper K (S \ T) c → c u = c v →
      ∃ c' : Fin n → Fin 4, Proper K S c' := by
    intro m
    induction m with
    | zero => intro T _ hTc hxT; have := card_pos.mpr ⟨x, hxT⟩; omega
    | succ k ih =>
      intro T hTR hTc hxT hTconn c hc hcuv
      by_cases hk0 : k = 0
      · subst hk0
        have hTeq : T = {x} := eq_singleton_iff_unique_mem.mpr ⟨hxT, fun y hy => card_le_one.mp hTc.le y hy x hxT⟩
        -- u and v are both in nbrs K S x and have the same color!
        have hu_in : u ∈ nbrs K S x := huN
        have hv_in : v ∈ nbrs K S x := hvN
        have him_lt : ((nbrs K S x).image c).card < 4 := by
          have hsub : (nbrs K S x).image c ⊆ ((nbrs K S x).erase v).image c := by
            intro col hcol
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hcol
            by_cases hyv : y = v
            · subst hyv; exact mem_image.mpr ⟨u, mem_erase.mpr ⟨huv, hu_in⟩, hcuv⟩
            · exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hyv, hy⟩, rfl⟩
          calc ((nbrs K S x).image c).card
              ≤ (((nbrs K S x).erase v).image c).card := card_le_card hsub
            _ ≤ ((nbrs K S x).erase v).card := card_image_le
            _ = 3 := by rw [card_erase_of_mem hv_in, h4 x hx]
            _ < 4 := by omega
        obtain ⟨col, hcol⟩ := exists_unused_color him_lt
        refine ⟨Function.update c x col, fun a ha b hb hadj => ?_⟩
        by_cases hax : a = x
        · subst hax
          have hbx : b ≠ a := hadj.1.symm
          rw [Function.update_self, Function.update_of_ne hbx]
          exact fun heq => hcol (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩, heq.symm⟩)
        · by_cases hbx : b = x
          · subst hbx
            rw [Function.update_self, Function.update_of_ne hax]
            exact fun heq => hcol (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, adj_symm K hadj⟩, heq⟩)
          · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
            exact hc a (mem_sdiff.mpr ⟨ha, by simp [hTeq, hax]⟩) b (mem_sdiff.mpr ⟨hb, by simp [hTeq, hbx]⟩) hadj
      · -- k ≥ 1, so |T| ≥ 2; pick maximal proper connected subset T' ⊂ T containing x
        classical
        let fam := T.powerset.filter (fun T' => x ∈ T' ∧ T' ≠ T ∧ Conn K T')
        have hfam_ne : fam.Nonempty := by
          refine ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hxT),
            mem_singleton_self x, fun heq => ?_, conn_singleton K x⟩⟩
          have : T.card = 1 := by rw [← heq, card_singleton]
          omega
        obtain ⟨T', hT'mem, hT'max⟩ := exists_max_image fam Finset.card hfam_ne
        obtain ⟨hT'pow, hxT', hT'ne, hT'conn⟩ := mem_filter.mp hT'mem
        have hT'sub : T' ⊆ T := mem_powerset.mp hT'pow
        have hdiff_ne : (T \ T').Nonempty := sdiff_nonempty.mpr (fun h => hT'ne (Subset.antisymm hT'sub h))
        obtain ⟨y, hyT', w, hwdiff, hyw⟩ := hTconn T' (T \ T') ⟨x, hxT'⟩ hdiff_ne
          disjoint_sdiff_self_right (union_sdiff_of_subset hT'sub)
        have hwT : w ∈ T := (mem_sdiff.mp hwdiff).1
        have hwT' : w ∉ T' := (mem_sdiff.mp hwdiff).2
        have hins_sub : insert w T' ⊆ T := insert_subset hwT hT'sub
        have hins_conn : Conn K (insert w T') := conn_insert K hT'conn hyT' hwT' hyw
        have hins_eq : insert w T' = T := by
          by_contra hne
          have hmem : insert w T' ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr hins_sub,
            mem_insert_of_mem hxT', hne, hins_conn⟩
          have hle := hT'max (insert w T') hmem
          rw [card_insert_of_notMem hwT'] at hle
          omega
        have hT'card : T'.card = k := by
          have := card_insert_of_notMem hwT'
          rw [hins_eq, hTc] at this
          omega
        -- w has neighbor y ∈ T' ⊆ T, so at most 3 neighbors in S \ T!
        have hw_nbr_lt : ((nbrs K (S \ T) w).image c).card < 4 := by
          have hsub : nbrs K (S \ T) w ⊆ (nbrs K S w).erase y := by
            intro z hz
            obtain ⟨hzST, hadj⟩ := mem_filter.mp hz
            obtain ⟨hzS, hzT⟩ := mem_sdiff.mp hzST
            exact mem_erase.mpr ⟨fun h => hzT (h ▸ hT'sub hyT'), mem_filter.mpr ⟨hzS, hadj⟩⟩
          have hyN : y ∈ nbrs K S w := mem_filter.mpr ⟨hRsub (hTR (hT'sub hyT')), adj_symm K hyw⟩
          calc ((nbrs K (S \ T) w).image c).card
              ≤ (nbrs K (S \ T) w).card := card_image_le
            _ ≤ ((nbrs K S w).erase y).card := card_le_card hsub
            _ = 3 := by rw [card_erase_of_mem hyN, h4 w (hRsub (hTR hwT))]
            _ < 4 := by omega
        obtain ⟨col, hcol⟩ := exists_unused_color hw_nbr_lt
        let c1 := Function.update c w col
        have hST' : S \ T' = insert w (S \ T) := by
          ext z; simp only [mem_sdiff, mem_insert]
          rw [← hins_eq, mem_insert, not_or]
          constructor
          · rintro ⟨hzS, hzT'⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨hzS, hzw, hzT'⟩
          · rintro (rfl | ⟨hzS, _, hzT'⟩)
            · exact ⟨hRsub (hTR hwT), hwT'⟩
            · exact ⟨hzS, hzT'⟩
        have hc1 : Proper K (S \ T') c1 := by
          rw [hST']
          intro a ha b hb hadj
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hadj.1
          · have hba : b ≠ a := hadj.1.symm
            dsimp only [c1]; rw [Function.update_self, Function.update_of_ne hba]
            exact fun heq => hcol (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb', hadj⟩, heq.symm⟩)
          · have hab : a ≠ b := hadj.1
            dsimp only [c1]; rw [Function.update_self, Function.update_of_ne hab]
            exact fun heq => hcol (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha', adj_symm K hadj⟩, heq⟩)
          · have haw : a ≠ w := fun h => (mem_sdiff.mp ha').2 (h ▸ hwT)
            have hbw : b ≠ w := fun h => (mem_sdiff.mp hb').2 (h ▸ hwT)
            dsimp only [c1]; rw [Function.update_of_ne haw, Function.update_of_ne hbw]
            exact hc a ha' b hb' hadj
        have hwu : u ≠ w := fun h => (mem_erase.mp (mem_erase.mp (hTR hwT)).2).1 h.symm
        have hwv : v ≠ w := fun h => (mem_erase.mp (hTR hwT)).1 h.symm
        have hc1uv : c1 u = c1 v := by
          dsimp only [c1]; rw [Function.update_of_ne hwu, Function.update_of_ne hwv, hcuv]
        exact ih T' (hT'sub.trans hTR) hT'card hxT' hT'conn c1 hc1 hc1uv
  have hSR : S \ R = {u, v} := by
    ext z; simp only [R, mem_sdiff, mem_erase, mem_insert, mem_singleton]
    by_cases hzu : z = u
    · subst hzu; simp [huS]
    · by_cases hzv : z = v
      · subst hzv; simp [hvS]
      · simp [hzu, hzv]
  refine hext 7 R Subset.rfl hRcard hxR hRconn (fun _ => 0) ?_ rfl
  rw [hSR]
  intro a ha b hb hadj
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hadj.1
  · exact absurd hadj hnuv
  · exact absurd (adj_symm K hadj) hnuv
  · exact absurd rfl hadj.1

private lemma color_finset (K : Fin 3 → Fin n → Fin n)
    (hinj : Function.Injective (fun v i => K i v))
    (hK : ∀ i, (∀ v, (univ.filter (fun w => K i w = K i v)).card ≤ 3) ∧
      (∀ v w, 3 ≤ (univ.filter (fun u => K i u = K i v)).card →
        3 ≤ (univ.filter (fun u => K i u = K i w)).card → K i v = K i w))
    (m : ℕ) (hm : m ≤ 9) :
    ∀ S : Finset (Fin n), S.card = m → ∃ c : Fin n → Fin 4, Proper K S c := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hS
    by_cases hle4 : m ≤ 4
    · classical
      let e := S.equivFin
      refine ⟨fun x => if hx : x ∈ S then ⟨(e ⟨x, hx⟩).1, by omega⟩ else 0, ?_⟩
      intro v hv w hw hadj hce
      simp only [dif_pos hv, dif_pos hw, Fin.mk.injEq] at hce
      have heq : e ⟨v, hv⟩ = e ⟨w, hw⟩ := Fin.ext hce
      exact hadj.1 (congrArg Subtype.val (e.injective heq))
    · by_cases hlow : ∃ v ∈ S, (nbrs K S v).card ≤ 3
      · obtain ⟨v, hv, hdv⟩ := hlow
        have hSc : (S.erase v).card = m - 1 := by rw [card_erase_of_mem hv, hS]
        obtain ⟨c, hc⟩ := ih (m - 1) (by omega) (by omega) (S.erase v) hSc
        have him_lt : ((nbrs K S v).image c).card < 4 :=
          card_image_le.trans_lt (by omega)
        obtain ⟨col, hcol⟩ := exists_unused_color him_lt
        refine ⟨Function.update c v col, fun a ha b hb hadj => ?_⟩
        by_cases hav : a = v
        · subst hav
          have hbv : b ≠ a := hadj.1.symm
          rw [Function.update_self, Function.update_of_ne hbv]
          exact fun heq => hcol (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩, heq.symm⟩)
        · by_cases hbv : b = v
          · subst hbv
            rw [Function.update_self, Function.update_of_ne hav]
            exact fun heq => hcol (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, adj_symm K hadj⟩, heq⟩)
          · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
            exact hc a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hadj
      · push Not at hlow
        have hdeg : ∀ v ∈ S, 4 ≤ (nbrs K S v).card := hlow
        have hm59 : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
        rcases hm59 with rfl | rfl | rfl | rfl | rfl
        · exfalso
          apply no_K5 K hinj hK S hS
          intro v hv w hw hne
          have hsub : nbrs K S v ⊆ S.erase v := by
            intro z hz
            obtain ⟨hzS, hzadj⟩ := mem_filter.mp hz
            exact mem_erase.mpr ⟨hzadj.1.symm, hzS⟩
          have heq : nbrs K S v = S.erase v :=
            eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hv, hS]; exact hdeg v hv)
          have hwN : w ∈ nbrs K S v := by rw [heq]; exact mem_erase.mpr ⟨hne.symm, hw⟩
          exact (mem_filter.mp hwN).2
        · exact color_card6 K hK S hS hdeg
        · exact color_card7 K hK S hS hdeg
        · exfalso
          have hsum := total_deg_sum K S hK (by omega)
          rw [hS] at hsum
          have h32 : 32 ≤ ∑ v ∈ S, (nbrs K S v).card := by
            calc 32 = ∑ _v ∈ S, 4 := by simp [hS]
              _ ≤ ∑ v ∈ S, (nbrs K S v).card := sum_le_sum hdeg
          omega
        · exact color_card9 K hinj hK S hS hdeg

end Mo143656H1

theorem OMA.solution : OMA.R_mo_143656_R3.H1 := by
  intro n _ hn9 K hinj hK
  obtain ⟨c, hc⟩ := Mo143656H1.color_finset K hinj hK n hn9 univ (by simp)
  exact ⟨c, fun i v w hne hi => hc v (mem_univ v) w (mem_univ w) ⟨hne, i, hi⟩⟩
