import OMAReductions.R_max_minimal_dominating_sets_R1
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

-- Credit: @Qwert-ly

/-!
Use Sperner up to order four. At order five equality forces one entire middle level.
If every (k+1)-set is minimal dominating, the k-sets must all occur as neighborhoods
in the complement. For k = 2 this violates the vertex count, and for k = 1 it
would give a perfect matching on five vertices.
-/

open Finset OMA.S_max_minimal_dominating_sets
open scoped FinsetFamily

namespace MaxMdsR1H1

private theorem dominates_mono {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    (hST : S ⊆ T) (hS : Dominates G S) : Dominates G T := by
  intro v
  rcases hS v with hv | ⟨u, hu, hadj⟩
  · exact Or.inl (hST hv)
  · exact Or.inr ⟨u, hST hu, hadj⟩

open Classical in
private theorem minimal_antichain {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsAntichain (· ⊆ ·) ((Finset.univ.filter (Minimal G) : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
  intro A hA B hB hne hAB
  have hAmin : Minimal G A := (Finset.mem_filter.mp (Finset.mem_coe.mp hA)).2
  have hBmin : Minimal G B := (Finset.mem_filter.mp (Finset.mem_coe.mp hB)).2
  have hss : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩
  obtain ⟨v, hvB, hvA⟩ := Finset.exists_of_ssubset hss
  have hsub : A ⊆ B.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), hAB hx⟩
  exact hBmin.2 v hvB (dominates_mono hsub hAmin.1)

private theorem count_le_choose_half {n : ℕ} (G : SimpleGraph (Fin n)) :
    count G ≤ n.choose (n / 2) := by
  classical
  have h := (minimal_antichain G).sperner
  simpa [count] using h

private theorem swap_closed_all3 {X : Finset (Finset (Fin 5))}
    (hXsub : X ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)))
    (hswap : ∀ T ∈ X, ∀ a ∈ T, ∀ b : Fin 5, b ∉ T → insert b (T.erase a) ∈ X)
    (hne : X.Nonempty) :
    X = powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
  apply Finset.Subset.antisymm hXsub
  intro T' hT'
  have hc (T) (h : T ∈ X) := (mem_powersetCard.mp (hXsub h)).2
  have hc' := (mem_powersetCard.mp hT').2
  obtain ⟨T,hT,hmin⟩ := exists_min_image X (fun U => (T' \ U).card) hne
  have ht := hc T hT
  by_cases h : T' ⊆ T
  · exact (eq_of_subset_of_card_le h (by omega)).symm ▸ hT
  obtain ⟨b,hb⟩ := sdiff_nonempty.mpr h
  obtain ⟨a,ha⟩ := sdiff_nonempty.mpr (show ¬ T ⊆ T' from
    fun e => h (eq_of_subset_of_card_le e (by omega)).symm.subset)
  obtain ⟨ha,ha'⟩ := mem_sdiff.mp ha
  have le := hmin _ (hswap T hT a ha b (mem_sdiff.mp hb).2)
  have eq : T' \ insert b (T.erase a) = (T' \ T).erase b := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_erase]
    grind
  change (T' \ T).card ≤ (T' \ insert b (T.erase a)).card at le
  rw [eq,card_erase_of_mem hb] at le
  have := card_pos.mpr (show (T' \ T).Nonempty from ⟨b,hb⟩)
  omega

private theorem shadow_eq_implies_empty_or_univ {X : Finset (Finset (Fin 5))}
    (hXsub : X ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)))
    (heq : (∂ X).card = X.card) :
    X = ∅ ∨ X = powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
  by_cases hne : X.Nonempty
  · right
    have ht (T) (h : T ∈ X) := (mem_powersetCard.mp (hXsub h)).2
    have hs (S) (h : S ∈ ∂ X) : S.card = 2 := by
      obtain ⟨T,hT,a,ha,rfl⟩ := mem_shadow_iff.mp h
      rw [card_erase_of_mem ha, ht T hT]
    let U (S : Finset (Fin 5)) := X.filter fun T => S ⊆ T
    let V (S : Finset (Fin 5)) := Sᶜ.image fun b => insert b S
    have sub (S) (h : S ∈ ∂ X) : U S ⊆ V S := by
      intro T hT
      obtain ⟨hm,hl⟩ := mem_filter.mp hT
      obtain ⟨b,hb,rfl⟩ := exists_eq_insert_iff.2 ⟨hl, by rw [ht T hm, hs S h]⟩
      exact mem_image_of_mem _ (mem_compl.mpr hb)
    have cv (S) (h : S ∈ ∂ X) : (V S).card = 3 := by
      unfold V
      rw [card_image_of_injOn (insert_inj_on' _),card_compl,Fintype.card_fin,hs S h]
    have upper (S) (h : S ∈ ∂ X) : (U S).card ≤ 3 :=
      (card_le_card (sub S h)).trans_eq (cv S h)
    have total : (∑ _S ∈ ∂ X, 3) ≤ ∑ S ∈ ∂ X, (U S).card := by
      have d := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := (· ⊆ ·)) (s := ∂ X) (t := X)
      simp only [bipartiteAbove,bipartiteBelow] at d
      unfold U
      rw [d, sum_const, heq, ← sum_const]
      refine sum_le_sum fun T hT => ?_
      rw [← ht T hT, ← card_image_of_injOn T.erase_injOn]
      apply card_le_card
      exact image_subset_iff.mpr fun a ha => mem_filter.mpr
        ⟨erase_mem_shadow hT ha, erase_subset _ _⟩
    have eq := (sum_eq_sum_iff_of_le upper).mp (le_antisymm (sum_le_sum upper) total)
    refine swap_closed_all3 hXsub ?_ hne
    intro T hT a ha b hb
    have hm := erase_mem_shadow hT ha
    have e := eq_of_subset_of_card_le (sub _ hm) (by rw [cv _ hm, eq _ hm])
    have h : insert b (T.erase a) ∈ V (T.erase a) :=
      mem_image_of_mem _ (mem_compl.mpr fun p => hb (mem_of_mem_erase p))
    rw [← e] at h
    exact (mem_filter.mp h).1
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

private theorem no_level (G : SimpleGraph (Fin 5)) {k : ℕ} (hk : k = 1 ∨ k = 2)
    (hall : ∀ S : Finset (Fin 5), S.card = k + 1 → Minimal G S) : False := by
  classical
  have bound (v : Fin 5) : (Gᶜ.neighborFinset v).card ≤ k := by
    by_contra! h
    obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
    rcases (hall T hc).1 v with hv | ⟨u,hu,e⟩
    · exact ((Gᶜ.mem_neighborFinset _ _).mp (ht hv)).ne rfl
    · exact ((Gᶜ.mem_neighborFinset _ _).mp (ht hu)).2 e.symm
  have realize (S : Finset (Fin 5)) (hc : S.card = k) :
      ∃ v, Gᶜ.neighborFinset v = S := by
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (univ : Finset (Fin 5)).card by rw [card_univ,Fintype.card_fin]; omega)
    have h := (hall (insert a S) (by rw [card_insert_of_notMem ha,hc])).2 a
      (mem_insert_self _ _)
    rw [erase_insert ha] at h
    unfold Dominates at h
    push Not at h
    obtain ⟨v,hv,hn⟩ := h
    refine ⟨v,(eq_of_subset_of_card_le ?_ ((bound v).trans_eq hc.symm)).symm⟩
    exact fun u hu => (Gᶜ.mem_neighborFinset _ _).mpr
      ⟨fun e => hv (e.symm ▸ hu),fun e => hn u hu e.symm⟩
  rcases hk with rfl | rfl
  · have one (v : Fin 5) : Gᶜ.degree v = 1 := by
      obtain ⟨w,hw⟩ := realize {v} (card_singleton _)
      have e := (Gᶜ.mem_neighborFinset w v).mp (hw.symm ▸ mem_singleton_self v)
      have hp := card_pos.mpr (show (Gᶜ.neighborFinset v).Nonempty from
        ⟨w,(Gᶜ.mem_neighborFinset _ _).mpr e.symm⟩)
      rw [← Gᶜ.card_neighborFinset_eq_degree]
      exact le_antisymm (bound v) hp
    have he := Gᶜ.sum_degrees_eq_twice_card_edges
    simp only [one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
    omega
  · have sub : powersetCard 2 univ ⊆ univ.image (fun v => Gᶜ.neighborFinset v) := by
      intro S hs
      obtain ⟨v,hv⟩ := realize S (mem_powersetCard.mp hs).2
      exact mem_image.mpr ⟨v,mem_univ _,hv⟩
    have h := (card_le_card sub).trans card_image_le
    rw [card_powersetCard,card_univ,Fintype.card_fin] at h
    exact (by decide : ¬ (5 : ℕ).choose 2 ≤ 5) h
private theorem count_le_nine (G : SimpleGraph (Fin 5)) : count G ≤ 9 := by
  classical
  by_contra hgt
  have hge10 : 10 ≤ count G := by omega
  let A : Finset (Finset (Fin 5)) := Finset.univ.filter (Minimal G)
  have hanti : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin 5))) := minimal_antichain G
  have hlym : ∑ r ∈ Finset.range 6, ((A # r).card : ℚ) / ((5 : ℕ).choose r : ℚ) ≤ 1 := by
    simpa [Fintype.card_fin] using
      Finset.lubell_yamamoto_meshalkin_inequality_sum_card_div_choose (𝕜 := ℚ) hanti
  have hsum_card : A.card = ∑ r ∈ Finset.range 6, (A # r).card := by
    symm
    unfold slice
    rw [sum_card_fiberwise_eq_card_filter]
    have e : ∀ S : Finset (Fin 5), S.card ∈ range 6 :=
      fun S => mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
    simp [e]
  -- Expand both sums for r = 0..5
  have hlym10 : 10 * (A # 0).card + 2 * (A # 1).card + (A # 2).card + (A # 3).card +
      2 * (A # 4).card + 10 * (A # 5).card ≤ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlym
    have hch : (5 : ℕ).choose 0 = 1 ∧ (5 : ℕ).choose 1 = 5 ∧ (5 : ℕ).choose 2 = 10 ∧
        (5 : ℕ).choose 3 = 10 ∧ (5 : ℕ).choose 4 = 5 ∧ (5 : ℕ).choose 5 = 1 := by decide
    rcases hch with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
    rw [hc0, hc1, hc2, hc3, hc4, hc5] at hlym
    have hq : (10 * ((A # 0).card : ℚ) + 2 * ((A # 1).card : ℚ) + ((A # 2).card : ℚ) +
        ((A # 3).card : ℚ) + 2 * ((A # 4).card : ℚ) + 10 * ((A # 5).card : ℚ)) ≤ 10 := by
      linarith
    exact_mod_cast hq
  have hsum_exp : A.card = (A # 0).card + (A # 1).card + (A # 2).card + (A # 3).card +
      (A # 4).card + (A # 5).card := by
    simpa [Finset.sum_range_succ, Finset.sum_range_zero] using hsum_card
  have hA10 : 10 ≤ A.card := hge10
  have h23 : (A # 2).card + (A # 3).card = 10 := by omega
  -- Local LYM at r = 3: (A # 3).card ≤ (∂ (A # 3)).card
  have hloc : (A # 3).card ≤ (∂ (A # 3)).card := by
    have hsized : ((A # 3 : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))).Sized 3 :=
      Finset.sized_slice
    have hmul := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hsized
    simp only [Fintype.card_fin] at hmul
    omega
  -- Disjointness of A # 2 and ∂ (A # 3) inside powersetCard 2 univ (card 10)
  have hdisj : Disjoint (A # 2) (∂ (A # 3)) := by
    rw [Finset.disjoint_left]
    intro S hS2 hSsh
    rcases Finset.mem_slice.mp hS2 with ⟨hSA, _⟩
    rcases Finset.mem_shadow_iff.mp hSsh with ⟨T, hT3, a, haT, rfl⟩
    have hTA : T ∈ A := (Finset.mem_slice.mp hT3).1
    refine hanti (Finset.mem_coe.mpr hSA) (Finset.mem_coe.mpr hTA) ?_ (Finset.erase_subset a T)
    intro heq
    exact Finset.notMem_erase a T (heq.symm ▸ haT)
  have hunion_sub : (A # 2) ∪ ∂ (A # 3) ⊆ powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
    refine Finset.union_subset ?_ ?_
    · intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_slice.mp hS).2⟩
    · intro S hS
      rcases Finset.mem_shadow_iff.mp hS with ⟨T, hT, a, ha, rfl⟩
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_erase_of_mem ha, (Finset.mem_slice.mp hT).2]
  have hcard10 : (powersetCard 2 (Finset.univ : Finset (Fin 5))).card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hle10 : (A # 2).card + (∂ (A # 3)).card ≤ 10 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hcard10]
    exact Finset.card_le_card hunion_sub
  have hsh_eq : (∂ (A # 3)).card = (A # 3).card := by omega
  have hXsub : A # 3 ⊆ powersetCard 3 (Finset.univ : Finset (Fin 5)) := by
    intro T hT
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_slice.mp hT).2⟩
  rcases shadow_eq_implies_empty_or_univ hXsub hsh_eq with hX0 | hXall
  · -- A # 3 = ∅, so (A # 2).card = 10 -> all pairs minimal
    have h2card : (A # 2).card = 10 := by rw [hX0, Finset.card_empty] at h23; omega
    have h2sub : A # 2 ⊆ powersetCard 2 (Finset.univ : Finset (Fin 5)) := by
      intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_slice.mp hS).2⟩
    have h2eq : A # 2 = powersetCard 2 (Finset.univ : Finset (Fin 5)) :=
      Finset.eq_of_subset_of_card_le h2sub (by rw [hcard10, h2card])
    apply no_level G (k := 1) (.inl rfl)
    intro S hS2
    have hSin : S ∈ A # 2 := by
      rw [h2eq]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS2⟩
    exact (Finset.mem_filter.mp (Finset.mem_slice.mp hSin).1).2
  · -- A # 3 = powersetCard 3 univ -> all triples minimal
    apply no_level G (k := 2) (.inr rfl)
    intro S hS3
    have hSin : S ∈ A # 3 := by
      rw [hXall]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS3⟩
    exact (Finset.mem_filter.mp (Finset.mem_slice.mp hSin).1).2

end MaxMdsR1H1

theorem OMA.solution : OMA.R_max_minimal_dominating_sets_R1.H1 := by
  intro n hn G
  have hle : count G ≤ n.choose (n / 2) := MaxMdsR1H1.count_le_choose_half G
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    try exact le_trans (Nat.pow_le_pow_left hle 6) (by decide)
  · have h : count G ≤ 9 := MaxMdsR1H1.count_le_nine G
    exact le_trans (Nat.pow_le_pow_left h 6) (by decide)
