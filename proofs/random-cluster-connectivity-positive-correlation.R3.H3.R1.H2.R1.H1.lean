import OMAReductions.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1
import Mathlib

-- Proof of random-cluster-connectivity-positive-correlation.R3.H3.R1.H2.R1.H1
-- Credit: @Magicalliuning. OpenAI Codex (GPT-6) assisted with research and formalization.
-- The pin_many bound is by @SimonkingCat in the imported R3.
-- Standalone proof and dependencies:
-- https://github.com/Magicalliuning/random-cluster-series-parallel-positivity/tree/d053a5f54e143eeafc81e2163a489c9b0cb013a2/increments/rc/port-cost
noncomputable section
open Finset
open scoped Classical
open OMA.S_random_cluster_connectivity_positive_correlation
open OMA.S_random_cluster_connectivity_positive_correlation renaming connectivityEvent → CE, componentCount → CC
open OMA.R_random_cluster_connectivity_positive_correlation_R3
namespace RC.PivotalSize

variable {V : Type} [Fintype V]

lemma count_change (E : Finset (Sym2 V)) (e : Sym2 V) :
    CC E ≤ CC (insert e E) + 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    let A := spanningGraph E
    let B := spanningGraph (insert s(u,v) E)
    let p := A.connectedComponentMk
    let tag (x : V) := if p x = p u then p v else p x
    have he (x y : V) (h : B.Adj x y) : tag x = tag y := by
      have hm : s(x,y) ∈ insert s(u,v) E := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
      rcases mem_insert.mp hm with heq | he
      · rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [tag]
      · have hx : A.Adj x y :=
          (SimpleGraph.fromEdgeSet_adj _).mpr ⟨he,h.ne⟩
        have ht : p x = p y := SimpleGraph.ConnectedComponent.sound hx.reachable
        simp only [tag,ht]
    have htag (x y : V) (h : B.Reachable x y) : tag x = tag y := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => rfl
      | tail _ adj ih => exact ih.trans (he _ _ adj)
    let f : B.ConnectedComponent → A.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.lift tag (fun x y w _ => htag x y w.reachable)
    let F : Option B.ConnectedComponent → A.ConnectedComponent :=
      fun c => c.elim (p u) f
    have hs : Function.Surjective F := by
      intro c
      refine SimpleGraph.ConnectedComponent.ind ?_ c
      intro x
      by_cases hx : p x = p u
      · exact ⟨none,hx.symm⟩
      · exact ⟨some (B.connectedComponentMk x),show tag x = p x from if_neg hx⟩
    simpa only [Finite.card_option,CC,A,B] using Nat.card_le_card_of_surjective F hs

lemma close_one (G : SimpleGraph V) {q w : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hw : 0 < w) (e : Sym2 V) (P : Finset (Sym2 V) → Prop)
    (hp : ∀ A, P A → P (A.erase e)) :
    partitionSum G q (fun _ => w) P ≤
      (1+w/q) * partitionSum G q (fun _ => w) (fun A => e ∉ A ∧ P A) := by
  let D := G.edgeFinset.powerset.filter P
  let F := D.filter fun A => e ∉ A
  let J := D.filter fun A => e ∈ A
  let W := weight q (fun _ : Sym2 V => w)
  have hf : partitionSum G q (fun _ => w) (fun A => e ∉ A ∧ P A) = ∑ A ∈ F, W A := by
    unfold partitionSum
    refine sum_congr ?_ fun _ _ => rfl
    ext A
    simp only [F,D,mem_filter,and_assoc,and_left_comm,and_comm]
  have ha : ∀ A ∈ J, A.erase e ∈ F := by
    intro A hA
    obtain ⟨hG,hP⟩ := mem_filter.mp (mem_filter.mp hA).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      ((erase_subset e A).trans (mem_powerset.mp hG)),hp _ hP⟩,notMem_erase _ _⟩
  have hi : Set.InjOn (fun A : Finset (Sym2 V) => A.erase e) (J : Set (Finset (Sym2 V))) := by
    intro A hA B hB h
    have h₁ : e ∈ A := (mem_filter.mp hA).2
    have h₂ : e ∈ B := (mem_filter.mp hB).2
    simpa only [insert_erase h₁,insert_erase h₂] using congrArg (insert e) h
  have hb : q * (∑ A ∈ J, W A) ≤ w * ∑ A ∈ F, W A := by
    calc
      _ ≤ w * ∑ A ∈ J, W (A.erase e) := by
        rw [mul_sum,mul_sum]
        refine sum_le_sum fun A hA => ?_
        have he : e ∈ A := (mem_filter.mp hA).2
        have hc := count_change (A.erase e) e
        rw [insert_erase he] at hc
        have hl := pow_le_pow_of_le_one hq.le hq' hc
        rw [pow_succ] at hl
        let f := fun _ : Sym2 V => w
        have hn : 0 ≤ ∏ i ∈ A.erase e, f i := prod_nonneg fun _ _ => hw.le
        change q * (q ^ CC A * ∏ i ∈ A, f i) ≤ w * (q ^ CC (A.erase e) * ∏ i ∈ A.erase e, f i)
        rw [← mul_prod_erase A f he]
        change q * (q ^ CC A * (w * ∏ i ∈ A.erase e, f i)) ≤ _
        linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hw.le hn)]
      _ = w * ∑ A ∈ J.image (fun A => A.erase e), W A := by rw [sum_image hi]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hw.le
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro A hA
          obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
          exact ha _ hB
        · exact fun _ _ _ => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)
  rw [hf,add_mul,one_mul]
  change ∑ A ∈ D, W A ≤ _
  rw [← sum_filter_add_sum_filter_not D (fun A => e ∈ A) W,add_comm]
  apply add_le_add le_rfl
  rw [div_mul_eq_mul_div,le_div_iff₀ hq,mul_comm]
  exact hb

lemma close_many (G : SimpleGraph V) {q w : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hw : 0 < w) (S R : Finset (Sym2 V)) (hd : Disjoint S R) :
    partitionSum G q (fun _ => w) (fun A => R ⊆ A) ≤
      (1+w/q)^S.card * partitionSum G q (fun _ => w) (fun A => Disjoint S A ∧ R ⊆ A) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    obtain ⟨heR,hSR⟩ := disjoint_insert_left.mp hd
    have h := close_one G hq hq' hw e (fun A => Disjoint S A ∧ R ⊆ A) (by
      intro A hA
      exact ⟨hA.1.mono_right (erase_subset _ _),subset_erase.mpr ⟨hA.2,heR⟩⟩)
    rw [card_insert_of_notMem he,pow_succ,mul_assoc]
    simp only [disjoint_insert_left,and_assoc]
    exact (ih hSR).trans (mul_le_mul_of_nonneg_left h (by positivity))

omit [Fintype V] in
lemma seen {R : Finset (Sym2 V)} {c u : V} (h : CE c u R) :
    u ∈ insert c (R.biUnion Sym2.toFinset) := by
  rw [CE,SimpleGraph.reachable_iff_reflTransGen] at h
  cases h with
  | refl => exact mem_insert_self _ _
  | @tail x y _ hadj =>
    have hm : s(x,u) ∈ R := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,hm,Sym2.mem_toFinset.mpr (by simp)⟩)

lemma support (G : SimpleGraph V) (hg : ∀ u, Nat.card {x // G.Adj u x} ≤ 4)
    (c d : V) (R : Finset (Sym2 V)) (hn : ¬ CE c d R) :
    ∃ S : Finset (Sym2 V), Disjoint S R ∧ S.card ≤ 8 * (R.card + 1) ∧
      ∀ A ⊆ G.edgeFinset, Disjoint S A → ¬ CE c d A := by
  let U := insert c (R.biUnion Sym2.toFinset)
  let S := U.biUnion (fun v => G.incidenceFinset v) \ R
  have hu : U.card ≤ R.card * 2 + 1 := by
    have hm : (R.biUnion Sym2.toFinset).card ≤ R.card * 2 := by
      refine card_biUnion_le.trans ?_
      have hh : ∀ e ∈ R, e.toFinset.card ≤ 2 := by
        intro e _;rw [Sym2.card_toFinset];split <;> decide
      simpa only [sum_const,smul_eq_mul] using sum_le_sum hh
    exact (card_insert_le _ _).trans (Nat.add_le_add_right hm _)
  have hg' (u : V) : (G.incidenceFinset u).card ≤ 4 := by
    rw [SimpleGraph.card_incidenceFinset_eq_degree,← SimpleGraph.card_neighborSet_eq_degree,
      ← Nat.card_eq_fintype_card]
    exact hg u
  have hs : S.card ≤ 8 * (R.card+1) := by
    have hx : (U.biUnion (fun v => G.incidenceFinset v)).card ≤ U.card * 4 := by
      refine card_biUnion_le.trans ?_
      simpa only [sum_const,smul_eq_mul] using sum_le_sum (s := U) (fun u _ => hg' u)
    exact (card_le_card sdiff_subset).trans (hx.trans (by omega))
  refine ⟨S,disjoint_sdiff_self_left,hs,?_⟩
  intro A hA hd hac
  have hstay : ∀ v, CE c v A → CE c v R := by
    intro v hv
    rw [CE,SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail u v _ hadj ih =>
      have he : s(u,v) ∈ A := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
      have hu' : u ∈ U := seen ih
      have hi : s(u,v) ∈ G.incidenceFinset u := by
        rw [SimpleGraph.incidenceFinset_eq_filter]
        exact mem_filter.mpr ⟨hA he,by simp⟩
      have hr : s(u,v) ∈ R := by
        by_contra hn'
        exact disjoint_left.mp hd (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u,hu',hi⟩,hn'⟩) he
      have hvr : (spanningGraph R).Adj u v := (SimpleGraph.fromEdgeSet_adj _).mpr ⟨hr,hadj.ne⟩
      exact ih.trans hvr.reachable
  exact hn (hstay _ hac)

theorem small_support : OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.H1 := by
  intro q w hq hq' hw
  let C := (1 + w⁻¹) * (1 + w/q)^8
  have h₁ : 1 ≤ 1 + w⁻¹ := le_add_of_nonneg_right (by positivity)
  have h₂ : 1 ≤ 1 + w/q := le_add_of_nonneg_right (by positivity)
  refine ⟨C,one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ h₂),?_⟩
  intro V _ G hg a b c d R hr hn hy M
  obtain ⟨S,hd,hs,hno⟩ := support G hg c d R hn
  have hop : M (fun _ => True) ≤ (1+w⁻¹)^R.card * M (fun A => R ⊆ A) := by
    simpa only [and_true] using pin_many G hq hq'.le hw R hr (fun _ => True)
      (fun _ _ _ h => h)
  have hcl := close_many G hq hq'.le hw S R hd
  let J := fun A => ¬ CE c d A ∧ CE c d (insert s(a,b) A)
  have hcmp : M (fun A => Disjoint S A ∧ R ⊆ A) ≤ M J := by
    unfold M partitionSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro A hA
      simp only [mem_filter] at hA ⊢
      obtain ⟨hm,hd',hh⟩ := hA
      have hsub : spanningGraph (insert s(a,b) R) ≤ spanningGraph (insert s(a,b) A) :=
        SimpleGraph.fromEdgeSet_mono (coe_subset.mpr (insert_subset_insert _ hh))
      exact ⟨hm,hno A (mem_powerset.mp hm) hd',hy.mono hsub⟩
    exact fun _ _ _ => mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)
  have hJ : 0 ≤ M J := sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg hq.le _) (prod_nonneg fun _ _ => hw.le)
  calc
    _ ≤ (1+w⁻¹)^R.card * ((1+w/q)^S.card * M (fun A => Disjoint S A ∧ R ⊆ A)) :=
      hop.trans (mul_le_mul_of_nonneg_left hcl (by positivity))
    _ ≤ ((1+w⁻¹)^R.card * (1+w/q)^S.card) * M J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ ≤ C^(R.card+1) * M J := by
      apply mul_le_mul_of_nonneg_right _ hJ
      unfold C
      rw [mul_pow,← pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ h₁ (Nat.le_succ _)) (pow_le_pow_right₀ h₂ hs)
        (by positivity) (by positivity)

end RC.PivotalSize
end

theorem OMA.solution : OMA.R_random_cluster_connectivity_positive_correlation_R3_H3_R1_H2_R1.H1 := RC.PivotalSize.small_support
