import OMAReductions.R_opg_packing_t_joins_R1
import Mathlib

/-!
Restrict to a minimum edge set that preserves the odd-cut lower bound and
the branch-set obstruction. An edge whose deletion still permits the
obstruction must belong to a tight odd cut. A spanning regular bipartite
factor decomposes by Hall's theorem into perfect matchings, each an
all-terminal join.
-/

namespace OMA.R_opg_packing_t_joins_R1_H2_R1

open Finset OMA.S_opg_packing_t_joins
open scoped Classical

noncomputable section

private def FiberDegree {E V : Type} (p : E → V) (S : Finset E) (v : V) : ℕ :=
  (S.filter fun e => p e = v).card

private lemma regular_matching {L R E : Type} [Fintype L] [Fintype R]
    (left : E → L) (right : E → R) (S : Finset E) {k : ℕ} (hk : 0 < k)
    (hl : ∀ x, FiberDegree left S x = k) (hr : ∀ y, FiberDegree right S y = k) :
    ∃ M ⊆ S, (∀ x, FiberDegree left M x = 1) ∧ (∀ y, FiberDegree right M y = 1) := by
  let N (x : L) := (S.filter fun e => left e = x).image right
  have hsum {V : Type} (p : E → V) (A : Finset V)
      (h : ∀ v, FiberDegree p S v = k) : (S.filter fun e => p e ∈ A).card = A.card * k := by
    rw [← sum_card_fiberwise_eq_card_filter]
    change ∑ v ∈ A, FiberDegree p S v = A.card * k
    exact sum_const_nat (fun v _ => h v)
  have hall (A : Finset L) : A.card ≤ (A.biUnion N).card := by
    have hsub : S.filter (fun e => left e ∈ A) ⊆ S.filter (fun e => right e ∈ A.biUnion N) := by
      intro e he
      obtain ⟨heS, heA⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨heS, mem_biUnion.mpr
        ⟨left e, heA, mem_image_of_mem _ (mem_filter.mpr ⟨heS, rfl⟩)⟩⟩
    have hc := card_le_card hsub
    rw [hsum left A hl, hsum right (A.biUnion N) hr] at hc
    exact Nat.le_of_mul_le_mul_right hc hk
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  have hcard : Fintype.card L = Fintype.card R := by
    have h₁ := hsum left univ hl
    have h₂ := hsum right univ hr
    simp only [mem_univ, filter_true, card_univ] at h₁ h₂
    exact Nat.eq_of_mul_eq_mul_right hk (h₁.symm.trans h₂)
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩).2
  have pick (x : L) : ∃ e ∈ S, left e = x ∧ right e = f x := by
    obtain ⟨e, he, h⟩ := mem_image.mp (hmem x)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2, h⟩
  choose g hgS hgl hgr using pick
  let M := univ.image g
  refine ⟨M, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.mp he
    exact hgS x
  · intro x
    have hF : (M.filter fun e => left e = x) = {g x} := by
      ext e
      simp only [M, mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨a,rfl⟩,ha⟩
        exact congrArg g ((hgl a).symm.trans ha)
      · rintro rfl
        exact ⟨⟨x,rfl⟩,hgl x⟩
    simp [FiberDegree, hF]
  · intro y
    obtain ⟨x,rfl⟩ := hsurj y
    have hF : (M.filter fun e => right e = f x) = {g x} := by
      ext e
      simp only [M, mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨a,rfl⟩,ha⟩
        exact congrArg g (hf ((hgr a).symm.trans ha))
      · rintro rfl
        exact ⟨⟨x,rfl⟩,hgr x⟩
    simp [FiberDegree, hF]

private lemma regular_factors {L R E : Type} [Fintype L] [Fintype R]
    (left : E → L) (right : E → R) (k : ℕ) (S : Finset E)
    (hl : ∀ x, FiberDegree left S x = k) (hr : ∀ y, FiberDegree right S y = k) :
    ∃ M : Fin k → Finset E, (∀ i, M i ⊆ S) ∧ Pairwise (fun i j => Disjoint (M i) (M j)) ∧
      (∀ i x, FiberDegree left (M i) x = 1) ∧ (∀ i y, FiberDegree right (M i) y = 1) := by
  induction k generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨M, hM, hMl, hMr⟩ := regular_matching left right S (Nat.zero_lt_succ k) hl hr
    have remove {V : Type} (p : E → V) (v : V) (hS : FiberDegree p S v = k+1)
        (hm : FiberDegree p M v = 1) : FiberDegree p (S \ M) v = k := by
      have hf : ((S \ M).filter fun e => p e = v) =
          (S.filter fun e => p e = v) \ (M.filter fun e => p e = v) := by
        ext e
        simp only [mem_filter, mem_sdiff]
        tauto
      have hs : (M.filter fun e => p e = v) ⊆ (S.filter fun e => p e = v) := by
        intro e he
        exact mem_filter.mpr ⟨hM (mem_filter.mp he).1, (mem_filter.mp he).2⟩
      unfold FiberDegree at *
      rw [hf, card_sdiff_of_subset hs, hS, hm]
      omega
    obtain ⟨F,hF,hd,hFl,hFr⟩ := ih (S \ M) (fun x => remove left x (hl x) (hMl x))
      (fun y => remove right y (hr y) (hMr y))
    refine ⟨Fin.cases M F, ?_, ?_, ?_, ?_⟩
    · exact Fin.cases hM (fun i => (hF i).trans sdiff_subset)
    · have hdis (i) : Disjoint (F i) M := disjoint_left.mpr fun e he hm => (mem_sdiff.mp (hF i he)).2 hm
      intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i => ?_) i
      · exact Fin.cases (fun h => (h rfl).elim) (fun j _ => (hdis j).symm) j
      · exact Fin.cases (fun _ => hdis i) (fun j h => hd (fun h' => h (congrArg Fin.succ h'))) j
    · exact Fin.cases hMl hFl
    · exact Fin.cases hMr hFr

private def Incidence {W E : Type} (ends : E → Sym2 W) (S : Finset E) (w : W) : ℕ :=
  (S.filter fun e => w ∈ ends e).card

private lemma bipartite_factors {W E : Type} [Fintype W] [DecidableEq W]
    (ends : E → Sym2 W) (color : W → Bool)
    (hc : ∀ e, ∃ a b, ends e = s(a,b) ∧ color a ≠ color b)
    (k : ℕ) (S : Finset E) (hr : ∀ w, Incidence ends S w = k) :
    ∃ M : Fin k → Finset E, (∀ i, IsTJoin ends univ (M i)) ∧
      Pairwise (fun i j => Disjoint (M i) (M j)) := by
  let L := {w : W // color w = false}
  let R := {w : W // color w = true}
  have orient (e : E) : ∃ (x : L) (y : R), ends e = s(x.val,y.val) := by
    obtain ⟨a,b,hab,hc'⟩ := hc e
    cases ha : color a <;> cases hb : color b
    · exact (hc' (ha.trans hb.symm)).elim
    · exact ⟨⟨a,ha⟩,⟨b,hb⟩,hab⟩
    · exact ⟨⟨b,hb⟩,⟨a,ha⟩,hab.trans (Sym2.eq_swap)⟩
    · exact (hc' (ha.trans hb.symm)).elim
  choose left right hp using orient
  have leftDeg (M : Finset E) (x : L) : FiberDegree left M x = Incidence ends M x.val := by
    unfold FiberDegree Incidence
    congr 1
    ext e
    have hn : x.val ≠ (right e).val := by
      intro h
      have := x.property.symm.trans ((congrArg color h).trans (right e).property)
      simp at this
    simp only [mem_filter, hp e, Sym2.mem_iff, hn, or_false, and_congr_right_iff]
    exact fun _ => ⟨fun he => (congrArg Subtype.val he).symm, fun he => Subtype.ext he.symm⟩
  have rightDeg (M : Finset E) (y : R) : FiberDegree right M y = Incidence ends M y.val := by
    unfold FiberDegree Incidence
    congr 1
    ext e
    have hn : y.val ≠ (left e).val := by
      intro h
      have := y.property.symm.trans ((congrArg color h).trans (left e).property)
      simp at this
    simp only [mem_filter, hp e, Sym2.mem_iff, hn, false_or, and_congr_right_iff]
    exact fun _ => ⟨fun he => (congrArg Subtype.val he).symm, fun he => Subtype.ext he.symm⟩
  obtain ⟨M, _, hdisj, hl, hr'⟩ := regular_factors left right k S
    (fun x => (leftDeg S x).trans (hr x.val)) (fun y => (rightDeg S y).trans (hr y.val))
  refine ⟨M, fun i w => ?_, hdisj⟩
  change Odd (Incidence ends (M i) w) ↔ w ∈ (univ : Finset W)
  cases hw : color w
  · have h := (leftDeg (M i) ⟨w,hw⟩).symm.trans (hl i ⟨w,hw⟩)
    simp [h]
  · have h := (rightDeg (M i) ⟨w,hw⟩).symm.trans (hr' i ⟨w,hw⟩)
    simp [h]

private def Branch {W E : Type} [DecidableEq W] (ends : E → Sym2 W)
    (A : Finset E) (B : Fin 5 → Finset W) : Prop :=
  let G := SimpleGraph.fromRel (fun u v => ∃ e ∈ A, ends e = s(u,v))
  Pairwise (fun i j => Disjoint (B i) (B j)) ∧
  (∀ i, (G.induce (B i : Set W)).Connected) ∧
  (∀ i, Odd (B i).card ↔ i ≠ 1) ∧
  (∀ i j : Fin 5, (i : ℕ) < 2 → 2 ≤ (j : ℕ) →
    ∃ a ∈ B i, ∃ b ∈ B j, ∃ e ∈ A, ends e = s(a,b))

private def Cuts {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (A : Finset E) (k : ℕ) : Prop :=
  ∀ Y : Finset W, Odd Y.card → k ≤ (cutSet ends Y ∩ A).card

private def Critical {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (A : Finset E) (k : ℕ) : Prop :=
  ∀ e ∈ A, (∃ B, Branch ends (A.erase e) B) →
    ∃ Y : Finset W, Odd Y.card ∧ e ∈ cutSet ends Y ∧ (cutSet ends Y ∩ A).card = k

private lemma exists_critical {W E : Type} [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (k : ℕ)
    (hb : ∃ B, Branch ends univ B) (hk : Cuts ends univ k) :
    ∃ (A : Finset E) (B : Fin 5 → Finset W), Branch ends A B ∧ Cuts ends A k ∧ Critical ends A k := by
  let candidates : Finset (Finset E) := univ.filter fun A => (∃ B, Branch ends A B) ∧ Cuts ends A k
  have hu : (univ : Finset E) ∈ candidates := mem_filter.mpr ⟨mem_univ _,hb,hk⟩
  obtain ⟨A, hA, hmin⟩ := exists_min_image candidates card ⟨univ,hu⟩
  obtain ⟨⟨B,hAB⟩,hAC⟩ := (mem_filter.mp hA).2
  refine ⟨A,B,hAB,hAC,?_⟩
  intro e he hB
  have hsmall : ¬ Cuts ends (A.erase e) k := by
    intro hcut
    have hmem : A.erase e ∈ candidates := mem_filter.mpr ⟨mem_univ _,hB,hcut⟩
    have h := hmin _ hmem
    rw [card_erase_of_mem he] at h
    have := card_pos.mpr (show A.Nonempty from ⟨e,he⟩)
    omega
  unfold Cuts at hsmall
  push Not at hsmall
  obtain ⟨Y,hodd,hlt⟩ := hsmall
  have hge := hAC Y hodd
  have hEq : cutSet ends Y ∩ A.erase e = (cutSet ends Y ∩ A).erase e := by
    ext f
    simp only [mem_inter, mem_erase]
    tauto
  rw [hEq] at hlt
  have hmem : e ∈ cutSet ends Y ∩ A := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hlt
    omega
  rw [card_erase_of_mem hmem] at hlt
  exact ⟨Y,hodd,(mem_inter.mp hmem).1,by omega⟩

private def HasFactor {W E : Type} (ends : E → Sym2 W) (A : Finset E) (k : ℕ) : Prop :=
  ∃ d : ℕ, 2*k ≤ 3*(d+1) ∧ ∃ S ⊆ A, ∀ w, Incidence ends S w = d

private def Packed {W E : Type} [Fintype W] [DecidableEq W]
    (ends : E → Sym2 W) (A : Finset E) (k c : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Finset E), (∀ i, S i ⊆ A) ∧ (∀ i, IsTJoin ends univ (S i)) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (2 / 3 : ℝ) * k - c ≤ m

private def Balanced {W : Type} [Fintype W] (color : W → Bool) : Prop :=
  Fintype.card {w : W // color w = false} = Fintype.card {w : W // color w = true}

/-- Equal color-class sizes and no spanning regular factor within one join of the rate. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (W E : Type) [Fintype W] [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (color : W → Bool),
    (∀ e, ∃ a b, ends e = s(a,b) ∧ color a ≠ color b) → Even (Fintype.card W) →
    ∀ (k : ℕ) (A : Finset E) (B : Fin 5 → Finset W), 2 ≤ k → Branch ends A B → Cuts ends A k →
      Critical ends A k → Balanced color → ¬ HasFactor ends A k → Packed ends A k c

/-- Unequal color-class sizes after restricting to a critical edge set. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ (W E : Type) [Fintype W] [Fintype E] [DecidableEq W]
    (ends : E → Sym2 W) (color : W → Bool),
    (∀ e, ∃ a b, ends e = s(a,b) ∧ color a ≠ color b) → Even (Fintype.card W) →
    ∀ (k : ℕ) (A : Finset E) (B : Fin 5 → Finset W), 2 ≤ k → Branch ends A B → Cuts ends A k →
      Critical ends A k → ¬ Balanced color → Packed ends A k c

theorem main : H1 → H2 → OMA.R_opg_packing_t_joins_R1.H2 := by
  intro h1 h2
  obtain ⟨c,hc⟩ := h1
  obtain ⟨d,hd⟩ := h2
  let allowance := max 1 (max c d)
  have hone : (1 : ℝ) ≤ (allowance : ℝ) := by
    exact_mod_cast (le_max_left 1 (max c d))
  refine ⟨allowance, ?_⟩
  intro W E _ _ _ ends color G hcolor heven hObs k hCut
  by_cases hk : 2 ≤ k
  case neg =>
    have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,by linarith⟩
  obtain ⟨B,hBdis,hBconn,hBodd,hBedge⟩ := hObs
  have hbranch : Branch ends univ B := by
    refine ⟨hBdis,?_,hBodd,?_⟩
    · have heq : SimpleGraph.fromRel (fun u v => ∃ e ∈ (univ : Finset E), ends e = s(u,v)) =
          SimpleGraph.fromRel (fun u v => ∃ e, ends e = s(u,v)) := by
        congr 1
        funext u v
        simp
      simpa only [heq] using hBconn
    · simpa only [mem_univ, true_and] using hBedge
  obtain ⟨A,B,hAB,hAC,hcrit⟩ := exists_critical ends k ⟨B,hbranch⟩ (by simpa [Cuts] using hCut)
  have liftPacking {a : ℕ} (ha : a ≤ allowance) (hp : Packed ends A k a) :
      ∃ (m : ℕ) (S : Fin m → Finset E), (∀ i, IsTJoin ends univ (S i)) ∧
        Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (2 / 3 : ℝ) * k - allowance ≤ m := by
    obtain ⟨m,S,_,hj,hdisj,hsize⟩ := hp
    have ha' : (a : ℝ) ≤ (allowance : ℝ) := by exact_mod_cast ha
    exact ⟨m,S,hj,hdisj,by linarith⟩
  by_cases hbal : Balanced color
  · by_cases hf : HasFactor ends A k
    · obtain ⟨n,hn,S,_,hS⟩ := hf
      obtain ⟨M,hM,hdisj⟩ := bipartite_factors ends color hcolor n S hS
      refine ⟨n,M,hM,hdisj,?_⟩
      have hn' : 2*(k : ℝ) ≤ 3*((n : ℝ)+1) := by exact_mod_cast hn
      linarith
    · exact liftPacking ((le_max_left c d).trans (le_max_right 1 _))
        (hc W E ends color hcolor heven k A B hk hAB hAC hcrit hbal hf)
  · exact liftPacking ((le_max_right c d).trans (le_max_right 1 _))
      (hd W E ends color hcolor heven k A B hk hAB hAC hcrit hbal)

end

end OMA.R_opg_packing_t_joins_R1_H2_R1
