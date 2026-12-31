import OMAReductions.R_opg_ramsey_properties_of_cayley_graphs_R2

-- Credit: @Cameron-Lyons

-- Credit: @longvvy

/-!
Integer lifts as in B. Green, arXiv:math/0304183, and the projection argument
of Q. Li, arXiv:2612.34536, §2. Instead of counting all sets we count small
witnesses. Maximising the difference count subject to a lower bound on
expansion gives a dense graph after deleting a few exceptional points.
-/

open Nat renaming mul_le_mul → mle, mul_le_mul_left → mL, mul_le_mul_right → mR, pow_le_pow_left → pL, pow_le_pow_right → pR, clog → clg, add_le_add_left → aL, add_le_add → ale
open Fintype renaming card → fc
open Real renaming log → rlg
open Function
open LinearMap renaming proj → prj, ker → kerL, mem_ker → mkK
open Finset renaming mem_filter → mF, mem_union_right → uR, mem_union_left → uL, mem_sdiff → mD, mem_image → mI, mem_biUnion → mB, mem_sub → mS, mem_univ → mU, mem_insert_self → iS, card_le_card → cLE, card_le_card_of_injOn → ci, card_image_le → cIm, card_union_le → cUn, card_union_of_disjoint → cDj, card_image_of_injective → cIi, card_insert_le → isC, card_univ → cU, card_pos → cP, card_sub_le → cS, sum_le_sum → sl, sum_add_distrib → sA, sum_sub_distrib → ss, sum_const → sK, sum_congr → sC, mul_sum → muS, sdiff_subset → subD, union_subset → subU, disjoint_left → sL, mem_insert_of_mem → iM
open Function renaming Injective → Inj
open SimpleGraph renaming isClique_iff → cli
private abbrev FS := Finset

namespace CyclicWitness

noncomputable section

abbrev FT := Fintype
abbrev DE := DecidableEq
open Finset Module
open scoped Pointwise RealInnerProductSpace Classical

def hsW (T D : FS ℝ) (x : ℝ) :=
  T.filter λ y ↦ x - y ∉ D

lemma manyW {X T D E : FS ℝ} {L : ℕ}
    (hL : 0 < L) (hX : #X = 128 * L)
    (hbad : ∀ x ∈ X, #T < 16 * (hsW T D x).card)
    (hE : 32 * #E ≤ #T) :
    ∃ y ∈ T, 4 * L < (X.filter λ x ↦ x - y ∉ D ∪ E).card := by
  by_contra! h
  have hx (x : ℝ) (hx : x ∈ X) : #T < 32 * (hsW T (D ∪ E) x).card := by
    have hsub : hsW T D x ⊆ hsW T (D ∪ E) x ∪ E.image (λ z ↦ x - z) := by
      intro y hy
      obtain ⟨hy, hd⟩ := mF.1 hy
      by_cases he : x - y ∈ E
      · exact uR _ (mI.2 ⟨_, he, sub_sub_cancel x y⟩)
      · exact uL _ (mF.2 ⟨hy, by simp [hd, he]⟩)
    have hc := (cLE hsub).trans ((cUn _ _).trans
      (aL (cIm) _))
    have := hbad x hx
    omega
  have htot : (∑ x ∈ X, (hsW T (D ∪ E) x).card) ≤ #T * (4 * L) := by
    simp only [hsW, card_filter] at h ⊢
    rw [sum_comm]
    exact (sl h).trans_eq (by simp)
  have hlt := sum_lt_sum_of_nonempty (show X.Nonempty from cP.1 (by omega)) hx
  rw [← muS, sK, smul_eq_mul, hX] at hlt
  nlinarith

lemma grX {X T D : FS ℝ} {L : ℕ}
    (hL : 0 < L) (hX : #X = 128 * L)
    (hbig : 32 * (128 * L) ^ 2 ≤ #T)
    (hbad : ∀ x ∈ X, #T < 16 * (hsW T D x).card)
    (j : ℕ) (hj : j ≤ 128 * L) :
    ∃ Y ⊆ T, #Y ≤ j ∧ 4 * L * j ≤ ((X - Y) \ D).card := by
  induction j with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ j ih =>
    obtain ⟨Y, hY, hc, hd⟩ := ih (by omega)
    let E := (X - Y) \ D
    have he : 32 * #E ≤ #T := by
      refine le_trans (mL 32 ?_) hbig
      exact (cLE subD).trans (cS.trans
        (by rw [sq, hX]; exact mL _ (by omega)))
    obtain ⟨y, hy, ht⟩ := manyW hL hX hbad he
    let Z := (X.filter λ x ↦ x - y ∉ D ∪ E).image (λ x ↦ x - y)
    have hz : 4 * L < #Z := by
      rwa [show #Z = _ from cIi _ (sub_left_injective (b := y))]
    have hdis : Disjoint Z E := by
      apply sL.2
      intro z hz he
      obtain ⟨x, hx, rfl⟩ := mI.1 hz
      exact (mF.1 hx).2 (uR _ he)
    have hsub : Z ∪ E ⊆ (X - insert y Y) \ D := by
      intro z h
      rcases mem_union.1 h with h|h
      · obtain ⟨x, hx, rfl⟩ := mI.1 h
        obtain ⟨hx, hn⟩ := mF.1 hx
        exact mD.2 ⟨mS.2 ⟨x, hx, y, iS .., rfl⟩,
          λ hh ↦ hn (uL _ hh)⟩
      · obtain ⟨ht, hd⟩ := mD.1 h
        obtain ⟨u, hu, v, hv, rfl⟩ := mS.1 ht
        exact mD.2 ⟨mS.2 ⟨u, hu, v, iM hv, rfl⟩, hd⟩
    refine ⟨insert y Y, insert_subset hy hY, (isC ..).trans (by omega), ?_⟩
    have hle := cLE hsub
    rw [cDj hdis] at hle
    change 4 * L * j ≤ #E at hd
    rw [Nat.mul_succ]
    omega

def topW (L : ℕ) (T : FS ℝ) : FS ℝ :=
  Classical.choose (exists_max_image
    (T.powerset.filter λ U ↦ L * #U ≤ (U - U).card)
    (λ U ↦ (U - U).card) ⟨∅, by simp⟩)

lemma spW (L : ℕ) (T : FS ℝ) :
    topW L T ⊆ T ∧ L * (topW L T).card ≤ (topW L T - topW L T).card ∧
    ∀ U ⊆ T, L * #U ≤ (U - U).card →
      (U - U).card ≤ (topW L T - topW L T).card := by
  have h := Classical.choose_spec (exists_max_image
    (T.powerset.filter λ U ↦ L * #U ≤ (U - U).card)
    (λ U ↦ (U - U).card) ⟨∅, by simp⟩)
  obtain ⟨hs, he⟩ := mF.1 h.1
  exact ⟨mem_powerset.1 hs, he, λ U hu hb ↦
    h.2 U (mF.2 ⟨mem_powerset.2 hu, hb⟩)⟩

lemma satW {T B : FS ℝ} {L : ℕ} (hB : B ⊆ T) :
    ((B - B) \ (topW L T - topW L T)).card ≤ L * #B := by
  let U := topW L T
  obtain ⟨hu, he, hm⟩ := spW L T
  let F := (B - B) \ (U - U)
  have hs : (U - U) ∪ F ⊆ (U ∪ B) - (U ∪ B) := by
    intro z hz
    rcases mem_union.1 hz with h|h
    · obtain ⟨x,hx,y,hy,rfl⟩ := mS.1 h
      exact mS.2 ⟨_, uL _ hx, _, uL _ hy, rfl⟩
    · obtain ⟨x,hx,y,hy,rfl⟩ := mS.1 (mD.1 h).1
      exact mS.2 ⟨_, uR _ hx, _, uR _ hy, rfl⟩
  have hc := cLE hs
  rw [cDj (sL.2 λ _ h hf ↦ (mD.1 hf).2 h)] at hc
  change #F ≤ _
  by_contra! h
  have hle : L * (U ∪ B).card ≤ ((U ∪ B) - (U ∪ B)).card :=
    calc
      _ ≤ L * (#U + #B) := mL _ (cUn ..)
      _ ≤ _ := by rw [mul_add]; exact (ale he h.le).trans hc
  have := hm _ (subU hu hB) hle
  exact this.not_gt (lt_of_lt_of_le (Nat.lt_add_of_pos_right (show 0 < #F by omega)) hc)

lemma cutW {T : FS ℝ} {L : ℕ} (hL : 0 < L)
    (hbig : 32 * (128 * L) ^ 2 ≤ #T) :
    ∃ V ⊆ T, #T ≤ #V + 128 * L ∧
      ∀ x ∈ V, 16 * (hsW V (topW L T - topW L T) x).card ≤ #T := by
  let D := topW L T - topW L T
  let B := T.filter λ x ↦ #T < 16 * (hsW T D x).card
  have hb : #B < 128 * L := by
    by_contra! h
    obtain ⟨X,hx,hc⟩ := exists_subset_card_eq h
    obtain ⟨Y,hy,hcy,hd⟩ := grX hL hc hbig (λ x h ↦ (mF.1 (hx h)).2) _ le_rfl
    have hs : (X - Y) \ D ⊆ ((X ∪ Y) - (X ∪ Y)) \ D := by
      intro z hz
      obtain ⟨h, hn⟩ := mD.1 hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mS.1 h
      exact mD.2 ⟨mS.2 ⟨_, uL _ hx, _, uR _ hy, rfl⟩, hn⟩
    have ht : X ⊆ T := hx.trans (filter_subset ..)
    have hu := (hd.trans (cLE hs)).trans (satW (L := L) (subU ht hy))
    have hv := hu.trans (mL _ (cUn ..))
    nlinarith
  refine ⟨T \ B, subD, ?_, ?_⟩
  · rw [card_sdiff_of_subset (show B ⊆ T from filter_subset ..)]
    omega
  intro x hx
  obtain ⟨ht, hn⟩ := mD.1 hx
  have hs : hsW (T \ B) D x ⊆ hsW T D x := filter_subset_filter _ subD
  exact (mL _ (cLE hs)).trans
    (le_of_not_gt λ h ↦ hn (mF.2 ⟨ht, h⟩))

lemma trW {L : ℕ} {V : FS ℝ}
    (h : L ^ 2 < (topW L V - topW L V).card) (x : ℝ) (hx : x ∈ V) :
    ∃ a ∈ topW L V, ∃ b ∈ topW L V, ∃ c ∈ topW L V, a - b + c = x := by
  let U := topW L V
  have hl : L < #U := by
    by_contra! he
    exact h.not_ge (cS.trans (by rw [sq]; exact mle he he))
  by_contra! hn
  let F := U.image λ c ↦ x - c
  have hd : Disjoint (U - U) F := by
    refine sL.2 ?_
    intro z hz hf
    obtain ⟨c,hc,rfl⟩ := mI.1 hf
    obtain ⟨a,ha,b,hb,he⟩ := mS.1 hz
    exact hn a ha b hb c hc (eq_sub_iff_add_eq.1 he)
  have hs : (U - U) ∪ F ⊆ insert x U - insert x U := by
    refine subU (sub_subset_sub (subset_insert ..) (subset_insert ..)) ?_
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mI.1 hz
    exact mS.2 ⟨_, iS .., _, iM hc, rfl⟩
  have hc := cLE hs
  rw [cDj hd, show #F = #U from
    cIi _ sub_right_injective] at hc
  obtain ⟨hu, he, hm⟩ := spW L V
  have hb : L * (insert x U).card ≤ (insert x U - insert x U).card :=
    (mL L (isC ..)).trans (by
      rw [Nat.mul_succ]; exact (ale he hl.le).trans hc)
  have := hm _ (insert_subset hx hu) hb
  exact this.not_gt (lt_of_lt_of_le (Nat.lt_add_of_pos_right (show 0 < #U by omega)) hc)

lemma sizeW {V D : FS ℝ} (hv : 0 < #V)
    (hd : ∀ x ∈ V, 8 * (hsW V D x).card ≤ #V) : #V ≤ 2 * #D := by
  obtain ⟨x,hx⟩ := cP.1 hv
  have hs : V ⊆ hsW V D x ∪ D.image (λ z ↦ x - z) := by
    intro y hy
    by_cases he : x - y ∈ D
    · exact uR _ (mI.2 ⟨_, he, sub_sub_cancel x y⟩)
    · exact uL _ (mF.2 ⟨hy,he⟩)
  have hc := (cLE hs).trans ((cUn _ _).trans
    (aL cIm _))
  have := hd x hx
  omega

lemma exW {L k : ℕ} (hL : 0 < L) (hk : 64 * (128 * L) ^ 2 ≤ k)
    (j : ℕ) (T : FS ℝ) (ht : k + 2 * (128 * L) * j ≤ 2 * #T)
    (hm : (topW L T - topW L T).card < 2 ^ j) :
    ∃ V ⊆ T, ∃ D : FS ℝ, k ≤ 2 * #V ∧ #V ≤ 2 * #D ∧
      #D ≤ 2 * (topW L V - topW L V).card ∧
      (∀ x ∈ V, 8 * (hsW V D x).card ≤ #V) ∧
      (∀ z ∈ D, -z ∈ D) := by
  induction j generalizing T with
  | zero =>
    have hb : 32 * (128 * L) ^ 2 ≤ #T := by omega
    obtain ⟨V,_,hc,hd⟩ := cutW hL hb
    have hi : 256 * L ≤ #T := by nlinarith
    have h := sizeW (V := V) (D := topW L T - topW L T)
      (by omega) (λ x hx ↦ by have := hd x hx; omega)
    rw [pow_zero] at hm
    omega
  | succ j ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨V,hv,hc,hd⟩ := cutW hL (T := T) (by omega)
    have hi : 256 * L ≤ #T := by nlinarith
    have hd' : ∀ x ∈ V, 8 * (hsW V (topW L T - topW L T) x).card ≤ #V :=
      λ x hx ↦ by have := hd x hx; omega
    by_cases he : (topW L T - topW L T).card ≤ 2 * (topW L V - topW L V).card
    · refine ⟨V,hv,_,by omega,sizeW (by omega) hd',he,hd',?_⟩
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mS.1 hz
      exact mS.2 ⟨_,hy,_,hx,(neg_sub ..).symm⟩
    rw [pow_succ] at hm
    obtain ⟨W,hw,h⟩ := ih V (by omega) (by omega)
    exact ⟨W,hw.trans hv,h⟩

section Energy

variable {X I : Type} [FT X] [DE X] [FT I]
  {f : I → EuclideanSpace ℝ X}

lemma bsW (hf : Orthonormal ℝ f) (S : FS X) :
    ∑ i, (∑ x ∈ S, f i x) ^ 2 ≤ (#S : ℝ) := by
  let v : EuclideanSpace ℝ X := WithLp.toLp 2 (λ x ↦ if x ∈ S then (1 : ℝ) else 0)
  have h := hf.sum_inner_products_le (s := univ) v
  rw [EuclideanSpace.real_norm_sq_eq] at h
  simpa [PiLp.inner_apply, Real.norm_eq_abs, sq_abs, v, apply_ite,
    Real.inner_apply, mul_ite, sum_ite_mem] using h

lemma bpW (a b : ℝ) : (a - b)^2 ≤ 2 * a^2 + 2 * b^2 := by
  nlinarith [sq_nonneg (a+b)]

def enW (f : I → EuclideanSpace ℝ X) (p : X × X) :=
  ∑ i, (f i p.1 - f i p.2) ^ 2

lemma bfW (hf : Orthonormal ℝ f) (S : FS (X × X))
    (h₁ : Set.InjOn Prod.fst (S : Set (X × X)))
    (h₂ : Set.InjOn Prod.snd (S : Set (X × X)))
    (he : ∀ p ∈ S, ∀ q ∈ S, ∀ i, f i p.1 - f i p.2 = f i q.1 - f i q.2) :
    ∑ p ∈ S, enW f p ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h|⟨q,hq⟩
  · simp [h]
  have ha := bsW hf (S.image Prod.fst)
  have hb := bsW hf (S.image Prod.snd)
  simp_rw [sum_image h₁, card_image_of_injOn h₁] at ha
  simp_rw [sum_image h₂, card_image_of_injOn h₂] at hb
  have hr : ∑ i, (∑ p ∈ S, (f i p.1 - f i p.2))^2 ≤ 4 * (#S : ℝ) := by
    simp_rw [ss]
    refine (sl (λ i _ ↦ bpW _ _)).trans ?_
    rw [sA, ← muS, ← muS]
    linarith
  have hc (i : I) : ∑ p ∈ S, (f i p.1 - f i p.2) =
      #S * (f i q.1 - f i q.2) := by
    rw [sC rfl (λ p hp ↦ he p hp q hq i), sK, nsmul_eq_mul]
  simp_rw [hc, mul_pow, ← muS] at hr
  rw [sC rfl (show ∀ p ∈ S, enW f p = enW f q from
    λ p hp ↦ sC rfl (λ i _ ↦ congrArg (· ^ 2) (he p hp q hq i))),
    sK, nsmul_eq_mul]
  have hp : 0 < (#S : ℝ) := by exact_mod_cast cP.2 (show S.Nonempty from ⟨_,hq⟩)
  apply le_of_mul_le_mul_left _ hp
  unfold enW
  rw [← mul_assoc, ← sq, mul_comm _ (4 : ℝ)]
  exact hr

def egW (a : X → ℝ) (D : FS ℝ) :=
  (univ : FS (X × X)).filter λ p ↦ a p.1 - a p.2 ∈ D

lemma upW (hf : Orthonormal ℝ f) (a : X → ℝ) (ha : Inj a)
    (D : FS ℝ) (hr : ∀ x y z w, a x - a y = a z - a w →
      ∀ i, f i x - f i y = f i z - f i w) :
    ∑ p ∈ egW a D, enW f p ≤ 4 * (#D : ℝ) := by
  let g := λ p : X × X => a p.1 - a p.2
  have hs : ∀ p ∈ egW a D, g p ∈ D := λ _ h ↦ (mF.1 h).2
  rw [← sum_fiberwise_of_maps_to hs]
  refine (sl (g := λ _ ↦ (4 : ℝ)) ?_).trans_eq (by simp [mul_comm])
  intro d _
  let S := (egW a D).filter (λ p ↦ g p = d)
  have he (p : X × X) (hp : p ∈ S) (q : X × X) (hq : q ∈ S) :
      a p.1 - a p.2 = a q.1 - a q.2 :=
    (mF.1 hp).2.trans (mF.1 hq).2.symm
  refine bfW hf S ?_ ?_ (λ p hp q hq ↦ hr _ _ _ _ (he p hp q hq))
  · intro p hp q hq h
    have hh := he p hp q hq
    rw [h] at hh
    exact Prod.ext h (ha (sub_right_injective hh))
  · intro p hp q hq h
    have hh := he p hp q hq
    rw [h] at hh
    exact Prod.ext (ha (sub_left_injective hh)) h

omit [DE X] in
lemma feW (u : X → ℝ) :
    (∑ p : X × X, (u p.1 - u p.2)^2) =
      2 * fc X * (∑ x, u x ^ 2) - 2 * (∑ x, u x)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [sub_sq, sA, ss, sK, cU,
    nsmul_eq_mul, ← muS, ← sum_mul]
  ring

omit [DE X] in
lemma loss (a : X → ℝ) (D : FS ℝ) (hs : ∀ d ∈ D, -d ∈ D)
    (hd : ∀ x, 8 * (univ.filter λ y ↦ a x - a y ∉ D).card ≤ fc X)
    (u : X → ℝ) (hu : ∑ x, u x ^ 2 = 1) :
    (∑ p : X × X with a p.1 - a p.2 ∉ D, (u p.1 - u p.2)^2) ≤ (fc X : ℝ) := by
  let S := (univ : FS (X × X)).filter λ p ↦ a p.1 - a p.2 ∉ D
  have h : (∑ p ∈ S, u p.1 ^ 2) ≤ (fc X : ℝ) / 8 := by
    unfold S
    rw [sum_filter, Fintype.sum_prod_type]
    refine (sl (g := λ x ↦ (fc X : ℝ) / 8 * u x ^ 2) ?_).trans_eq
      (by rw [← muS, hu, mul_one])
    intro x _
    simp only [← sum_filter, sK, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), mul_comm]
    exact_mod_cast hd x
  have hs' (p : X × X) (hp : p ∈ S) : p.swap ∈ S := by
    refine mF.2 ⟨mU _, λ hh ↦ (mF.1 hp).2 ?_⟩
    simpa using hs _ hh
  have hswap : ∑ p ∈ S, u p.2 ^ 2 = ∑ p ∈ S, u p.1 ^ 2 :=
    sum_bij (λ p _ ↦ p.swap) hs' (λ _ _ _ _ h ↦ Prod.swap_injective h)
      (λ p hp ↦ ⟨_, hs' p hp, rfl⟩) (λ _ _ ↦ rfl)
  refine (sl (s := S) λ p _ ↦ bpW (u p.1) (u p.2)).trans ?_
  rw [sA, ← muS, ← muS, hswap]
  linarith [Nat.cast_nonneg (α := ℝ) (fc X)]

lemma rbW (hf : Orthonormal ℝ f) (a : X → ℝ) (ha : Inj a)
    (D : FS ℝ) (hs : ∀ d ∈ D, -d ∈ D)
    (hd : ∀ x, 8 * (univ.filter λ y ↦ a x - a y ∉ D).card ≤ fc X)
    (hr : ∀ x y z w, a x - a y = a z - a w →
      ∀ i, f i x - f i y = f i z - f i w) :
    fc X * fc I ≤ 4 * #D + 2 * fc X := by
  have h (i : I) : (fc X : ℝ) - 2 * (∑ x, f i x)^2 ≤
      ∑ p ∈ egW a D, (f i p.1 - f i p.2)^2 := by
    have hu : ∑ x, f i x ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hf.norm_eq_one i, one_pow]
    have ht := sum_filter_add_sum_filter_not (univ : FS (X × X))
      (λ p ↦ a p.1 - a p.2 ∈ D) (λ p ↦ (f i p.1 - f i p.2)^2)
    rw [feW (λ x ↦ f i x), hu] at ht
    unfold egW
    linarith [loss a D hs hd _ hu]
  have hb := bsW hf univ
  rw [cU] at hb
  have hu := upW hf a ha D hr
  unfold enW at hu
  rw [sum_comm] at hu
  have ht := (sl (s := univ) (λ i _ ↦ h i)).trans hu
  rw [ss, sK, cU, nsmul_eq_mul, ← muS] at ht
  have he : (fc X : ℝ) * fc I ≤ 4 * #D + 2 * (fc X : ℝ) := by
    linarith
  exact_mod_cast he

end Energy

/- A list of at most s linear equations cuts out the same subspace.
   In a d-dimensional subspace, at most d coordinates are needed. -/
section Encode

variable {s : ℕ}

lemma cpW {A : Type} (g : A → (Fin s → ℝ) →ₗ[ℝ] ℝ) (P : A → Prop)
    (W : Submodule ℝ (Fin s → ℝ)) (n : ℕ) (hn : finrank ℝ W ≤ n) :
    ∃ c : Fin n → Option A, (∀ i a, c i = some a → P a) ∧
      ∀ v ∈ W, (∀ i a, c i = some a → g a v = 0) → ∀ a, P a → g a v = 0 := by
  induction n generalizing W with
  | zero =>
    refine ⟨λ _ ↦ none, by simp, λ v hv _ a _ ↦ ?_⟩
    have hh : W = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [hh, Submodule.mem_bot] at hv
    rw [hv, map_zero]
  | succ n ih =>
    by_cases he : ∀ v ∈ W, ∀ a, P a → g a v = 0
    · exact ⟨λ _ ↦ none, by simp, λ v hv _ ↦ he v hv⟩
    push Not at he
    obtain ⟨v,hv,a,ha,hne⟩ := he
    have hl : W ⊓ kerL (g a) < W :=
      lt_of_le_not_ge inf_le_left λ h ↦ hne (mkK.1 ((h hv).2))
    have := Submodule.finrank_lt_finrank_of_lt hl
    obtain ⟨c,hc,hg⟩ := ih _ (by omega : finrank ℝ ↥(W ⊓ kerL (g a)) ≤ n)
    refine ⟨Fin.cons (some a) c, ?_, ?_⟩
    · intro i b h
      cases i using Fin.cases with
      | zero => simp at h; exact h ▸ ha
      | succ i => exact hc i b (by simpa using h)
    · intro u hu h
      exact hg u ⟨hu, mkK.2 (h 0 a (by simp))⟩
        λ i b hb ↦ h i.succ b (by simpa using hb)

lemma grW {A : Type} [FT A] (e : A → ℝ) (he : Inj e)
    (S : FS (Fin s → A)) (W : Submodule ℝ (Fin s → ℝ))
    (hw : ∀ u ∈ S, (e ∘ u) ∈ W) :
    #S ≤ (fc A + 1) ^ finrank ℝ W := by
  obtain ⟨c,_,hc⟩ := cpW (λ i : Fin s => prj i) (λ _ ↦ True)
    W _ le_rfl
  let F := λ (u : ↥S) i => (c i).map u.1
  have hin : Inj F := by
    intro u v h
    have hv := hc _ (W.sub_mem (hw u u.2) (hw v v.2))
    have hz : ∀ i a, c i = some a →
        (prj a : (Fin s → ℝ) →ₗ[ℝ] ℝ) ((e ∘ u.1) - (e ∘ v.1)) = 0 := by
      intro i a hi
      have hh := congrFun h i
      simp [F, hi] at hh
      change e (u.1 a) - e (v.1 a) = 0
      rw [hh, sub_self]
    apply Subtype.ext
    funext i
    exact he (sub_eq_zero.1 (hv hz i trivial))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F hin

abbrev Tri (s : ℕ) := Fin s × Fin s × Fin s
abbrev RW (s : ℕ) := Tri s × Tri s × Tri s × Tri s

def fmW (p : Tri s) : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
  let f := λ i : Fin s => (prj i : (Fin s → ℝ) →ₗ[ℝ] ℝ)
  f p.1 - f p.2.1 + f p.2.2

def row (p : RW s) : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
  fmW p.1 - fmW p.2.1 - (fmW p.2.2.1 - fmW p.2.2.2)

def spc (u : Fin s → ℝ) : Submodule ℝ (Fin s → ℝ) :=
  ⨅ p : RW s, ⨅ (_ : row p u = 0), kerL (row p)

lemma inS {u v : Fin s → ℝ} :
    v ∈ spc u ↔ ∀ p, row p u = 0 → row p v = 0 := by
  simp [spc, Submodule.mem_iInf]

lemma ctG {A : Type} [FT A] (e : A → ℝ) (he : Inj e)
    (S : FS (Fin s → A)) (d : ℕ)
    (hd : ∀ u ∈ S, finrank ℝ (spc (e ∘ u)) ≤ d) :
    #S ≤ (s^12 + 1)^s * (fc A + 1)^d := by
  have hcode (u : Fin s → A) :
      ∃ c : Fin s → Option (RW s), (∀ i a, c i = some a → row a (e ∘ u) = 0) ∧
        ∀ v, (∀ i a, c i = some a → row a v = 0) → v ∈ spc (e ∘ u) := by
    obtain ⟨c,hc,h⟩ := cpW row (λ a ↦ row a (e ∘ u) = 0) ⊤ s (by simp)
    exact ⟨c,hc,λ v hv ↦ inS.2 (h v Submodule.mem_top hv)⟩
  choose c hc hh using hcode
  have hf (b) (hb : b ∈ S.image c) :
      (S.filter λ u ↦ c u = b).card ≤ (fc A + 1)^d := by
    obtain ⟨u,hu,rfl⟩ := mI.1 hb
    refine le_trans (grW e he _ (spc (e ∘ u)) ?_) (pR (by omega) (hd u hu))
    intro v hv
    apply hh u
    rw [← (mF.1 hv).2]
    exact hc v
  refine (S.card_le_mul_card_image _ hf).trans ?_
  rw [mul_comm]
  apply mR
  refine (card_le_univ _).trans ?_
  simp [RW, Tri]
  exact le_of_eq (by ring)

end Encode

lemma eqF {s : ℕ} {u v : Fin s → ℝ} (hv : v ∈ spc u)
    (p q : Tri s) (he : fmW p u = fmW q u) : fmW p v = fmW q v := by
  have h := inS.1 hv (p,q,p,p)
  simpa [row, he, sub_eq_zero] using h

lemma dmW {s : ℕ} (u : Fin s → ℝ) (V D : FS ℝ)
    (hu : ∀ i, u i ∈ V) (ht : ∀ x ∈ V, ∃ p : Tri s, fmW p u = x)
    (hs : ∀ d ∈ D, -d ∈ D)
    (hd : ∀ x ∈ V, 8 * (hsW V D x).card ≤ #V) :
    #V * finrank ℝ (spc u) ≤ 4 * #D + 2 * #V := by
  choose t h using λ x : ↥V => ht x x.2
  let F : spc u →ₗ[ℝ] EuclideanSpace ℝ ↥V :=
    (WithLp.linearEquiv 2 ℝ (↥V → ℝ)).symm.toLinearMap.comp
      (LinearMap.pi λ x ↦ (fmW (t x)).comp (spc u).subtype)
  have hi : Inj F := by
    intro v w he
    apply Subtype.ext
    funext i
    let x : ↥V := ⟨u i,hu i⟩
    have hx : fmW (t x) u = fmW (i,i,i) u := by rw [h]; simp [fmW, x]
    have heq : fmW (t x) v.1 = fmW (t x) w.1 :=
      congrArg (λ z : EuclideanSpace ℝ ↥V => z x) he
    rw [eqF v.2 _ _ hx, eqF w.2 _ _ hx] at heq
    simpa [fmW] using heq
  let W := LinearMap.range F
  let b := stdOrthonormalBasis ℝ W
  let f := W.subtypeₗᵢ ∘ b
  have hf : Orthonormal ℝ f := W.subtypeₗᵢ.orthonormal_comp_iff.2 b.orthonormal
  have hr (x y z w : ↥V) (he : x.1 - y.1 = z.1 - w.1) (i) :
      f i x - f i y = f i z - f i w := by
    obtain ⟨v,hv⟩ := (b i).2
    have he' : row (t x,t y,t z,t w) u = 0 := by simp [row, h, he]
    have hh := inS.1 v.2 _ he'
    change (b i).1 x - (b i).1 y = (b i).1 z - (b i).1 w
    rw [← hv]
    exact sub_eq_zero.1 hh
  have hdr (x : ↥V) :
      8 * (univ.filter λ y : ↥V => x.1 - y.1 ∉ D).card ≤ fc ↥V := by
    rw [Fintype.card_coe]
    refine le_trans (mL 8 ?_) (hd x x.2)
    exact ci Subtype.val
      (λ y hy ↦ mF.2 ⟨y.2,(mF.1 hy).2⟩)
      Subtype.val_injective.injOn
  have hh := rbW hf Subtype.val Subtype.val_injective D hs hdr hr
  simpa only [Fintype.card_coe, Fintype.card_fin, W, LinearMap.finrank_range_of_inj hi] using hh

section Witness

variable {A : Type} [FT A] [DE A]

def suW {s : ℕ} (e : A → ℝ) (u : Fin s → A) :=
  univ.image (e ∘ u)

def canW (e : A → ℝ) (k r s m : ℕ) : FS (Fin s → A) :=
  univ.filter λ u ↦
    k ≤ 8 * m ∧ 1024 * r * s ≤ m ∧
    (suW e u - suW e u).card = m ∧
    k * finrank ℝ (spc (e ∘ u)) ≤ 32 * m

omit [DE A] in
lemma witW (e : A → ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : k = 2 ^ r)
    (hb : 64 * (128 * (1024 * r)) ^ 2 ≤ k)
    (T : FS ℝ) (hT : #T = k) (he : ∀ x ∈ T, ∃ a, e a = x) :
    ∃ s ≤ k, ∃ m ≤ k * k, ∃ u ∈ canW e k r s m, suW e u ⊆ T := by
  let L := 1024 * r
  have ht : k + 2 * (128 * L) * (r + r + 1) ≤ 2 * #T := by
    rw [hT]
    have h : 2 * (128 * L) * (r+r+1) ≤ k := by
      unfold L
      nlinarith
    omega
  have hm : (topW L T - topW L T).card < 2 ^ (r+r+1) := by
    have h := cLE (spW L T).1
    refine lt_of_le_of_lt (cS.trans (mle h h)) ?_
    rw [hT,hk,pow_succ,pow_add]
    have : 0 < 2 ^ r * 2 ^ r := by positivity
    omega
  obtain ⟨V,hv,D,hn,hd,hc,hh,hs⟩ := exW (L := L) (by unfold L; omega) hb _ T ht hm
  let U := topW L V
  obtain ⟨hu,hb',_⟩ := spW L V
  have huT : U ⊆ T := hu.trans hv
  have huc : #U ≤ k := (cLE huT).trans_eq hT
  choose g hg using λ x : ↥U => he x (huT x.2)
  let u := g ∘ U.equivFin.symm
  have hmem (i) : e (u i) ∈ U := by
    unfold u
    rw [comp_apply, hg]
    exact Subtype.property _
  have honto (x) (hx : x ∈ U) : ∃ i, (e ∘ u) i = x :=
    ⟨U.equivFin ⟨x,hx⟩, by simp [u,hg]⟩
  have hsup : suW e u = U := by
    ext x
    simp only [suW,mI,mU,true_and]
    exact ⟨λ ⟨i,hi⟩ ↦ hi ▸ hmem i, honto x⟩
  have hm' : k ≤ 8 * (U - U).card := by unfold U; omega
  have hl : L ^ 2 < (U - U).card := by
    have : 64 * (128 * L) ^ 2 ≤ k := hb
    have : 0 < L := by unfold L; omega
    nlinarith
  have ht' : ∀ x ∈ V, ∃ p : Tri #U, fmW p (e ∘ u) = x := by
    intro x hx
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := trW hl x hx
    obtain ⟨i,hi⟩ := honto a ha
    obtain ⟨j,hj⟩ := honto b hb
    obtain ⟨l,hl⟩ := honto c hc
    refine ⟨(i,j,l), ?_⟩
    change (e ∘ u) i - (e ∘ u) j + (e ∘ u) l = x
    rw [hi,hj,hl,h]
  have hd' := dmW (e ∘ u) V D (λ i ↦ hu (hmem i)) ht' hs hh
  refine ⟨#U,huc,(U - U).card,cS.trans (mle huc huc),
    u,mF.2 ⟨mU _,hm',hb',by rw [hsup],?_⟩,by rw [hsup]; exact huT⟩
  refine (mR _ hn).trans ?_
  rw [mul_assoc]
  change #D ≤ 2 * (U - U).card at hc
  omega

lemma bdW {r k q s m : ℕ}
    (hr : 1 ≤ r) (hq : 4096 * q ≤ k)
    (hm : k ≤ 8 * m) (hl : 1024 * r * s ≤ m)
    (hb : 1024 * r ≤ k) :
    8 * ((r + 1 + (r + r + 1) + 1) + ((r * 12 + 1) * s + q * (32 * m / k)) + 1) ≤ m := by
  have ha := Nat.div_mul_le_self (32 * m) k
  have hb' := mL (32 * m / k) hq
  rw [← mul_assoc, mul_comm _ 4096, mul_assoc, mul_comm (32 * m / k) q] at hb'
  have ht : s ≤ r * s := by simpa using mR s hr
  rw [mul_assoc] at hl
  rw [add_mul, one_mul, mul_comm r 12, mul_assoc]
  omega

def fxW (P : FS A) (b : Bool) : FS (FS A) :=
  univ.filter λ W ↦ ∀ x ∈ P, (x ∈ W ↔ b = true)

lemma fcW (P : FS A) (b : Bool) :
    (fxW P b).card * 2 ^ #P ≤ 2 ^ fc A := by
  have h : (fxW P b).card ≤ (univ \ P).powerset.card := by
    refine ci (λ W ↦ W \ P) ?_ ?_
    · exact λ W _ ↦ mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
    intro W hw V hv he
    ext x
    by_cases hx : x ∈ P
    · exact ((mF.1 hw).2 x hx).trans ((mF.1 hv).2 x hx).symm
    · have hh : x ∈ W \ P ↔ x ∈ V \ P := by rw [show W \ P = V \ P from he]
      simpa [hx] using hh
  refine (mR _ h).trans_eq ?_
  rw [card_powerset, ← pow_add, card_sdiff_add_card_eq_card (subset_univ _), cU]

lemma ucW {B C : Type} [DE C]
    (S : FS B) (F : B → FS C) (p t n : ℕ) (hc : #S ≤ 2 ^ t)
    (h : ∀ b ∈ S, (F b).card * 2 ^ (p + t) ≤ n) :
    (S.biUnion F).card * 2 ^ p ≤ n := by
  apply le_of_mul_le_mul_right _ (show 0 < 2^t by positivity)
  rw [mul_assoc, ← pow_add]
  refine (mR _ card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sl h).trans ?_
  rw [sK, smul_eq_mul, mul_comm n]
  exact mR _ hc

def fbW (e : A → ℝ) (P : FS ℝ → FS A) (k r : ℕ) :=
  (range (k+1)).biUnion λ s ↦
    (range (k*k+1)).biUnion λ m ↦
      (canW e k r s m).biUnion λ u ↦
        (univ : FS Bool).biUnion (fxW (P (suW e u)))

lemma bcW (e : A → ℝ) (he : Inj e)
    (P : FS ℝ → FS A)
    (hP : ∀ U : FS ℝ, (∀ x ∈ U, ∃ a, e a = x) → (U - U).card ≤ 4 * (P U).card + 1)
    {r k q : ℕ} (hr : 1 ≤ r) (hk : k = 2 ^ r) (hb : 1024 * r ≤ k)
    (hN : fc A + 1 ≤ 2 ^ q) (hq : 4096 * q ≤ k) :
    (fbW e P k r).card * 2 ^ 1 ≤ 2 ^ fc A := by
  have hk' : 0 < k := by rw [hk]; positivity
  apply ucW _ _ 1 (r+1)
  · rw [card_range, pow_succ, ← hk]; omega
  intro s hs
  have hs' := Nat.le_of_lt_succ (mem_range.1 hs)
  apply ucW _ _ _ (r+r+1)
  · rw [card_range,pow_succ,pow_add,← hk]
    have : 0 < k*k := by positivity
    omega
  intro m _
  let d := 32 * m / k
  apply ucW _ _ _ ((r * 12 + 1) * s + q * d)
  · have hd (u) (hu : u ∈ canW e k r s m) : finrank ℝ (spc (e ∘ u)) ≤ d := by
      apply (Nat.le_div_iff_mul_le hk').mpr
      rw [mul_comm]
      exact (mF.1 hu).2.2.2.2
    refine (ctG e he _ d hd).trans ?_
    rw [pow_add, pow_mul, pow_mul]
    refine mle (pL ?_ _) (pL hN _)
    have h : s ^ 12 ≤ k ^ 12 := pL hs' _
    rw [pow_succ 2 (r * 12), pow_mul, ← hk]
    have : 0 < k ^ 12 := by positivity
    omega
  intro u hu
  obtain ⟨hm,hl,heq,_⟩ := (mF.1 hu).2
  have hp := hP (suW e u) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mI.1 hx
    exact ⟨_,rfl⟩)
  have hbud := bdW hr hq hm hl hb
  apply ucW _ _ _ 1
  · simp
  intro b _
  refine (mL _ (pR (by decide : 0 < 2) ?_)).trans
    (fcW _ b)
  unfold d
  omega

lemma avW (e : A → ℝ) (he : Inj e)
    (P : FS ℝ → FS A)
    (hP : ∀ U : FS ℝ, (∀ x ∈ U, ∃ a, e a = x) → (U - U).card ≤ 4 * (P U).card + 1)
    {r k q : ℕ} (hr : 1 ≤ r) (hk : k = 2 ^ r) (hb : 64 * (128 * (1024 * r)) ^ 2 ≤ k)
    (hN : fc A + 1 ≤ 2 ^ q) (hq : 4096 * q ≤ k) :
    ∃ W : FS A, ∀ t : FS A, ∀ b : Bool,
      (∀ U ⊆ t.image e, ∀ z ∈ P U, (z ∈ W ↔ b = true)) → #t ≤ k := by
  have h := bcW e he P hP hr hk (by nlinarith) hN hq
  have hn : ¬ univ ⊆ fbW e P k r := by
    intro hs
    have hle := cLE hs
    rw [cU,Fintype.card_finset] at hle
    have : 0 < 2 ^ fc A := by positivity
    rw [pow_one] at h
    omega
  obtain ⟨W,_,hw⟩ := not_subset.1 hn
  refine ⟨W,λ t b ht ↦ ?_⟩
  by_contra! hc
  have hti : k ≤ (t.image e).card := by rw [cIi _ he]; omega
  obtain ⟨T,hT,heq⟩ := exists_subset_card_eq hti
  obtain ⟨s,hs,m,hm,u,hu,hsu⟩ := witW e hr hk hb T heq (by
    intro x hx
    obtain ⟨a,_,ha⟩ := mI.1 (hT hx)
    exact ⟨_,ha⟩)
  apply hw
  exact mB.2 ⟨s,mem_range.2 (by omega),mB.2
    ⟨m,mem_range.2 (by omega),mB.2 ⟨u,hu,mB.2
      ⟨b,mU _,mF.2 ⟨mU _,ht _ (hsu.trans hT)⟩⟩⟩⟩⟩

end Witness

section Cyclic

variable {G : Type} [AddCommGroup G] [FT G] {N : ℕ} [NeZero N]
  (e : G ≃+ ZMod N)

def lv (x : G) : ℝ := (e x).val

omit [FT G] in
lemma ilW : Inj (lv e) := by
  intro x y h
  exact e.injective (ZMod.val_injective N (Nat.cast_injective (R := ℝ) h))

def rep (d : G) := if (e d).val ≤ (e (-d)).val then d else -d

omit [FT G] in
lemma rnW (d : G) : rep e (-d) = rep e d := by
  unfold rep
  rw [neg_neg]
  rcases lt_trichotomy (e d).val (e (-d)).val with h|h|h
  · rw [if_neg (not_le.2 h), if_pos h.le]
  · rw [if_pos h.ge, if_pos h.le]
    exact e.injective (ZMod.val_injective N h.symm)
  · rw [if_pos h.le, if_neg (not_le.2 h)]

def btW (U : FS ℝ) : FS G := by
  exact univ.filter λ z ↦ ∃ x y : G, lv e x ∈ U ∧ lv e y ∈ U ∧
    x ≠ y ∧ rep e (x - y) = z

omit [NeZero N] in
lemma inB {U : FS ℝ} {z : G} :
    z ∈ btW e U ↔ ∃ x y : G, lv e x ∈ U ∧ lv e y ∈ U ∧
      x ≠ y ∧ rep e (x - y) = z := by
  simp [btW]

omit [FT G] in
lemma subV {x y : G} (h : (e y).val ≤ (e x).val) :
    lv e (x-y) = lv e x - lv e y := by
  unfold lv
  rw [map_sub, ZMod.val_sub h, Nat.cast_sub h]

lemma goodB (U : FS ℝ) (h : ∀ a ∈ U, ∃ x, lv e x = a) :
    (U - U).card ≤ 4 * (btW e U).card + 1 := by
  let B := btW e U
  let F := B.image (lv e) ∪ B.image (λ d ↦ lv e (-d))
  have hp (x y : G) (hx : lv e x ∈ U) (hy : lv e y ∈ U)
      (hn : x ≠ y) (hle : (e y).val ≤ (e x).val) :
      lv e x - lv e y ∈ F := by
    rw [← subV e hle]
    have hr : rep e (x-y) ∈ B := (inB e).2 ⟨x,y,hx,hy,hn,rfl⟩
    unfold rep at hr
    split at hr
    · exact uL _ (mem_image_of_mem _ hr)
    · exact uR _ (mI.2 ⟨_,hr,by simp⟩)
  have hs : U - U ⊆ insert 0 (F ∪ F.image Neg.neg) := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mS.1 hz
    obtain ⟨x,rfl⟩ := h _ ha
    obtain ⟨y,rfl⟩ := h _ hb
    by_cases he : x = y
    · simp [he]
    apply iM
    rcases le_total (e y).val (e x).val with hl|hl
    · exact uL _ (hp x y ha hb he hl)
    · exact uR _ (mI.2 ⟨_,hp y x hb ha (Ne.symm he) hl,neg_sub ..⟩)
  have hf : #F ≤ #B + #B :=
    (cUn ..).trans (ale cIm cIm)
  have hg : (F ∪ F.image Neg.neg).card ≤ #F + #F :=
    (cUn ..).trans (aL cIm _)
  change _ ≤ 4 * #B + 1
  have := (cLE hs).trans (isC ..)
  omega

end Cyclic

lemma thW {r : ℕ} (hr : 64 ≤ r) :
    64 * (128 * (1024 * r)) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    rw [pow_succ 2 r]
    nlinarith [mR r hr]

lemma ceilP {q : ℕ} (hq : 1 < q) :
    2 ^ clg 2 q ≤ 2 * q := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hq
  cases he : clg 2 q with
  | zero => simp; omega
  | succ n =>
    rw [he, Nat.pred_succ] at h
    rw [pow_succ]
    omega

lemma logW {N : ℕ} (hN : 2 ≤ N) :
    (clg 2 (N+1) : ℝ) ≤ 4 * rlg N := by
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2)
    (show 1 < N+1 by omega)
  let q := clg 2 (N+1)
  have hle : (2 : ℝ) ^ q.pred ≤ N := by
    exact_mod_cast Nat.le_of_lt_succ h
  have ht := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at ht
  have hk := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ N by exact_mod_cast hN)
  have hs : (q : ℝ) ≤ q.pred + (1 : ℝ) := by
    exact_mod_cast (show q ≤ q.pred + 1 by unfold q; rw [Nat.pred_eq_sub_one]; omega)
  have hl : (1 : ℝ) / 2 < rlg 2 := by linarith [Real.log_two_gt_d9]
  change (q : ℝ) ≤ _
  nlinarith [Nat.cast_nonneg (α := ℝ) q.pred]

lemma parW {N : ℕ} (hN : 2 ≤ N) :
    ∃ r q : ℕ, 1 ≤ r ∧ 64 * (128 * (1024 * r)) ^ 2 ≤ 2 ^ r ∧
      N + 1 ≤ 2 ^ q ∧ 4096 * q ≤ 2 ^ r ∧
      (2 : ℝ) ^ r ≤ (2 ^ 64 * 8) * rlg N := by
  let q := clg 2 (N+1)
  have hn : N+1 ≤ 2 ^ q := Nat.le_pow_clog (by decide) _
  have hq : 1 < q := by
    by_contra! h
    have := hn.trans (pR (by decide : 0 < 2) h)
    norm_num at this
    omega
  refine ⟨64 + clg 2 q,q,by omega,thW (by omega),hn,?_,?_⟩
  · rw [pow_add]
    exact mle (by norm_num) (Nat.le_pow_clog (by decide) q)
  · rw [pow_add, mul_assoc]
    have he : (2 : ℝ) ^ clg 2 q ≤ 2 * q := by exact_mod_cast ceilP hq
    have hl : (q : ℝ) ≤ 4 * rlg N := logW hN
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

open OMA.S_opg_ramsey_properties_of_cayley_graphs

lemma goW {G : Type} [AddCommGroup G] [FT G] {N : ℕ} [NeZero N]
    (e : G ≃+ ZMod N) (W : FS G) (k : ℕ)
    (hw : ∀ t : FS G, ∀ b : Bool,
      (∀ U ⊆ t.image (lv e), ∀ z ∈ btW e U, (z ∈ W ↔ b = true)) → #t ≤ k)
    (t : FS G) (b : Bool)
    (ht : ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      ((cayley {d : G | rep e d ∈ W}).Adj x y ↔ b = true)) : #t ≤ k := by
  apply hw t b
  intro U hu z hz
  obtain ⟨x,y,hx,hy,hne,rfl⟩ := (inB e).1 hz
  have hm (a : G) (ha : lv e a ∈ U) : a ∈ t := by
    obtain ⟨c,hc,he⟩ := mI.1 (hu ha)
    exact ilW e he ▸ hc
  have h := ht x (hm x hx) y (hm y hy) hne
  rw [cayley, SimpleGraph.fromRel_adj] at h
  change (x ≠ y ∧ (rep e (x-y) ∈ W ∨ rep e (y-x) ∈ W) ↔ b = true) at h
  rw [← neg_sub x y, rnW] at h
  simpa [hne] using h

end

end CyclicWitness

open Finset CyclicWitness OMA.S_opg_ramsey_properties_of_cayley_graphs

theorem OMA.solution : OMA.R_opg_ramsey_properties_of_cayley_graphs_R2.H1 := by
  classical
  refine ⟨2 ^ 64 * 8, ?_⟩
  intro G _ _ hN hcyc
  have hn : 2 ≤ Nat.card G := by rwa [Nat.card_eq_fintype_card]
  let _ : NeZero (Nat.card G) := ⟨by omega⟩
  let e := (zmodAddCyclicAddEquiv (G := G) ⟨hcyc⟩).symm
  obtain ⟨r,q,hr,hb,hq,hk,hlog⟩ := parW hN
  obtain ⟨W,hw⟩ := avW (lv e) (ilW e) (btW e) (goodB e)
    hr rfl hb hq hk
  have bound (t : FS G) (ht : #t ≤ 2 ^ r) :
      (#t : ℝ) ≤ 2 ^ 64 * 8 * rlg (fc G) :=
    le_trans (by exact_mod_cast ht) hlog
  refine ⟨{d : G | rep e d ∈ W}, ?_, ?_, ?_⟩
  · intro d hd
    change rep e (-d) ∈ W
    rwa [rnW]
  · intro t ht
    rw [cli] at ht
    exact bound t (goW e W _ hw t true (λ _ hx _ hy hn ↦
      iff_of_true (ht hx hy hn) rfl))
  · intro t ht
    rw [SimpleGraph.isIndepSet_iff] at ht
    exact bound t (goW e W _ hw t false (λ _ hx _ hy hn ↦
      iff_of_false (ht hx hy hn) (by decide)))
