import OMAStatements.S_mo_247486
import Mathlib

-- Problem: mo-247486
-- Upstream: https://mathoverflow.net/questions/247486
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_247486
open OMA.S_mo_247486 Finsupp
open scoped Pointwise
noncomputable section

variable {G : Type*} [Group G] {H : Subgroup G}
abbrev q1 (H : Subgroup G) := BoundedCosetPoset H

instance : Fact (H ≤ ⊤) := ⟨le_top⟩

def q3 (g : G) : Set.Icc H ⊤ ↪o q1 H :=
  .ofMapLEIff (fun K => ⟨MulOpposite.op g • (K.1 : Set G), .inr ⟨K.1, K.2.1, g, rfl⟩⟩)
    fun _ _ => Set.smul_set_subset_smul_set_iff

instance : BoundedOrder (q1 H) where
  bot := ⟨∅, .inl rfl⟩
  top := ⟨.univ, .inr ⟨⊤, le_top, 1, by simp⟩⟩
  bot_le _ := Set.empty_subset _
  le_top _ := Set.subset_univ _

lemma q45 (g : G) : q3 g ⊤ = (⊤ : q1 H) := Subtype.ext Set.smul_set_univ

lemma q6 (g : G) (K : Set.Icc H ⊤) : g ∈ (q3 g K).1 := mem_own_rightCoset K.1.toSubmonoid g

lemma q13 (g : G) (K : Set.Icc H ⊤) : ⊥ < q3 g K :=
  bot_lt_iff_ne_bot.2 fun h => (congrArg Subtype.val h).subset (q6 g K)

lemma q10 (p : q1 H) (hp : p ≠ ⊥) : ∃ g K, p = q3 g K := by
  obtain ⟨s, rfl | ⟨K, hK, g, rfl⟩⟩ := p
  · exact (hp rfl).elim
  · exact ⟨g, ⟨K, hK, le_top⟩, rfl⟩

lemma q14 (p : q1 H) (g : G) (hg : g ∈ p.1) : ∃ K, p = q3 g K := by
  obtain ⟨x, K, rfl⟩ := q10 p fun h => (congrArg Subtype.val h).subset hg
  exact ⟨K, Subtype.ext ((rightCoset_eq_iff _).2 ((mem_rightCoset_iff _).1 hg))⟩

variable (e : Set.Icc H ⊤ ≃o Finset (Fin 2))

open Classical in
def q16 (p : q1 H) : ℕ :=
  if p = ⊥ then 0 else (e ⟨H ⊔ MulAction.stabilizer G p.1, le_sup_left, le_top⟩).card + 1

lemma q18 (g : G) (K : Set.Icc H ⊤) : q16 e (q3 g K) = (e K).card + 1 := by
  rw [q16, if_neg (q13 g K).ne']
  congr 3
  refine Subtype.ext ?_
  change H ⊔ MulAction.stabilizer G (MulOpposite.op g • (K.1 : Set G)) = K.1
  simp [K.2.1]

lemma q22 (p : q1 H) : q16 e p ≤ 3 := by
  unfold q16
  split
  · omega
  · exact Nat.succ_le_succ (card_finset_fin_le _)

lemma q23 : StrictMono (q16 e) := by
  intro p q h
  rcases eq_or_ne p ⊥ with rfl | hp
  · simp [q16, h.ne_bot]
  · obtain ⟨g, K, rfl⟩ := q10 p hp
    obtain ⟨L, rfl⟩ := q14 q g (h.le (q6 g K))
    simpa [q18] using Finset.card_lt_card (e.strictMono ((q3 g).lt_iff_lt.1 h))

lemma q28 (p q : q1 H) (h : p ⋖ q) : q16 e q ≤ q16 e p + 1 := by
  rcases eq_or_ne p ⊥ with rfl | hp
  · obtain ⟨g, L, rfl⟩ := q10 q h.lt.ne'
    obtain rfl : L = ⊥ := by
      by_contra hL
      exact h.2 (q13 g ⊥) ((q3 g).strictMono (Ne.bot_lt hL))
    simp [q18]
  · obtain ⟨g, K, rfl⟩ := q10 p hp
    obtain ⟨L, rfl⟩ := q14 q g (h.le (q6 g K))
    have := ((apply_covBy_apply_iff e).2 (h.of_image (q3 g))).card_finset
    simp [q18] at this ⊢
    omega

section
variable {Q : Type*} [PartialOrder Q]
def q31 : Fin 0 ↪o Q := .ofIsEmpty
def q32 (x : Q) : Fin 1 ↪o Q := .ofStrictMono (fun _ => x) (Subsingleton.strictMono _)
def q36 (x : Q) := (LinearMap.range (orderBoundary Q 1)).mkQ (single (q32 x) 1)

lemma q35 (c : Fin 1 ↪o Q) : c = q32 (c 0) :=
  DFunLike.ext _ _ fun _ => congrArg c (Subsingleton.elim _ _)

lemma q37 (c : Fin 1 ↪o Q) (a : ℂ) : orderBoundary Q 0 (single c a) = single q31 a := by
  simp [orderBoundary, show (Fin.succAboveOrderEmb (0 : Fin 1)).trans c = q31 from DFunLike.ext _ _ finZeroElim]

lemma q38 {x y : Q} (h : x ≤ y) : q36 x = q36 y := by
  rcases h.lt_or_eq with h | rfl
  · let c : Fin 2 ↪o Q := .ofStrictMono ![x, y] (strictMono_vecEmpty.vecCons h)
    have hc (j : Fin 2) : (Fin.succAboveOrderEmb j).trans c = q32 (c (j.succAbove 0)) := q35 _
    have : orderBoundary Q 1 (single c 1) = single (q32 y) 1 - single (q32 x) 1 := by
      simp [orderBoundary, Fin.sum_univ_two, hc, c, sub_eq_add_neg]
    exact ((Submodule.Quotient.eq _).2 (this ▸ LinearMap.mem_range_self _ _)).symm
  · rfl

lemma q39 (x : Q) (z : OrderChains Q 0) : ∃ w, orderBoundary Q 0 w = z :=
  ⟨single (q32 x) (z q31), (q37 _ _).trans (Finsupp.ext fun c => by
    rw [show c = q31 from DFunLike.ext _ _ finZeroElim, single_eq_same])⟩
end

def q46 (K : Set.Icc H ⊤) (hK : K ≠ ⊤) (g : G) : Set.Ioo (⊥ : q1 H) ⊤ :=
  ⟨q3 g K, q13 g K, ((q3 g).strictMono hK.lt_top).trans_le le_top⟩

end
end OMA.Aux_mo_247486

open OMA.S_mo_247486 OMA.Aux_mo_247486 in
theorem OMA.solution : type_of% @OMA.S_mo_247486.main := by
  intro G _ _ H ⟨e⟩
  refine ⟨⟨⊥, ⊤, fun x => ⟨bot_le, le_top⟩⟩, ⟨4, fun s hs => ?_⟩, ?_⟩
  · classical
    let F := Flag.ofIsMaxChain s hs
    let f (x : F) : Fin 4 := ⟨q16 e x, Nat.lt_succ_of_le (q22 e _)⟩
    have hf : StrictMono f := fun _ _ h => q23 e h
    refine (Nat.card_eq_of_bijective f ⟨hf.injective, fun i => ?_⟩).trans (Nat.card_fin 4)
    induction i using Fin.induction with
    | zero => exact ⟨⟨⊥, F.bot_mem⟩, Fin.ext (if_pos rfl)⟩
    | succ i ih =>
      obtain ⟨a, ha⟩ := ih
      replace ha : q16 e a.1 = i := congrArg Fin.val ha
      obtain ⟨b, hb⟩ := exists_covBy_of_wellFoundedLT (a := a) fun h => by
        have : q16 e ⊤ ≤ q16 e a.1 := (q23 e).monotone (h (b := ⟨⊤, F.top_mem⟩) (le_top : a.1 ≤ ⊤))
        rw [← q45 1, q18, map_top] at this
        simp at this
        have := i.2
        omega
      refine ⟨b, Fin.ext ?_⟩
      have := q23 e (show a.1 < b.1 from hb.lt)
      have := q28 e _ _ (Flag.coe_covBy_coe.2 hb)
      show q16 e b.1 = i + 1
      omega
  intro x y _ n ⟨c⟩ z hz
  have h i j (h : i < j) : q16 e (c i).1 < q16 e (c j).1 := q23 e (c.strictMono h)
  have h₁ i := q23 e (c i).2.1
  have h₂ i := q23 e (c i).2.2
  have h₃ := q22 e y
  rcases n with _ | _ | n
  · exact q39 (c 0) z
  · have := h 0 1 (by decide)
    have := h₁ 0
    have := h₂ 1
    obtain rfl : x = ⊥ := by
      by_contra hx
      have := q23 e (Ne.bot_lt hx)
      omega
    obtain rfl : y = ⊤ := by
      by_contra hy
      have := q23 e (Ne.lt_top hy)
      have := q22 e ⊤
      omega
    have hb : (⊥ : Set.Icc H ⊤) ≠ ⊤ := fun h => by simpa using congrArg (Finset.card ∘ e) h
    let P (g : G) := q36 (q46 (H := H) ⊥ hb g)
    have step (K hK g) : P g = q36 (q46 K hK g) := q38 ((q3 g).monotone bot_le)
    let S : Subgroup G :=
      { carrier := {a | ∀ x, P (a * x) = P x}
        one_mem' := by simp
        mul_mem' := fun ha hb x => by rw [mul_assoc, ha, hb]
        inv_mem' := fun ha x => by rw [← ha, mul_inv_cancel_left] }
    have hS (i : Fin 2) : (e.symm {i}).1 ≤ S := fun a ha x => by
      have hK : e.symm {i} ≠ ⊤ := fun h => by simpa using congrArg (Finset.card ∘ e) h
      rw [step _ hK, step _ hK x]
      exact congrArg q36 (Subtype.ext (Subtype.ext ((rightCoset_eq_iff _).2 (by simpa using ha))))
    have hP g : P g = P 1 := by
      have h : (e.symm {0} ⊔ e.symm {1}).1 = ⊤ := by
        rw [← map_sup]
        exact congrArg Subtype.val (map_top e.symm)
      simpa using h.ge.trans (sup_le (hS 0) (hS 1)) (Subgroup.mem_top g) 1
    have key p : q36 p = P 1 := by
      obtain ⟨g, K, h⟩ := q10 p.1 p.2.1.ne'
      have hK : K ≠ ⊤ := by
        rintro rfl
        exact p.2.2.ne (h.trans (q45 g))
      rw [show p = q46 K hK g from Subtype.ext h, ← step, hP]
    have : (LinearMap.range (orderBoundary _ 1)).mkQ =
        (Finsupp.lapply q31 ∘ₗ orderBoundary (Set.Ioo (⊥ : q1 H) ⊤) 0).smulRight (P 1) := by
      ext c
      rw [q35 c]
      exact (key _).trans (by simp [q37])
    refine (Submodule.Quotient.mk_eq_zero (LinearMap.range (orderBoundary _ 1))).1 ?_
    simpa [show orderBoundary _ 0 z = 0 from hz] using LinearMap.congr_fun this z
  · have := h ⟨0, by omega⟩ ⟨1, by omega⟩ Nat.zero_lt_one
    have := h ⟨1, by omega⟩ ⟨2, by omega⟩ Nat.one_lt_two
    have := h₁ ⟨0, by omega⟩
    have := h₂ ⟨2, by omega⟩
    omega
