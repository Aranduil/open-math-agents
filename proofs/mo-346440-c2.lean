import OMAStatements.S_mo_346440_c2
import Mathlib

namespace OMA.P_mo_346440_c2

open OMA.S_mo_346440_c2 Finset

variable {n : ℕ}

/-- Permutations are read as linear orders on the letters: `a` stands before `b` if `w a < w b`. -/
abbrev Om (n : ℕ) := Equiv.Perm (Fin n)

/-- Half the sign of the order of `a` and `b`. -/
noncomputable def e (w : Om n) (a b : Fin n) : ℂ :=
  if w a < w b then 1 / 2 else if w b < w a then -1 / 2 else 0

lemma e_anti (w : Om n) (a b : Fin n) : e w b a = -e w a b := by
  unfold e
  rcases lt_trichotomy (w a) (w b) with h | h | h
  · rw [if_neg h.asymm, if_pos h, if_pos h]; ring
  · simp [h]
  · rw [if_pos h, if_neg h.asymm, if_pos h]; ring

/-- `w` and `w'` order the letters of `B` in the same way. -/
def Agree (B : Finset (Fin n)) (w w' : Om n) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, (w a < w b ↔ w' a < w' b)

lemma Agree.mono {A B : Finset (Fin n)} (h : A ⊆ B) {w w' : Om n} (hw : Agree B w w') :
    Agree A w w' := fun a ha b hb => hw a (h ha) b (h hb)

lemma Agree.symm {B : Finset (Fin n)} {w w' : Om n} (hw : Agree B w w') : Agree B w' w :=
  fun a ha b hb => (hw a ha b hb).symm

lemma Agree.trans {B : Finset (Fin n)} {w w' w'' : Om n} (h : Agree B w w') (h' : Agree B w' w'') :
    Agree B w w'' := fun a ha b hb => (h a ha b hb).trans (h' a ha b hb)

/-- `G` depends only on the order of the letters of `B`. -/
def Dep (B : Finset (Fin n)) (G : Om n → ℂ) : Prop := ∀ w w', Agree B w w' → G w = G w'

lemma Dep.mono {A B : Finset (Fin n)} (h : A ⊆ B) {G : Om n → ℂ} (hG : Dep A G) : Dep B G :=
  fun w w' hw => hG w w' (hw.mono h)

lemma Dep.mul {B : Finset (Fin n)} {G H : Om n → ℂ} (hG : Dep B G) (hH : Dep B H) :
    Dep B (fun w => G w * H w) := fun w w' hw => by simp only [hG w w' hw, hH w w' hw]

/-- Sum of `e w a b` over `b ∈ B`. -/
noncomputable def E (a : Fin n) (B : Finset (Fin n)) (w : Om n) : ℂ := ∑ b ∈ B, e w a b

/-- Sum of `e w a b` over `a ∈ A`, `b ∈ B`. -/
noncomputable def EE (A B : Finset (Fin n)) (w : Om n) : ℂ := ∑ a ∈ A, E a B w

lemma dep_e {B : Finset (Fin n)} {a b : Fin n} (ha : a ∈ B) (hb : b ∈ B) :
    Dep B (fun w => e w a b) := fun w w' hw => by
  simp only [e, hw a ha b hb, hw b hb a ha]

lemma dep_E {S B : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) (hB : B ⊆ S) : Dep S (E a B) :=
  fun w w' hw => Finset.sum_congr rfl fun _ hb => dep_e ha (hB hb) w w' hw

lemma dep_EE {S A B : Finset (Fin n)} (hA : A ⊆ S) (hB : B ⊆ S) : Dep S (EE A B) :=
  fun w w' hw => Finset.sum_congr rfl fun _ ha => dep_E (hA ha) hB w w' hw

lemma EE_insert_right {A B : Finset (Fin n)} {a : Fin n} (ha : a ∉ B) (w : Om n) :
    EE A (insert a B) w = EE A B w - E a A w := by
  unfold EE E
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_insert ha, e_anti w a c]
  ring

lemma EE_insert_left {A B : Finset (Fin n)} {a : Fin n} (ha : a ∉ A) (w : Om n) :
    EE (insert a A) B w = E a B w + EE A B w := by
  unfold EE
  rw [Finset.sum_insert ha]

lemma E_union {A B : Finset (Fin n)} (h : Disjoint A B) (a : Fin n) (w : Om n) :
    E a (A ∪ B) w = E a A w + E a B w := Finset.sum_union h

/-- The span of the functions `(y + E a (S \ a)) G` with `a ∈ S` and `G` depending on `S \ a`. -/
noncomputable def W (y : ℂ) (S : Finset (Fin n)) : Submodule ℂ (Om n → ℂ) :=
  Submodule.span ℂ {F | ∃ a ∈ S, ∃ G, Dep (S.erase a) G ∧ F = fun w => (y + E a (S.erase a) w) * G w}

lemma mem_W {y : ℂ} {T : Finset (Fin n)} {a : Fin n} (ha : a ∉ T) {G : Om n → ℂ} (hG : Dep T G) :
    (fun w => (y + E a T w) * G w) ∈ W y (insert a T) := by
  refine Submodule.subset_span ⟨a, Finset.mem_insert_self _ _, G, ?_, ?_⟩ <;>
    rw [Finset.erase_insert ha]
  exact hG

/-- The functions `F` such that `(|S| y + EE S B) F H` lies in `W y (S ∪ B)` for every `H` that
depends on a set `B` disjoint from `S`. -/
noncomputable def Q (y : ℂ) (S : Finset (Fin n)) : Submodule ℂ (Om n → ℂ) where
  carrier := {F | ∀ B, Disjoint S B → ∀ H, Dep B H →
    (fun w => ((S.card : ℂ) * y + EE S B w) * F w * H w) ∈ W y (S ∪ B)}
  add_mem' := by
    intro F F' h h' B hB H hH
    convert Submodule.add_mem _ (h B hB H hH) (h' B hB H hH) using 1
    funext w
    simp only [Pi.add_apply]
    ring
  zero_mem' := by
    intro B hB H hH
    convert Submodule.zero_mem _ using 1
    funext w
    simp
  smul_mem' := by
    intro c F h B hB H hH
    convert Submodule.smul_mem _ c (h B hB H hH) using 1
    funext w
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

lemma Q_insert {y : ℂ} {S : Finset (Fin n)} {F : Om n → ℂ} (hF : F ∈ Q y S) (hd : Dep S F)
    {a : Fin n} (ha : a ∉ S) : F ∈ Q y (insert a S) := by
  intro B hB H hH
  rw [Finset.disjoint_insert_left] at hB
  have hu : S ∪ insert a B = insert a S ∪ B := by
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hu' : insert a (S ∪ B) = insert a S ∪ B := (Finset.insert_union a S B).symm
  have hn : a ∉ S ∪ B := by simp [ha, hB.1]
  have h1 := hF (insert a B) (by rw [Finset.disjoint_insert_right]; exact ⟨ha, hB.2⟩) H
    (hH.mono (Finset.subset_insert _ _))
  have h2 := mem_W (y := y) hn
    ((hd.mono Finset.subset_union_left).mul (hH.mono Finset.subset_union_right))
  rw [hu] at h1
  rw [hu'] at h2
  convert Submodule.add_mem _ h1 h2 using 1
  funext w
  simp only [Pi.add_apply]
  rw [EE_insert_right hB.1, EE_insert_left ha, E_union hB.2, Finset.card_insert_of_notMem ha]
  push_cast
  ring

lemma Q_insert_E {y : ℂ} {S : Finset (Fin n)} {F : Om n → ℂ} (hF : F ∈ Q y S) (hd : Dep S F)
    {a : Fin n} (ha : a ∉ S) : (fun w => E a S w * F w) ∈ Q y (insert a S) := by
  intro B hB H hH
  rw [Finset.disjoint_insert_left] at hB
  have hu : S ∪ insert a B = insert a S ∪ B := by
    ext c; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  have hu' : insert a (S ∪ B) = insert a S ∪ B := (Finset.insert_union a S B).symm
  have hn : a ∉ S ∪ B := by simp [ha, hB.1]
  have hdis : Disjoint S (insert a B) := by rw [Finset.disjoint_insert_right]; exact ⟨ha, hB.2⟩
  have hH' : Dep (insert a B) H := hH.mono (Finset.subset_insert _ _)
  have h1 := hF (insert a B) hdis H hH'
  have h3 := hF (insert a B) hdis (fun w => E a B w * H w)
    ((dep_E (Finset.mem_insert_self _ _) (Finset.subset_insert _ _)).mul hH')
  have hFH : Dep (S ∪ B) (fun w => F w * H w) :=
    (hd.mono Finset.subset_union_left).mul (hH.mono Finset.subset_union_right)
  have hc : Dep (S ∪ B) (fun w => (S.card : ℂ) * y + EE S B w) := fun w w' hw => by
    simp only [dep_EE (Finset.subset_union_left (s₁ := S) (s₂ := B)) Finset.subset_union_right
      w w' hw]
  have h2 := mem_W (y := y) hn (hc.mul hFH)
  rw [hu] at h1 h3
  rw [hu'] at h2
  convert Submodule.sub_mem _ (Submodule.sub_mem _ h2 (Submodule.smul_mem _ y h1)) h3 using 1
  funext w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [EE_insert_right hB.1, EE_insert_left ha, E_union hB.2, Finset.card_insert_of_notMem ha]
  push_cast
  ring

/-- `a` is the last letter of `S`. -/
def Last (S : Finset (Fin n)) (a : Fin n) (w : Om n) : Prop := ∀ b ∈ S, w b ≤ w a

lemma last_agree {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) {w w' : Om n} (h : Agree S w w') :
    Last S a w ↔ Last S a w' := by
  unfold Last
  refine forall₂_congr fun b hb => ?_
  rw [← not_lt, ← not_lt, h a ha b hb]

open Classical in
noncomputable def ind (S : Finset (Fin n)) (a : Fin n) (w : Om n) : ℂ := if Last S a w then 1 else 0

lemma dep_ind {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) : Dep S (ind S a) := fun w w' h => by
  by_cases hl : Last S a w
  · rw [ind, ind, if_pos hl, if_pos ((last_agree ha h).1 hl)]
  · rw [ind, ind, if_neg hl, if_neg fun hl' => hl ((last_agree ha h).2 hl')]

lemma sum_ind {S : Finset (Fin n)} (hS : S.Nonempty) (w : Om n) : ∑ a ∈ S, ind S a w = 1 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S w hS
  rw [Finset.sum_eq_single_of_mem m hm]
  · exact if_pos hmax
  · intro b hb hbm
    refine if_neg fun hl => hbm (w.injective ?_)
    exact le_antisymm (hmax b hb) (hl m hm)

/-- On the orders in which `a` is last, a function of the order of `S` is a function of the order
of `S \ a`. -/
lemma exists_dep {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) {F : Om n → ℂ} (hF : Dep S F) :
    ∃ H, Dep (S.erase a) H ∧ ∀ w, ind S a w * F w = ind S a w * H w := by
  classical
  have key : ∀ w w' : Om n, Agree (S.erase a) w w' → Last S a w → Last S a w' → Agree S w w' := by
    intro w w' h hw hw' b hb c hc
    by_cases hba : b = a
    · subst hba
      exact ⟨fun hlt => absurd (hw c hc) (not_le.2 hlt), fun hlt => absurd (hw' c hc) (not_le.2 hlt)⟩
    by_cases hca : c = a
    · subst hca
      exact ⟨fun _ => lt_of_le_of_ne (hw' b hb) fun h => hba (w'.injective h),
        fun _ => lt_of_le_of_ne (hw b hb) fun h => hba (w.injective h)⟩
    exact h b (Finset.mem_erase.2 ⟨hba, hb⟩) c (Finset.mem_erase.2 ⟨hca, hc⟩)
  refine ⟨fun w => if h : ∃ w', Agree (S.erase a) w w' ∧ Last S a w' then F h.choose else 0, ?_, ?_⟩
  · intro w v hwv
    by_cases h : ∃ w', Agree (S.erase a) w w' ∧ Last S a w'
    · have h' : ∃ w', Agree (S.erase a) v w' ∧ Last S a w' :=
        ⟨h.choose, hwv.symm.trans h.choose_spec.1, h.choose_spec.2⟩
      simp only [dif_pos h, dif_pos h']
      exact hF _ _ (key _ _ ((h.choose_spec.1.symm.trans hwv).trans h'.choose_spec.1)
        h.choose_spec.2 h'.choose_spec.2)
    · have h' : ¬ ∃ w', Agree (S.erase a) v w' ∧ Last S a w' :=
        fun ⟨u, hu, hl⟩ => h ⟨u, hwv.trans hu, hl⟩
      simp only [dif_neg h, dif_neg h']
  · intro w
    by_cases hl : Last S a w
    · have h : ∃ w', Agree (S.erase a) w w' ∧ Last S a w' := ⟨w, fun _ _ _ _ => Iff.rfl, hl⟩
      simp only [dif_pos h]
      rw [hF w _ (key _ _ h.choose_spec.1 hl h.choose_spec.2)]
    · simp [ind, hl]

/-- If everything on `S` lies in `Q`, then `W y S` is everything for `y ≠ 0`. -/
lemma W_of_Q {y : ℂ} (hy : y ≠ 0) {S : Finset (Fin n)} (hS : S.Nonempty) {F : Om n → ℂ}
    (hF : F ∈ Q y S) : F ∈ W y S := by
  have h := hF ∅ (Finset.disjoint_empty_right S) (fun _ => 1) (fun _ _ _ => rfl)
  rw [Finset.union_empty] at h
  have hc : (S.card : ℂ) * y ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hS.card_pos.ne') hy
  convert Submodule.smul_mem _ ((S.card : ℂ) * y)⁻¹ h using 1
  funext w
  have : EE S ∅ w = 0 := by simp [EE, E]
  simp only [Pi.smul_apply, smul_eq_mul, this, add_zero, mul_one]
  exact (inv_mul_cancel_left₀ hc _).symm

/-- With `a` last, the weight of `b` in `S \ a` turns into a weight in `S`. -/
lemma ind_weight {S : Finset (Fin n)} {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : b ≠ a)
    (w : Om n) :
    ind S a w * ((S.card : ℂ) / 2 + E b ((S.erase a).erase b) w) =
      (((S.card : ℂ) - 1) / 2 + E b (S.erase b) w) * ind (S.erase b) a w := by
  have ha' : a ∈ S.erase b := Finset.mem_erase.2 ⟨hab.symm, ha⟩
  by_cases h' : Last (S.erase b) a w
  · by_cases hlt : w b < w a
    · have h : Last S a w := fun c hc => by
        by_cases hcb : c = b
        · rw [hcb]; exact hlt.le
        · exact h' c (Finset.mem_erase.2 ⟨hcb, hc⟩)
      have hE : E b (S.erase b) w = 1 / 2 + E b ((S.erase a).erase b) w := by
        unfold E
        rw [← Finset.add_sum_erase _ _ ha', Finset.erase_right_comm]
        congr 1
        exact if_pos hlt
      rw [ind, ind, if_pos h, if_pos h', hE]
      ring
    · have hgt : w a < w b := lt_of_le_of_ne (not_lt.1 hlt) fun h => hab (w.injective h).symm
      have h : ¬ Last S a w := fun h => hlt (lt_of_le_of_ne (h b hb) fun h => hab (w.injective h))
      have hE : E b (S.erase b) w = -((S.card : ℂ) - 1) / 2 := by
        unfold E
        rw [Finset.sum_congr rfl (g := fun _ => (-1 / 2 : ℂ)), Finset.sum_const,
          Finset.card_erase_of_mem hb, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.2 ⟨b, hb⟩)]
        · push_cast; ring
        · intro c hc
          have hcb : w c < w b := (h' c hc).trans_lt hgt
          rw [e, if_neg hcb.asymm, if_pos hcb]
      rw [ind, ind, if_neg h, if_pos h', hE]
      ring
  · have h : ¬ Last S a w := fun h => h' fun c hc => h c (Finset.mem_of_mem_erase hc)
    rw [ind, ind, if_neg h, if_neg h']
    ring

lemma all_Q : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m → ∀ (y : ℂ) (F : Om n → ℂ), Dep S F →
    F ∈ Q y S := by
  intro m
  induction m with
  | zero =>
    intro S hS y F hF B hB H hH
    rw [Finset.card_eq_zero] at hS
    subst hS
    convert Submodule.zero_mem _ using 1
    funext w
    simp [EE]
  | succ m ih =>
    intro S hS y F hF
    have hSn : S.Nonempty := Finset.card_pos.1 (by omega)
    have hsum : F = ∑ a ∈ S, fun w => ind S a w * F w := by
      funext w
      rw [Finset.sum_apply, ← Finset.sum_mul, sum_ind hSn, one_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨H, hH, hHF⟩ := exists_dep ha hF
    rw [show (fun w => ind S a w * F w) = fun w => ind S a w * H w from funext hHF]
    have hca : (S.erase a).card = m := by rw [Finset.card_erase_of_mem ha]; omega
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have h0 : S.erase a = ∅ := Finset.card_eq_zero.1 (hca.trans hm)
      have h1 : (fun w => ind S a w * H w) = H := by
        funext w
        have : Last S a w := fun b hb => by
          by_cases hba : b = a
          · rw [hba]
          · have : b ∈ S.erase a := Finset.mem_erase.2 ⟨hba, hb⟩
            rw [h0] at this
            exact absurd this (Finset.notMem_empty b)
        rw [ind, if_pos this, one_mul]
      rw [h1, ← Finset.insert_erase ha]
      exact Q_insert (ih _ hca y H hH) hH (Finset.notMem_erase a S)
    · have hy : (S.card : ℂ) / 2 ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.2 (by omega)) two_ne_zero
      have hW := W_of_Q hy (Finset.card_pos.1 (by omega)) (ih _ hca _ H hH)
      unfold W at hW
      clear hHF hH
      induction hW using Submodule.span_induction with
      | mem F' hF' =>
        obtain ⟨b, hb, G, hG, rfl⟩ := hF'
        obtain ⟨hba, hbS⟩ := Finset.mem_erase.1 hb
        have haS : a ∈ S.erase b := Finset.mem_erase.2 ⟨hba.symm, ha⟩
        have hcb : (S.erase b).card = m := by rw [Finset.card_erase_of_mem hbS]; omega
        have hd : Dep (S.erase b) (fun w => ind (S.erase b) a w * G w) :=
          (dep_ind haS).mul (hG.mono (by
            rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _))
        have hq := ih _ hcb y _ hd
        have h1 := Q_insert hq hd (Finset.notMem_erase b S)
        have h2 := Q_insert_E hq hd (Finset.notMem_erase b S)
        rw [Finset.insert_erase hbS] at h1 h2
        convert Submodule.add_mem _ (Submodule.smul_mem _ (((S.card : ℂ) - 1) / 2) h1) h2 using 1
        funext w
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ind_weight ha hbS hba w]
        ring
      | zero => convert Submodule.zero_mem _ using 1; funext w; simp
      | add f g _ _ hf hg =>
        convert Submodule.add_mem _ hf hg using 1
        funext w; simp only [Pi.add_apply]; ring
      | smul c f _ hf =>
        convert Submodule.smul_mem _ c hf using 1
        funext w; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma dep_univ (F : Om n → ℂ) : Dep Finset.univ F := by
  intro w w' h
  have hm : StrictMono (w' ∘ w.symm) := fun i j hij =>
    (h (w.symm i) (Finset.mem_univ _) (w.symm j) (Finset.mem_univ _)).1 (by simpa using hij)
  have h1 := Subsingleton.elim
    (hm.orderIsoOfSurjective _ (w'.surjective.comp w.symm.surjective)) (OrderIso.refl (Fin n))
  have h2 : w = w' := by
    ext a
    have := congrArg (fun f : Fin n ≃o Fin n => f (w a)) h1
    simp only [StrictMono.coe_orderIsoOfSurjective, Function.comp_apply, Equiv.symm_apply_apply,
      OrderIso.refl_apply] at this
    rw [this]
  rw [h2]

lemma exists_G {y : ℂ} {F : Om n → ℂ} (hF : F ∈ W y Finset.univ) :
    ∃ G : Fin n → Om n → ℂ, (∀ a, Dep (Finset.univ.erase a) (G a)) ∧
      ∀ w, F w = ∑ a, (y + E a (Finset.univ.erase a) w) * G a w := by
  unfold W at hF
  induction hF using Submodule.span_induction with
  | mem F' hF' =>
    obtain ⟨a, -, G, hG, rfl⟩ := hF'
    refine ⟨fun b => if b = a then G else 0, fun b => ?_, fun w => ?_⟩
    · by_cases h : b = a
      · subst h; simpa using hG
      · simp only [if_neg h]; exact fun _ _ _ => rfl
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ h; simp [h]
      · simp
  | zero => exact ⟨fun _ _ => 0, fun _ _ _ _ => rfl, fun w => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨G, hG, h⟩ := hf
    obtain ⟨G', hG', h'⟩ := hg
    refine ⟨fun a w => G a w + G' a w, fun a w w' hw => ?_, fun w => ?_⟩
    · simp only [hG a w w' hw, hG' a w w' hw]
    · rw [Pi.add_apply, h, h', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
  | smul c f _ hf =>
    obtain ⟨G, hG, h⟩ := hf
    refine ⟨fun a w => c * G a w, fun a w w' hw => ?_, fun w => ?_⟩
    · simp only [hG a w w' hw]
    · rw [Pi.smul_apply, h, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

/-- The weight of `a` in the whole order: half of (letters after minus letters before). -/
lemma E_univ (a : Fin n) (w : Om n) :
    E a (Finset.univ.erase a) w = ((n - ((w a).val + 1) : ℕ) : ℂ) - ((n : ℂ) - 1) / 2 := by
  have h0 : e w a a = 0 := by simp [e]
  have h1 : E a (Finset.univ.erase a) w = ∑ b, e w a b := by
    unfold E
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h0, zero_add]
  have h2 : ∑ b, e w a b = ∑ j : Fin n, ((if w a < j then (1 / 2 : ℂ) else 0) +
      if j < w a then (-1 / 2 : ℂ) else 0) := by
    rw [← Equiv.sum_comp w (fun j => (if w a < j then (1 / 2 : ℂ) else 0) +
      if j < w a then (-1 / 2 : ℂ) else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold e
    rcases lt_trichotomy (w a) (w b) with h | h | h
    · simp [h, h.asymm]
    · simp [h]
    · simp [h, h.asymm]
  have h3 : (Finset.univ.filter fun j : Fin n => w a < j) = Finset.Ioi (w a) := by ext; simp
  have h4 : (Finset.univ.filter fun j : Fin n => j < w a) = Finset.Iio (w a) := by ext; simp
  have h5 : (w a).val + 1 ≤ n := (w a).isLt
  rw [h1, h2, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, h3, h4,
    Finset.sum_const, Finset.sum_const, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul, nsmul_eq_mul,
    show n - 1 - (w a).val = n - ((w a).val + 1) by omega, Nat.cast_sub h5]
  push_cast
  ring

lemma T_lt (k i j : Fin n) (hi : i ≠ k) (hj : j ≠ k) : T n k i < T n k j ↔ i < j := by
  have hi' : i.val ≠ k.val := fun h => hi (Fin.ext h)
  have hj' : j.val ≠ k.val := fun h => hj (Fin.ext h)
  unfold T
  rw [if_neg hi, if_neg hj]
  split_ifs <;> simp only [Fin.lt_def] <;> omega

lemma T_self (k : Fin n) : (T n k k).val = n - 1 := by simp [T]

lemma T_inj (k : Fin n) : Function.Injective (T n k) := by
  intro i j h
  have h' := congrArg Fin.val h
  have hin := i.isLt
  have hjn := j.isLt
  have hkn := k.isLt
  unfold T at h'
  refine Fin.ext ?_
  by_cases hi : i = k <;> by_cases hj : j = k
  · rw [hi, hj]
  · have hj' : j.val ≠ k.val := fun h => hj (Fin.ext h)
    subst hi
    rw [if_neg (lt_irrefl _), if_pos rfl, if_neg hj] at h'
    split_ifs at h' <;> (try simp only at h') <;> omega
  · have hi' : i.val ≠ k.val := fun h => hi (Fin.ext h)
    subst hj
    rw [if_neg (lt_irrefl _), if_pos rfl, if_neg hi] at h'
    split_ifs at h' <;> (try simp only at h') <;> omega
  · have hi' : i.val ≠ k.val := fun h => hi (Fin.ext h)
    have hj' : j.val ≠ k.val := fun h => hj (Fin.ext h)
    rw [if_neg hi, if_neg hj] at h'
    split_ifs at h' <;> (try simp only at h') <;> omega

/-- The shift as a permutation. -/
noncomputable def Tp (k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (T n k) (Finite.injective_iff_bijective.1 (T_inj k))

lemma sum_xs (c : ℂ) (v : Om n → ℂ) (h : Om n) :
    ∑ g, v g * xs n c (g * h⁻¹) =
      ∑ k : Fin n, (((n - (k.val + 1) : ℕ) : ℂ) + c) * v (Tp k * h) := by
  unfold xs
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (Tp k * h)]
  · rw [if_pos (by rw [mul_inv_cancel_right]; rfl)]
    ring
  · intro g _ hg
    rw [if_neg, mul_zero]
    intro hT
    refine hg ?_
    have : g * h⁻¹ = Tp k := Equiv.ext fun j => congrFun hT j
    rw [← this, inv_mul_cancel_right]
  · simp

lemma vecMul_surj (hn : 1 ≤ n) {c : ℂ} (hc : 2 * c + n - 1 ≠ 0) (t : Om n → ℂ) :
    ∃ v : Om n → ℂ, ∀ h, ∑ g, v g * xs n c (g * h⁻¹) = t h := by
  have hy : ((n : ℂ) - 1) / 2 + c ≠ 0 := fun h => hc (by linear_combination 2 * h)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨G, hG, hF⟩ := exists_G (W_of_Q hy hne (all_Q _ _ rfl _ t (dep_univ t)))
  refine ⟨fun g => G (g⁻¹ ⟨n - 1, by omega⟩) g, fun h => ?_⟩
  rw [sum_xs, hF h, ← Equiv.sum_comp h]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : (Tp (h a) * h)⁻¹ ⟨n - 1, by omega⟩ = a := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact (Fin.ext (T_self (h a))).symm
  have h2 : G a (Tp (h a) * h) = G a h := by
    refine hG a _ _ fun b hb d hd => ?_
    exact T_lt (h a) (h b) (h d) (fun hh => (Finset.mem_erase.1 hb).1 (h.injective hh))
      (fun hh => (Finset.mem_erase.1 hd).1 (h.injective hh))
  rw [h1, h2, E_univ]
  ring

lemma sum_weights (n : ℕ) (c : ℂ) :
    ∑ k : Fin n, (((n - (k.val + 1) : ℕ) : ℂ) + c) = n * (2 * c + n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((n - (k + 1) : ℕ) : ℂ) + c) n, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : ∑ k ∈ Finset.range n, ((n - (k + 1) : ℕ) : ℂ) = ∑ k ∈ Finset.range n, (k : ℂ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [show n - (n - 1 - k + 1) = k by omega]
  have h2 : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℂ) = m * (m - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h1, h2]
  ring

lemma det_iff (n : ℕ) (hn : 1 ≤ n) (c : ℂ) :
    (Matrix.of fun g h : Equiv.Perm (Fin n) => xs n c (g * h⁻¹)).det ≠ 0 ↔ 2 * c + n - 1 ≠ 0 := by
  constructor
  · intro hd hc
    refine hd (Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun _ => 1, ?_, ?_⟩)
    · exact fun h => one_ne_zero (congrFun h 1)
    · funext h
      have := sum_xs c (fun _ => 1) h
      simp only [mul_one, sum_weights, hc, mul_zero, zero_div] at this
      simpa [Matrix.vecMul, dotProduct] using this
  · intro hc hd
    obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    refine hv (funext fun h => ?_)
    obtain ⟨u, hu⟩ := vecMul_surj hn hc (Pi.single h 1)
    have h1 : Matrix.vecMul u (Matrix.of fun g h : Equiv.Perm (Fin n) => xs n c (g * h⁻¹)) =
        Pi.single h 1 := funext fun k => by simpa [Matrix.vecMul, dotProduct] using hu k
    have h2 := Matrix.dotProduct_mulVec u
      (Matrix.of fun g h : Equiv.Perm (Fin n) => xs n c (g * h⁻¹)) v
    rw [h0, h1] at h2
    simpa using h2.symm

end OMA.P_mo_346440_c2

open OMA.S_mo_346440_c2 OMA.P_mo_346440_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_346440_c2.main := by
  refine ⟨fun n hn => ?_, det_iff⟩
  have h := (det_iff n (by omega) 0).2 (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ((n : ℝ) - 1 : ℝ) ≠ 0 := by linarith
    have h3 : (((n : ℝ) - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
    push_cast at h3
    simpa using h3)
  have hx : x n = xs n 0 := by funext g; simp [x, xs]
  rw [hx]
  exact h
