import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

/- The argument uses the homological version of the colorful Hall principle.
The binary chain and selection lemmas used below are proved here. -/
open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/-! Finite augmented chains over the field of two elements. A chain acts linearly
on tests on all finite faces, including the empty face. The weighted boundary
operators are useful for summing the flag certificates of topological Hall. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

abbrev Test (A : Type) := Finset A → Bit
abbrev Ch (A : Type) := Test A →ₗ[Bit] Bit
abbrev Family (A : Type) := Finset A → Prop

variable {A : Type}

def At (P : Family A) (z : Ch A) : Prop :=
  ∀ f : Test A, (∀ a, P a → f a = 0) → z f = 0

def Grade (C : Family A) (k : ℕ) (a : Finset A) : Prop := C a ∧ a.card = k

def Fills (C : Family A) (d : Ch A → Ch A) (n : ℕ) : Prop :=
  ∀ k < n, ∀ z, At (Grade C k) z → d z = 0 → ∃ w, At (Grade C (k+1)) w ∧ d w = z

theorem At.mono {P Q : Family A} {z : Ch A} (hz : At P z) (le : ∀ a, P a → Q a) : At Q z :=
  fun f hf => hz f (fun a ha => hf a (le a ha))

theorem At.congr {P : Family A} {z : Ch A} (hz : At P z) {f g : Test A}
    (hfg : ∀ a, P a → f a = g a) : z f = z g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hz _ (fun a ha => sub_eq_zero.mpr (hfg a ha))

theorem At.add {P : Family A} {z w : Ch A} (hz : At P z) (hw : At P w) : At P (z+w) :=
  fun f hf => by simp [hz f hf,hw f hf]

theorem At.zero (P : Family A) : At P 0 := fun _ _ => rfl

theorem At.empty {P : Family A} {z : Ch A} (hz : At P z) (h : ∀ a, ¬ P a) : z = 0 := by
  apply LinearMap.ext
  exact fun f => hz f (fun a ha => (h a ha).elim)

def cobd (p : A → Bit) : Test A →ₗ[Bit] Test A where
  toFun f a := ∑ x ∈ a, p x * f (a.erase x)
  map_add' f g := by ext a; simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    ext a
    simp [mul_sum,mul_left_comm]

theorem cobd_apply (p : A → Bit) (f : Test A) (a : Finset A) :
    cobd p f a = ∑ x ∈ a, p x * f (a.erase x) := rfl

def del (p : A → Bit) : Ch A →ₗ[Bit] Ch A where
  toFun z := z.comp (cobd p)
  map_add' z w := by ext f; rfl
  map_smul' c z := by ext f; rfl

theorem del_apply (p : A → Bit) (z : Ch A) (f : Test A) :
    del p z f = z (cobd p f) := rfl

abbrev bd (A : Type) := del (A := A) (fun _ => 1)
abbrev Eta (C : Family A) (n : ℕ) := Fills C (bd A) n

theorem del_add (p q : A → Bit) (z : Ch A) :
    del (p+q) z = del p z + del q z := by
  apply LinearMap.ext
  intro f
  change z _ = z _ + z _
  rw [← map_add]
  congr 1
  funext a
  simp [cobd_apply,add_mul,sum_add_distrib]

theorem del_sum {B : Type} (s : Finset B) (p : B → A → Bit) (z : Ch A) :
    del (∑ i ∈ s, p i) z = ∑ i ∈ s, del (p i) z := by
  apply LinearMap.ext
  intro f
  rw [del_apply,LinearMap.sum_apply]
  simp only [del_apply,← map_sum]
  congr 1
  funext a
  simp only [cobd_apply,Finset.sum_apply,sum_mul]
  exact sum_comm

theorem del_comm (p q : A → Bit) (z : Ch A) : del p (del q z) = del q (del p z) := by
  apply LinearMap.ext
  intro f
  simp only [del_apply]
  congr 1
  funext a
  simp only [cobd_apply,mul_sum]
  rw [sum_comm' (s' := a.erase) (t' := a) (by intro x y; simp [mem_erase]; grind)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [erase_right_comm,mul_left_comm]

theorem del_self (p : A → Bit) (z : Ch A) : del p (del p z) = 0 := by
  apply LinearMap.ext
  intro f
  simp only [del_apply]
  suffices h : cobd p (cobd p f) = 0 by rw [h,map_zero]; rfl
  funext a
  simp only [cobd_apply,mul_sum]
  rw [sum_sigma']
  refine sum_involution (fun ⟨x,y⟩ _ => ⟨y,x⟩) ?_ ?_ ?_ (by intro i _; rfl)
  · rintro ⟨x,y⟩ _
    dsimp
    rw [erase_right_comm,mul_left_comm]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨x,y⟩ h _ he
    have hne := (mem_erase.mp (mem_sigma.mp h).2).1
    exact hne (congrArg Sigma.fst he)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact mem_sigma.mpr ⟨hy,mem_erase.mpr ⟨hne.symm,hx⟩⟩

theorem del_congr {P : Family A} {z : Ch A} (hz : At P z) {p q : A → Bit}
    (eq : ∀ a, P a → ∀ i ∈ a, p i = q i) : del p z = del q z := by
  apply LinearMap.ext
  intro f
  apply hz.congr
  intro a ha
  exact sum_congr rfl (fun i hi => by rw [eq a ha i hi])

theorem At.del_of {P Q : Family A} {z : Ch A} (hz : At P z) (p : A → Bit)
    (h : ∀ a, P a → ∀ i ∈ a, p i ≠ 0 → Q (a.erase i)) : At Q (del p z) := by
  intro f hf
  apply hz
  intro a ha
  apply sum_eq_zero
  intro i hi
  by_cases hp : p i = 0
  · rw [hp,zero_mul]
  · rw [hf _ (h a ha i hi hp),mul_zero]

def emptyPoint (A : Type) : Ch A where
  toFun f := f ∅
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem bd_emptyPoint : bd A (emptyPoint A) = 0 := by
  apply LinearMap.ext
  intro f
  change cobd (fun _ => 1) f ∅ = 0
  simp [cobd_apply]

theorem emptyPoint_ne_zero : emptyPoint A ≠ 0 := by
  intro h
  exact one_ne_zero (show (1:Bit) = 0 from DFunLike.congr_fun h (fun _ => 1))

end
end Gillibert.Mosaic
end

section
/-! Localization of a chain to a link and the reverse operation. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

def link (C : Family A) (T : Finset A) : Family A :=
  fun s => Disjoint T s ∧ C (T ∪ s)

def avoid (C : Family A) (T : Finset A) : Family A :=
  fun s => C s ∧ ¬ T ⊆ s

def Hered (C : Family A) := ∀ s, C s → ∀ t ⊆ s, C t

def localizeTest (T : Finset A) : Test A →ₗ[Bit] Test A where
  toFun f s := if T ⊆ s then f (s \ T) else 0
  map_add' f g := by ext s; by_cases h : T ⊆ s <;> simp [h]
  map_smul' c f := by ext s; by_cases h : T ⊆ s <;> simp [h]

def localize (T : Finset A) : Ch A →ₗ[Bit] Ch A where
  toFun z := z.comp (localizeTest T)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem localizeTest_apply (T s : Finset A) (f : Test A) :
    localizeTest T f s = if T ⊆ s then f (s \ T) else 0 := rfl
theorem localize_apply (T : Finset A) (z : Ch A) (f : Test A) :
    localize T z f = z (localizeTest T f) := rfl

theorem localize_bd (T : Finset A) (z : Ch A) :
    localize T (bd A z) = bd A (localize T z) := by
  apply LinearMap.ext
  intro f
  simp only [bd,del_apply,localize_apply]
  congr 1
  funext s
  rw [localizeTest_apply,cobd_apply]
  by_cases h : T ⊆ s
  · rw [if_pos h,cobd_apply,← sum_sdiff h]
    have zero : ∑ x ∈ T, (1:Bit) * localizeTest T f (s.erase x) = 0 := by
      exact sum_eq_zero fun x hx => by simp [localizeTest_apply,subset_erase,hx]
    rw [zero,add_zero]
    apply sum_congr rfl
    intro x hx
    have eq : s.erase x \ T = (s \ T).erase x := by ext; simp; tauto
    simp [localizeTest_apply,subset_erase,h,(mem_sdiff.mp hx).2,eq]
  rw [if_neg h]
  exact sum_eq_zero fun x _ => by simp [localizeTest_apply,subset_erase,h]

def thickenTest (T : Finset A) : Test A →ₗ[Bit] Test A where
  toFun f s := f (T ∪ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def thicken (T : Finset A) (z : Ch A) := z.comp (thickenTest T)

theorem localize_thicken {P : Family A} {T : Finset A} {z : Ch A} (hz : At P z)
    (h : ∀ s, P s → Disjoint T s) : localize T (thicken T z) = z := by
  apply LinearMap.ext
  intro f
  apply hz.congr
  intro s hs
  change localizeTest T f (T ∪ s) = f s
  rw [localizeTest_apply,if_pos subset_union_left,union_sdiff_cancel_left (h _ hs)]

theorem localize_zero {P : Family A} {T : Finset A} {z : Ch A}
    (hz : At P z) (h : ∀ s, P s → ¬ T ⊆ s) : localize T z = 0 := by
  apply LinearMap.ext
  intro f
  apply hz
  intro s hs
  exact if_neg (h s hs)

theorem At.localize_link {C : Family A} {T : Finset A} {z : Ch A} {k : ℕ}
    (hz : At (Grade C k) z) :
    At (Grade (link C T) (k - T.card)) (localize T z) := by
  intro f hf
  apply hz
  intro s hs
  rw [localizeTest_apply]
  split
  · next le =>
      exact hf _ ⟨⟨disjoint_sdiff,by rw [union_sdiff_of_subset le]; exact hs.1⟩,
        by rw [card_sdiff_of_subset le,hs.2]⟩
  rfl

theorem At.thicken_link {C : Family A} {T : Finset A} {z : Ch A} {k : ℕ}
    (hz : At (Grade (link C T) k) z) :
    At (Grade C (T.card+k)) (thicken T z) := by
  intro f hf
  apply hz
  intro s hs
  exact hf _ ⟨hs.1.2,by rw [card_union_of_disjoint hs.1.1,hs.2]⟩

theorem At.of_localize_zero {C : Family A} {T : Finset A} {z : Ch A} {k : ℕ}
    (hz : At (Grade C k) z) (zero : localize T z = 0) : At (Grade (avoid C T) k) z := by
  intro f hf
  have equ : z f = localize T z (thickenTest T f) := by
    apply hz.congr
    intro s hs
    rw [localizeTest_apply]
    split
    · next le => change f s = f (T ∪ s \ T); rw [union_sdiff_of_subset le]
    · next no => exact hf s ⟨⟨hs.1,no⟩,hs.2⟩
  rw [equ,zero]
  rfl

end
end Gillibert.Mosaic
end

section
/-! An elementary Mayer–Vietoris step and the cone case for the
deletion–explosion game. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

theorem At.sub {P : Family A} {z w : Ch A} (hz : At P z) (hw : At P w) : At P (z-w) :=
  fun f hf => by simp [hz f hf,hw f hf]

theorem At.bd_grade {C : Family A} {k : ℕ} {z : Ch A}
    (hc : Hered C) (hz : At (Grade C (k+1)) z) : At (Grade C k) (bd A z) := by
  refine hz.del_of _ ?_
  intro s hs i hi _
  exact ⟨hc _ hs.1 _ (erase_subset _ _),by rw [card_erase_of_mem hi,hs.2]; rfl⟩

theorem Eta.mono {C : Family A} {m n : ℕ} (h : Eta C n) (le : m ≤ n) : Eta C m :=
  fun k hk => h k (hk.trans_le le)

theorem Eta.zero (C : Family A) : Eta C 0 := fun _ h => (Nat.not_lt_zero _ h).elim

theorem Eta.step {C : Family A} {T : Finset A} {n : ℕ}
    (hc : Hered C) (drop : Eta C n) (explode : Eta (link C T) (n+1-T.card)) :
    Eta (avoid C T) n := by
  intro k hk z hz cyc
  obtain ⟨w,hw,fill⟩ := drop _ hk _ (hz.mono (fun _ hs => ⟨hs.1.1,hs.2⟩)) cyc
  by_cases le : T.card ≤ k+1
  · have c : bd A (localize T w) = 0 := by
      rw [← localize_bd,fill]
      exact localize_zero hz (fun _ hs => hs.1.2)
    obtain ⟨y,hy,fy⟩ := explode (k+1-T.card) (by omega) _ hw.localize_link c
    have supp := hy.thicken_link
    rw [show T.card + (k+1-T.card+1) = k+1+1 by omega] at supp
    refine ⟨w - bd A (thicken T y),(hw.sub (supp.bd_grade hc)).of_localize_zero ?_,?_⟩
    · rw [map_sub,localize_bd,localize_thicken hy (fun _ hs => hs.1.1),fy,sub_self]
    rw [map_sub,fill,bd,del_self,sub_zero]
  · refine ⟨w,hw.mono (fun s hs => ⟨⟨hs.1,?_⟩,hs.2⟩),fill⟩
    exact fun h => le ((card_le_card h).trans hs.2.le)

def coneTest (x : A) : Test A →ₗ[Bit] Test A where
  toFun f s := if x ∈ s then 0 else f (insert x s)
  map_add' f g := by ext s; by_cases h : x ∈ s <;> simp [h]
  map_smul' c f := by ext s; by_cases h : x ∈ s <;> simp [h]

theorem coneTest_apply (x : A) (f : Test A) (s : Finset A) :
    coneTest x f s = if x ∈ s then 0 else f (insert x s) := rfl

theorem cone_cobd (x : A) (f : Test A) :
    coneTest x (cobd (fun _ => 1) f) + cobd (fun _ => 1) (coneTest x f) = f := by
  funext s
  rw [Pi.add_apply,coneTest_apply]
  simp only [cobd_apply]
  by_cases hx : x ∈ s
  · rw [if_pos hx,zero_add,sum_eq_single x]
    · simp [coneTest_apply,insert_erase hx]
    · intro y _ hne
      simp [coneTest_apply,hne.symm,hx]
    · exact fun hn => (hn hx).elim
  rw [if_neg hx,sum_insert hx,erase_insert hx,one_mul,add_assoc]
  have eq : ∑ y ∈ s, (1:Bit) * coneTest x f (s.erase y) =
      ∑ y ∈ s, (1:Bit) * f ((insert x s).erase y) := by
    apply sum_congr rfl
    intro y hy
    have ne : x ≠ y := fun h => hx (h ▸ hy)
    simp [coneTest_apply,hx,erase_insert_of_ne ne]
  rw [eq,CharTwo.add_self_eq_zero,add_zero]

theorem Eta.cone {C : Family A} (x : A) (cone : ∀ s, C s → C (insert x s)) (n : ℕ) :
    Eta C n := by
  intro k _ z hz cyc
  refine ⟨z.comp (coneTest x),?_,?_⟩
  · intro f hf
    apply hz
    intro s hs
    rw [coneTest_apply]
    split
    · rfl
    · next no => exact hf _ ⟨cone s hs.1,by rw [card_insert_of_notMem no,hs.2]⟩
  apply LinearMap.ext
  intro f
  change z (coneTest x (cobd (fun _ => 1) f)) = z f
  have eq := congrArg z (cone_cobd x f)
  rw [map_add,show z (cobd (fun _ => 1) (coneTest x f)) = 0 from
    DFunLike.congr_fun cyc (coneTest x f),add_zero] at eq
  exact eq

end
end Gillibert.Mosaic
end

section
/-! An ordered version of the deletion and explosion game. Conflicts in G
stay in force while the conflicts in H are processed. -/
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.Mosaic

variable {E : Type} (U J : Finset E) (H : Finset (Finset E))
def board : Family E := fun S =>
  S ⊆ U ∧ Disjoint J S ∧ ∀ T ∈ H, ¬T ⊆ J ∪ S

lemma hered : Hered (board U J H) := by
  rintro S ⟨sub,disj,b⟩ T t
  exact ⟨t.trans sub,disj.mono_right t,fun A a d => b A a
    (d.trans (union_subset_union Subset.rfl t))⟩

variable {U J H} {G : Finset (Finset E)} {T : Finset E}

lemma board_drop (U J : Finset E) (H G : Finset (Finset E)) (T : Finset E) :
    board U J (insert T H ∪ G) =
      avoid (board U J (H ∪ G)) (T \ J) := by
  funext S
  apply propext
  have eq : T \ J ⊆ S ↔ T ⊆ J ∪ S := by
    simp only [Finset.subset_iff,mem_sdiff,mem_union]
    grind
  simp only [avoid,board,eq,insert_union,forall_mem_insert]
  tauto

lemma board_link (U J : Finset E) (H : Finset (Finset E)) (T : Finset E) (inc : T ⊆ U) :
    link (board U J H) (T \ J) = board U (J ∪ T) H := by
  funext S
  apply propext
  simp only [link,board,union_subset_iff,disjoint_union_left,disjoint_union_right]
  have no : Disjoint J (T \ J) := disjoint_left.mpr fun _ h q => (mem_sdiff.mp q).2 h
  have sub : T \ J ⊆ U := sdiff_subset.trans inc
  have a : J ∪ (T \ J ∪ S) = J ∪ T ∪ S := by ext; simp; tauto
  rw [a]
  have d : Disjoint J S → Disjoint (T \ J) S → Disjoint T S := by
    simp only [disjoint_left,mem_sdiff]
    grind
  have e : Disjoint T S → Disjoint (T \ J) S := fun p => p.mono_left sdiff_subset
  tauto

def Priced (p : Finset E → ℕ) (H : Finset (Finset E)) : Prop :=
  ∀ T ∈ H, ∀ J, 2 ≤ (T \ J).card → p (J ∪ T) + 3 ≤ p J + 3 * (T \ J).card

lemma run (U : Finset E) (H G : Finset (Finset E)) (p : Finset E → ℕ) (J : Finset E) (d : ℕ)
    (inc : ∀ T ∈ H, T ⊆ U) (pay : Priced p H)
    (bad : ¬Eta (board U J (H ∪ G)) d) :
    ∃ (F : Finset (Finset E)) (W : Finset E) (n : ℕ),
      F ⊆ H ∧ J ⊆ W ∧ 0 < n ∧ n ≤ d ∧
      W.card + 2*n ≤ J.card + 2*d ∧ p W + 3*n ≤ p J + 3*d ∧
      (∀ i ∈ W, i ∉ J → ∃ T ∈ H, i ∈ T) ∧ (∀ T ∈ F, (T \ W).card ≤ 1) ∧
      ¬Eta (board U W (F ∪ G)) n := by
  induction H using Finset.strongInductionOn generalizing J d with
  | _ H ih =>
    by_cases small : ∀ T ∈ H, (T \ J).card ≤ 1
    · have h : 0 < d := Nat.pos_of_ne_zero fun eq => bad (eq ▸ Eta.zero _)
      exact ⟨H,J,d,Subset.rfl,Subset.rfl,h,le_rfl,le_refl _,le_refl _,
        fun _ a b => (b a).elim,small,bad⟩
    push Not at small
    obtain ⟨T,ht,big⟩ := small
    let B := H.erase T
    have bi : B ⊂ H := erase_ssubset ht
    have step := ih B bi
    have j : ∀ T ∈ B, T ⊆ U := fun _ h => inc _ (bi.1 h)
    have c : Priced p B := fun _ h => pay _ (bi.1 h)
    by_cases keep : Eta (board U J (B ∪ G)) d
    · have no : ¬Eta (board U (J ∪ T) (B ∪ G)) (d+1-(T \ J).card) := by
        intro a
        apply bad
        rw [show H = insert T B from (insert_erase ht).symm,board_drop]
        exact Eta.step (hered _ _ _) keep (by rw [board_link _ _ _ _ (inc _ ht)]; exact a)
      obtain ⟨F,W,n,bf,sw,pos,le,l,m,e,a,h⟩ := step _ _ j c no
      have u := pay _ ht J big
      have card := card_sdiff_add_card_eq_card (show J ⊆ J ∪ T from subset_union_left)
      rw [show (J ∪ T) \ J = T \ J by ext; simp; tauto] at card
      refine ⟨F,W,n,bf.trans bi.1,subset_union_left.trans sw,pos,by omega,by omega,
        by omega,?_,a,h⟩
      intro i hi ij
      by_cases it : i ∈ T
      · exact ⟨T,ht,it⟩
      obtain ⟨D,g,t⟩ := e _ hi (by simp [ij,it])
      exact ⟨D,bi.1 g,t⟩
    obtain ⟨F,W,n,bf,sw,pos,le,l,m,e,a,h⟩ := step _ _ j c keep
    refine ⟨F,W,n,bf.trans bi.1,sw,pos,le,l,m,?_,a,h⟩
    intro i hi ij
    obtain ⟨D,g,t⟩ := e _ hi ij
    exact ⟨D,bi.1 g,t⟩



end
end Gillibert.Confluence.Loft
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
/- Tight rank inequalities and their common refinement. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}

structure Rank (ρ : Finset E → ℕ) : Prop where
  empty : ρ ∅ = 0
  single : ∀ i, ρ {i} ≤ 1
  submod : ∀ A B, ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B

structure Base (ρ : Finset E → ℕ) (x : E → ℚ) : Prop where
  pos : ∀ i, 0 ≤ x i
  bound : ∀ A, ∑ i ∈ A, x i ≤ ρ A
  full : ∑ i, x i = ρ univ

def active (x : E → ℚ) := univ.filter (fun i => 0 < x i)
def frozen (x : E → ℚ) := univ.filter (fun i => ¬0 < x i)

def exacts (ρ : Finset E → ℕ) (x : E → ℚ) :=
  univ.filter (fun A => ∑ i ∈ A, x i = (ρ A : ℚ))

def pattern (ρ : Finset E → ℕ) (x : E → ℚ) (i : E) :=
  (exacts ρ x).filter (fun A => i ∈ A)

@[simp] theorem mem_active {i : E} : i ∈ active x ↔ 0 < x i := by simp [active]
@[simp] theorem mem_frozen {i : E} : i ∈ frozen x ↔ ¬0 < x i := by simp [frozen]
@[simp] theorem mem_exacts {A : Finset E} :
    A ∈ exacts ρ x ↔ ∑ i ∈ A, x i = ρ A := by simp [exacts]

theorem Base.le_one (h : Base ρ x) (r : Rank ρ) (i : E) : x i ≤ 1 := by
  have := h.bound {i}
  rw [sum_singleton] at this
  exact this.trans (by exact_mod_cast r.single i)

theorem Base.subset (h : Base ρ x) {A B : Finset E}
    (eq : ∀ i ∈ active x, i ∈ A ↔ i ∈ B) :
    ∑ i ∈ A, x i = ∑ i ∈ B, x i := by
  have sub : ∀ C : Finset E, ∑ i ∈ C ∩ active x, x i = ∑ i ∈ C, x i := by
    intro C
    apply sum_subset inter_subset_left
    intro i hi hn
    exact le_antisymm (le_of_not_gt (fun t => hn (mem_inter.mpr ⟨hi,mem_active.mpr t⟩))) (h.pos i)
  have he : A ∩ active x = B ∩ active x := by
    ext i
    by_cases hi : i ∈ active x
    · simp only [mem_inter,hi,and_true,eq i hi]
    · simp only [mem_inter,hi,and_false]
  rw [← sub A,← sub B,he]

theorem uncross (r : Rank ρ) (h : Base ρ x) {A B : Finset E}
    (ha : A ∈ exacts ρ x) (hb : B ∈ exacts ρ x) :
    A ∪ B ∈ exacts ρ x ∧ A ∩ B ∈ exacts ρ x := by
  have sub : (ρ (A ∪ B) : ℚ) + ρ (A ∩ B) ≤ ρ A + ρ B := by exact_mod_cast r.submod A B
  have e := sum_union_inter (f := x) (s₁ := A) (s₂ := B)
  rw [mem_exacts] at ha hb
  rw [mem_exacts,mem_exacts]
  constructor <;> linarith [h.bound (A ∪ B),h.bound (A ∩ B)]

theorem class_mass (r : Rank ρ) (h : Base ρ x) (i : E) (hi : i ∈ active x) :
    1 ≤ ∑ j ∈ active x with pattern ρ x j = pattern ρ x i, x j := by
  let S := (exacts ρ x).filter (fun A => i ∈ A)
  let T := (exacts ρ x).filter (fun A => i ∉ A)
  have S₀ : univ ∈ S := mem_filter.mpr ⟨mem_exacts.mpr h.full,mem_univ i⟩
  have T₀ : ∅ ∈ T := mem_filter.mpr ⟨mem_exacts.mpr (by simp [r.empty]),notMem_empty _⟩
  obtain ⟨A,hA,hmin⟩ := S.exists_min_image card ⟨_,S₀⟩
  obtain ⟨B,hB,hmax⟩ := T.exists_max_image card ⟨_,T₀⟩
  obtain ⟨ha,hia⟩ := mem_filter.mp hA
  obtain ⟨hb,hib⟩ := mem_filter.mp hB
  have small : ∀ C ∈ exacts ρ x, i ∈ C → A ⊆ C := by
    intro C hc hi
    have e := eq_of_subset_of_card_le inter_subset_left (hmin (A ∩ C)
      (mem_filter.mpr ⟨(uncross r h ha hc).2,mem_inter.mpr ⟨hia,hi⟩⟩))
    exact e ▸ (inter_subset_right (s₁ := A) (s₂ := C))
  have large : ∀ C ∈ exacts ρ x, i ∉ C → C ⊆ B := by
    intro C hc hi
    have e := eq_of_subset_of_card_le subset_union_left (hmax (B ∪ C)
      (mem_filter.mpr ⟨(uncross r h hb hc).1,fun t => (mem_union.mp t).elim hib hi⟩))
    exact e.symm ▸ (subset_union_right (s₁ := B) (s₂ := C))
  let D := A ∩ B
  have hd : D ∈ exacts ρ x := (uncross r h ha hb).2
  have eq : ∀ j ∈ active x,
      j ∈ (active x).filter (fun t => pattern ρ x t = pattern ρ x i) ↔ j ∈ A \ D := by
    intro j hj
    rw [mem_filter,and_iff_right hj,mem_sdiff]
    constructor
    · intro he
      have ha' : A ∈ pattern ρ x j := he.symm ▸ mem_filter.mpr ⟨ha,hia⟩
      have hb' : B ∉ pattern ρ x j := by
        rw [he]
        exact fun t => hib (mem_filter.mp t).2
      exact ⟨(mem_filter.mp ha').2,fun t => hb' (mem_filter.mpr ⟨hb,(mem_inter.mp t).2⟩)⟩
    · rintro ⟨hjA,hjD⟩
      ext C
      simp only [pattern,mem_filter]
      constructor
      · rintro ⟨hc,hjc⟩
        exact ⟨hc,by_contra fun hn => hjD (mem_inter.mpr ⟨hjA,large C hc hn hjc⟩)⟩
      · exact fun ⟨hc,hic⟩ => ⟨hc,small C hc hic hjA⟩
  have pos : 0 < ∑ j ∈ A \ D, x j :=
    sum_pos' (fun j _ => h.pos j)
      ⟨i,mem_sdiff.mpr ⟨hia,fun t => hib (mem_inter.mp t).2⟩,mem_active.mp hi⟩
  have ht := sum_sdiff (f := x) (show D ⊆ A from inter_subset_left)
  rw [mem_exacts.mp hd,mem_exacts.mp ha] at ht
  have lt : ρ D < ρ A := by
    have t : (ρ D : ℚ) < ρ A := by linarith
    exact_mod_cast t
  have t : (ρ D : ℚ) + 1 ≤ ρ A := by exact_mod_cast lt
  rw [h.subset eq]
  linarith

theorem classes_le_mass (r : Rank ρ) (h : Base ρ x) :
    (((active x).image (pattern ρ x)).card : ℚ) ≤ ∑ i ∈ active x, x i := by
  have maps : ∀ i ∈ active x, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps x]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := (active x).image (pattern ρ x)) (f := fun _ => (1 : ℚ))
      (g := fun j => ∑ i ∈ active x with pattern ρ x i = j, x i)
      (by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact class_mass r h i hi)

end
end Gillibert.Clique.Round
end

section
/-! Normalized finite matroid ranks for a two-matroid packing argument. -/
namespace Gillibert.Confluence
open Finset
open scoped Classical
noncomputable section

variable {E : Type}

structure Rank (r : Finset E → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ {A B}, A ⊆ B → r A ≤ r B
  sub : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B
  unit : ∀ e, r {e} ≤ 1

variable {r s : Finset E → ℕ} {U T : Finset E}

def Free (r : Finset E → ℕ) (T : Finset E) := r T = T.card

def shrink (r : Finset E → ℕ) (U T : Finset E) := r (U ∪ T) - r U

lemma Rank.lip (h : Rank r) (U T : Finset E) : r (U ∪ T) ≤ r U + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have e : U ∪ insert x T = {x} ∪ (U ∪ T) := by ext; simp
    rw [e,card_insert_of_notMem hx]
    have := h.sub {x} (U ∪ T)
    have := h.unit x
    omega

lemma Rank.le (h : Rank r) (T : Finset E) : r T ≤ T.card := by
  simpa [h.empty] using h.lip ∅ T

lemma Rank.free (h : Rank r) (hT : Free r T) (sub : U ⊆ T) : Free r U := by
  have a := h.lip U (T \ U)
  rw [union_sdiff_of_subset sub,card_sdiff_of_subset sub] at a
  unfold Free at *
  have := h.le U
  have := card_le_card sub
  omega

lemma Rank.shrunk (h : Rank r) (U : Finset E) : Rank (shrink r U) := by
  constructor
  · simp [Confluence.shrink]
  · intro A B sub
    exact Nat.sub_le_sub_right (h.mono (union_subset_union_right sub)) _
  · intro A B
    have := h.sub (U ∪ A) (U ∪ B)
    rw [show (U ∪ A) ∩ (U ∪ B) = U ∪ (A ∩ B) by ext; simp; tauto,show U ∪ A ∪ (U ∪ B) = U ∪ (A ∪ B) by ext; simp; tauto] at this
    unfold Confluence.shrink
    have h₁ := h.mono (subset_union_left (s₁:=U) (s₂:=A))
    have h₂ := h.mono (subset_union_left (s₁:=U) (s₂:=B))
    have h₃ := h.mono (subset_union_left (s₁:=U) (s₂:=A∩B))
    have h₄ := h.mono (subset_union_left (s₁:=U) (s₂:=A∪B))
    omega
  · intro e
    unfold Confluence.shrink
    have a := h.lip U {e}
    rw [card_singleton] at a
    omega

lemma Rank.transfer (h : Rank r) (tf : Free (shrink r U) T)
    {B : Finset E} (bf : Free r B) (sub : B ⊆ U) : Free r (B ∪ T) := by
  have g : r (U ∪ T) + r B ≤ r U + r (B ∪ T) := calc
    _ ≤ r (U ∪ (B ∪ T)) + r (U ∩ (B ∪ T)) := by
      exact Nat.add_le_add (h.mono (union_subset_union_right subset_union_right))
        (h.mono (subset_inter sub subset_union_left))
    _ ≤ _ := h.sub _ _
  unfold Free at *
  unfold shrink at tf
  have := h.le (B ∪ T)
  have := card_union_le B T
  have := h.mono (subset_union_left (s₁:=U) (s₂:=T))
  omega

lemma Rank.base (h : Rank r) (U : Finset E) : ∃ T ⊆ U, Free r T ∧ r U = T.card := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,h.empty,h.empty⟩
  | @insert x U hx ih =>
    obtain ⟨T,ts,f,eq⟩ := ih
    by_cases q : r (insert x U) = r U
    · exact ⟨T,ts.trans (subset_insert _ _),f,q.trans eq⟩
    have g : Free (shrink r U) {x} := by
      have l := h.mono (subset_insert x U)
      have u := h.lip U {x}
      unfold Free shrink
      simp only [union_singleton,card_singleton] at u ⊢
      omega
    refine ⟨T ∪ {x},union_subset (ts.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self _ _)),h.transfer g f ts,?_⟩
    unfold Free shrink at g
    simp only [union_singleton,card_singleton,card_insert_of_notMem
      (show x ∉ T from fun e => hx (ts e))] at g ⊢
    omega

end
end Gillibert.Confluence
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.Mosaic

variable {V E : Type} (r : Finset V → ℕ) (p l : E → Finset V)

def level (S : Finset E) := r (S.biUnion p)
def full (S : Finset E) := level r p S = 2 * S.card
def separate (S : Finset E) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (l i) (l j)

def trials (U : Finset E) :=
  U.powerset.filter fun T => ¬full r p T ∧ ∀ J ⊂ T, full r p J
def inner (U : Finset E) :=
  U.powerset.filter fun T => ∃ i j, i ≠ j ∧ T = {i,j} ∧ ¬Disjoint (l i) (l j)

def Joint (S : Finset E) := full r p S ∧ separate l S

variable {r p l} {S T U J : Finset E}

lemma sites (h : ∀ i, (p i).card ≤ 2) (S : Finset E) :
    (S.biUnion p).card ≤ 2 * S.card := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const,smul_eq_mul,mul_comm] using
    (sum_le_sum (s:=S) (g:=fun _ => 2) fun i _ => h i)

lemma level_add (hr : Rank r) (hp : ∀ i, (p i).card ≤ 2) (J T : Finset E) :
    level r p (J ∪ T) ≤ level r p J + 2*T.card := by
  simpa only [level,union_biUnion] using
    (hr.lip (J.biUnion p) (T.biUnion p)).trans (Nat.add_le_add_left (sites hp T) _)

lemma hereditary (hr : Rank r) (hp : ∀ i, (p i).card ≤ 2)
    (a : full r p S) (le : T ⊆ S) : full r p T := by
  have b := level_add hr hp T (S \ T)
  rw [union_sdiff_of_subset le,card_sdiff_of_subset le] at b
  have := card_le_card le
  have h : level r p T ≤ 2*T.card := (hr.le _).trans (sites hp T)
  unfold full at *
  omega

lemma contains {T : Finset E} (sub : T ⊆ U) (fail : ¬full r p T) :
    ∃ B ∈ trials r p U, B ⊆ T := by
  let F := T.powerset.filter (fun B => ¬full r p B)
  obtain ⟨B,h,best⟩ := F.exists_min_image card
    ⟨T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fail⟩⟩
  have bt := mem_powerset.mp (mem_filter.mp h).1
  refine ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (bt.trans sub),(mem_filter.mp h).2,?_⟩,bt⟩
  intro J j
  by_contra no
  exact (not_le_of_gt (card_lt_card j))
    (best J (mem_filter.mpr ⟨mem_powerset.mpr (j.1.trans bt),no⟩))

lemma start (hr : Rank r) (hp : ∀ i, (p i).card ≤ 2) (l : E → Finset V) (U : Finset E) :
    board U ∅ (trials r p U ∪ inner l U) =
      fun S => Joint r p l S ∧ S ⊆ U := by
  funext S
  apply propext
  simp only [board,empty_union,disjoint_empty_left,true_and]
  constructor
  · rintro ⟨sub,ok⟩
    refine ⟨⟨?_,?_⟩,sub⟩
    · by_contra a
      obtain ⟨T,h,t⟩ := contains sub a
      exact ok _ (mem_union_left _ h) t
    intro i hi j hj ne
    by_contra f
    have ij : ({i,j} : Finset E) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj)
    exact ok _ (mem_union_right _ (mem_filter.mpr ⟨mem_powerset.mpr (ij.trans sub),
      i,j,ne,rfl,f⟩)) ij
  rintro ⟨⟨f,s⟩,sub⟩
  refine ⟨sub,?_⟩
  intro T ht t
  rcases mem_union.mp ht with g|g
  · exact (mem_filter.mp g).2.1 (hereditary hr hp f t)
  obtain ⟨i,j,ne,rfl,nd⟩ := (mem_filter.mp g).2
  exact nd (s _ (t (by simp)) _ (t (by simp)) ne)

lemma cheaper (hr : Rank r) (hp : ∀ i, (p i).card ≤ 2) (tj : T ∈ trials r p U) (J : Finset E)
    (big : 1 ≤ (T \ J).card) :
    level r p (J ∪ T) + 1 ≤ level r p J + 2*(T \ J).card := by
  have sub : T ∩ J ⊂ T := by
    refine ⟨inter_subset_left,?_⟩
    intro a
    obtain ⟨x,hx⟩ := card_pos.mp big
    exact (mem_sdiff.mp hx).2 (mem_inter.mp (a (mem_sdiff.mp hx).1)).2
  have rem := (mem_filter.mp tj).2.2 _ sub
  have h := hr.sub (J.biUnion p) (T.biUnion p)
  have incl : (T ∩ J).biUnion p ⊆ J.biUnion p ∩ T.biUnion p := by
    intro x hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,xi⟩,
      mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,xi⟩⟩
  have := hr.mono incl
  have len := card_sdiff_add_card_inter T J
  have loss := (mem_filter.mp tj).2.1
  have cap := (hr.le _).trans (sites hp T)
  unfold full level at *
  rw [union_biUnion]
  omega

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.Mosaic

variable {V E : Type} {r : Finset V → ℕ} {p l : E → Finset V}
    {U J T : Finset E} {i : E}

lemma fails (hr : Rank r) (hp : ∀ i, (p i).card ≤ 2)
    (t : T ∈ trials r p U) (few : (T \ J).card ≤ 1) (mark : i ∈ T) (fresh : i ∉ J)
    (gain : level r p J + 2 ≤ level r p (insert i J)) : False := by
  have a : T \ J = {i} := eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mark,fresh⟩))
    (few.trans (card_singleton _).ge) |>.symm
  have v := cheaper hr hp t J (by rw [a,card_singleton])
  have b : J ∪ T = insert i J := by
    calc
      _ = J ∪ (T \ J) := by ext; simp
      _ = _ := by rw [a,union_singleton]
  rw [b] at v
  omega

lemma touches (t : T ∈ inner l U) (mark : i ∈ T) :
    ∃ j ∈ T, j ≠ i ∧ ¬Disjoint (l i) (l j) := by
  obtain ⟨x,y,n,rfl,d⟩ := (mem_filter.mp t).2
  simp only [mem_insert,mem_singleton] at mark
  rcases mark with rfl|rfl
  · exact ⟨_,by simp,n.symm,d⟩
  exact ⟨_,by simp,n,fun q => d q.symm⟩

/-- Process the rank constraints before the internal vertex conflicts.
Each unit of dimension can forbid at most three units of port rank
and four internal vertices. -/
theorem descent (hr : Rank r) (hp : ∀ i, (p i).card ≤ 2)
    (hl : ∀ i, (l i).card ≤ 2)
    {d : ℕ} (bad : ¬Eta (fun S => Joint r p l S ∧ S ⊆ U) d) :
    ∃ (J K : Finset E) (n : ℕ), n < d ∧
      level r p J ≤ 3*n ∧ (K.biUnion l).card ≤ 4*n ∧
      ∀ i ∈ U, Disjoint (l i) (K.biUnion l) →
        level r p J + 2 ≤ level r p (insert i J) → False := by
  let H := trials r p U
  let G := inner l U
  have pay : Priced (level r p) H := by
    intro T ht J big
    have := cheaper hr hp ht J (Nat.le_trans (by decide : 1 ≤ 2) big)
    omega
  rw [← start hr hp] at bad
  obtain ⟨F,J,m,sub,_,pos,sm,k,len,_,fin,conf⟩ :=
    run U H G (level r p) ∅ d (fun _ t => mem_powerset.mp (mem_filter.mp t).1) pay bad
  rw [union_comm] at conf
  have low : Priced (fun _ : Finset E => 0) G := by
    intro _ _ _ a
    dsimp
    omega
  obtain ⟨B,K,z,sub',jk,pz,sz,w,_,extra,fin',stop⟩ :=
    run U G F _ J m (fun _ t => mem_powerset.mp (mem_filter.mp t).1) low conf
  have pk := sites hl K
  rw [show level r p ∅ = 0 by simp [level,hr.empty]] at len
  rw [card_empty] at k
  refine ⟨J,K,d-z,by omega,by omega,by omega,?_⟩
  intro i hi disj gain
  have ij : i ∉ J := by
    intro h
    rw [insert_eq_of_mem h] at gain
    omega
  have diff (T) (t : T ∈ inner l U) (it : i ∈ T) (u : ∀ x ∈ T, x ≠ i → x ∈ K) :
      False := by
    obtain ⟨j,g,ne,crossed⟩ := touches t it
    exact crossed (disj.mono_right (fun x hx => mem_biUnion.mpr ⟨j,u j g ne,hx⟩))
  have ki : i ∉ K := by
    intro ik
    obtain ⟨T,ht,t⟩ := extra i ik ij
    obtain ⟨j,g,ne,crossed⟩ := touches ht t
    have : Disjoint (l i) (l i) :=
      disj.mono_right (fun x hx => mem_biUnion.mpr ⟨i,ik,hx⟩)
    exact crossed (disjoint_left.mpr fun x hx _ => disjoint_left.mp this hx hx)
  apply stop
  refine Eta.cone i ?_ _
  rintro S ⟨s,a,b⟩
  refine ⟨insert_subset hi s,disjoint_insert_right.mpr ⟨ki,a⟩,?_⟩
  intro T ht y
  have it : i ∈ T := by
    by_contra no
    apply b T ht
    intro j hj
    have ji : j ≠ i := fun e => no (e ▸ hj)
    exact (mem_union.mp (y hj)).elim (mem_union_left _)
      (fun r => mem_union_right _ ((mem_insert.mp r).resolve_left ji))
  rcases mem_union.mp ht with t|t
  · apply diff T (sub' t) it
    intro j g ne
    by_contra h
    have lt := fin' _ t
    have big := one_lt_card.mpr
      (show ∃ x ∈ T \ K, ∃ y ∈ T \ K, x ≠ y from
       ⟨j,mem_sdiff.mpr ⟨g,h⟩,i,mem_sdiff.mpr ⟨it,ki⟩,ne⟩)
    omega
  exact fails hr hp (sub t) (fin _ t) it ij gain



end
end Gillibert.Confluence.Loft
end

section
/-! # Picking compatible linear constraints

The starting point is Chen, Folz and Shan, A Proof of Chvátal's Toughness
Conjecture (arXiv:2612.22466v1), Lemma 3.6. We replace forests with
common nullspaces. The induction minimizes the dimension left by the
currently unblocked constraints. This allows one exchange to add a new
constraint without specifying a fundamental circuit. -/

namespace Gillibert.General.Conflict
open Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {E V : Type} [AddCommGroup V] [Module Bit V]
    (κ : E → Space V) (R : E → E → Prop)

def flat (F : Finset E) : Space V := ⨅ e ∈ F, κ e
def Free (F : Finset E) : Prop := ∀ e ∈ F, ∀ f ∈ F, e ≠ f → R e f
def Avoid (F Y : Finset E) : Prop := ∀ e ∈ F, ∀ y ∈ Y, R e y
def Good (W : Space V) (Y F : Finset E) : Prop :=
  flat κ F = W ∧ Free R F ∧ Avoid R F Y

theorem flat_union (A B : Finset E) :
    flat κ (A ∪ B) = flat κ A ⊓ flat κ B := by
  ext x
  simp only [flat,Submodule.mem_iInf,Submodule.mem_inf,mem_union]
  grind

theorem flat_insert (a : E) (A : Finset E) :
    flat κ (insert a A) = κ a ⊓ flat κ A := by
  ext x
  simp only [flat,Submodule.mem_iInf,Submodule.mem_inf,mem_insert]
  grind

theorem flat_le {F : Finset E} {e : E} (he : e ∈ F) : flat κ F ≤ κ e :=
  iInf₂_le e he

theorem avoid_union {A B Y : Finset E} :
    Avoid R (A ∪ B) Y ↔ Avoid R A Y ∧ Avoid R B Y := by
  unfold Avoid
  simp only [mem_union]
  grind

theorem free_union {A B : Finset E} (sym : ∀ a b, R a b → R b a)
    (ha : Free R A) (hb : Free R B) (ok : Avoid R A B) : Free R (A ∪ B) := by
  unfold Free at *
  unfold Avoid at ok
  simp only [mem_union]
  grind

theorem free_insert {A : Finset E} {a : E} (sym : ∀ a b, R a b → R b a)
    (ha : Free R A) (ok : ∀ b ∈ A, R a b) : Free R (insert a A) := by
  unfold Free at *
  simp only [mem_insert]
  grind

variable [Finite V]

theorem smaller {A B : Space V} (h : ¬ A ≤ B) :
    finrank Bit (↥(B ⊓ A)) < finrank Bit A := by
  by_contra! hle
  have eq := Submodule.eq_of_le_of_finrank_le (inf_le_right : B ⊓ A ≤ A) hle
  exact h (eq.ge.trans inf_le_left)

/-- Throw away redundant constraints in B relative to the earlier A. -/
theorem thin (A B : Finset E) :
    ∃ D ⊆ B, flat κ (A ∪ D) = flat κ (A ∪ B) ∧
      D.card + finrank Bit (flat κ (A ∪ B)) ≤ finrank Bit (flat κ A) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,by simp,rfl,by rw [union_empty,card_empty,zero_add]⟩
  | @insert b B hb ih =>
    obtain ⟨D,hd,eq,le⟩ := ih
    rw [union_insert,flat_insert]
    by_cases h : flat κ (A ∪ B) ≤ κ b
    · rw [inf_eq_right.mpr h]
      exact ⟨D,hd.trans (subset_insert _ _),eq,le⟩
    · refine ⟨insert b D,insert_subset_insert _ hd,?_,?_⟩
      · rw [union_insert,flat_insert,eq]
      · have := smaller h
        have := card_insert_le b D
        omega

variable [Finite E]

def Plenty (r : ℕ) : Prop :=
  ∀ (W : Space V) (Y : Finset E), 2*r + Y.card < 2 * finrank Bit W →
    ∃ e, (¬ W ≤ κ e) ∧ ∀ y ∈ Y, R e y

theorem augment {r : ℕ} (sym : ∀ a b, R a b → R b a)
    (strong : Plenty κ R r) (W : Space V) (Y : Finset E)
    (budget : 2*r + Y.card < 2 * finrank Bit W)
    (available : ∃ F, Good κ R W Y F) :
    ∃ F e, Good κ R W Y F ∧ (¬ W ≤ κ e) ∧ (∀ y ∈ Y, R e y) ∧ ∀ f ∈ F, R e f := by
  let P := {p : Finset E × Finset E × E //
    Good κ R W Y (p.1 ∪ p.2.1) ∧ (¬ W ≤ κ p.2.2) ∧
    (∀ y ∈ Y, R p.2.2 y) ∧ ∀ f ∈ p.1, R p.2.2 f}
  have : Nonempty P := by
    obtain ⟨F,hF⟩ := available
    obtain ⟨e,he,ok⟩ := strong W Y budget
    exact ⟨⟨(∅,F,e),by simpa using hF,he,ok,by simp⟩⟩
  obtain ⟨⟨⟨A,B,e⟩,hp⟩,best⟩ := Finite.exists_min (fun p : P => finrank Bit (flat κ p.val.1))
  change Good κ R W Y (A ∪ B) ∧ (¬ W ≤ κ e) ∧ (∀ y ∈ Y, R e y) ∧ ∀ f ∈ A, R e f at hp
  obtain ⟨⟨eq,free,avoid⟩,he,ey,ea⟩ := hp
  let W' := flat κ A
  have sub : W ≤ W' := by rw [← eq,flat_union]; exact inf_le_left
  by_cases same : W' = W
  · exact ⟨A,e,⟨same,fun i hi j hj => free i (mem_union_left _ hi) j (mem_union_left _ hj),
      ((avoid_union R).mp avoid).1⟩,he,ey,ea⟩
  have grow : finrank Bit W < finrank Bit W' := by
    by_contra! h
    exact same (Submodule.eq_of_le_of_finrank_le sub h).symm
  obtain ⟨D,hd,eqd,le⟩ := thin κ A (B \ A)
  have disjoint : Disjoint A D := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hd hj)).2 hi
  have hd : D ⊆ B := hd.trans sdiff_subset
  rw [union_sdiff_self_eq_union] at eqd le
  rw [eq] at eqd le
  let Y' := insert e (D ∪ Y)
  have pay : 2*r + Y'.card < 2 * finrank Bit W' := by
    have := card_insert_le e (D ∪ Y)
    have := card_union_le D Y
    change D.card + finrank Bit W ≤ finrank Bit W' at le
    unfold Y'
    omega
  have avail : ∃ F, Good κ R W' Y' F := by
    refine ⟨A,rfl,fun i hi j hj => free i (mem_union_left _ hi) j (mem_union_left _ hj),?_⟩
    intro i hi y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact sym _ _ (ea i hi)
    rcases mem_union.mp hy with h|h
    · exact free i (mem_union_left _ hi) y (mem_union_right _ (hd h))
        (fun e => disjoint_left.mp disjoint hi (e.symm ▸ h))
    · exact avoid _ (mem_union_left _ hi) _ h
  obtain ⟨F,a,⟨hf,ff,fy⟩,ha,ay,af⟩ := augment sym strong W' Y' pay avail
  have newG : Good κ R W Y (F ∪ D) := by
    refine ⟨?_,?_,?_⟩
    · rw [flat_union,hf]
      rwa [flat_union] at eqd
    · exact free_union R sym ff
        (fun i hi j hj => free i (mem_union_right _ (hd hi)) j (mem_union_right _ (hd hj)))
        (fun i hi j hj => fy i hi j (mem_insert_of_mem (mem_union_left _ hj)))
    · exact (avoid_union R).mpr
        ⟨fun i hi j hj => fy i hi j (mem_insert_of_mem (mem_union_right _ hj)),
         fun i hi j hj => avoid i (mem_union_right _ (hd hi)) j hj⟩
  have ok : ∀ i ∈ F ∪ D, R a i := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact af i h
    · exact ay i (mem_insert_of_mem (mem_union_left _ h))
  have ay' : ∀ y ∈ Y, R a y :=
    fun y hy => ay y (mem_insert_of_mem (mem_union_right _ hy))
  by_cases outside : W ≤ κ a
  · exfalso
    have better : Good κ R W Y (insert a F ∪ D) := by
      rw [insert_union]
      refine ⟨by rw [flat_insert,newG.1,inf_eq_right.mpr outside],
        free_insert R sym newG.2.1 ok,?_⟩
      intro i hi y hy
      rcases mem_insert.mp hi with rfl|hi
      · exact ay' y hy
      exact newG.2.2 _ hi y hy
    have no : ∀ i ∈ insert a F, R e i := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact sym _ _ (ay _ (mem_insert_self _ _))
      exact sym _ _ (fy _ hi _ (mem_insert_self _ _))
    have worse := best ⟨(insert a F,D,e),better,he,ey,no⟩
    change finrank Bit W' ≤ finrank Bit (flat κ (insert a F)) at worse
    rw [flat_insert,hf] at worse
    exact (smaller ha).not_ge worse
  · exact ⟨_,_,newG,outside,ay',ok⟩
termination_by finrank Bit V - finrank Bit W
decreasing_by
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le grow (Submodule.finrank_le W')) grow


theorem select {r : ℕ} (sym : ∀ a b, R a b → R b a) (strong : Plenty κ R r) :
    ∃ F, Free R F ∧ finrank Bit (flat κ F) ≤ r := by
  let T := {F : Finset E // Free R F}
  have : Nonempty T := ⟨⟨∅,by simp [Free]⟩⟩
  obtain ⟨⟨F,hF⟩,best⟩ := Finite.exists_min (fun p : T => finrank Bit (flat κ p.val))
  refine ⟨F,hF,?_⟩
  by_contra! h
  have pay : 2*r + (∅ : Finset E).card < 2 * finrank Bit (flat κ F) := by simp; omega
  obtain ⟨D,e,⟨eq,hd,_⟩,he,_,ok⟩ := augment κ R sym strong (flat κ F) ∅ pay
    ⟨F,rfl,hF,by simp [Avoid]⟩
  have bad := best ⟨insert e D,free_insert R sym hd ok⟩
  change finrank Bit (flat κ F) ≤ finrank Bit (flat κ (insert e D)) at bad
  rw [flat_insert,eq] at bad
  exact (smaller he).not_ge bad




variable {A : Type} [Fintype A]

def vanish (tag : E → A) (e : E) : Space (A → Bit) :=
  LinearMap.ker (LinearMap.proj (tag e))

theorem transversal (tag : E → A) (sym : ∀ a b, R a b → R b a)
    (test : ∀ F : Finset A, ∀ Y : Finset E, Y.card < 2 * F.card →
      ∃ e, tag e ∈ F ∧ ∀ y ∈ Y, R e y) :
    ∃ c : A → E, (∀ a, tag (c a) = a) ∧ ∀ a b, a ≠ b → R (c a) (c b) := by
  have pay : Plenty (vanish tag) R 0 := by
    intro W Y size
    let F := univ.filter (fun a : A => ∃ f ∈ W, f a ≠ (0 : Bit))
    let res : W →ₗ[Bit] (F → Bit) :=
      { toFun := fun f a => f.val a
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have inj : Function.Injective res := by
      intro f g he
      apply Subtype.ext
      ext a
      by_cases h : a ∈ F
      · exact congrFun he ⟨a,h⟩
      simp only [F,mem_filter,mem_univ,true_and,not_exists,not_and,not_not] at h
      exact (h f.val f.property).trans (h g.val g.property).symm
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_pi,Fintype.card_coe] at le
    obtain ⟨e,he,ok⟩ := test F Y (by omega)
    obtain ⟨f,hf,hn⟩ := (mem_filter.mp he).2
    exact ⟨e,fun h => hn (h hf),ok⟩
  obtain ⟨D,hd,le⟩ := select (vanish tag) R sym pay
  have full : ∀ a : A, ∃ e ∈ D, tag e = a := by
    intro a
    by_contra! h
    let f : A → Bit := fun b => if b = a then 1 else 0
    have hf : f ∈ flat (vanish tag) D := by
      rw [flat, Submodule.mem_iInf]; intro e; rw [Submodule.mem_iInf]; intro he
      exact (show f (tag e) = 0 from if_neg (h e he))
    have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero le)
    have ff := Submodule.mem_bot Bit (x := f)
    rw [bot] at hf
    have bad : f a = 0 := congrFun (ff.mp hf) a
    simp [f] at bad
  choose c hc he using full
  exact ⟨c,he,fun a b ne => hd _ (hc a) _ (hc b) fun h =>
    ne ((he a).symm.trans ((congrArg tag h).trans (he b)))⟩



end
end Gillibert.General.Conflict
end

section
/-! # A clique partition from large cliques in transitive graphs

Pack disjoint cliques of size 34. Group each uncovered vertex with 17
members of one large clique through it. Reserve the entire original block
of each donor so that each original block services at most one request. -/

namespace Gillibert.General.Pack
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

def Complete (C : Finset V) : Prop := ∀ v ∈ C, ∀ w ∈ C, v ≠ w → Γ.Adj v w
def Packed (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, C.card = 34 ∧ Complete Γ C) ∧
  ∀ C ∈ P, ∀ D ∈ P, ∀ x ∈ C, x ∈ D → C = D

def remnant (P : Finset (Finset V)) := univ.filter (fun v => ∀ C ∈ P, v ∉ C)

theorem maximal :
    ∃ P : Finset (Finset V), Packed Γ P ∧
      ∀ C, Complete Γ C → (C ∩ remnant P).card < 34 := by
  let T := {P : Finset (Finset V) // Packed Γ P}
  have : Nonempty T := ⟨⟨∅,by simp [Packed]⟩⟩
  obtain ⟨⟨P,hP⟩,best⟩ := Finite.exists_max (fun t : T => t.val.card)
  refine ⟨P,hP,?_⟩
  intro C hc
  by_contra! h
  obtain ⟨D,hd,size⟩ := exists_subset_card_eq h
  have apart (x : V) (hx : x ∈ D) (A : Finset V) (ha : A ∈ P) : x ∉ A :=
    (mem_filter.mp (mem_inter.mp (hd hx)).2).2 A ha
  have fresh : D ∉ P := by
    intro hp
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact apart x hx D hp hx
  have push : Packed Γ (insert D P) := by
    constructor
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨size,fun v hv w hw => hc _ (mem_inter.mp (hd hv)).1 _ (mem_inter.mp (hd hw)).1⟩
      exact hP.1 A ha
    · intro A ha B hb x hx hy
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · rfl
      · exact (apart x hx _ hb' hy).elim
      · exact (apart x hy _ ha' hx).elim
      exact hP.2 _ ha' _ hb' _ hx hy
  have bad := best ⟨_,push⟩
  change (insert D P).card ≤ P.card at bad
  rw [card_insert_of_notMem fresh] at bad
  omega

/-- Average a local comparison over all translates of one clique. -/
theorem average (vt : IsVertexTransitive Γ) (C : Finset V) (ne : C.Nonempty)
    (L D : Finset V) (a b : ℕ)
    (test : ∀ g : Γ ≃g Γ,
      a * (L.filter (fun v => g v ∈ C)).card ≤ b * (D.filter (fun v => g v ∈ C)).card) :
    a * L.card ≤ b * D.card := by
  let A := Γ ≃g Γ
  have : Finite A := DFunLike.finite _
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨u,hu⟩ := ne
  let w := fun v : V => if v ∈ C then 1 else 0
  let k := ∑ g : A, w (g u)
  have hk : 0 < k := by
    have le : w ((1 : A) u) ≤ k := single_le_sum (f := fun g : A => w (g u))
      (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact lt_of_lt_of_le (by change 0 < w u; simp [w,hu]) le
  have count (T : Finset V) : ∑ g : A, (T.filter (fun v => g v ∈ C)).card = T.card * k := by
    simp only [card_filter]
    rw [sum_comm]
    have same (v : V) : ∑ g : A, w (g v) = k := by
      obtain ⟨h,rfl⟩ := vt u v
      exact Equiv.sum_comp (Equiv.mulRight h) (fun g : A => w (g u))
    change ∑ v ∈ T, (∑ g : A, w (g v)) = _
    simp only [same,sum_const,smul_eq_mul]
  have h := Finset.sum_le_sum (s := (univ : Finset A)) fun g _ => test g
  rw [← mul_sum,← mul_sum,count,count,← mul_assoc,← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h hk

variable (P : Finset (Finset V))

abbrev Request :=
  {p : remnant P × Finset V //
    p.2.card = 17 ∧ Disjoint p.2 (remnant P) ∧ Complete Γ (insert p.1.val p.2)}

def users (e : Request Γ P) : Finset (Finset V) :=
  P.filter (fun C => ∃ v ∈ e.val.2, v ∈ C)

theorem users_small (hp : Packed Γ P) (e : Request Γ P) : (users Γ P e).card ≤ 17 := by
  let f := fun C : users Γ P e => (mem_filter.mp C.property).2.choose
  have into (C : users Γ P e) : f C ∈ e.val.2 ∧ f C ∈ C.val :=
    (mem_filter.mp C.property).2.choose_spec
  let g := fun C : users Γ P e => (⟨f C,(into C).1⟩ : ↥e.val.2)
  have inj : Function.Injective g := by
    intro C D h
    have eq : f C = f D := congrArg Subtype.val h
    exact Subtype.ext (hp.2 _ (mem_filter.mp C.property).1 _ (mem_filter.mp D.property).1
      _ (into C).2 (eq.symm ▸ (into D).2))
  have le := Fintype.card_le_of_injective g inj
  rwa [Fintype.card_coe,Fintype.card_coe,e.property.1] at le

def donate (Y : Finset (Request Γ P)) := (Y.biUnion (users Γ P)).biUnion id

theorem donate_small (hp : Packed Γ P) (Y : Finset (Request Γ P)) :
    (donate Γ P Y).card ≤ Y.card * 578 := by
  have a := card_biUnion_le_card_mul Y (users Γ P) 17 fun e _ => users_small Γ P hp e
  have b : (donate Γ P Y).card ≤ (Y.biUnion (users Γ P)).card * 34 := by
    apply card_biUnion_le_card_mul
    intro C hC
    obtain ⟨e,_,he⟩ := mem_biUnion.mp hC
    exact (hp.1 C (mem_filter.mp he).1).1.le
  omega


def compatible (x y : Request Γ P) := Disjoint (users Γ P x) (users Γ P y)

theorem assignment (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 38198 ≤ C.card) (hp : Packed Γ P)
    (maxi : ∀ B, Complete Γ B → (B ∩ remnant P).card < 34) :
    ∃ c : remnant P → Request Γ P, (∀ a, (c a).val.1 = a) ∧
      ∀ a b, a ≠ b → compatible Γ P (c a) (c b) := by
  refine Conflict.transversal (compatible Γ P) (fun e => e.val.1) (fun _ _ h => h.symm) ?_
  intro F Y size
  let L : Finset V := F.image Subtype.val
  have card : L.card = F.card := card_image_of_injective _ Subtype.val_injective
  let D := donate Γ P Y
  have dsmall : D.card ≤ Y.card * 578 := donate_small Γ P hp Y
  by_contra no
  have h : 38148 * L.card ≤ 33 * D.card := by
    refine average Γ vt C (card_pos.mp (by omega)) L D _ _ ?_
    intro g
    let A := univ.filter (fun v => g v ∈ C)
    have ca : Complete Γ A := by
      intro v hv w hw ne
      exact g.map_adj_iff.mp (cl _ (mem_filter.mp hv).2 _ (mem_filter.mp hw).2 (g.injective.ne ne))
    have ea : A.card = C.card := by
      apply card_bij (fun v _ => g v)
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ he => g.injective he
      · intro w hw
        obtain ⟨v,rfl⟩ := g.surjective w
        exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
    have cap := maxi A ca
    let X := L.filter (fun v => g v ∈ C)
    have small : X.card ≤ 33 := by
      apply le_trans _ (Nat.le_of_lt_succ cap)
      apply card_le_card
      intro v hv
      obtain ⟨hL,hg⟩ := mem_filter.mp hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hL
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,i.property⟩
    by_cases ne : X.Nonempty
    · obtain ⟨v,hv⟩ := ne
      obtain ⟨hL,hg⟩ := mem_filter.mp hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hL
      let U := (A \ remnant P) \ D
      have few : U.card < 17 := by
        by_contra! h
        obtain ⟨B,hB,sz⟩ := exists_subset_card_eq h
        have sub : insert i.val B ⊆ A := by
          intro v hv
          rcases mem_insert.mp hv with rfl|hv
          · exact mem_filter.mpr ⟨mem_univ _,hg⟩
          exact (mem_sdiff.mp (mem_sdiff.mp (hB hv)).1).1
        let e : Request Γ P := ⟨(i,B),sz,disjoint_left.mpr
          (fun _ hv => (mem_sdiff.mp (mem_sdiff.mp (hB hv)).1).2),
          fun v hv w hw => ca v (sub hv) w (sub hw)⟩
        apply no
        refine ⟨e,hi,?_⟩
        intro y hy
        refine disjoint_left.mpr ?_
        intro Q he hq
        obtain ⟨x,hx,hxq⟩ := (mem_filter.mp he).2
        exact (mem_sdiff.mp (hB hx)).2
          (mem_biUnion.mpr ⟨Q,mem_biUnion.mpr ⟨y,hy,hq⟩,hxq⟩)
      have union : A ⊆ U ∪ (A ∩ remnant P) ∪ D.filter (fun v => g v ∈ C) := by
        intro v hv
        simp only [U,mem_union,mem_inter,mem_filter,mem_sdiff]
        have := (mem_filter.mp hv).2
        tauto
      have lower := (card_le_card union).trans (card_union_le _ _)
      have := card_union_le U (A ∩ remnant P)
      change 38148 * X.card ≤ _
      omega
    · change 38148 * X.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp ne]
  omega



end
end Gillibert.General.Pack
end

section
/-! # A packing of 65-cliques and a bound on poorly supported residual labels -/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Pack
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def Packed (P : Finset (Finset V)) : Prop :=
  (∀ C ∈ P, C.card = 65 ∧ Complete Γ C) ∧
  ∀ C ∈ P, ∀ D ∈ P, ∀ x ∈ C, x ∈ D → C = D

def remnant (P : Finset (Finset V)) := univ.filter (fun v => ∀ C ∈ P, v ∉ C)

theorem maximal :
    ∃ P : Finset (Finset V), Packed Γ P ∧
      ∀ C, Complete Γ C → (C ∩ remnant P).card < 65 := by
  let T := {P : Finset (Finset V) // Packed Γ P}
  have : Nonempty T := ⟨⟨∅,by simp [Packed]⟩⟩
  obtain ⟨⟨P,hP⟩,best⟩ := Finite.exists_max (fun t : T => t.val.card)
  refine ⟨P,hP,?_⟩
  intro C hc
  by_contra! h
  obtain ⟨D,hd,size⟩ := exists_subset_card_eq h
  have apart (x : V) (hx : x ∈ D) (A : Finset V) (ha : A ∈ P) : x ∉ A :=
    (mem_filter.mp (mem_inter.mp (hd hx)).2).2 A ha
  have fresh : D ∉ P := by
    intro hp
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
    exact apart x hx D hp hx
  have push : Packed Γ (insert D P) := by
    constructor
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨size,fun v hv w hw => hc _ (mem_inter.mp (hd hv)).1 _ (mem_inter.mp (hd hw)).1⟩
      exact hP.1 A ha
    · intro A ha B hb x hx hy
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · rfl
      · exact (apart x hx _ hb' hy).elim
      · exact (apart x hy _ ha' hx).elim
      exact hP.2 _ ha' _ hb' _ hx hy
  have bad := best ⟨_,push⟩
  change (insert D P).card ≤ P.card at bad
  rw [card_insert_of_notMem fresh] at bad
  omega

def Sparse (L : Finset V) := ∀ U, Complete Γ U → (U ∩ L).card ≤ 64

def Rooms {A : Type} (L : Finset V) (b : V → A) :=
  ∀ x ∉ L, ∀ y ∉ L, b x = b y → x ≠ y → Γ.Adj x y

def Large {A : Type} [DecidableEq A] (L : Finset V) (b : V → A) :=
  ∀ a, 65 ≤ (univ.filter (fun v => v ∉ L ∧ b v = a)).card

theorem pack (C : Finset V) (cl : Complete Γ C) (big : 680 ≤ C.card) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (L : Finset V) (b : V → A),
      Sparse Γ L ∧ Rooms Γ L b ∧ Large L b := by
  obtain ⟨P,hP,maxi⟩ := maximal Γ
  have ne : P.Nonempty := by
    by_contra hn
    have := maxi C cl
    simp [remnant,not_nonempty_iff_eq_empty.mp hn] at this
    omega
  let L := remnant P
  let A := ↥P
  have : Nonempty A := ne.to_subtype
  have cover (x : V) : ∃ a : A, x ∉ L → x ∈ a.val := by
    by_cases h : x ∈ L
    · exact ⟨Classical.arbitrary A,fun e => (e h).elim⟩
    by_contra! hn
    exact h (mem_filter.mpr ⟨mem_univ _,fun Q hQ => (hn ⟨Q,hQ⟩).2⟩)
  choose b hb using cover
  refine ⟨A,inferInstance,this,inferInstance,L,b,fun U h => Nat.le_of_lt_succ (maxi U h),?_,?_⟩
  · intro x hx y hy he
    exact (hP.1 _ (b y).property).2 _ (he ▸ hb x hx) _ (hb y hy)
  · intro a
    rw [← (hP.1 _ a.property).1]
    apply card_le_card
    intro x hx
    have out : x ∉ L := fun h => (mem_filter.mp h).2 _ a.property hx
    exact mem_filter.mpr ⟨mem_univ _,out,
      Subtype.ext (hP.2 _ (b x).property _ a.property x (hb x out) hx)⟩

theorem poor (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 680 ≤ C.card) (L : Finset V) (sp : Sparse Γ L) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) :
    615 * M.card ≤ 64 * B.card := by
  refine average Γ vt C (card_pos.mp (by omega)) M B _ _ ?_
  intro g
  let U := univ.filter (fun v => g v ∈ C)
  have complete : Complete Γ U := by
    intro x hx y hy ne
    exact g.map_adj_iff.mp (cl _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (g.injective.ne ne))
  have card : U.card = C.card := by
    apply card_bij (fun v _ => g v)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ he => g.injective he
    · intro w hw
      obtain ⟨v,rfl⟩ := g.surjective w
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  let X := M.filter (fun v => g v ∈ C)
  have cap := sp U complete
  have few : X.card ≤ 64 := by
    apply le_trans _ cap
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      sub (mem_filter.mp h).1⟩
  by_cases ne : X.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hu : z ∈ U := mem_filter.mpr ⟨mem_univ _,hc⟩
    let W := (U \ L) \ B
    have one : W.card ≤ 1 := by
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨h₅,h₆⟩ := mem_sdiff.mp hy
      obtain ⟨h₇,h₈⟩ := mem_sdiff.mp h₅
      exact failed z hm x h₄ h₂ y h₈ h₆
        (complete _ h₃ _ hu (fun e => h₄ (e.symm ▸ sub hm)))
        (complete _ hu _ h₇ (fun e => h₈ (e ▸ sub hm))) (complete _ h₃ _ h₇ ne)
    have incl : U ⊆ W ∪ (U ∩ L) ∪ B.filter (fun v => g v ∈ C) := by
      intro v hv
      simp only [W,mem_union,mem_inter,mem_filter,mem_sdiff]
      have := (mem_filter.mp hv).2
      tauto
    have := (card_le_card incl).trans (card_union_le _ _)
    have := card_union_le W (U ∩ L)
    change 615 * X.card ≤ _
    omega
  · change 615 * X.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]


end
end Gillibert.General.Route
end

section
/-! # Candidate connections between packed cliques

A connection either contributes to one of two spanning families or
reserves a place to insert a specified residual vertex later. -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {V A : Type} [DecidableEq V] (Γ : SimpleGraph V) (L : Finset V)

structure Event where
  l : V
  r : V
  middle : List V
  color : Bool
  ask : Option ↥L
  outL : l ∉ L
  outR : r ∉ L
  short : middle.length ≤ 2
  inside : ∀ z ∈ middle, z ∈ L
  distinct : l ≠ r
  clean : middle.Nodup
  along : (l :: (middle ++ [r])).IsChain Γ.Adj
  reserve : ∀ z, ask = some z → color = false ∧ middle = [] ∧ Γ.Adj l z.val ∧ Γ.Adj z.val r

variable {Γ L}
theorem Event.ext {a b : Event Γ L} (l : a.l = b.l) (r : a.r = b.r)
    (mid : a.middle = b.middle) (color : a.color = b.color) (ask : a.ask = b.ask) :
    a = b := by
  cases a
  cases b
  simp only at l r mid color ask
  subst_vars
  rfl

instance [Finite V] : Finite (Event Γ L) := by
  let code := fun e : Event Γ L =>
    (e.l,e.r,e.color,e.ask,fun i : Fin 2 => e.middle[i.val]?)
  refine Finite.of_injective code ?_
  intro e d h
  simp only [code,Prod.mk.injEq] at h
  apply Event.ext
  · exact h.1
  · exact h.2.1
  · apply List.ext_getElem?'
    intro i hi
    have := e.short
    have := d.short
    exact congrFun h.2.2.2.2 ⟨i,by omega⟩
  · exact h.2.2.1
  · exact h.2.2.2.1

def Event.support (e : Event Γ L) : Finset V := insert e.l (insert e.r e.middle.toFinset)
def Event.port (e : Event Γ L) : Finset V := {e.l,e.r}

def Safe (e d : Event Γ L) : Prop := Disjoint e.support d.support

theorem mem_support (e : Event Γ L) (x : V) :
    x ∈ e.support ↔ x = e.l ∨ x = e.r ∨ x ∈ e.middle := by simp [Event.support]

theorem support_card (e : Event Γ L) : e.support.card ≤ 4 := by
  apply le_trans (card_insert_le _ _)
  have := card_insert_le e.r e.middle.toFinset
  have := List.toFinset_card_le (l := e.middle)
  have := e.short
  omega

theorem port_card (e : Event Γ L) : e.port.card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem port_of_support {e : Event Γ L} {x : V} (hx : x ∈ e.support) (out : x ∉ L) :
    x ∈ e.port := by
  rcases (mem_support e x).mp hx with rfl|rfl|hm
  · simp [Event.port]
  · simp [Event.port]
  exact (out (e.inside x hm)).elim

abbrev Tests (A : Type) (L : Finset V) := Signals A × (↥L → Bit)

def constraints (b : V → A) (e : Event Γ L) : Space (Tests A L) where
  carrier := {f | (e.ask = none → f.1 (b e.l) e.color = f.1 (b e.r) e.color) ∧
                  ∀ z, e.ask = some z → f.2 z = 0}
  add_mem' := by
    intro f g hf hg
    refine ⟨fun h => congrArg₂ (· + ·) (hf.1 h) (hg.1 h),?_⟩
    intro z h
    change f.2 z + g.2 z = 0
    rw [hf.2 z h,hg.2 z h,zero_add]
  zero_mem' := ⟨fun _ => rfl,fun _ _ => rfl⟩
  smul_mem' := by
    intro c f hf
    refine ⟨fun h => congrArg (c • ·) (hf.1 h),?_⟩
    intro z h
    change c • f.2 z = 0
    rw [hf.2 z h,smul_zero]

variable [Fintype V] [Fintype A] [Nonempty A] (b : V → A)

omit [DecidableEq V] in
theorem full {F : Finset (Event Γ L)} (low : finrank Bit (Conflict.flat (constraints b) F) ≤ 2)
    {f : Tests A L} (hf : f ∈ Conflict.flat (constraints b) F) :
    (∀ x y, f.1 x = f.1 y) ∧ ∀ z, f.2 z = 0 := by
  let k : (Bool → Bit) →ₗ[Bit] Tests A L :=
    { toFun := fun g => (fun _ => g,0)
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl }
  have inj : Function.Injective k :=
    fun _ _ he => congrFun (congrArg Prod.fst he) (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_bool]
  have sub : k.range ≤ Conflict.flat (constraints b) F := by
    intro g hg
    obtain ⟨a,rfl⟩ := hg
    simp only [Conflict.flat,Submodule.mem_iInf]
    intro e _
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_,rfl⟩ := (Submodule.eq_of_le_of_finrank_le sub (low.trans dim.ge)).ge hf
  exact ⟨fun _ _ => rfl,fun _ => rfl⟩

omit [DecidableEq V] in
theorem demands {F : Finset (Event Γ L)} (low : finrank Bit (Conflict.flat (constraints b) F) ≤ 2)
    (z : ↥L) : ∃ e ∈ F, e.ask = some z := by
  by_contra! h
  let f : Tests A L := (0,fun x => if x = z then 1 else 0)
  have hf : f ∈ Conflict.flat (constraints b) F := by
    simp only [Conflict.flat,Submodule.mem_iInf]
    intro e he
    refine ⟨fun _ => rfl,fun x hx => ?_⟩
    have ne : x ≠ z := fun eq => h e he (eq ▸ hx)
    simp [f,ne]
  have hz := (full b low hf).2 z
  simp [f] at hz

omit [DecidableEq V] in
theorem linked {F : Finset (Event Γ L)} (low : finrank Bit (Conflict.flat (constraints b) F) ≤ 2)
    (i : Bool) : LinkedBy (fun e : ↥F => e.val.color)
      (fun e => b e.val.l) (fun e => b e.val.r) i := by
  intro f hf x y
  let g : Tests A L := (fun a j => if j = i then f a else 0,0)
  have hg : g ∈ Conflict.flat (constraints b) F := by
    simp only [Conflict.flat,Submodule.mem_iInf]
    intro e he
    refine ⟨?_,fun _ _ => rfl⟩
    intro _
    by_cases h : e.color = i
    · have eq : f (b e.l) = f (b e.r) := hf ⟨e,he⟩ h
      simp [g,h,eq]
    · simp [g,h]
  simpa [g] using congrFun ((full b low hg).1 x y) i


end
end Gillibert.General.Route
end

section
/-! # What remains when a small set of connections blocks every useful test -/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {V A I : Type} [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (b : V → A) (W : Space (Tests A L)) (Y : Finset (Event Γ L))

def Obstruction := ∀ e, (∀ d ∈ Y, Safe e d) → W ≤ constraints b e

def blocked := Y.biUnion Event.support

theorem small : (blocked Y).card ≤ Y.card * 4 :=
  card_biUnion_le_card_mul _ _ _ (fun e _ => support_card e)

theorem few : (blocked Y \ L).card ≤ Y.card * 2 := by
  refine le_trans (card_le_card ?_) (card_biUnion_le_card_mul Y Event.port 2
    (fun e _ => port_card e))
  intro x hx
  obtain ⟨hb,hl⟩ := mem_sdiff.mp hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hb
  exact mem_biUnion.mpr ⟨e,he,port_of_support hx hl⟩

theorem clear (e : Event Γ L) (hl : e.l ∉ blocked Y) (hr : e.r ∉ blocked Y)
    (mid : ∀ z ∈ e.middle, z ∉ blocked Y) : ∀ d ∈ Y, Safe e d := by
  intro d hd
  refine disjoint_left.mpr ?_
  intro x hx hy
  have hb : x ∈ blocked Y := mem_biUnion.mpr ⟨d,hd,hy⟩
  rcases (mem_support e x).mp hx with rfl|rfl|hm
  · exact hl hb
  · exact hr hb
  exact mid x hm hb

def misses := univ.filter (fun z : ↥L => ∃ f : W, f.val.2 z ≠ 0)
def stranded := L.filter (fun z => ∀ x ∉ L, x ∉ blocked Y → ¬Γ.Adj x z)
def profile (a : A) (f : W) := f.val.1 a

theorem short_join (ob : Obstruction b W Y)
    {x y : V} (xo : x ∉ L) (xf : x ∉ blocked Y) (yo : y ∉ L) (yf : y ∉ blocked Y)
    (m : List V) (size : m.length ≤ 2) (inside : ∀ z ∈ m, z ∈ L)
    (fresh : ∀ z ∈ m, z ∉ blocked Y) (clean : m.Nodup)
    (along : (x :: (m ++ [y])).IsChain Γ.Adj) :
    profile W (b x) = profile W (b y) := by
  by_cases ne : x = y
  · rw [ne]
  funext f i
  let e : Event Γ L := ⟨x,y,m,i,none,xo,yo,size,inside,ne,clean,along,by simp⟩
  exact (ob e (clear Y e xf yf fresh) f.property).1 rfl

omit [DecidableEq V] in
theorem mem_misses (z : ↥L) : z ∈ misses W ↔ ∃ f : W, f.val.2 z ≠ 0 := by
  simp [misses]

theorem mem_stranded (z : V) :
    z ∈ stranded Y ↔ z ∈ L ∧ ∀ x ∉ L, x ∉ blocked Y → ¬Γ.Adj x z := by
  simp [stranded]

variable [Fintype V]

theorem missed_bound (ob : Obstruction b W Y)
    (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 680 ≤ C.card) (sp : Sparse Γ L) :
    615 * (misses W).card ≤ 128 * Y.card := by
  let M := (misses W).image Subtype.val
  have size : M.card = (misses W).card := card_image_of_injective _ Subtype.val_injective
  have sub : M ⊆ L := by
    intro z hz
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    exact z.property
  have fail : 615 * M.card ≤ 64 * (blocked Y \ L).card := by
    apply poor Γ vt C cl big L sp M _ sub
    intro z hz x xo xb y yo yb xz zy xy
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨f,hf⟩ := (mem_misses W z).mp hm
    let e : Event Γ L := ⟨x,y,[],false,some z,xo,yo,by simp,by simp,
      xy.ne,by simp,by simpa using xy,by simp [xz,zy]⟩
    have xf : x ∉ blocked Y := fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)
    have yf : y ∉ blocked Y := fun h => yb (mem_sdiff.mpr ⟨h,yo⟩)
    exact hf ((ob e (clear Y e xf yf (by simp [e])) f.property).2 z rfl)
  have := few Y
  omega

theorem stranded_bound (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 680 ≤ C.card) (sp : Sparse Γ L) :
    615 * (stranded Y).card ≤ 128 * Y.card := by
  have fail : 615 * (stranded Y).card ≤ 64 * (blocked Y \ L).card := by
    apply poor Γ vt C cl big L sp (stranded Y) _ (fun z hz => ((mem_stranded Y z).mp hz).1)
    intro z hz x xo xb y yo yb xz _ _
    exact ((mem_stranded Y z).mp hz).2 x xo (fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)) xz
  have := few Y
  omega

omit [Fintype V] [DecidableEq V] in
theorem dim [Fintype I] (σ : A → I) (surj : Function.Surjective σ)
    (test : ∀ a c, σ a = σ c → profile W a = profile W c) :
    finrank Bit W ≤ 2 * Fintype.card I + (misses W).card := by
  choose r hr using surj
  let M : W →ₗ[Bit] (Signals I × (↥(misses W) → Bit)) :=
    { toFun := fun f => (fun i => f.val.1 (r i),fun z => f.val.2 z.val)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective M := by
    intro f g he
    apply Subtype.ext
    apply Prod.ext
    · funext a
      exact (congrFun (test _ a (hr (σ a))) f).symm.trans
        ((congrFun (congrArg Prod.fst he) (σ a)).trans (congrFun (test _ a (hr (σ a))) g))
    · funext z
      by_cases h : z ∈ misses W
      · exact congrFun (congrArg Prod.snd he) ⟨z,h⟩
      have zero (u : W) : u.val.2 z = 0 := by
        by_contra ne
        exact h ((mem_misses W z).mpr ⟨u,ne⟩)
      exact (zero f).trans (zero g).symm
  have le := LinearMap.finrank_le_finrank_of_injective inj
  unfold Signals at le
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi] at le
  simpa only [Module.finrank_pi,Fintype.card_bool,sum_const,card_univ,smul_eq_mul,
    Fintype.card_coe,mul_comm] using le


end
end Gillibert.General.Route
end

section
/-! # Edge boundary and translates -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def val (x y : V) : ℕ := if Γ.Adj x y then 1 else 0
def degree (x : V) := (univ.filter (Γ.Adj x)).card
def exterior (X : Finset V) (x : V) := (Xᶜ.filter (Γ.Adj x)).card
def bd (X : Finset V) := ∑ x ∈ X, exterior Γ X x
def flux (X : Finset V) (x y : V) := if x ∈ X ∧ y ∉ X then val Γ x y else 0

omit [Fintype V] [DecidableEq V] in
theorem val_symm (x y : V) : val Γ x y = val Γ y x := by
  simp only [val,Γ.adj_comm]

omit [DecidableEq V] in
theorem sum_val (x : V) : ∑ y, val Γ x y = degree Γ x := by
  simp only [degree,card_filter,val]

theorem bd_eq (X : Finset V) : bd Γ X = ∑ x, ∑ y, flux Γ X x y := by
  have eq : X = univ.filter (· ∈ X) := by ext; simp
  unfold bd
  conv_lhs => arg 1; rw [eq]
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ X
  · have eq' : Xᶜ = univ.filter (· ∉ X) := by ext; simp
    rw [if_pos hx,exterior,card_filter,eq',sum_filter]
    simp only [flux,hx,true_and,val]
  simp [flux,hx]

theorem bd_compl (X : Finset V) : bd Γ Xᶜ = bd Γ X := by
  rw [bd_eq,bd_eq,sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [flux,mem_compl,not_not,val_symm Γ x y,and_comm]

theorem submodular (X Y : Finset V) :
    bd Γ (X ∩ Y) + bd Γ (X ∪ Y) ≤ bd Γ X + bd Γ Y := by
  simp only [bd_eq,← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  simp only [flux,mem_inter,mem_union]
  by_cases a : x ∈ X <;> by_cases b : x ∈ Y <;> by_cases c : y ∈ X <;> by_cases d : y ∈ Y <;>
    simp [a,b,c,d]

def pull (X : Finset V) (g : Γ ≃g Γ) := univ.filter (fun x => g x ∈ X)

theorem mem_pull (X : Finset V) (g : Γ ≃g Γ) (x : V) : x ∈ pull Γ X g ↔ g x ∈ X := by
  simp [pull]

theorem card_pull (X : Finset V) (g : Γ ≃g Γ) : (pull Γ X g).card = X.card := by
  apply card_bij (fun v _ => g v)
  · exact fun _ h => (mem_filter.mp h).2
  · exact fun _ _ _ _ he => g.injective he
  · intro w hw
    obtain ⟨v,rfl⟩ := g.surjective w
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩

theorem exterior_pull (X : Finset V) (g : Γ ≃g Γ) (x : V) :
    exterior Γ (pull Γ X g) x = exterior Γ X (g x) := by
  unfold exterior
  apply card_bij (fun v _ => g v)
  · intro v
    simp [mem_pull,g.map_adj_iff]
  · exact fun _ _ _ _ he => g.injective he
  · intro w hw
    obtain ⟨v,rfl⟩ := g.surjective w
    exact ⟨v,by simpa [mem_pull,g.map_adj_iff] using hw,rfl⟩

theorem bd_pull (X : Finset V) (g : Γ ≃g Γ) : bd Γ (pull Γ X g) = bd Γ X := by
  rw [bd_eq,bd_eq]
  refine Fintype.sum_equiv g.toEquiv _ _ fun x => Fintype.sum_equiv g.toEquiv _ _ fun y => ?_
  simp [flux,mem_pull,val,g.map_adj_iff]

omit [DecidableEq V] in
theorem degree_eq (vt : IsVertexTransitive Γ) (x y : V) : degree Γ x = degree Γ y := by
  obtain ⟨g,rfl⟩ := vt x y
  rw [← sum_val,← sum_val]
  refine Fintype.sum_equiv g.toEquiv _ _ fun v => ?_
  simp [val,g.map_adj_iff]

theorem degree_le (x : V) (X : Finset V) : degree Γ x ≤ X.card + exterior Γ X x := by
  let Z := Xᶜ.filter (Γ.Adj x)
  have incl : univ.filter (Γ.Adj x) ⊆ X ∪ Z := by
    intro v hv
    by_cases h : v ∈ X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,(mem_filter.mp hv).2⟩)
  exact (card_le_card incl).trans (card_union_le _ _)

end
end Gillibert.General.Cut
end

section
/-! # Small sides of minimum restricted cuts

If a smallest minimum fragment has at least twice the restricted size,
the fragment and each of its translates are either disjoint or equal. -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def Both (X : Finset V) := 17 ≤ X.card ∧ 17 ≤ Xᶜ.card

structure Atom (X : Finset V) : Prop where
  both : Both X
  min_bd : ∀ Y, Both Y → bd Γ X ≤ bd Γ Y
  min_card : ∀ Y, Both Y → bd Γ Y ≤ bd Γ X → X.card ≤ Y.card

theorem atom {X : Finset V} (hx : Both X) : ∃ Z, Atom Γ Z := by
  let T := {Y : Finset V // Both Y}
  have : Nonempty T := ⟨⟨X,hx⟩⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun p : T => bd Γ p.val)
  let U := {Y : Finset V // Both Y ∧ bd Γ Y ≤ bd Γ A}
  have : Nonempty U := ⟨⟨A,ha,le_rfl⟩⟩
  obtain ⟨⟨Z,hz,eq⟩,best⟩ := Finite.exists_min (fun p : U => p.val.card)
  exact ⟨Z,hz,fun B hb => eq.trans (le ⟨B,hb⟩),
    fun B hb h => best ⟨B,hb,h.trans eq⟩⟩

theorem half {X : Finset V} (a : Atom Γ X) : X.card + X.card ≤ Fintype.card V := by
  have hc : Both Xᶜ := ⟨a.both.2,by rw [compl_compl]; exact a.both.1⟩
  have := a.min_card _ hc (bd_compl Γ X).le
  have := card_add_card_compl X
  omega

theorem absorb {X Y : Finset V} (a : Atom Γ X) (cut : bd Γ Y = bd Γ X)
    (bounds : X.card + Y.card ≤ Fintype.card V) (mix : 17 ≤ (X ∩ Y).card) : X ⊆ Y := by
  have e := card_union_add_card_inter X Y
  have e₁ := card_add_card_compl (X ∩ Y)
  have e₂ := card_add_card_compl (X ∪ Y)
  have e₃ := card_le_card (inter_subset_left (s₁ := X) (s₂ := Y))
  have large := a.both.1
  have h := half Γ a
  have ab : Both (X ∩ Y) := ⟨mix,by omega⟩
  have cd : Both (X ∪ Y) := by
    have := card_le_card (subset_union_left (s₁ := X) (s₂ := Y))
    exact ⟨by omega,by omega⟩
  have low := a.min_bd _ cd
  have mid := submodular Γ X Y
  have high := a.min_card _ ab (by omega)
  have eq := eq_of_subset_of_card_le inter_subset_left high
  exact eq ▸ inter_subset_right

theorem blocks {X : Finset V} (a : Atom Γ X) (big : 34 ≤ X.card) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  let Y := pull Γ X g
  have same : Y.card = X.card := card_pull Γ X g
  have cut : bd Γ Y = bd Γ X := bd_pull Γ X g
  by_cases h : 17 ≤ (X ∩ Y).card
  · have := half Γ a
    exact .inl (eq_of_subset_of_card_le (absorb Γ (Y := Y) a cut (by omega) h) same.le)
  · have union := card_add_card_compl Y
    have eq : X ∩ Yᶜ = X \ Y := by ext; simp
    have := card_sdiff_add_card_inter X Y
    have sub := absorb Γ a ((bd_compl Γ Y).trans cut) (by omega) (by rw [eq]; omega)
    exact .inr (disjoint_left.mpr fun _ hx => mem_compl.mp (sub hx))

theorem crosses (conn : Γ.Connected) {X : Finset V} (hx : Both X) :
    ∃ x ∈ X, ∃ y ∉ X, Γ.Adj x y := by
  obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 17) hx.1)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 17) hx.2)
  by_contra! h
  have stay {u v : V} (p : Γ.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | cons h' _ ih =>
      apply ih
      by_contra hn
      exact h _ hu _ hn h'
  exact mem_compl.mp hy (stay (conn.preconnected x y).some hx')

end
end Gillibert.General.Cut
end

section
/-! # A restricted edge cut estimate for graphs with edges in large cliques -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

def Thick : Prop :=
  ∀ x y, Γ.Adj x y → ∃ C : Finset V, x ∈ C ∧ y ∈ C ∧ Pack.Complete Γ C ∧ 64 ≤ C.card

theorem wide_degree {C : Finset V} (cl : Pack.Complete Γ C) {x : V} (hx : x ∈ C) :
    C.card ≤ degree Γ x + 1 := by
  let N := univ.filter (Γ.Adj x)
  have incl : C ⊆ insert x N := by
    intro w hw
    by_cases h : x = w
    · exact mem_insert.mpr (.inl h.symm)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,cl _ hx _ hw h⟩)
  exact (card_le_card incl).trans (card_insert_le _ _)

theorem constant_exterior (vt : IsVertexTransitive Γ) {X : Finset V} (a : Atom Γ X)
    (big : 34 ≤ X.card) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    exterior Γ X x = exterior Γ X y := by
  obtain ⟨g,rfl⟩ := vt x y
  have eq := (blocks Γ a big g).resolve_right (fun h =>
    disjoint_left.mp h hx ((mem_pull Γ X g x).mpr hy))
  exact (congrArg (fun Z => exterior Γ Z x) eq).trans (exterior_pull Γ X g x)

theorem exterior_large (thick : Thick Γ) (vt : IsVertexTransitive Γ)
    {X : Finset V} (a : Atom Γ X) (big : 34 ≤ X.card)
    {x y : V} (hx : x ∈ X) (hy : y ∉ X) (adj : Γ.Adj x y) :
    32 ≤ exterior Γ X x := by
  obtain ⟨C,hxC,hyC,cl,large⟩ := thick x y adj
  obtain ⟨g,hg⟩ := vt y x
  let Y := pull Γ X g
  have hyY : y ∈ Y := (mem_pull Γ X g y).mpr (hg.symm ▸ hx)
  have apart : Disjoint X Y := (blocks Γ a big g).resolve_left (fun h => hy (h.symm ▸ hyY))
  have incl : C ⊆ Xᶜ.filter (Γ.Adj x) ∪ Yᶜ.filter (Γ.Adj y) := by
    intro z hz
    by_cases h : z ∈ X
    · have h' := disjoint_left.mp apart h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h',
        cl _ hyC _ hz (fun e => h' (e ▸ hyY))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr h,
      cl _ hxC _ hz (fun e => h (e ▸ hx))⟩)
  have h : 64 ≤ exterior Γ X x + exterior Γ Y y :=
    large.trans ((card_le_card incl).trans (card_union_le _ _))
  have eq : exterior Γ Y y = exterior Γ X x := (exterior_pull Γ X g y).trans
    (congrArg (exterior Γ X) hg)
  omega

theorem product (d n m : ℕ) (u : d ≤ n + m) (a : 32 ≤ n) (b : 32 ≤ m) :
    16 * d ≤ n * m := by
  have h := Nat.mul_le_mul_right m a
  have k := Nat.mul_le_mul_left n b
  omega

theorem boundary (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 561 ≤ degree Γ v) {T : Finset V} (ht : Both T) :
    16 * degree Γ v ≤ bd Γ T := by
  obtain ⟨X,a⟩ := atom Γ ht
  apply le_trans _ (a.min_bd _ ht)
  by_cases big : 34 ≤ X.card
  · obtain ⟨x,hx,y,hy,adj⟩ := crosses Γ conn a.both
    have large := exterior_large Γ thick vt a big hx hy adj
    have eq : bd Γ X = X.card * exterior Γ X x := by
      unfold bd
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun y h => constant_exterior Γ vt a big h hx
    rw [eq,degree_eq Γ vt v x]
    exact product _ _ _ (degree_le Γ x X) (by omega) large
  · have large := a.both.1
    calc
      _ ≤ 17 * (degree Γ v - 33) := by omega
      _ ≤ X.card * (degree Γ v - 33) := Nat.mul_le_mul_right _ large
      _ ≤ bd Γ X := by
        unfold bd
        rw [← smul_eq_mul,← sum_const]
        apply sum_le_sum
        intro x _
        have := degree_le Γ x X
        rw [degree_eq Γ vt v x]
        omega



end
end Gillibert.General.Cut
end

section
/-! # Vertex pt_covers of edges crossing a partition with large parts -/
namespace Gillibert.General.Cut
open OMA.S_gillibert_ggraph_lovasz
open Finset
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (Γ : SimpleGraph V)

def level (f : V → I) (i : I) := univ.filter (fun v => f v = i)
def incident (B : Finset V) (x y : V) := if x ∈ B then val Γ x y else 0

theorem sum_incident (vt : IsVertexTransitive Γ) (B : Finset V) (v : V) :
    ∑ x, ∑ y, incident Γ B x y = B.card * degree Γ v := by
  have eq (x : V) : ∑ y, incident Γ B x y = if x ∈ B then degree Γ v else 0 := by
    by_cases h : x ∈ B
    · simp [incident,h,sum_val,degree_eq Γ vt x v]
    simp [incident,h]
  simp only [eq,← sum_filter]
  simp

theorem one_charge (f : V → I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) (x y : V) :
    ∑ i, flux Γ (level f i) x y ≤ incident Γ B x y + incident Γ B y x := by
  rw [sum_eq_single (f x)]
  · simp only [level,flux,mem_filter,mem_univ,true_and,eq_self,incident,val_symm Γ y x]
    by_cases a : x ∈ B
    · simp [a]; split <;> omega
    by_cases b : y ∈ B
    · simp [b]; split <;> omega
    by_cases c : Γ.Adj x y
    · simp [h x a y b c]
    simp [val,c]
  · intro j _ hj
    simp [flux,level,Ne.symm hj]
  · simp

theorem sum_boundary (vt : IsVertexTransitive Γ) (v : V) (f : V → I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    ∑ i, bd Γ (level f i) ≤ 2 * B.card * degree Γ v := by
  have t := sum_incident Γ vt B v
  calc
    _ = ∑ x, ∑ y, ∑ i, flux Γ (level f i) x y := by
      simp only [bd_eq]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_comm
    _ ≤ ∑ x, ∑ y, (incident Γ B x y + incident Γ B y x) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => one_charge Γ f B h x y
    _ = _ := by
      simp only [sum_add_distrib]
      rw [t,sum_comm,t,← add_mul,← two_mul]

theorem many_blocked (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 561 ≤ degree Γ v) (f : V → I) (large : ∀ i, 17 ≤ (level f i).card)
    (two : 2 ≤ Fintype.card I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    8 * Fintype.card I ≤ B.card := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp two
  have bound (i : I) : 16 * degree Γ v ≤ bd Γ (level f i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    apply boundary Γ conn vt thick v high
    refine ⟨large i,(large j).trans (card_le_card ?_)⟩
    intro x hx
    exact mem_compl.mpr (fun k => hj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp k).2))
  have low := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at low
  have le := Nat.le_of_mul_le_mul_right (low.trans (sum_boundary Γ vt v f B h))
    (show 0 < degree Γ v by omega)
  omega


end
end Gillibert.General.Cut
end

section
/-! # Restricted edge cuts for the route construction

A smallest minimizing shore either forms a block with its translates or
has fewer than 130 vertices. The higher degree also controls small shores.
-/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
def Both (X : Finset V) := 65 ≤ X.card ∧ 65 ≤ Xᶜ.card

structure Atom (X : Finset V) : Prop where
  both : Both X
  min_bd : ∀ Y, Both Y → bd Γ X ≤ bd Γ Y
  min_card : ∀ Y, Both Y → bd Γ Y ≤ bd Γ X → X.card ≤ Y.card

theorem atom {X : Finset V} (hx : Both X) : ∃ Z, Atom Γ Z := by
  let T := {Y : Finset V // Both Y}
  have : Nonempty T := ⟨⟨X,hx⟩⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun p : T => bd Γ p.val)
  let U := {Y : Finset V // Both Y ∧ bd Γ Y ≤ bd Γ A}
  have : Nonempty U := ⟨⟨A,ha,le_rfl⟩⟩
  obtain ⟨⟨Z,hz,eq⟩,best⟩ := Finite.exists_min (fun p : U => p.val.card)
  exact ⟨Z,hz,fun B hb => eq.trans (le ⟨B,hb⟩),
    fun B hb h => best ⟨B,hb,h.trans eq⟩⟩

theorem half {X : Finset V} (a : Atom Γ X) : X.card + X.card ≤ Fintype.card V := by
  have hc : Both Xᶜ := ⟨a.both.2,by rw [compl_compl]; exact a.both.1⟩
  have := a.min_card _ hc (bd_compl Γ X).le
  have := card_add_card_compl X
  omega

theorem absorb {X Y : Finset V} (a : Atom Γ X) (cut : bd Γ Y = bd Γ X)
    (bounds : X.card + Y.card ≤ Fintype.card V) (mix : 65 ≤ (X ∩ Y).card) : X ⊆ Y := by
  have e := card_union_add_card_inter X Y
  have e₁ := card_add_card_compl (X ∩ Y)
  have e₂ := card_add_card_compl (X ∪ Y)
  have e₃ := card_le_card (inter_subset_left (s₁ := X) (s₂ := Y))
  have large := a.both.1
  have h := half Γ a
  have ab : Both (X ∩ Y) := ⟨mix,by omega⟩
  have cd : Both (X ∪ Y) := by
    have := card_le_card (subset_union_left (s₁ := X) (s₂ := Y))
    exact ⟨by omega,by omega⟩
  have low := a.min_bd _ cd
  have mid := submodular Γ X Y
  have high := a.min_card _ ab (by omega)
  have eq := eq_of_subset_of_card_le inter_subset_left high
  exact eq ▸ inter_subset_right

theorem blocks {X : Finset V} (a : Atom Γ X) (big : 130 ≤ X.card) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  let Y := pull Γ X g
  have same : Y.card = X.card := card_pull Γ X g
  have cut : bd Γ Y = bd Γ X := bd_pull Γ X g
  by_cases h : 65 ≤ (X ∩ Y).card
  · have := half Γ a
    exact .inl (eq_of_subset_of_card_le (absorb Γ (Y := Y) a cut (by omega) h) same.le)
  · have union := card_add_card_compl Y
    have eq : X ∩ Yᶜ = X \ Y := by ext; simp
    have := card_sdiff_add_card_inter X Y
    have sub := absorb Γ a ((bd_compl Γ Y).trans cut) (by omega) (by rw [eq]; omega)
    exact .inr (disjoint_left.mpr fun _ hx => mem_compl.mp (sub hx))

theorem crosses (conn : Γ.Connected) {X : Finset V} (hx : Both X) :
    ∃ x ∈ X, ∃ y ∉ X, Γ.Adj x y := by
  obtain ⟨x,hx'⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 65) hx.1)
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 65) hx.2)
  by_contra! h
  have stay {u v : V} (p : Γ.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | cons h' _ ih =>
      apply ih
      by_contra hn
      exact h _ hu _ hn h'
  exact mem_compl.mp hy (stay (conn.preconnected x y).some hx')
def Thick : Prop :=
  ∀ x y, Γ.Adj x y → ∃ C : Finset V, x ∈ C ∧ y ∈ C ∧ Pack.Complete Γ C ∧ 232 ≤ C.card

theorem constant_exterior (vt : IsVertexTransitive Γ) {X : Finset V} (a : Atom Γ X)
    (big : 130 ≤ X.card) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    exterior Γ X x = exterior Γ X y := by
  obtain ⟨g,rfl⟩ := vt x y
  have eq := (blocks Γ a big g).resolve_right (fun h =>
    disjoint_left.mp h hx ((mem_pull Γ X g x).mpr hy))
  exact (congrArg (fun Z => exterior Γ Z x) eq).trans (exterior_pull Γ X g x)

theorem exterior_large (thick : Thick Γ) (vt : IsVertexTransitive Γ)
    {X : Finset V} (a : Atom Γ X) (big : 130 ≤ X.card)
    {x y : V} (hx : x ∈ X) (hy : y ∉ X) (adj : Γ.Adj x y) :
    116 ≤ exterior Γ X x := by
  obtain ⟨C,hxC,hyC,cl,large⟩ := thick x y adj
  obtain ⟨g,hg⟩ := vt y x
  let Y := pull Γ X g
  have hyY : y ∈ Y := (mem_pull Γ X g y).mpr (hg.symm ▸ hx)
  have apart : Disjoint X Y := (blocks Γ a big g).resolve_left (fun h => hy (h.symm ▸ hyY))
  have incl : C ⊆ Xᶜ.filter (Γ.Adj x) ∪ Yᶜ.filter (Γ.Adj y) := by
    intro z hz
    by_cases h : z ∈ X
    · have h' := disjoint_left.mp apart h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h',
        cl _ hyC _ hz (fun e => h' (e ▸ hyY))⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr h,
      cl _ hxC _ hz (fun e => h (e ▸ hx))⟩)
  have h : 232 ≤ exterior Γ X x + exterior Γ Y y :=
    large.trans ((card_le_card incl).trans (card_union_le _ _))
  have eq : exterior Γ Y y = exterior Γ X x := (exterior_pull Γ X g y).trans
    (congrArg (exterior Γ X) hg)
  omega

theorem product (d n m : ℕ) (u : d ≤ n + m) (a : 116 ≤ n) (b : 116 ≤ m) :
    58 * d ≤ n * m := by
  have h := Nat.mul_le_mul_right m a
  have k := Nat.mul_le_mul_left n b
  omega

theorem boundary (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 679 ≤ degree Γ v) {T : Finset V} (ht : Both T) :
    58 * degree Γ v ≤ bd Γ T := by
  obtain ⟨X,a⟩ := atom Γ ht
  apply le_trans _ (a.min_bd _ ht)
  by_cases big : 130 ≤ X.card
  · obtain ⟨x,hx,y,hy,adj⟩ := crosses Γ conn a.both
    have large := exterior_large Γ thick vt a big hx hy adj
    have eq : bd Γ X = X.card * exterior Γ X x := by
      unfold bd
      rw [← smul_eq_mul,← sum_const]
      exact sum_congr rfl fun y h => constant_exterior Γ vt a big h hx
    rw [eq,degree_eq Γ vt v x]
    exact product _ _ _ (degree_le Γ x X) (by omega) large
  · have large := a.both.1
    have low : 58 * degree Γ v ≤ X.card * (degree Γ v - X.card) := by
      have h := Nat.mul_le_mul_right (degree Γ v - X.card - 65) large
      have hd : 65 ≤ degree Γ v - X.card := by omega
      rw [Nat.mul_sub, Nat.mul_sub X.card] at h
      rw [mul_comm X.card 65] at h
      have u := Nat.mul_le_mul_left X.card hd
      have w := Nat.mul_le_mul_left 65 hd
      rw [mul_comm X.card 65] at u
      omega
    apply low.trans
    unfold bd
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    have := degree_le Γ x X
    rw [degree_eq Γ vt v x]
    omega

variable {I : Type} [Fintype I] [DecidableEq I]
theorem many_blocked (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 679 ≤ degree Γ v) (f : V → I) (large : ∀ i, 65 ≤ (level f i).card)
    (two : 2 ≤ Fintype.card I) (B : Finset V)
    (h : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    29 * Fintype.card I ≤ B.card := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp two
  have bound (i : I) : 58 * degree Γ v ≤ bd Γ (level f i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    apply boundary Γ conn vt thick v high
    refine ⟨large i,(large j).trans (card_le_card ?_)⟩
    intro x hx
    exact mem_compl.mpr (fun k => hj ((mem_filter.mp hx).2.symm.trans (mem_filter.mp k).2))
  have low := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc] at low
  have le := Nat.le_of_mul_le_mul_right (low.trans (sum_boundary Γ vt v f B h))
    (show 0 < degree Γ v by omega)
  omega


end
end Gillibert.General.Route
end

section
/-! # A blocked test would induce an impossibly cheap partition cut -/
namespace Gillibert.General.Route
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Module Finset
open scoped Classical
noncomputable section

variable {V A I : Type} [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (b : V → A) (W : Space (Tests A L)) (Y : Finset (Event Γ L))

theorem lifted (ob : Obstruction b W Y) :
    ∃ c : V → A, (∀ x ∉ L, c x = b x) ∧
      ∀ x ∉ blocked Y ∪ stranded Y, ∀ y ∉ blocked Y ∪ stranded Y,
        Γ.Adj x y → profile W (c x) = profile W (c y) := by
  have pick (x : V) : ∃ u, (x ∉ L → u = x) ∧
      (x ∈ L → x ∉ stranded Y → u ∉ L ∧ u ∉ blocked Y ∧ Γ.Adj u x) := by
    by_cases h : x ∈ L
    · by_cases s : x ∈ stranded Y
      · exact ⟨x,fun _ => rfl,fun _ k => (k s).elim⟩
      rw [mem_stranded] at s
      have := not_and.mp s h
      push Not at this
      obtain ⟨u,hu⟩ := this
      exact ⟨u,fun k => (k h).elim,fun _ _ => hu⟩
    exact ⟨x,fun _ => rfl,fun k => (h k).elim⟩
  choose u hu using pick
  refine ⟨b ∘ u,fun x hx => congrArg b ((hu x).1 hx),?_⟩
  intro x hx y hy adj
  rw [mem_union,not_or] at hx hy
  simp only [Function.comp_apply]
  by_cases a : x ∈ L
  · obtain ⟨xo,xf,xa⟩ := (hu x).2 a hx.2
    by_cases d : y ∈ L
    · obtain ⟨yo,yf,ya⟩ := (hu y).2 d hy.2
      exact short_join b W Y ob xo xf yo yf [x,y] (by simp)
        (by simp [a,d]) (by simp [hx.1,hy.1]) (by simp [adj.ne])
        (by simp [xa,adj,ya.symm])
    rw [(hu y).1 d]
    exact short_join b W Y ob xo xf d hy.1 [x] (by simp) (by simp [a])
      (by simp [hx.1]) (by simp) (by simp [xa,adj])
  rw [(hu x).1 a]
  by_cases d : y ∈ L
  · obtain ⟨yo,yf,ya⟩ := (hu y).2 d hy.2
    exact short_join b W Y ob a hx.1 yo yf [y] (by simp) (by simp [d])
      (by simp [hy.1]) (by simp) (by simp [adj,ya.symm])
  rw [(hu y).1 d]
  exact short_join b W Y ob a hx.1 d hy.1 [] (by simp) (by simp)
    (by simp) (by simp) (by simpa using adj)

variable [Fintype V] [Fintype A] [DecidableEq A]

theorem enough (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Thick Γ)
    (v : V) (high : 679 ≤ Cut.degree Γ v) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 680 ≤ C.card) (sp : Sparse Γ L) (large : Large L b) :
    Conflict.Plenty (constraints (Γ := Γ) (L := L) b) Safe 2 := by
  intro W Y size
  by_contra no
  have ob : Obstruction b W Y := by
    intro e ok
    by_contra bad
    exact no ⟨e,bad,ok⟩
  have pay := missed_bound b W Y ob vt C cl big sp
  have low := stranded_bound Y vt C cl big sp
  obtain ⟨c,agrees,respect⟩ := lifted b W Y ob
  let I := Set.range (profile W)
  let σ : A → I := Set.rangeFactorization (profile W)
  let _ : Fintype I := Fintype.ofFinite _
  have surj : Function.Surjective σ := Set.rangeFactorization_surjective
  have rank := dim W σ surj (fun _ _ h => congrArg Subtype.val h)
  have many : ∀ i, 65 ≤ (Cut.level (σ ∘ c) i).card := by
    intro i
    obtain ⟨a,rfl⟩ := surj i
    apply (large a).trans
    apply card_le_card
    intro x hx
    obtain ⟨out,eq⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,congrArg σ ((agrees x out).trans eq)⟩
  have le := many_blocked Γ conn vt thick v high (σ ∘ c) many (by omega)
    (blocked Y ∪ stranded Y) (fun x hx y hy h => Subtype.ext (respect x hx y hy h))
  have := small Y
  have := card_union_le (blocked Y) (stranded Y)
  omega


end
end Gillibert.General.Route
end

section
/- An Euler trail argument on edge *labels*.  Repeated endpoints, loops
and parallel edges are all allowed and use no multigraph library. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A}

def Step (l r : E → A) (e : E) (x y : A) : Prop :=
  (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

def Touch (l r : E → A) (e : E) (x : A) : Prop := l e = x ∨ r e = x

inductive Trace (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trace l r x x []
  | cons {x y z : A} {e : E} {s : List E} :
      Step l r e x y → Trace l r y z s → Trace l r x z (e :: s)

variable {x y z : A} {e : E} {s t : List E}

theorem Step.left (h : Step l r e x y) : Touch l r e x :=
  h.elim (fun a => .inl a.1) (fun b => .inr b.1)

theorem Step.right (h : Step l r e x y) : Touch l r e y :=
  h.elim (fun a => .inr a.2) (fun b => .inl b.2)

theorem Trace.append (h : Trace l r x y s) (h' : Trace l r y z t) :
    Trace l r x z (s ++ t) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Trace.split (p : A) (h : Trace l r x y s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ a b : List E, s = a ++ b ∧ Trace l r x p a ∧ Trace l r p y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · have hxy : p = x ∨ p = y := by unfold Step at hu; unfold Touch at hp; grind
      rcases hxy with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.cons hu h⟩
      · exact ⟨[e],_,rfl,.cons hu (.nil _),h⟩
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.rotate (p : A) (h : Trace l r x x s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ t, Trace l r p p t ∧ s.Perm t := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split p he hp
  exact ⟨b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.boundary [DecidableEq E] (h : Trace l r x y s) (hn : s.Nodup) (f : A → Bit) :
    ∑ e ∈ s.toFinset, (f (l e) + f (r e)) = f x + f y := by
  induction h with
  | nil => simp [bit_add]
  | @cons x y z e s he _ ih =>
    obtain ⟨he',hs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he'),ih hs]
    have hxy : f (l e) + f (r e) = f x + f y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [hxy,add_assoc,← add_assoc (f y),bit_add,zero_add]

theorem Trace.chain {R : E → E → Prop}
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → R i j)
    (h : Trace l r x y s) (hn : s.Nodup) : s.IsChain R := by
  induction h with
  | nil => simp
  | @cons x y z e s he hs ih =>
    obtain ⟨he',hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | nil => simp
    | cons i t =>
      have hi : Touch l r i y := by cases hs with | cons a _ => exact a.left
      exact List.isChain_cons_cons.mpr ⟨adj y e i he.right hi
        (fun h => he' (List.mem_cons.mpr (.inl h))),ih hn'⟩

variable [Fintype E] [Nonempty E]

/-- Every connected even collection of indexed edges can be exhausted by one trail. -/
theorem euler (h : Linked l r) (b : Balanced l r) :
    ∃ x s, Trace l r x x s ∧ s.Nodup ∧ ∀ e, e ∈ s := by
  let T := {s : Finset E // ∃ x y t, Trace l r x y t ∧ t.Nodup ∧ t.toFinset = s}
  let e₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l e₀,l e₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,hs,hn,hse⟩ := u.property
  have maximal : ∀ {p q t}, Trace l r p q t → t.Nodup → t.toFinset.card ≤ s.toFinset.card :=
    fun {p q t} ht nt => by rw [hse]; exact hu ⟨_,p,q,t,ht,nt,rfl⟩
  have start : ∀ {p q t}, Trace l r p q t → s.Perm t →
      ∀ e, Touch l r e p → e ∈ s := by
    intro p q t ht perm e he
    by_contra hn'
    have hnt : e ∉ t := fun h' => hn' (perm.mem_iff.mpr h')
    obtain ⟨a,ha⟩ : ∃ a, Step l r e a p := by
      rcases he with he|he
      · exact ⟨r e,.inr ⟨rfl,he⟩⟩
      · exact ⟨l e,.inl ⟨rfl,he⟩⟩
    have nd := perm.nodup_iff.mp hn
    have le := maximal (.cons ha ht) (List.nodup_cons.mpr ⟨hnt,nd⟩)
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnt,nd⟩),
        List.toFinset_card_of_nodup hn,List.length_cons,perm.length_eq] at le
    omega
  have hx : ∀ e, Touch l r e x → e ∈ s := start hs (.refl s)
  have heq : y = x := by
    by_contra ne
    let f : A → Bit := fun p => if p = x then 1 else 0
    have hf := b f
    have red : ∑ e ∈ s.toFinset, (f (l e) + f (r e)) =
        ∑ e, (f (l e) + f (r e)) := by
      apply Finset.sum_subset (subset_univ _)
      intro e _ hn'
      have hn'' : e ∉ s := fun he => hn' (List.mem_toFinset.mpr he)
      have hl : l e ≠ x := fun a => hn'' (hx e (.inl a))
      have hr : r e ≠ x := fun a => hn'' (hx e (.inr a))
      simp [f,hl,hr]
    have bz := (hs.boundary hn f).symm.trans (red.trans hf)
    simp [f,ne] at bz
  subst y
  let used (a : A) := ∃ i ∈ s, Touch l r i a
  have all_inc : ∀ a, used a → ∀ e, Touch l r e a → e ∈ s := by
    rintro a ⟨i,hi,ha⟩
    obtain ⟨t,ht,pt⟩ := hs.rotate a hi ha
    exact start ht pt
  have used_some : ∃ a, used a := by
    have le := maximal (Trace.cons (.inl ⟨rfl,rfl⟩ : Step l r e₀ (l e₀) (r e₀))
      (.nil _)) (by simp)
    have pos : 0 < s.toFinset.card := by simpa using le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨_,i,List.mem_toFinset.mp hi,.inl rfl⟩
  let f : A → Bit := fun a => if used a then 1 else 0
  have hconstant : ∀ x y, f x = f y := by
    apply h f
    intro i
    have he : used (l i) ↔ used (r i) := by
      constructor
      · intro hl
        exact ⟨i,all_inc _ hl i (.inl rfl),.inr rfl⟩
      · intro hr
        exact ⟨i,all_inc _ hr i (.inr rfl),.inl rfl⟩
    simp [f,he]
  refine ⟨x,s,hs,hn,?_⟩
  intro i
  obtain ⟨a,ha⟩ := used_some
  have hli : used (l i) := by
    by_contra hn'
    have eq := hconstant a (l i)
    simp [f,ha,hn'] at eq
  exact all_inc _ hli i (.inl rfl)

theorem path_of_incidence [Finite A] [Nonempty A] [DecidableEq E]
    (H : E → A → Prop) (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,r,hl,hr,he⟩ := representatives H hn hb
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
/-! # Subdivide each auxiliary Euler edge into as many edges as its list of labels -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

variable {E A : Type} (n : E → ℕ) (l r : E → A)

abbrev Step := Σ e, Fin (n e + 1)
abbrev Joint (A : Type) := A ⊕ Σ e, Fin (n e)

def start : Step n → Joint n A :=
  fun p => Fin.cons (α := fun _ => Joint n A) (.inl (l p.1)) (fun i => .inr ⟨p.1,i⟩) p.2
def stop : Step n → Joint n A :=
  fun p => Fin.snoc (α := fun _ => Joint n A) (fun i => .inr ⟨p.1,i⟩) (.inl (r p.1)) p.2

@[simp] theorem start_zero (e : E) : start n l ⟨e,0⟩ = .inl (l e) := by
  simp [start]
@[simp] theorem stop_last (e : E) : stop n r ⟨e,Fin.last _⟩ = .inl (r e) := by
  simp [stop]
@[simp] theorem start_succ (e : E) (i : Fin (n e)) :
    start n l ⟨e,i.succ⟩ = .inr ⟨e,i⟩ := by simp [start]
@[simp] theorem stop_prev (e : E) (i : Fin (n e)) :
    stop n r ⟨e,i.castSucc⟩ = .inr ⟨e,i⟩ := by simp [stop]

theorem linkage (h : Linked l r) : Linked (start n l) (stop n r) := by
  intro f hf
  have eq (e : E) (i : Fin (n e + 1)) : f (start n l ⟨e,i⟩) = f (.inl (l e)) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih => rw [hf,stop_prev] at ih; rwa [start_succ]
  have same := h (fun a => f (.inl a)) (fun e => by
    have := eq e (Fin.last _)
    rw [hf,stop_last] at this
    exact this.symm)
  have reduce (x : Joint n A) : ∃ a : A, f x = f (.inl a) := by
    rcases x with a|⟨e,i⟩
    · exact ⟨_,rfl⟩
    exact ⟨l e,by simpa using eq e i.succ⟩
  intro x y
  obtain ⟨a,ha⟩ := reduce x
  obtain ⟨b,hb⟩ := reduce y
  exact ha.trans ((same a b).trans hb.symm)

theorem balance [Fintype E] (h : Balanced l r) : Balanced (start n l) (stop n r) := by
  intro f
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (h (fun a => f (.inl a)))
  apply sum_congr rfl
  intro e _
  rw [sum_add_distrib,Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i => f (stop n r ⟨e,i⟩))]
  simp only [start_zero,stop_last,start_succ,stop_prev]
  rw [add_assoc,← add_assoc (∑ i : Fin (n e), f (.inr ⟨e,i⟩)),bit_add,zero_add]

theorem end_touch (a : A) (p : Step n) (h : Touch (start n l) (stop n r) p (.inl a)) :
    (p.2 = 0 ∧ l p.1 = a) ∨ (p.2 = Fin.last _ ∧ r p.1 = a) := by
  rcases p with ⟨e,i⟩
  rcases h with h|h
  · cases i using Fin.cases with
    | zero => exact Or.inl ⟨rfl,Sum.inl.inj ((start_zero n l e).symm.trans h)⟩
    | succ i => simp at h
  · cases i using Fin.lastCases with
    | last => exact Or.inr ⟨rfl,Sum.inl.inj ((stop_last n r e).symm.trans h)⟩
    | cast i => simp at h

theorem inner_touch (e : E) (j : Fin (n e)) (p : Step n)
    (h : Touch (start n l) (stop n r) p (.inr ⟨e,j⟩)) :
    p = ⟨e,j.castSucc⟩ ∨ p = ⟨e,j.succ⟩ := by
  rcases p with ⟨d,i⟩
  rcases h with h|h
  · cases i using Fin.cases with
    | zero => simp at h
    | succ i =>
      obtain ⟨eq,he⟩ := Sigma.mk.inj (Sum.inr.inj ((start_succ n l d i).symm.trans h))
      subst d
      rw [eq_of_heq he]
      exact Or.inr rfl
  · cases i using Fin.lastCases with
    | last => simp at h
    | cast i =>
      obtain ⟨eq,he⟩ := Sigma.mk.inj (Sum.inr.inj ((stop_prev n r d i).symm.trans h))
      subst d
      rw [eq_of_heq he]
      exact Or.inl rfl


end
end Gillibert.General.Route
end

section
/-! # Lifting an auxiliary Euler tour to an ordering of the original labels -/
namespace Gillibert.General.Route
open Gillibert.Clique
open scoped Classical
noncomputable section

variable {V A E : Type} [DecidableEq V] [Nonempty V] [Fintype E]
    {Γ : SimpleGraph V} {L : Finset V} (b : V → A) (l r : E → V)

theorem path_of_steps (rooms : Rooms Γ L b) (front : ∀ e, l e ∉ L) (back : ∀ e, r e ∉ L)
    (link : Linked (b ∘ l) (b ∘ r)) (even : Balanced (b ∘ l) (b ∘ r))
    (n : E → ℕ) (u : Step n → V) (bij : Function.Bijective u)
    (hl : ∀ e, u ⟨e,0⟩ = l e) (hr : ∀ e, u ⟨e,Fin.last _⟩ = r e)
    (adj : ∀ e (i : Fin (n e)), Γ.Adj (u ⟨e,i.castSucc⟩) (u ⟨e,i.succ⟩)) :
    ∃ (v w : V) (p : Γ.Walk v w), p.IsHamiltonian := by
  let f := start n (b ∘ l)
  let g := stop n (b ∘ r)
  have : Nonempty (Step n) := ⟨(bij.2 (Classical.arbitrary V)).choose⟩
  obtain ⟨_,s,hs,ns,cover⟩ := euler (linkage n _ _ link) (balance n _ _ even)
  have all (v : V) : v ∈ s.map u := by
    obtain ⟨i,rfl⟩ := bij.2 v
    exact List.mem_map.mpr ⟨i,cover i,rfl⟩
  refine path_of_order _ (List.ne_nil_of_mem (all (Classical.arbitrary V))) ?_
    (ns.map bij.1) all
  rw [List.isChain_map]
  apply hs.chain _ ns
  intro a i j hi hj ne
  rcases a with x|⟨e,k⟩
  · have place (p : Step n) (hp : Touch f g p (.inl x)) : u p ∉ L ∧ b (u p) = x := by
      rcases p with ⟨e,k⟩
      rcases end_touch n (b ∘ l) (b ∘ r) x _ hp with ⟨h,h'⟩|⟨h,h'⟩
      · change k = 0 at h
        rw [h,hl]
        exact ⟨front _,h'⟩
      · change k = Fin.last _ at h
        rw [h,hr]
        exact ⟨back _,h'⟩
    obtain ⟨il,ix⟩ := place i hi
    obtain ⟨jl,jx⟩ := place j hj
    exact rooms _ il _ jl (ix.trans jx.symm) (bij.1.ne ne)
  · rcases inner_touch n (b ∘ l) (b ∘ r) e k _ hi with rfl|rfl <;>
      rcases inner_touch n (b ∘ l) (b ∘ r) e k _ hj with rfl|rfl
    · contradiction
    · exact adj e k
    · exact (adj e k).symm
    · contradiction

theorem path_of_lists (rooms : Rooms Γ L b) (front : ∀ e, l e ∉ L) (back : ∀ e, r e ∉ L)
    (link : Linked (b ∘ l) (b ∘ r)) (even : Balanced (b ∘ l) (b ∘ r))
    (s : E → List V) (first : ∀ e, (s e).head? = some (l e))
    (last : ∀ e, (s e).getLast? = some (r e))
    (chain : ∀ e, (s e).IsChain Γ.Adj)
    (nd : ∀ e, (s e).Nodup)
    (sep : ∀ e d, ∀ x ∈ s e, x ∈ s d → e = d)
    (cover : ∀ x, ∃ e, x ∈ s e) :
    ∃ (v w : V) (p : Γ.Walk v w), p.IsHamiltonian := by
  have pos (e : E) : 0 < (s e).length := by
    have := first e
    cases h : s e <;> simp [h] at this ⊢
  let n := fun e => (s e).length - 1
  have len (e : E) : n e + 1 = (s e).length := Nat.sub_add_cancel (pos e)
  let k := fun e => finCongr (len e)
  let u := fun p : Step n => (s p.1).get (k p.1 p.2)
  have mem (p : Step n) : u p ∈ s p.1 := List.get_mem _ _
  apply path_of_steps b l r rooms front back link even n u
  · constructor
    · rintro ⟨e,i⟩ ⟨d,j⟩ h
      have he : e = d := sep e d _ (mem ⟨e,i⟩) (h.symm ▸ mem ⟨d,j⟩)
      subst d
      have hj : i = j := (k e).injective ((nd e).get_inj_iff.mp h)
      rw [hj]
    · intro v
      obtain ⟨e,he⟩ := cover v
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
      obtain ⟨j,rfl⟩ := (k e).surjective i
      exact ⟨⟨e,j⟩,hi⟩
  · intro e
    have := first e
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (pos e)] at this
    exact Option.some.inj this
  · intro e
    have := last e
    have he := pos e
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  · intro e i
    exact (chain e).getElem i.val (by have := len e; omega)


end
end Gillibert.General.Route
end

section
/-! # Retaining mandatory edges and adding unused packed vertices as loops -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

variable {V A E : Type} [Fintype E]

theorem active (c : E → Bool) (l r : E → A)
    (link : ∀ i, LinkedBy c l r i) :
    ∃ (D : E → Prop) (_ : DecidablePred D), (∀ e, c e = false → D e) ∧
      Linked (l ∘ (Subtype.val : Subtype D → E)) (r ∘ Subtype.val) ∧
      Balanced (l ∘ (Subtype.val : Subtype D → E)) (r ∘ Subtype.val) := by
  obtain ⟨a,ha⟩ := parity_correction c l r (link true)
  let D := fun e => ¬(c e = true ∧ a e = 0)
  have keep (e : E) (he : c e = false) : D e := by simp [D,he]
  refine ⟨D,inferInstance,keep,?_,?_⟩
  · intro f hf
    apply link false f
    intro e he
    exact hf ⟨e,keep e he⟩
  · intro f
    let w := fun e => if D e then f (l e) + f (r e) else 0
    have outs : ∀ e ∉ Set.range (@Subtype.val E D), w e = 0 := by
      intro e he
      have h : ¬ D e := fun k => he ⟨⟨e,k⟩,rfl⟩
      simp only [w,if_neg h]
    refine Eq.trans (Fintype.sum_of_injective (@Subtype.val E D) Subtype.val_injective _ w outs
      (fun e => (if_pos e.property).symm)) ?_
    rw [← ha f]
    apply sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [w,D,he,hz]
      · simp [w,D,he,bit_nonzero _ hz]
    · simp [w,D,he]

variable [Fintype V] [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} {L : Finset V} (b : V → A) (l r : E → V)

theorem path_of_partial (rooms : Rooms Γ L b) (front : ∀ e, l e ∉ L) (back : ∀ e, r e ∉ L)
    (link : Linked (b ∘ l) (b ∘ r)) (even : Balanced (b ∘ l) (b ∘ r))
    (s : E → List V) (first : ∀ e, (s e).head? = some (l e))
    (last : ∀ e, (s e).getLast? = some (r e))
    (chain : ∀ e, (s e).IsChain Γ.Adj)
    (nd : ∀ e, (s e).Nodup)
    (sep : ∀ e d, ∀ x ∈ s e, x ∈ s d → e = d)
    (cover : ∀ x ∈ L, ∃ e, x ∈ s e) :
    ∃ (v w : V) (p : Γ.Walk v w), p.IsHamiltonian := by
  let U := {x : V // ∀ e, x ∉ s e}
  let l' : E ⊕ U → V := Sum.elim l Subtype.val
  let r' : E ⊕ U → V := Sum.elim r Subtype.val
  let t : E ⊕ U → List V := Sum.elim s (fun u => [u.val])
  have out (u : U) : u.val ∉ L := by
    intro h
    obtain ⟨e,he⟩ := cover _ h
    exact u.property e he
  refine path_of_lists b l' r' rooms ?_ ?_ ?_ ?_ t ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (e|u)
    · exact front e
    · exact out u
  · rintro (e|u)
    · exact back e
    · exact out u
  · exact fun f hf => link f (fun e => hf (.inl e))
  · intro f
    rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply,l',r',Sum.elim_inl,Sum.elim_inr,bit_add,sum_const_zero,add_zero]
    exact even f
  · rintro (e|u)
    · exact first e
    · rfl
  · rintro (e|u)
    · exact last e
    · rfl
  · rintro (e|u)
    · exact chain e
    · simp [t]
  · rintro (e|u)
    · exact nd e
    · simp [t]
  · rintro (e|u) (d|w) x hx hy <;> simp only [t,Sum.elim_inl,Sum.elim_inr,List.mem_singleton] at hx hy
    · exact congrArg Sum.inl (sep _ _ x hx hy)
    · exact (w.property e (hy ▸ hx)).elim
    · exact (u.property d (hx ▸ hy)).elim
    · exact congrArg Sum.inr (Subtype.ext (hx.symm.trans hy))
  · intro x
    by_cases h : ∀ e, x ∉ s e
    · exact ⟨.inr ⟨x,h⟩,by simp [t]⟩
    push Not at h
    obtain ⟨e,he⟩ := h
    exact ⟨.inl e,he⟩


end
end Gillibert.General.Route
end

section
/-! # Use a reserved edge precisely when its residual vertex is still absent -/
namespace Gillibert.General.Route
open Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

variable {V A E : Type} [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (v : E → Event Γ L) (owner : ↥L → E)

def Needed (e : E) (z : ↥L) := owner z = e ∧ ∀ d, z.val ∉ (v d).support

def line (e : E) : List V :=
  if h : ∃ z, Needed v owner e z then [(v e).l,h.choose.val,(v e).r]
  else (v e).l :: ((v e).middle ++ [(v e).r])

theorem first_line (e : E) : (line v owner e).head? = some (v e).l := by
  unfold line
  split <;> rfl

theorem last_line (e : E) : (line v owner e).getLast? = some (v e).r := by
  unfold line
  split
  · rfl
  · change (((v e).l :: (v e).middle) ++ [(v e).r]).getLast? = _
    rw [List.getLast?_append]; rfl

theorem chains (ho : ∀ z, (v (owner z)).ask = some z) (e : E) :
    (line v owner e).IsChain Γ.Adj := by
  unfold line
  split
  · rename_i h
    have eq := h.choose_spec.1
    have he := (v e).reserve _ (eq ▸ ho h.choose)
    simp [he.2.2.1,he.2.2.2]
  · exact (v e).along

theorem clean_line (e : E) : (line v owner e).Nodup := by
  have ne := (v e).distinct
  unfold line
  split
  · rename_i h
    have hl : (v e).l ≠ h.choose.val := fun he => (v e).outL (he.symm ▸ h.choose.property)
    have hr : h.choose.val ≠ (v e).r := fun he => (v e).outR (he ▸ h.choose.property)
    simp [hl,hr,ne]
  · have hl : (v e).l ∉ (v e).middle := fun h => (v e).outL ((v e).inside _ h)
    have hr : (v e).r ∉ (v e).middle := fun h => (v e).outR ((v e).inside _ h)
    simp [List.nodup_append,hl,ne,(v e).clean]
    exact fun a ha he => hr (he ▸ ha)

theorem line_mem (ho : ∀ z, (v (owner z)).ask = some z) (e : E) (x : V) :
    x ∈ line v owner e ↔ x ∈ (v e).support ∨ ∃ z, Needed v owner e z ∧ x = z.val := by
  rw [mem_support]
  unfold line
  split
  · rename_i h
    have eq := h.choose_spec.1
    have he := ho h.choose
    rw [eq] at he
    have ex : (∃ z, Needed v owner e z ∧ x = z.val) ↔ x = h.choose.val := by
      refine ⟨?_,fun hx => ⟨_,h.choose_spec,hx⟩⟩
      rintro ⟨z,hz,rfl⟩
      have ez : (v e).ask = some z := hz.1 ▸ ho z
      exact congrArg Subtype.val (Option.some.inj (ez.symm.trans he))
    rw [ex,((v e).reserve _ he).2.1]
    simp [or_assoc,or_comm]
  · rename_i h
    push Not at h
    simp [h,or_comm]

theorem separate (ho : ∀ z, (v (owner z)).ask = some z)
    (free : ∀ e d, e ≠ d → Safe (v e) (v d)) :
    ∀ e d, ∀ x ∈ line v owner e, x ∈ line v owner d → e = d := by
  intro e d x hx hy
  rw [line_mem v owner ho] at hx hy
  rcases hx with hx|⟨z,hz,rfl⟩ <;> rcases hy with hy|⟨w,hw,eq⟩
  · exact by_contra (fun hn => disjoint_left.mp (free e d hn) hx hy)
  · exact (hw.2 e (eq ▸ hx)).elim
  · exact (hz.2 d hy).elim
  · exact hz.1.symm.trans ((congrArg owner (Subtype.ext eq)).trans hw.1)

theorem covered (ho : ∀ z, (v (owner z)).ask = some z) (x : V) (hx : x ∈ L) :
    ∃ e, x ∈ line v owner e := by
  by_cases h : ∃ d, x ∈ (v d).support
  · obtain ⟨d,hd⟩ := h
    exact ⟨d,(line_mem v owner ho d x).mpr (.inl hd)⟩
  push Not at h
  let z : ↥L := ⟨x,hx⟩
  exact ⟨owner z,(line_mem v owner ho _ _).mpr (.inr ⟨z,⟨rfl,h⟩,rfl⟩)⟩


end
end Gillibert.General.Route
end

section
/-! # A Hamilton path from a large clique and a local clique condition

Pack 65-cliques greedily. Simultaneously choose two connected families on
the packed cliques, and reserve one edge for each vertex left outside.
Connections may already include one or two outside vertices. Retain one
connected family and every reservation, and use the other family to fix
parities. Each outside vertex still unused subdivides its reserved edge.
-/
namespace Gillibert.General
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique
open Finset
open scoped Classical
noncomputable section

namespace Route
variable {V A : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype A] [Nonempty A] {Γ : SimpleGraph V} {L : Finset V}

theorem construct (b : V → A) (rooms : Rooms Γ L b)
    (many : Conflict.Plenty (constraints (Γ := Γ) (L := L) b) Safe 2) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨F,free,low⟩ := Conflict.select _ _ (fun _ _ h => h.symm) many
  obtain ⟨D,dec,keep,link,even⟩ := active _ _ _ (linked b low)
  let v : Subtype D → Event Γ L := fun e => e.val.val
  have reserved (z : ↥L) : ∃ e, (v e).ask = some z := by
    obtain ⟨a,ha,eq⟩ := demands b low z
    exact ⟨⟨⟨a,ha⟩,keep ⟨a,ha⟩ (a.reserve z eq).1⟩,eq⟩
  choose owner ho using reserved
  have safe (e d : Subtype D) (ne : e ≠ d) : Safe (v e) (v d) :=
    free _ e.val.property _ d.val.property (fun h => ne (Subtype.ext (Subtype.ext h)))
  exact path_of_partial b (fun e => (v e).l) (fun e => (v e).r) rooms
    (fun e => (v e).outL) (fun e => (v e).outR) link even
    (line v owner) (first_line v owner) (last_line v owner)
    (chains v owner ho) (clean_line v owner)
    (separate v owner ho safe) (covered v owner ho)

end Route

theorem path_of_routes {V : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    (conn : Γ.Connected) (vt : IsVertexTransitive Γ) (thick : Route.Thick Γ)
    (C : Finset V) (cl : Pack.Complete Γ C) (big : 680 ≤ C.card) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have : Nonempty V := ⟨v⟩
  have high := Cut.wide_degree Γ cl hv
  obtain ⟨A,ft,ne,de,L,b,sp,rooms,large⟩ := Route.pack Γ C cl big
  exact Route.construct b rooms (Route.enough b conn vt thick v (by omega) C cl big sp large)

theorem route_tags {G : Type} [Group G] [Finite G] {S : Set G}
    (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (h : 680 ≤ Nat.card S) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ : Fintype (Vertex G S) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  let C := fun x : G => univ.image (fun s : S => point s x)
  have size (x : G) : 680 ≤ (C x).card := by
    have inj : Function.Injective (fun s : S => point s x) :=
      fun _ _ he => congrArg Sigma.fst he
    simpa only [C,card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card] using h
  have cl (x : G) : Pack.Complete (gGraph G S) (C x) := by
    intro v hv w hw ne
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    exact adj_pt _ _ _ (fun he => ne (he ▸ rfl))
  refine path_of_routes conn vt ?_ _ (cl 1) (size 1)
  rintro ⟨s,a⟩ ⟨t,b⟩ ⟨_,x,hx,hy⟩
  change Quotient.mk _ x = a at hx
  change Quotient.mk _ x = b at hy
  subst a b
  exact ⟨C x,mem_image.mpr ⟨s,mem_univ _,rfl⟩,mem_image.mpr ⟨t,mem_univ _,rfl⟩,
    cl x,le_trans (by decide) (size x)⟩


end
end Gillibert.General
end

section
/-! A parity count in the binary subspace lattice. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

abbrev Space (A : Type) := Submodule Bit (A → Bit)
variable {A : Type}

def lit (U : Space A) (a : A) := ∃ x ∈ U, x a ≠ 0
def lamp (U : Space A) (a : A) : Bit := if lit U a then 1 else 0
def detects (U : Space A) (s : Finset A) :=
  ∀ x ∈ U, (∀ a ∈ s, x a = 0) → x = 0

theorem lit_mono {U V : Space A} (le : U ≤ V) {a : A} (h : lit U a) : lit V a := by
  obtain ⟨x,hx,nz⟩ := h
  exact ⟨x,le hx,nz⟩

@[simp] theorem lamp_bot : lamp (⊥ : Space A) = 0 := by
  funext a
  simp [lamp,lit]

variable [Fintype A]
abbrev dim (U : Space A) := finrank Bit U
def down (U : Space A) : Finset (Space A) :=
  univ.filter (fun V => V ≤ U ∧ dim V + 1 = dim U)
def planes (U W : Space A) := (down U).filter (W ≤ ·)

@[simp] theorem mem_down {U V : Space A} :
    V ∈ down U ↔ V ≤ U ∧ dim V + 1 = dim U := by simp [down]

@[simp] theorem mem_planes {U W V : Space A} :
    V ∈ planes U W ↔ (V ≤ U ∧ dim V + 1 = dim U) ∧ W ≤ V := by
  simp [planes]

theorem smaller {U V : Space A} (hv : V ∈ down U) : V < U := by
  obtain ⟨le,dim⟩ := mem_down.mp hv
  refine lt_of_le_of_ne le ?_
  rintro rfl
  omega

theorem down_gen {U V : Space A} (hv : V ∈ down U) {x : A → Bit} (hx : x ∈ U) (hn : x ∉ V) :
    V ⊔ Submodule.span Bit {x} = U := by
  have le : V ⊔ Submodule.span Bit {x} ≤ U :=
    sup_le (mem_down.mp hv).1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
  have s : V < V ⊔ Submodule.span Bit {x} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro eq
    exact hn ((eq ▸ (show x ∈ V ⊔ Submodule.span Bit {x} from
      le_sup_right (α := Space A) (a := V) (b := Submodule.span Bit {x})
        (Submodule.mem_span_singleton_self x))) : x ∈ V)
  by_contra he
  have h1 := Submodule.finrank_lt_finrank_of_lt s
  have h2 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le he)
  have := (mem_down.mp hv).2
  unfold dim at this
  omega

theorem dim_join {W : Space A} {x : A → Bit} (hn : x ∉ W) :
    dim (W ⊔ Submodule.span Bit {x}) = dim W + 1 := by
  have ne : x ≠ 0 := fun h => hn (h ▸ W.zero_mem)
  have d : Disjoint W (Submodule.span Bit {x}) :=
    Submodule.disjoint_span_singleton.mpr (fun h => (hn h).elim)
  have s := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span Bit {x})
  rw [d.eq_bot,finrank_bot,add_zero,finrank_span_singleton ne] at s
  exact s

def elts (U : Space A) : Finset (A → Bit) := univ.filter (· ∈ U)
@[simp] theorem mem_elts {U : Space A} {x : A → Bit} : x ∈ elts U ↔ x ∈ U := by
  simp [elts]

theorem card_elts (U : Space A) : (elts U).card = 2 ^ dim U := by
  have c := Module.card_eq_pow_finrank (K := Bit) (V := ↥U)
  rw [show Fintype.card Bit = 2 from ZMod.card 2] at c
  rw [← show Fintype.card ↥U = 2 ^ dim U from c,← card_univ]
  exact card_bij (fun x hx => (⟨x,mem_elts.mp hx⟩ : ↥U))
    (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun x _ => ⟨_,mem_elts.mpr x.property,rfl⟩)

theorem card_elts_diff {W U : Space A} (h : W ≤ U) :
    (elts U \ elts W).card = 2 ^ dim U - 2 ^ dim W := by
  rw [card_sdiff_of_subset,card_elts,card_elts]
  exact fun _ hx => mem_elts.mpr (h (mem_elts.mp hx))

theorem planes_count (U W : Space A) (h : W < U) :
    (planes U W).card = 2 ^ (dim U - dim W) - 1 := by
  have lt : dim W < dim U := Submodule.finrank_lt_finrank_of_lt h
  by_cases base : dim W + 1 = dim U
  · have eq : planes U W = {W} := by
      ext V
      simp only [mem_planes,mem_singleton]
      constructor
      · rintro ⟨⟨_,he⟩,le⟩
        by_contra hv
        have hlt : dim W < dim V := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le (Ne.symm hv))
        omega
      · rintro rfl
        exact ⟨⟨h.le,base⟩,le_rfl⟩
    rw [eq,card_singleton,show dim U - dim W = 1 by omega]
    decide
  have count : (planes U W).card * (2 ^ (dim U - 1) - 2 ^ dim W) =
      (2 ^ dim U - 2 ^ dim W) * (2 ^ (dim U - 1 - dim W) - 1) := by
    calc
      _ = ∑ V ∈ planes U W, ∑ _x ∈ elts V \ elts W, (1:ℕ) := by
        rw [← smul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro V hV
        obtain ⟨⟨_,eq⟩,le⟩ := mem_planes.mp hV
        rw [sum_const,nsmul_eq_mul,Nat.mul_one,card_elts_diff le,show dim U - 1 = dim V by omega]
        rfl
      _ = ∑ x ∈ elts U \ elts W, ∑ V ∈ planes U (W ⊔ Submodule.span Bit {x}), (1:ℕ) := by
        refine sum_comm' ?_
        intro V x
        simp only [mem_planes,mem_sdiff,mem_elts,sup_le_iff,Submodule.span_le,Set.singleton_subset_iff]
        constructor
        · rintro ⟨⟨⟨le,eq⟩,wv⟩,inV,no⟩
          exact ⟨⟨⟨le,eq⟩,wv,inV⟩,le inV,no⟩
        · rintro ⟨⟨⟨le,eq⟩,wv,inV⟩,_,no⟩
          exact ⟨⟨⟨le,eq⟩,wv⟩,inV,no⟩
      _ = _ := by
        rw [← card_elts_diff h.le,← smul_eq_mul,← sum_const]
        apply sum_congr rfl
        intro x hx
        obtain ⟨hu,hw⟩ := mem_sdiff.mp hx
        have ne : x ∉ W := fun he => hw (mem_elts.mpr he)
        have eq := dim_join ne
        have sub : W ⊔ Submodule.span Bit {x} < U := by
          refine lt_of_le_of_ne (sup_le h.le ?_) ?_
          · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_elts.mp hu))
          · intro he
            rw [he] at eq
            omega
        rw [sum_const,nsmul_eq_mul,Nat.mul_one,planes_count _ _ sub,eq]
        rw [show dim U - (dim W + 1) = dim U - 1 - dim W by omega]
        rfl
  have pos : 0 < 2 ^ (dim U - 1) - 2 ^ dim W :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [count]
  have hpow (d : ℕ) (hd : dim W ≤ d) :
      2 ^ d - 2 ^ dim W = (2 ^ (d - dim W) - 1)*2 ^ dim W := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.pow_sub_mul_pow _ hd]
  rw [hpow (dim U) (by omega),hpow (dim U - 1) (by omega)]
  ac_rfl
termination_by dim U - dim W
decreasing_by omega

theorem planes_odd (U W : Space A) (h : W < U) : ((planes U W).card : Bit) = 1 := by
  have lt : dim W < dim U := Submodule.finrank_lt_finrank_of_lt h
  have c : (planes U W).card + 1 = 2 ^ (dim U - dim W) := by
    rw [planes_count U W h,Nat.sub_add_cancel]
    exact Nat.one_le_pow _ _ (by decide)
  have d := congrArg (Nat.cast : ℕ → Bit) c
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    show (↑(2:ℕ) : Bit) = 0 by decide,zero_pow (by omega : dim U - dim W ≠ 0)] at d
  exact add_right_cancel (d.trans (CharTwo.add_self_eq_zero _).symm)

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

def dark (U : Space A) (a : A) :=
  U ⊓ LinearMap.ker (LinearMap.proj a : (A → Bit) →ₗ[Bit] Bit)

@[simp] theorem mem_dark {U : Space A} {a : A} {x : A → Bit} :
    x ∈ dark U a ↔ x ∈ U ∧ x a = 0 := by
  simp [dark]

theorem dark_iff {U V : Space A} (le : V ≤ U) {a : A} :
    V ≤ dark U a ↔ ¬ lit V a := by
  constructor
  · rintro h ⟨x,hx,nz⟩
    exact nz (mem_dark.mp (h hx)).2
  · intro hn x hx
    exact mem_dark.mpr ⟨le hx,by_contra (fun he => hn ⟨x,hx,he⟩)⟩

theorem mem_down_dark {U : Space A} {a : A} (ha : lit U a) : dark U a ∈ down U := by
  obtain ⟨x,hx,ne⟩ := ha
  have eq : dark U a ⊔ Submodule.span Bit {x} = U := by
    refine le_antisymm (sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))) ?_
    intro y hy
    let b := y a / x a
    refine Submodule.mem_sup.mpr ⟨y-b•x,mem_dark.mpr ⟨U.sub_mem hy (U.smul_mem b hx),?_⟩,
      b•x,Submodule.mem_span_singleton.mpr ⟨b,rfl⟩,sub_add_cancel _ _⟩
    simp [b,div_mul_cancel₀ _ ne]
  have no : x ∉ dark U a := fun h => ne (mem_dark.mp h).2
  exact mem_down.mpr ⟨inf_le_left,(dim_join no).symm.trans (congrArg dim eq)⟩

theorem down_dark_unique {U V : Space A} (hv : V ∈ down U) {a : A}
    (hu : lit U a) (hn : ¬ lit V a) : V = dark U a := by
  have le := (dark_iff (mem_down.mp hv).1).mpr hn
  by_contra he
  have lt : dim V < dim (dark U a) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le he)
  have := (mem_down.mp hv).2
  have := (mem_down.mp (mem_down_dark hu)).2
  omega

theorem planes_lamp_sum {U W : Space A} (hw : W < U) :
    ∑ V ∈ planes U W, lamp V = lamp W := by
  funext a
  rw [Finset.sum_apply]
  by_cases lw : lit W a
  · have eq : ∀ V ∈ planes U W, lamp V a = 1 :=
      fun V hv => if_pos (lit_mono (mem_planes.mp hv).2 lw)
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,planes_odd U W hw,mul_one]
    exact (if_pos lw).symm
  rw [lamp,if_neg lw]
  by_cases lu : lit U a
  · have key : dark U a ∈ planes U W :=
      mem_filter.mpr ⟨mem_down_dark lu,(dark_iff hw.le).mpr lw⟩
    have eq : ∀ V ∈ (planes U W).erase (dark U a), lamp V a = 1 := by
      intro V hv
      obtain ⟨ne,mem⟩ := mem_erase.mp hv
      apply if_pos
      exact by_contra (fun hn => ne (down_dark_unique (mem_filter.mp mem).1 lu hn))
    have no : ¬ lit (dark U a) a := by
      rintro ⟨x,hx,nz⟩
      exact nz (mem_dark.mp hx).2
    rw [← sum_erase_add _ _ key,sum_congr rfl eq,lamp,if_neg no,add_zero,sum_const,nsmul_eq_mul,mul_one]
    have c := congrArg (Nat.cast : ℕ → Bit) (card_erase_add_one key)
    rw [Nat.cast_add,Nat.cast_one,planes_odd _ _ hw] at c
    exact add_right_cancel (c.trans (zero_add _).symm)
  exact sum_eq_zero fun V hv => if_neg (fun h => lu (lit_mono (mem_planes.mp hv).1.1 h))

theorem down_odd {U : Space A} (hu : U ≠ ⊥) : ((down U).card : Bit) = 1 := by
  simpa [planes] using planes_odd U ⊥ (bot_lt_iff_ne_bot.mpr hu)

theorem hidden_del {U V : Space A} (hv : V ∈ down U) {z : Ch A}
    (hz : At (fun s => ¬ detects U s) z) :
    At (fun s => ¬ detects V s) (del (lamp U - lamp V) z) := by
  refine hz.del_of _ ?_
  intro s hs i hi he hdet
  have ne : lamp U i ≠ lamp V i := sub_ne_zero.mp he
  have hn : ¬ lit V i := by
    intro lv
    exact ne (by simp [lamp,lv,lit_mono (mem_down.mp hv).1 lv])
  have lu : lit U i := by
    by_contra h
    exact ne (by simp [lamp,h,hn])
  apply hs
  intro x hx hzero
  apply hdet
  · rw [down_dark_unique hv lu hn]
    exact mem_dark.mpr ⟨hx,hzero i hi⟩
  exact fun a ha => hzero a (mem_of_mem_erase ha)

end
end Gillibert.Mosaic
end

section
/-! Chains carried by flags of subspaces. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type}

abbrev Marks (A : Type) := List (Space A) → Ch A

def pre (f : Marks A) (u : Space A) : Marks A := fun L => f (u::L)

def alt (f : Marks A) : Marks A
  | [] => 0
  | u::L => f L + alt (pre f u) L

theorem alt_alt (f : Marks A) (L : List (Space A)) : alt (alt f) L = 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons u L ih =>
    rw [alt, show pre (alt f) u = fun T => f T + alt (pre f u) T from rfl]
    have add (f g : Marks A) (T : List (Space A)) :
        alt (fun M => f M + g M) T = alt f T + alt g T := by
      induction T generalizing f g with
      | nil => simp [alt]
      | cons v T ht =>
        simp only [alt]
        rw [show pre (fun M => f M + g M) v =
          (fun M => pre f v M + pre g v M) from rfl,ht]
        ac_rfl
    rw [add,ih,add_zero]
    apply LinearMap.ext
    intro g
    exact CharTwo.add_self_eq_zero _

theorem del_alt (p : A → Bit) (f : Marks A) (L : List (Space A)) :
    del p (alt f L) = alt (fun T => del p (f T)) L := by
  induction L generalizing f with
  | nil => exact map_zero _
  | cons u L ih =>
    rw [alt,map_add,ih,alt]
    rfl

theorem alt_congr {f g : Marks A} {L : List (Space A)}
    (eq : ∀ T : List (Space A), T.Sublist L → T.length + 1 = L.length → f T = g T) :
    alt f L = alt g L := by
  induction L generalizing f g with
  | nil => rfl
  | cons u L ih =>
    simp only [alt]
    rw [eq L ((List.Sublist.refl L).cons u) rfl]
    congr 1
    apply ih
    intro T ht hl
    exact eq (u::T) (ht.cons_cons u) (congrArg Nat.succ hl)

theorem At.alt_of {P : Family A} {f : Marks A} {L : List (Space A)}
    (h : ∀ T : List (Space A), T.Sublist L → T.length + 1 = L.length → At P (f T)) :
    At P (alt f L) := by
  induction L generalizing f with
  | nil => exact At.zero _
  | cons u L ih =>
    rw [alt]
    refine (h L ((List.Sublist.refl L).cons u) rfl).add (ih ?_)
    exact fun T ht hl => h (u::T) (ht.cons_cons u) (congrArg Nat.succ hl)

def Flag (U : Space A) (L : List (Space A)) :=
  L.Pairwise (· > ·) ∧ ∀ V ∈ L, V ≠ ⊥ ∧ V ≤ U

theorem Flag.sub {U : Space A} {L T : List (Space A)} (h : Flag U L) (s : T.Sublist L) :
    Flag U T := ⟨h.1.sublist s,fun V hv => h.2 V (s.subset hv)⟩

theorem Flag.mono {U W : Space A} {L : List (Space A)} (h : Flag U L) (le : U ≤ W) :
    Flag W L :=
  ⟨h.1,fun V hv => ⟨(h.2 V hv).1, (h.2 V hv).2.trans le⟩⟩

theorem Flag.top {W U : Space A} {L : List (Space A)} (h : Flag W (U::L)) :
    Flag U (U::L) := by
  refine ⟨h.1,fun V hv => ⟨(h.2 V hv).1,?_⟩⟩
  rcases List.mem_cons.mp hv with rfl|hv
  · exact le_rfl
  exact ((List.pairwise_cons.mp h.1).1 _ hv).le

theorem Flag.cons {V U : Space A} {L : List (Space A)} (h : Flag V L) (lt : V < U) :
    Flag U (U::L) := by
  refine ⟨List.pairwise_cons.mpr ⟨?_,h.1⟩,?_⟩
  · exact fun W hw => (h.2 W hw).2.trans_lt lt
  · intro W hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ⟨ne_of_gt (bot_le.trans_lt lt),le_rfl⟩
    exact ⟨(h.2 W hw).1,(h.2 W hw).2.trans lt.le⟩

variable [Fintype A]

omit [Fintype A] in
theorem dim_bot : dim (⊥ : Space A) = 0 := finrank_bot _ _

theorem dim_pos {U : Space A} (h : U ≠ ⊥) : 0 < dim U := by
  rw [←dim_bot (A := A)]
  exact Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h)

theorem Flag.length {U : Space A} {L : List (Space A)} (h : Flag U L) :
    L.length ≤ dim U := by
  induction L generalizing U with
  | nil => exact Nat.zero_le _
  | cons V L ih =>
    have hv := h.2 V List.mem_cons_self
    have le : dim V ≤ dim U := Submodule.finrank_mono hv.2
    rw [List.length_cons]
    apply le_trans _ le
    cases L with
    | nil => exact dim_pos hv.1
    | cons W L =>
      have lt : dim W < dim V := Submodule.finrank_lt_finrank_of_lt
        ((List.pairwise_cons.mp h.1).1 W List.mem_cons_self)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt
        (ih (h.sub ((List.Sublist.refl _).cons V)).top) lt)

def localFaces (C : Family A) (U : Space A) : Family A :=
  fun s => C s ∧ ∀ a ∈ s, lit U a

omit [Fintype A] in
theorem localFaces_mono {C : Family A} {U W : Space A} (le : U ≤ W) {k : ℕ} (a : Finset A)
    (h : Grade (localFaces C U) k a) : Grade (localFaces C W) k a :=
  ⟨⟨h.1.1,fun x hx => lit_mono le (h.1.2 x hx)⟩,h.2⟩

end
end Gillibert.Mosaic
end

section
/-! Construction of a carried chain per flag, by filling. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type}

def Carried (C : Family A) (W : Space A) (f : Marks A) (L : List (Space A)) (z : Ch A) :=
  bd A z = alt f L ∧ ∀ U ≤ W, Flag U L → At (Grade (localFaces C U) L.length) z

variable [Fintype A] {C : Family A} {W : Space A}

theorem extend_carried
    (h : ∀ U ≤ W, Eta (localFaces C U) (dim U))
    (f : Marks A) (L : List (Space A)) (hl : Flag W L) (hp : L ≠ [])
    (ih : ∀ T : List (Space A), T.Sublist L → T.length + 1 = L.length → Carried C W f T (f T)) :
    ∃ z, Carried C W f L z := by
  cases L with
  | nil => exact (hp rfl).elim
  | cons V L =>
    have hv := (hl.2 _ List.mem_cons_self).2
    have hc : bd A (alt f (V::L)) = 0 := by
      rw [bd,del_alt]
      exact (alt_congr (g := alt f) (fun T hs ht => (ih T hs ht).1)).trans (alt_alt f (V::L))
    have ha : At (Grade (localFaces C V) L.length) (alt f (V::L)) := by
      apply At.alt_of
      intro T hs ht
      rw [← Nat.succ.inj ht]
      exact (ih T hs ht).2 _ hv (hl.top.sub hs)
    obtain ⟨z,hz,he⟩ := h V hv L.length hl.top.length _ ha hc
    exact ⟨z,he,fun U _ hu => hz.mono (localFaces_mono (hu.2 _ List.mem_cons_self).2)⟩

theorem carried_upto (empty : C ∅)
    (h : ∀ U ≤ W, Eta (localFaces C U) (dim U)) (k : ℕ) :
    ∃ f : Marks A, f [] = emptyPoint A ∧
      ∀ L : List (Space A), Flag W L → L.length ≤ k → Carried C W f L (f L) := by
  induction k with
  | zero =>
    refine ⟨fun _ => emptyPoint A,rfl,?_⟩
    intro L _ hl
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst L
    exact ⟨bd_emptyPoint,fun _ _ _ f hf => hf ∅ ⟨⟨empty,by simp⟩,rfl⟩⟩
  | succ k ih =>
    obtain ⟨f,fe,hf⟩ := ih
    have next (L : List (Space A)) :
        ∃ z, Flag W L → L.length = k+1 → Carried C W f L z := by
      by_cases good : Flag W L ∧ L.length = k+1
      · obtain ⟨z,hz⟩ := extend_carried h f L good.1
          (by intro eq; have := good.2; simp [eq] at this)
          (fun T hs ht => hf _ (good.1.sub hs) (Nat.le_of_succ_le_succ (ht.trans good.2).le))
        exact ⟨z,fun _ _ => hz⟩
      exact ⟨0,fun h1 h2 => (good ⟨h1,h2⟩).elim⟩
    choose z hz using next
    let g : Marks A := fun L => if L.length ≤ k then f L else z L
    refine ⟨g,by simp [g,fe],?_⟩
    intro L hL le
    have here : Carried C W f L (g L) := by
      unfold g
      split
      · next h => exact hf _ hL h
      · exact hz _ hL (by omega)
    refine ⟨here.1.trans (alt_congr ?_),here.2⟩
    intro T hs ht
    exact (if_pos (show T.length ≤ k by omega)).symm

theorem carried (empty : C ∅) (h : ∀ U ≤ W, Eta (localFaces C U) (dim U)) :
    ∃ f : Marks A, f [] = emptyPoint A ∧
      ∀ L : List (Space A), Flag W L → Carried C W f L (f L) := by
  obtain ⟨f,hf,hc⟩ := carried_upto empty h (dim W)
  exact ⟨f,hf,fun L hL => hc _ hL hL.length⟩

end
end Gillibert.Mosaic
end

section
/-! Contract full flags with the support lamps. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type}

theorem del_sub (p q : A → Bit) (z : Ch A) :
    del (p-q) z = del p z - del q z := by
  apply LinearMap.ext
  intro f
  change z _ = z _ - z _
  rw [← map_sub]
  congr 1
  funext a
  simp [cobd_apply,sub_mul,sum_sub_distrib]

variable [Fintype A]

def wreath : ℕ → Space A → Marks A → Ch A
  | 0,_,f => f []
  | k+1,U,f => del (lamp U) (∑ V ∈ down U, wreath k V (pre f U))

def fan (k : ℕ) (U : Space A) (f : Marks A) : Ch A :=
  ∑ V ∈ down U, wreath k V f

theorem wreath_succ (k : ℕ) (U : Space A) (f : Marks A) :
    wreath (k+1) U f = del (lamp U) (fan k U (pre f U)) := rfl

theorem wreath_add (k : ℕ) (U : Space A) (f g : Marks A) :
    wreath k U (fun L => f L + g L) = wreath k U f + wreath k U g := by
  induction k generalizing U f g with
  | zero => rfl
  | succ k ih =>
    simp only [wreath_succ,fan,show pre (fun T => f T + g T) U =
      (fun T => pre f U T + pre g U T) from rfl,ih,sum_add_distrib,map_add]

theorem fan_add (k : ℕ) (U : Space A) (f g : Marks A) :
    fan k U (fun L => f L + g L) = fan k U f + fan k U g := by
  simp only [fan,wreath_add,sum_add_distrib]

theorem del_wreath (p : A → Bit) (k : ℕ) (U : Space A) (f : Marks A) :
    del p (wreath k U f) = wreath k U (fun L => del p (f L)) := by
  induction k generalizing U f with
  | zero => rfl
  | succ k ih =>
    rw [wreath_succ,del_comm,wreath_succ]
    simp only [fan,map_sum,ih]
    rfl

theorem del_fan (p : A → Bit) (k : ℕ) (U : Space A) (f : Marks A) :
    del p (fan k U f) = fan k U (fun L => del p (f L)) := by
  simp only [fan,map_sum,del_wreath]

theorem del_wreath_self {k : ℕ} {U : Space A} (hu : dim U = k) (f : Marks A) :
    del (lamp U) (wreath k U f) = 0 := by
  cases k with
  | zero =>
    have bot : U = ⊥ := by_contra (fun he => (dim_pos he).ne' hu)
    rw [bot,lamp_bot]
    apply LinearMap.ext
    intro g
    simp [del_apply,show cobd (0 : A → Bit) g = 0 by ext; simp [cobd_apply]]
  | succ k => rw [wreath_succ,del_self]

theorem wreath_congr {k : ℕ} {U : Space A} {f g : Marks A}
    (eq : ∀ L : List (Space A), Flag U L → L.length = k → f L = g L) :
    wreath k U f = wreath k U g := by
  induction k generalizing U f g with
  | zero => exact eq [] ⟨List.Pairwise.nil,by simp⟩ rfl
  | succ k ih =>
    rw [wreath_succ,wreath_succ]
    apply congrArg
    apply sum_congr rfl
    intro V hv
    exact ih fun L hl he => eq _ (hl.cons (smaller hv)) (congrArg Nat.succ he)

theorem fan_congr {k : ℕ} {U : Space A} {f g : Marks A}
    (eq : ∀ V ∈ down U, ∀ L : List (Space A), Flag V L → L.length = k → f L = g L) :
    fan k U f = fan k U g :=
  sum_congr rfl (fun V hv => wreath_congr (eq V hv))

theorem wreath_hidden {k : ℕ} {U : Space A} {f : Marks A} (hu : dim U = k)
    (h : ∀ L : List (Space A), Flag U L → L.length = k →
      At (fun s => ¬ detects U s) (f L)) :
    wreath k U f = 0 := by
  induction k generalizing U f with
  | zero =>
    have bot : U = ⊥ := by_contra (fun he => (dim_pos he).ne' hu)
    exact (h [] ⟨List.Pairwise.nil,by simp⟩ rfl).empty (by
      intro s
      simp [bot,detects])
  | succ k ih =>
    rw [wreath_succ,fan,map_sum]
    apply sum_eq_zero
    intro V hv
    have d := Nat.succ.inj ((mem_down.mp hv).2.trans hu)
    rw [← sub_zero (del (lamp U) _),← del_wreath_self d (pre f U),← del_sub,del_wreath,del_wreath_self d]
    exact ih d (fun L hl he => hidden_del hv (h _ (hl.cons (smaller hv)) (congrArg Nat.succ he)))

end
end Gillibert.Mosaic
end

section
/-! An elementary topological Hall theorem for binary spaces. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

theorem fan_alt {k : ℕ} {U : Space A} (hu : dim U = k+1) (f : Marks A) :
    fan k U (alt f) = 0 := by
  induction k generalizing U f with
  | zero =>
    exact sum_eq_zero (fun V _ => rfl)
  | succ k ih =>
    let s := univ.filter (fun W : Space A => W ≤ U ∧ dim W = k)
    calc
      _ = ∑ V ∈ down U, ∑ W ∈ down V, del (lamp V) (wreath k W f) := by
        apply sum_congr rfl
        intro V hv
        have d := Nat.succ.inj ((mem_down.mp hv).2.trans hu)
        rw [wreath_succ, show pre (alt f) V = (fun T => f T + alt (pre f V) T) from rfl,
          fan_add,ih d,add_zero,fan,map_sum]
      _ = ∑ W ∈ s, ∑ V ∈ planes U W, del (lamp V) (wreath k W f) := by
        refine sum_comm' ?_
        intro V W
        simp only [mem_down,mem_planes,s,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨⟨vu,dv⟩,wv,dw⟩
          exact ⟨⟨⟨vu,dv⟩,wv⟩,wv.trans vu,by omega⟩
        · rintro ⟨⟨⟨vu,dv⟩,wv⟩,_,dw⟩
          exact ⟨⟨vu,dv⟩,wv,by omega⟩
      _ = 0 := by
        apply sum_eq_zero
        intro W hw
        obtain ⟨wu,dw⟩ := (mem_filter.mp hw).2
        have lt : W < U := lt_of_le_of_ne wu (fun h => by rw [h] at dw; omega)
        rw [←del_sum,planes_lamp_sum lt,del_wreath_self dw]

theorem wreath_carried {C : Family A} {W : Space A} {f : Marks A}
    (empty : f [] = emptyPoint A)
    (h : ∀ L : List (Space A), Flag W L → Carried C W f L (f L))
    {k : ℕ} {U : Space A} (le : U ≤ W) (hu : dim U = k) :
    wreath k U f = emptyPoint A := by
  induction k generalizing U with
  | zero => exact empty
  | succ k ih =>
    have ne : U ≠ ⊥ := fun he => by rw [he,dim_bot] at hu; omega
    calc
      _ = fan k U (fun L => del (lamp U) (pre f U L)) := by rw [wreath_succ,del_fan]
      _ = fan k U (fun L => f L + alt (pre f U) L) := by
        apply fan_congr
        intro V hv L hl hlk
        have good := hl.cons (smaller hv)
        obtain ⟨b,car⟩ := h _ (good.mono le)
        have eq := del_congr (p := lamp U) (q := fun _ => 1)
          (car _ le good) (fun s hs i hi => if_pos (hs.1.2 i hi))
        exact eq.trans b
      _ = fan k U f := by rw [fan_add,fan_alt hu,add_zero]
      _ = ∑ _ ∈ down U, emptyPoint A := by
        exact sum_congr rfl (fun V hv =>
          ih ((mem_down.mp hv).1.trans le) (Nat.succ.inj ((mem_down.mp hv).2.trans hu)))
      _ = emptyPoint A := by
        apply LinearMap.ext
        intro g
        rw [LinearMap.sum_apply,sum_const,nsmul_eq_mul,down_odd ne,one_mul]

/-- If all support restrictions have sufficiently high reduced homological
connectivity, some face detects the given binary space. -/
theorem hall {C : Family A} (empty : C ∅) (W : Space A)
    (h : ∀ U ≤ W, Eta (localFaces C U) (dim U)) :
    ∃ s, C s ∧ s.card = dim W ∧ detects W s := by
  obtain ⟨f,fe,hf⟩ := carried empty h
  have one : wreath (dim W) W f = emptyPoint A := wreath_carried fe hf le_rfl rfl
  by_contra hn
  apply emptyPoint_ne_zero (A := A)
  rw [← one]
  apply wreath_hidden rfl
  intro L hl he
  refine ((hf _ hl).2 _ le_rfl hl).mono ?_
  exact fun s hs hdet => hn ⟨s,hs.1.1,hs.2.trans he,hdet⟩

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}

def encode (b : V → A) : Signals A →ₗ[Bit] (Event Γ L → Bit) where
  toFun f e := f (b e.l) e.color + f (b e.r) e.color
  map_add' f g := by ext; simp [add_add_add_comm]
  map_smul' c f := by ext; simp [mul_add]

def shade (b : V → A) (U : Mosaic.Space (Event Γ L)) (a : A)
    (f : {f : Signals A // encode b f ∈ U}) := f.val a

lemma colors {b : V → A} {U : Mosaic.Space (Event Γ L)} (sub : U ≤ (encode b).range)
    (σ : A → I) (surj : Function.Surjective σ)
    (same : ∀ a c, σ a = σ c → shade b U a = shade b U c) :
    U ≤ (encode (σ ∘ b)).range := by
  intro f hf
  obtain ⟨g,rfl⟩ := sub hf
  choose r eq using surj
  have pick (a : A) : g (r (σ a)) = g a := congrFun (same _ _ (eq (σ a))) ⟨g,hf⟩
  exact ⟨g ∘ r,by ext; simp [encode,pick]⟩

lemma budget [Fintype (Event Γ L)] [Nonempty I] [Fintype I] (c : V → I) {U : Mosaic.Space (Event Γ L)}
    (sub : U ≤ (encode c).range) :
    Mosaic.dim U + 2 ≤ 2 * Fintype.card I := by
  let Q : Signals I →ₗ[Bit] (Event Γ L → Bit) := encode c
  let K : (Bool → Bit) →ₗ[Bit] Q.ker :=
    { toFun := fun g => ⟨fun _ => g,by ext; simp [Q,encode,bit_add]⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective K :=
    fun _ _ he => congrFun (congrArg Subtype.val he) (Classical.arbitrary I)
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_bool] at bound
  have eq := Q.finrank_range_add_finrank_ker
  have amount : Module.finrank Bit (Signals I) = 2 * Fintype.card I := by
    unfold Signals
    rw [Module.finrank_pi_fintype]
    simp [Fintype.card_bool,mul_comm]
  rw [amount] at eq
  exact (Nat.add_le_add (Submodule.finrank_mono sub) bound).trans eq.le

lemma zero {b : V → A} {U : Mosaic.Space (Event Γ L)}
    (x y : V) (path : List V) (xo : x ∉ L) (yo : y ∉ L)
    (short : path.length ≤ 2) (inside : ∀ z ∈ path, z ∈ L) (clean : path.Nodup)
    (along : (x :: (path ++ [y])).IsChain Γ.Adj)
    (silent : ∀ e : Event Γ L, e.l = x → e.r = y → e.middle = path → ¬Mosaic.lit U e) :
    shade b U (b x) = shade b U (b y) := by
  by_cases ne : x = y
  · rw [ne]
  funext f i
  let e : Event Γ L := ⟨x,y,path,i,none,xo,yo,short,inside,ne,clean,along,by simp⟩
  change f.val (b x) i = f.val (b y) i
  by_contra no
  apply silent e rfl rfl rfl
  refine ⟨_,f.property,?_⟩
  change f.val (b x) i + f.val (b y) i ≠ 0
  intro h
  have a := congrArg (· + f.val (b y) i) h
  rw [add_assoc,bit_add,add_zero,zero_add] at a
  exact no a

end
end Gillibert.Confluence.Loft
end

section
/-! Ports that remain after two distinct neighbors per residual site are reserved. -/
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section

variable {V : Type} (L : Finset V) (N : V → Finset V)

def Many : Prop := ∀ D ⊆ L, 2 * D.card ≤ (D.biUnion N).card
def region (U D : Finset V) := U ∪ D.biUnion N
def room (U D : Finset V) := (region N U D).card - 2*D.card
def rank (U : Finset V) := L.powerset.inf' (powerset_nonempty _) (room N U)

variable {L N} {U T D B : Finset V}

lemma combine (N : V → Finset V) (U T D B : Finset V) :
    region N (U ∪ T) (D ∪ B) = region N U D ∪ region N T B := by
  ext i
  simp only [region,mem_union,mem_biUnion]
  grind

lemma overlap (N : V → Finset V) (U T D B : Finset V) :
    region N (U ∩ T) (D ∩ B) ⊆ region N U D ∩ region N T B := by
  intro i
  simp only [region,mem_union,mem_biUnion,mem_inter]
  grind

lemma paid (en : Many L N) (U : Finset V) (d : D ⊆ L) :
    room N U D + 2 * D.card = (region N U D).card :=
  Nat.sub_add_cancel ((en D d).trans (card_le_card (by exact subset_union_right)))

lemma below (en : Many L N) (U : Finset V) (d : D ⊆ L) :
    rank L N U + 2 * D.card ≤ (region N U D).card := by
  rw [← paid en U d]
  exact Nat.add_le_add_right (inf'_le _ (mem_powerset.mpr d)) _

lemma attained (en : Many L N) (U : Finset V) :
    ∃ D ⊆ L, rank L N U + 2 * D.card = (region N U D).card := by
  obtain ⟨D,d,t⟩ := Finset.exists_mem_eq_inf' (powerset_nonempty L) (room N U)
  rw [mem_powerset] at d
  exact ⟨D,d,by rw [rank,t,paid en U d]⟩

lemma region_mono (N : V → Finset V) (le : U ⊆ T) (inc : D ⊆ B) :
    region N U D ⊆ region N T B := by
  apply union_subset_union le
  intro i h
  obtain ⟨j,hj,t⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨j,inc hj,t⟩

lemma laws (en : Many L N) : Rank (rank L N) := by
  have cap (U : Finset V) : rank L N U ≤ U.card := by
    simpa [region] using below en U (empty_subset _)
  constructor
  · simpa using cap ∅
  · intro U T le
    obtain ⟨D,d,t⟩ := attained en T
    have := (below en U d).trans (card_le_card (region_mono _ le (Subset.refl D)))
    omega
  · intro U T
    obtain ⟨D,d,u⟩ := attained en U
    obtain ⟨B,b,t⟩ := attained en T
    have p := below en (U ∪ T) (union_subset d b)
    rw [combine] at p
    have q := (below en (U ∩ T) ((show D ∩ B ⊆ D from inter_subset_left).trans d)).trans
      (card_le_card (overlap N U T D B))
    have := card_union_add_card_inter (region N U D) (region N T B)
    have := card_union_add_card_inter D B
    omega
  · intro i
    simpa using cap {i}

lemma free (en : Many L N) :
    Free (rank L N) U ↔ ∀ D ⊆ L, 2 * D.card ≤ (D.biUnion N \ U).card := by
  constructor
  · intro f D d
    have a := below en U d
    rw [show rank L N U = U.card from f,region,← card_sdiff_add_card_eq_card
      (subset_union_left (s₁:=U) (s₂:=D.biUnion N))] at a
    rw [show (U ∪ D.biUnion N) \ U = D.biUnion N \ U by ext; simp; tauto] at a
    omega
  intro h
  obtain ⟨D,d,t⟩ := attained en U
  have := h D d
  have c := card_sdiff_add_card_eq_card (subset_union_left (s₁:=U) (s₂:=D.biUnion N))
  rw [show (U ∪ D.biUnion N) \ U = D.biUnion N \ U by ext; simp; tauto] at c
  have := (laws en).le U
  unfold region at t
  unfold Free
  omega

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section

variable {V : Type} (L : Finset V) (N : V → Finset V) (U : Finset V)

structure Close (e : ℕ) (D : Finset V) : Prop where
  inside : D ⊆ L
  cap : (region N U D).card ≤ rank L N U + 2*D.card + e

structure First (e : ℕ) (D : Finset V) : Prop extends Close L N U e D where
  best : ∀ B, Close L N U e B → D ⊆ B → B ⊆ D

variable {L N U} {D B K : Finset V} {e : ℕ}

lemma Close.enlarge (h : Close L N U e D) :
    ∃ B, First L N U e B ∧ D ⊆ B := by
  let F := L.powerset.filter fun B => Close L N U e B ∧ D ⊆ B
  obtain ⟨B,hb,best⟩ := F.exists_max_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr h.inside,h,Subset.rfl⟩⟩
  obtain ⟨_,small,db⟩ := mem_filter.mp hb
  refine ⟨B,⟨small,fun T q s => ?_⟩,db⟩
  exact (eq_of_subset_of_card_le s
    (best T (mem_filter.mpr ⟨mem_powerset.mpr q.inside,q,db.trans s⟩))).ge

lemma modular (N : V → Finset V) (U D B : Finset V) :
    (region N U (D ∪ B)).card + (region N U D ∩ region N U B).card =
      (region N U D).card + (region N U B).card := by
  have eq := combine N U U D B
  rw [union_idempotent] at eq
  rw [eq,card_union_add_card_inter]

lemma meet_region (N : V → Finset V) (U D B : Finset V) :
    region N U (D ∩ B) ⊆ region N U D ∩ region N U B := by
  simpa only [inter_self] using overlap N U U D B

lemma First.contains (en : Many L N) (a : First L N U e D)
    (b : Close L N U 0 B) : B ⊆ D := by
  have c := (below en U ((show D ∩ B ⊆ B from inter_subset_right).trans b.inside)).trans
    (card_le_card (meet_region N U D B))
  have g : Close L N U e (D ∪ B) := by
    refine ⟨union_subset a.inside b.inside,?_⟩
    have := a.cap
    have := b.cap
    have := modular N U D B
    have := card_union_add_card_inter D B
    omega
  exact subset_union_right.trans (a.best _ g subset_union_left)

lemma First.intersection (en : Many L N) (a : First L N U 1 D) (b : First L N U 1 B)
    (ne : D ≠ B) :
    Close L N U 0 (D ∩ B) ∧
    region N U D ∩ region N U B = region N U (D ∩ B) := by
  have h : ¬Close L N U 1 (D ∪ B) := by
    intro join
    exact ne (Subset.antisymm (subset_union_left.trans (b.best _ join subset_union_right))
      (subset_union_right.trans (a.best _ join subset_union_left)))
  have gap : rank L N U + 2*(D ∪ B).card + 1 < (region N U (D ∪ B)).card :=
    lt_of_not_ge fun le => h ⟨union_subset a.inside b.inside,le⟩
  have ul : D ∩ B ⊆ L := inter_subset_left.trans a.inside
  have x := below en U ul
  have y := meet_region N U D B
  have := card_le_card y
  have := a.cap
  have := b.cap
  have := modular N U D B
  have := card_union_add_card_inter D B
  exact ⟨⟨ul,by omega⟩,(eq_of_subset_of_card_le y (by omega)).symm⟩

lemma initial (en : Many L N) (U : Finset V) : ∃ K, First L N U 0 K := by
  obtain ⟨D,d,t⟩ := attained en U
  obtain ⟨K,k,_⟩ := Close.enlarge (show Close L N U 0 D from ⟨d,t.ge⟩)
  exact ⟨K,k⟩

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {L U D B K : Finset V} {N : V → Finset V}

lemma trim (en : Many L N) (k : First L N U 0 K) (d : First L N U 1 D) :
    ∃ B, B ⊆ region N U D ∧ B.card ≤ 2*(D \ K).card ∧
      (region N U D \ (region N U K ∪ B)).card ≤ 1 := by
  let T := region N U D \ region N U K
  have kd := d.contains en k.toClose
  have inc : region N U K ⊆ region N U D := region_mono _ Subset.rfl kd
  have bd : T.card ≤ 2*(D \ K).card + 1 := by
    have := below en U k.inside
    have := d.cap
    unfold T
    rw [card_sdiff_of_subset inc,card_sdiff_of_subset kd]
    omega
  by_cases sm : T.card ≤ 2*(D \ K).card
  · exact ⟨T,sdiff_subset,sm,by
      have a : region N U D ⊆ region N U K ∪ T := by intro x hx; simp [T,hx]
      simp [sdiff_eq_empty_iff_subset.mpr a]⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show T.card > 0 by omega)
  refine ⟨T.erase i,(erase_subset _ _).trans sdiff_subset,by rw [card_erase_of_mem hi]; omega,?_⟩
  have a : region N U D \ (region N U K ∪ T.erase i) ⊆ {i} := by
    intro x hx
    by_contra h
    have q := mem_sdiff.mp hx
    have nx : x ∉ region N U K := fun g => q.2 (mem_union_left _ g)
    exact q.2 (mem_union_right _ (mem_erase.mpr ⟨fun e => h (by simp [e]),mem_sdiff.mpr ⟨q.1,nx⟩⟩))
  exact (card_le_card a).trans (card_singleton _).le

lemma spread (en : Many L N) (k : First L N U 0 K)
    (F : Finset (Finset V)) (good : ∀ D ∈ F, First L N U 1 D) :
    ∃ S Y : Finset V, K ⊆ S ∧ S ⊆ L ∧ Y ⊆ region N U S ∧ region N U K ⊆ Y ∧
      Y.card ≤ rank L N U + 2*S.card ∧
      (∀ j ∈ S, (N j \ Y).card ≤ 1) ∧
      (∀ D ∈ F, (region N U D \ Y).card ≤ 1) ∧
      (∀ j ∈ S, j ∈ K ∨ ∃ D ∈ F, j ∈ D) := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨K,region N U K,Subset.rfl,k.inside,Subset.rfl,Subset.rfl,k.cap,?_,by simp,
      fun j hj => .inl hj⟩
    intro j hj
    have sub : N j ⊆ region N U K :=
      fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,hx⟩)
    simp [sdiff_eq_empty_iff_subset.mpr sub]
  | @insert D F nd ih =>
    have d := good _ (mem_insert_self _ _)
    have old := fun E h => good E (mem_insert_of_mem h)
    obtain ⟨S,Y,ks,sl,ys,ky,pay,low,prior,cover⟩ := ih old
    have inter : D ∩ S ⊆ K := by
      intro j hj
      obtain ⟨jd,js⟩ := mem_inter.mp hj
      rcases cover j js with m|⟨E,e,m⟩
      · exact m
      have q := (d.intersection en (old E e) (fun t => nd (t ▸ e))).1
      exact k.contains en q (mem_inter.mpr ⟨jd,m⟩)
    obtain ⟨B,hB,len,one⟩ := trim en k d
    have now : (region N U D \ (Y ∪ B)).card ≤ 1 :=
      (card_le_card (sdiff_subset_sdiff Subset.rfl (union_subset_union ky Subset.rfl))).trans one
    refine ⟨S ∪ D,Y ∪ B,ks.trans subset_union_left,union_subset sl d.inside,
      union_subset (ys.trans (region_mono _ Subset.rfl subset_union_left))
       (hB.trans (region_mono _ Subset.rfl subset_union_right)),
      ky.trans subset_union_left,?_,?_,?_,?_⟩
    · have h : D \ K ⊆ D \ S := by
        intro j hj
        have q := mem_sdiff.mp hj
        exact mem_sdiff.mpr ⟨q.1,fun v => q.2 (inter (mem_inter.mpr ⟨q.1,v⟩))⟩
      have := card_le_card h
      have u := card_sdiff_add_card_eq_card
        (show S ⊆ S ∪ D from subset_union_left)
      rw [show (S ∪ D) \ S = D \ S by ext; simp; tauto] at u
      have := card_union_le Y B
      omega
    · intro j hj
      rcases mem_union.mp hj with s|a
      · exact (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans (low j s)
      have sub : N j ⊆ region N U D :=
        fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨j,a,hx⟩)
      exact (card_le_card (sdiff_subset_sdiff sub Subset.rfl)).trans now
    · intro E he
      rcases mem_insert.mp he with rfl|e
      · exact now
      exact (card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans (prior E e)
    · intro j hj
      rcases mem_union.mp hj with s|a
      · rcases cover j s with m|⟨E,e,m⟩
        · exact .inl m
        exact .inr ⟨_,mem_insert_of_mem e,m⟩
      exact .inr ⟨D,mem_insert_self _ _,a⟩

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {L U D B K : Finset V} {N : V → Finset V}

theorem protect (en : Many L N) (U : Finset V) :
    ∃ S Y : Finset V, S ⊆ L ∧ Y ⊆ region N U S ∧ U ⊆ Y ∧
      Y.card ≤ rank L N U + 2*S.card ∧
      (∀ j ∈ S, (N j \ Y).card ≤ 1) ∧
      ∀ P : Finset V, P.card ≤ 2 → Disjoint P Y →
        rank L N U + P.card ≤ rank L N (U ∪ P) := by
  obtain ⟨K,k⟩ := initial en U
  let F := L.powerset.filter (First L N U 1)
  obtain ⟨S,Y,_,sl,ys,ky,pay,low,prior,_⟩ :=
    spread en k F (fun _ h => (mem_filter.mp h).2)
  refine ⟨S,Y,sl,ys,subset_union_left.trans ky,pay,low,?_⟩
  intro P pc py
  obtain ⟨D,d,t⟩ := attained en (U ∪ P)
  have old := below en U d
  rw [show region N (U ∪ P) D = region N U D ∪ P by
    simp only [region,union_assoc,union_comm P]] at t
  have add := card_union_add_card_inter (region N U D) P
  by_contra! h
  have lc := card_le_card (show region N U D ∩ P ⊆ P from inter_subset_right)
  have small : Close L N U 1 D := ⟨d,by omega⟩
  obtain ⟨B,hB,db⟩ := small.enlarge
  have less := prior B (mem_filter.mpr ⟨mem_powerset.mpr hB.inside,hB⟩)
  have hsub : region N U D ∩ P ⊆ region N U B \ Y := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨region_mono _ Subset.rfl db a,disjoint_left.mp py b⟩
  have := card_le_card hsub
  have tight : Close L N U 0 D := ⟨d,by omega⟩
  have sub : region N U D ⊆ Y := (region_mono _ Subset.rfl (k.contains en tight)).trans ky
  have empty : region N U D ∩ P = ∅ :=
    disjoint_iff_inter_eq_empty.mp (py.symm.mono_left sub)
  rw [empty,card_empty] at add
  omega



end
end Gillibert.Confluence.Loft
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Pack
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

theorem greedy (U : Finset V) :
    ∃ a : V → Finset V,
      (∀ x ∈ U, x ∈ a x ∧ a x ⊆ U ∧ Complete Γ (a x) ∧ ∀ y ∈ a x, a y = a x) ∧
      ∀ C ⊆ U, Complete Γ C → ∀ p : ℕ, 0 < p → (C.filter (fun v => (a v).card < p)).card < p := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : U.Nonempty
    swap
    · refine ⟨fun _ => ∅,?_,?_⟩
      · simp [not_nonempty_iff_eq_empty.mp ne]
      intro C sub _ p hp
      exact lt_of_le_of_lt ((card_filter_le _ _).trans (card_le_card sub))
        (by rwa [not_nonempty_iff_eq_empty.mp ne,card_empty])
    obtain ⟨x,hx⟩ := ne
    let T := {D : Finset V // D ⊆ U ∧ Complete Γ D}
    have : Nonempty T := ⟨⟨{x},singleton_subset_iff.mpr hx,by
      intro v hv w hw h
      rw [mem_singleton.mp hv,mem_singleton.mp hw] at h
      contradiction⟩⟩
    obtain ⟨⟨D,sub,cl⟩,best⟩ := Finite.exists_max (fun t : T => t.val.card)
    have max (C : Finset V) (sc : C ⊆ U) (hc : Complete Γ C) : C.card ≤ D.card :=
      best ⟨C,sc,hc⟩
    have dn : D.Nonempty := by
      obtain ⟨t⟩ := this
      have l := max {x} (singleton_subset_iff.mpr hx) (by
        intro v hv w hw h
        rw [mem_singleton.mp hv,mem_singleton.mp hw] at h
        contradiction)
      exact card_pos.mp (by simpa using l)
    have lt : U \ D ⊂ U := by
      refine ⟨sdiff_subset,fun e => ?_⟩
      obtain ⟨v,hv⟩ := dn
      exact (mem_sdiff.mp (e (sub hv))).2 hv
    obtain ⟨b,hb,sp⟩ := ih _ lt
    let a := fun v => if v ∈ D then D else b v
    refine ⟨a,?_,?_⟩
    · intro v hv
      by_cases vd : v ∈ D
      · rw [show a v = D from if_pos vd]
        exact ⟨vd,sub,cl,fun y hy => if_pos hy⟩
      rw [show a v = b v from if_neg vd]
      obtain ⟨m,s,h,e⟩ := hb v (mem_sdiff.mpr ⟨hv,vd⟩)
      exact ⟨m,s.trans sdiff_subset,h,fun y hy =>
        (if_neg (mem_sdiff.mp (s hy)).2).trans (e y hy)⟩
    intro C sc hc p hp
    by_cases big : D.card < p
    · exact lt_of_le_of_lt ((card_filter_le _ _).trans (max C sc hc)) big
    have incl : C \ D ⊆ U \ D := by
      intro v h
      exact mem_sdiff.mpr ⟨sc (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have h := sp (C \ D) incl (fun _ hx _ hy => hc _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1) p hp
    refine lt_of_le_of_lt (card_le_card ?_) h
    intro v hv
    obtain ⟨m,le⟩ := mem_filter.mp hv
    have vd : v ∉ D := by
      intro k
      rw [show a v = D from if_pos k] at le
      exact big le
    rw [show a v = b v from if_neg vd] at le
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,vd⟩,le⟩

def Graded (L : Finset V) (size : V → ℕ) :=
  (∀ U, Complete Γ U → ∀ p, 10 ≤ p → (U.filter (fun x => size x < p)).card < p) ∧
  ∀ x, x ∈ L ↔ size x < 10

def Full {A : Type} (L : Finset V) (size : V → ℕ) (b : V → A) :=
  ∀ i, ∃ U : Finset V, 10 ≤ U.card ∧ ∀ x ∈ U, x ∉ L ∧ b x = i ∧ size x = U.card

theorem graded (C : Finset V) (hc : Complete Γ C) (k : 81 ≤ C.card) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (L : Finset V)
      (size : V → ℕ) (b : V → A), Graded Γ L size ∧ Route.Rooms Γ L b ∧ Full L size b := by
  obtain ⟨a,good,sparse⟩ := greedy Γ univ
  let size := fun x => (a x).card
  let L := univ.filter (fun x => size x < 10)
  let A := {D : Finset V // D ∈ Set.range a ∧ 10 ≤ D.card}
  have : Nonempty A := by
    by_contra hn
    have e : C.filter (fun v => (a v).card < 10) = C := by
      apply filter_true_of_mem
      intro v _
      by_contra! h
      exact hn ⟨⟨a v,⟨v,rfl⟩,h⟩⟩
    have l := sparse _ (subset_univ C) hc 10 (by decide)
    rw [e] at l
    omega
  have pick (x : V) : ∃ t : A, x ∉ L → t.val = a x := by
    by_cases h : x ∈ L
    · exact ⟨Classical.arbitrary A,fun e => (e h).elim⟩
    exact ⟨⟨a x,⟨x,rfl⟩,by simpa [L,size] using h⟩,fun _ => rfl⟩
  choose b hb using pick
  refine ⟨A,Fintype.ofFinite _,this,inferInstance,L,size,b,⟨?_,?_⟩,?_,?_⟩
  · exact fun U h p hp => sparse _ (subset_univ U) h p (by omega)
  · simp [L]
  · intro x hx y hy he ne
    have e := (hb x hx).symm.trans ((congrArg Subtype.val he).trans (hb y hy))
    exact (good x (mem_univ _)).2.2.1 _ (good x (mem_univ _)).1 _
      (by rw [e];exact (good y (mem_univ _)).1) ne
  intro i
  obtain ⟨D,⟨x,rfl⟩,l⟩ := i
  refine ⟨a x,l,?_⟩
  intro y hy
  have ey := (good x (mem_univ _)).2.2.2 y hy
  have o : y ∉ L := by simp [L,size,ey,l]
  exact ⟨o,Subtype.ext ((hb y o).trans ey),congrArg Finset.card ey⟩

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Pack
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

def cost (n : ℕ) :=
  (if 14 ≤ n then 22 else 0) + (if 18 ≤ n then 13 else 0) + (if 24 ≤ n then 11 else 0) +
  (if 33 ≤ n then 9 else 0) + (if 45 ≤ n then 7 else 0) + (if 62 ≤ n then 5 else 0)

theorem cost_low (n : ℕ) : cost n ≤ 80 := by unfold cost; split_ifs <;> omega
theorem cost_high {n : ℕ} (h : 10 ≤ n) : 800 ≤ n * (80 - cost n) := by
  unfold cost; split_ifs <;> omega

variable {V A I : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V}
    {L : Finset V} (size : V → ℕ) (B : Finset V)

def tall (p : ℕ) := B.filter (fun v => p ≤ size v)
def totalCost := ∑ x ∈ B, cost (size x)

theorem expand :
    totalCost size B = (tall size B 14).card*22 + (tall size B 18).card*13 +
      (tall size B 24).card*11 + (tall size B 33).card*9 +
      (tall size B 45).card*7 + (tall size B 62).card*5 := by
  simp only [totalCost,cost,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,tall]

theorem dead [Fintype I] [DecidableEq I] {b : V → A} (h : Full L size b)
    (f : V → I) (σ : A → I) (sur : Function.Surjective σ)
    (eq : ∀ x ∉ L, f x = σ (b x)) (T : Finset V) (incl : T \ L ⊆ B) :
    800 * (Tᶜ.image f)ᶜ.card + totalCost size B ≤ 80 * B.card := by
  let w := fun x => 80 - cost (size x)
  have pay : 800 * (Tᶜ.image f)ᶜ.card ≤ ∑ x ∈ B, w x := by
    have big (i : I) (hi : i ∈ (Tᶜ.image f)ᶜ) : 800 ≤ ∑ x ∈ B.filter (fun x => f x = i), w x := by
      obtain ⟨a,rfl⟩ := sur i
      obtain ⟨U,hu,fill⟩ := h a
      have sub : U ⊆ B.filter (fun x => f x = σ a) := by
        intro x hx
        obtain ⟨o,r,_⟩ := fill x hx
        have g : f x = σ a := (eq x o).trans (congrArg σ r)
        have t : x ∈ T := by
          by_contra n
          exact mem_compl.mp hi (mem_image.mpr ⟨x,mem_compl.mpr n,g⟩)
        exact mem_filter.mpr ⟨incl (mem_sdiff.mpr ⟨t,o⟩),g⟩
      refine le_trans ?_ (sum_le_sum_of_subset sub)
      have e : ∑ x ∈ U, w x = U.card * (80-cost U.card) := by
        calc
          _ = ∑ _x ∈ U, (80-cost U.card) := sum_congr rfl fun x hx => by
            simp only [w,(fill _ hx).2.2]
          _ = _ := by rw [sum_const,smul_eq_mul]
      exact (cost_high hu).trans e.ge
    have y := (sum_le_sum big).trans (sum_le_sum_of_subset (subset_univ _))
    rw [sum_fiberwise,sum_const,smul_eq_mul,mul_comm] at y
    exact y
  apply le_trans (Nat.add_le_add_right pay _)
  rw [totalCost,← sum_add_distrib]
  have z (x : V) : w x + cost (size x) = 80 := Nat.sub_add_cancel (cost_low _)
  simp only [z,sum_const,smul_eq_mul,mul_comm,le_refl]

end
end Gillibert.Reach
end

section
open scoped Classical
open Gillibert.General.Pack Gillibert.General Gillibert.Reach Finset
noncomputable section
namespace Gillibert.Confluence.Loft

/-- Credit assigned to an occupied vertex of a block of size n. -/
def rate (n : ℕ) := if 9 ≤ n then 29 - 263 / n else 0
def bump (n : ℕ) := rate (n+1) - rate n

theorem rate_low (n : ℕ) : rate n ≤ 30 := by unfold rate; split; exact (Nat.sub_le _ _).trans (by decide); exact Nat.zero_le _

theorem rate_high {n : ℕ} (h : 9 ≤ n) : 264 ≤ n * (30 - rate n) := by
  rw [rate,if_pos h]
  have ok : 263 / n ≤ 29 := (Nat.div_le_div_left h (by decide : 0 < 9)).trans (by decide)
  have sub : ∀ a : ℕ, a ≤ 29 → 30 - (29 - a) = a + 1 := by intros; omega
  rw [sub _ ok,Nat.mul_add,mul_one]
  have := Nat.mod_add_div 263 n
  have := Nat.mod_lt 263 (by omega : 0 < n)
  omega

theorem rate_mono : Monotone rate := by
  intro i j ij
  rw [rate,rate]
  split_ifs with a b <;> try omega
  have : 263 / j ≤ 263 / i := Nat.div_le_div_left ij (by omega : 0 < i)
  exact Nat.sub_le_sub_left this _

def potential : ℕ → ℕ
  | 0 => 0
  | n+1 => potential n + bump n * (45 - (n+1))

theorem enough_credit : 624 ≤ potential 44 := by decide +kernel

variable {V A I : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    (size : V → ℕ) (B : Finset V)

def payment (n : ℕ) := ∑ x ∈ B, rate (min n (size x))

omit [Fintype V] [DecidableEq V] in
theorem payment_more (n : ℕ) :
    payment size B (n+1) = payment size B n + bump n * (tall size B (n+1)).card := by
  have one (x : V) : rate (min (n+1) (size x)) = rate (min n (size x)) +
      if n+1 ≤ size x then bump n else 0 := by
    split_ifs with l
    · rw [min_eq_left l,min_eq_left (by omega : n ≤ size x),bump,
        Nat.add_sub_of_le (rate_mono (Nat.le_succ n))]
    · rw [min_eq_right (by omega : size x ≤ n+1),min_eq_right (by omega : size x ≤ n),add_zero]
  simp only [payment,one,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,tall,mul_comm]

def totalRate := ∑ x ∈ B, rate (size x)

omit [Fintype V] [DecidableEq V] in
theorem funding (m : ℕ) (h : ∀ p : ℕ, 9 ≤ p → (45-p) * m ≤ 8 * (tall size B p).card) :
    78*m ≤ totalRate size B := by
  have step (n : ℕ) : potential n * m ≤ 8 * payment size B n := by
    induction n with
    | zero => simp [potential]
    | succ n ih =>
      rw [potential,Nat.add_mul,payment_more,Nat.mul_add,Nat.mul_assoc]
      apply Nat.add_le_add ih
      by_cases good : 9 ≤ n+1
      · rw [Nat.mul_left_comm 8]
        exact Nat.mul_le_mul_left _ (h _ good)
      · rw [show bump n = 0 by simp [bump, rate,good,show ¬ 9 ≤ n by omega],zero_mul]
        exact Nat.zero_le _
  have small : payment size B 44 ≤ totalRate size B :=
    sum_le_sum fun _ _ => rate_mono (min_le_right _ _)
  have := (Nat.mul_le_mul_right m enough_credit).trans (step 44)
  omega

def graded9 (L : Finset V) (size : V → ℕ) (Γ : SimpleGraph V) :=
  (∀ U, Complete Γ U → ∀ p, 9 ≤ p → (U.filter (fun x => size x < p)).card < p) ∧
  ∀ x, x ∈ L ↔ size x < 9

def full9 (L : Finset V) (size : V → ℕ) (b : V → A) :=
  ∀ i, ∃ U : Finset V, 9 ≤ U.card ∧ ∀ x ∈ U, x ∉ L ∧ b x = i ∧ size x = U.card
theorem lost [Fintype I] [DecidableEq I] {b : V → A} (h : full9 L size b)
    (f : V → I) (σ : A → I) (sur : Function.Surjective σ)
    (eq : ∀ x ∉ L, f x = σ (b x)) (T : Finset V) (incl : T \ L ⊆ B) :
    264 * (Tᶜ.image f)ᶜ.card + totalRate size B ≤ 30 * B.card := by
  let w := fun x => 30 - rate (size x)
  have pay : 264 * (Tᶜ.image f)ᶜ.card ≤ ∑ x ∈ B, w x := by
    have big (i : I) (hi : i ∈ (Tᶜ.image f)ᶜ) : 264 ≤ ∑ x ∈ B.filter (fun x => f x = i), w x := by
      obtain ⟨a,rfl⟩ := sur i
      obtain ⟨U,hu,fill⟩ := h a
      have sub : U ⊆ B.filter (fun x => f x = σ a) := by
        intro x hx
        obtain ⟨o,r,_⟩ := fill x hx
        have g : f x = σ a := (eq x o).trans (congrArg σ r)
        have t : x ∈ T := by
          by_contra n
          exact mem_compl.mp hi (mem_image.mpr ⟨x,mem_compl.mpr n,g⟩)
        exact mem_filter.mpr ⟨incl (mem_sdiff.mpr ⟨t,o⟩),g⟩
      refine le_trans ?_ (sum_le_sum_of_subset sub)
      have e : ∑ x ∈ U, w x = U.card * (30-rate U.card) := by
        calc
          _ = ∑ _x ∈ U, (30-rate U.card) := sum_congr rfl fun x hx => by
            simp only [w,(fill _ hx).2.2]
          _ = _ := by rw [sum_const,smul_eq_mul]
      exact (rate_high hu).trans e.ge
    have y := (sum_le_sum big).trans (sum_le_sum_of_subset (subset_univ _))
    rw [sum_fiberwise,sum_const,smul_eq_mul,mul_comm] at y
    exact y
  apply le_trans (Nat.add_le_add_right pay _)
  rw [totalRate,← sum_add_distrib]
  have z (x : V) : w x + rate (size x) = 30 := Nat.sub_add_cancel (rate_low _)
  simp only [z,sum_const,smul_eq_mul,mul_comm,le_refl]

end Gillibert.Confluence.Loft
end
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

def touches (X : Finset V) (g : Γ ≃g Γ) : ℕ := if ∃ v ∈ C, g v ∈ X then 1 else 0
def count (X : Finset V) := ∑ g, touches Γ C X g
def score (X : Finset V) :=
  Fintype.card V ^ 2 * count Γ C X +
  Fintype.card (Γ ≃g Γ) * (Fintype.card V - (C.card - 1)) * Xᶜ.card

structure Atom (X : Finset V) : Prop where
  ne : X.Nonempty
  best : ∀ Y : Finset V, Y.Nonempty → score Γ C X ≤ score Γ C Y
  least : ∀ Y : Finset V, Y.Nonempty → score Γ C Y ≤ score Γ C X → X.card ≤ Y.card

theorem atom (v : V) : ∃ X, Atom Γ C X := by
  let T := {X : Finset V // X.Nonempty}
  have : Nonempty T := ⟨{v},singleton_nonempty _⟩
  obtain ⟨⟨A,ha⟩,le⟩ := Finite.exists_min (fun x : T => score Γ C x.val)
  let U := {X : Finset V // X.Nonempty ∧ score Γ C X ≤ score Γ C A}
  have : Nonempty U := ⟨A,ha,le_rfl⟩
  obtain ⟨⟨X,hx,h⟩,best⟩ := Finite.exists_min (fun x : U => x.val.card)
  exact ⟨X,hx,fun Y hy => h.trans (le ⟨Y,hy⟩),fun Y hy n => best ⟨Y,hy,n.trans h⟩⟩

theorem subcount (X Y : Finset V) :
    count Γ C (X ∩ Y) + count Γ C (X ∪ Y) ≤ count Γ C X + count Γ C Y := by
  rw [count,count,count,count,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro g _
  have union : (∃ v ∈ C, g v ∈ X ∪ Y) ↔ (∃ v ∈ C, g v ∈ X) ∨ ∃ v ∈ C, g v ∈ Y := by
    simp only [mem_union,and_or_left,exists_or]
  have inter : (∃ v ∈ C, g v ∈ X ∩ Y) → (∃ v ∈ C, g v ∈ X) ∧ ∃ v ∈ C, g v ∈ Y := by
    rintro ⟨v,hv,h⟩
    exact ⟨⟨v,hv,(mem_inter.mp h).1⟩,⟨v,hv,(mem_inter.mp h).2⟩⟩
  simp only [touches,union]
  by_cases a : ∃ v ∈ C, g v ∈ X ∩ Y
  · rw [if_pos a,if_pos (inter a).1,if_pos (inter a).2, if_pos (Or.inl (inter a).1)]
  · rw [if_neg a]
    by_cases b : ∃ v ∈ C, g v ∈ X
    · rw [if_pos b,if_pos (Or.inl b)]; omega
    · simp [b]

theorem subscore (X Y : Finset V) :
    score Γ C (X ∩ Y) + score Γ C (X ∪ Y) ≤ score Γ C X + score Γ C Y := by
  have comp : (X ∩ Y)ᶜ.card + (X ∪ Y)ᶜ.card = Xᶜ.card + Yᶜ.card := by
    rw [compl_inter,compl_union,card_union_add_card_inter]
  have low := Nat.mul_le_mul_left (Fintype.card V ^ 2) (subcount Γ C X Y)
  simp only [score]
  rw [add_add_add_comm,← mul_add _ (X ∩ Y)ᶜ.card,comp]
  simpa only [mul_add,add_assoc,add_comm,add_left_comm] using Nat.add_le_add_right low
    (Fintype.card (Γ ≃g Γ) * (Fintype.card V - (C.card - 1)) * (Xᶜ.card + Yᶜ.card))

theorem score_eq (X : Finset V) (g : Γ ≃g Γ) :
    score Γ C (pull Γ X g) = score Γ C X := by
  have c : count Γ C (pull Γ X g) = count Γ C X := by
    refine (sum_congr rfl fun h _ => ?_).trans
      (Equiv.sum_comp (Equiv.mulLeft g) (touches Γ C X))
    simp [touches,mem_pull]
    rfl
  rw [score,score,c,card_compl,card_pull,card_compl]

theorem blocks {X : Finset V} (h : Atom Γ C X) (g : Γ ≃g Γ) :
    X = pull Γ X g ∨ Disjoint X (pull Γ X g) := by
  by_cases a : (X ∩ pull Γ X g).Nonempty
  · have low := subscore Γ C X (pull Γ X g)
    rw [score_eq] at low
    have le := h.best (X ∪ pull Γ X g) (h.ne.mono subset_union_left)
    have m := h.least _ a (by omega)
    have eq := eq_of_subset_of_card_le inter_subset_left m
    have sub : X ∩ pull Γ X g ⊆ pull Γ X g := inter_subset_right
    rw [eq] at sub
    exact .inl (eq_of_subset_of_card_le sub (card_pull Γ X g).le)
  exact .inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp a))

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

structure Orbit : Prop where
  complete : General.Pack.Complete Γ C
  edges : ∀ x y, Γ.Adj x y → ∃ f : Γ ≃g Γ, f x ∈ C ∧ f y ∈ C
  move : ∀ v ∈ C, ∃ f : Γ ≃g Γ, f v = v ∧ ∀ u ∈ C, u ≠ v → f u ∉ C

def freq (X : Finset V) (x : V) := ∑ g : Γ ≃g Γ, if g x ∈ X then 1 else 0
theorem freq_card (vt : IsVertexTransitive Γ) (X : Finset V) (x : V) :
    Fintype.card V * freq Γ X x = Fintype.card (Γ ≃g Γ) * X.card := by
  let w := fun u => if u ∈ X then 1 else 0
  have eq (z : V) : freq Γ X z = freq Γ X x := by
    obtain ⟨g,rfl⟩ := vt x z
    exact Equiv.sum_comp (Equiv.mulRight g) (fun f : Γ ≃g Γ => w (f x))
  have p (g : Γ ≃g Γ) : ∑ z : V, (if g z ∈ X then 1 else 0) = X.card := by
    refine (Equiv.sum_comp g.toEquiv w).trans ?_
    simp [w]
  calc
    _ = ∑ z : V, freq Γ X z := by simp [eq]
    _ = _ := by unfold freq; rw [sum_comm];simp [p]

def spot (X : Finset V) (g : Γ ≃g Γ) := C.filter (fun v => g v ∈ X)
theorem spot_eq (X : Finset V) (g : Γ ≃g Γ) : spot Γ C X g = C ∩ pull Γ X g := by
  ext
  simp [spot,mem_pull]

theorem total (vt : IsVertexTransitive Γ) (X : Finset V) :
    Fintype.card V * (∑ g, (spot Γ C X g).card) =
      C.card * (Fintype.card (Γ ≃g Γ) * X.card) := by
  simp only [spot,card_filter]
  rw [sum_comm,mul_sum]
  change ∑ v ∈ C, Fintype.card V * freq Γ X v = _
  simp [freq_card Γ vt]

theorem meetings {X : Finset V} (h : Atom Γ C X) (g f : Γ ≃g Γ) :
    pull Γ X g = pull Γ X f ∨ Disjoint (pull Γ X g) (pull Γ X f) := by
  have n : (pull Γ X g).Nonempty := card_pos.mp (by rw [card_pull];exact card_pos.mpr h.ne)
  have a : Atom Γ C (pull Γ X g) :=
    ⟨n,by rw [score_eq];exact h.best,by rw [score_eq,card_pull];exact h.least⟩
  have eq : pull Γ (pull Γ X g) (g⁻¹*f) = pull Γ X f := by
    ext x; simp [mem_pull]
  rw [← eq]
  exact blocks Γ C a _

omit [Fintype (Γ ≃g Γ)] in
theorem coverage (vt : IsVertexTransitive Γ) {X : Finset V} (ne : X.Nonempty) (x : V) :
    ∃ g : Γ ≃g Γ, x ∈ pull Γ X g := by
  obtain ⟨y,hy⟩ := ne
  obtain ⟨g,rfl⟩ := vt x y
  exact ⟨g,(mem_pull _ _ _ _).mpr hy⟩

theorem crowded (o : Orbit Γ C) {X : Finset V} (h : Atom Γ C X)
    (g : Γ ≃g Γ) : 2 * (spot Γ C X g).card ≤ (X.card+1) * touches Γ C X g := by
  unfold touches
  split
  next p =>
    obtain ⟨v,hv,m⟩ := p
    have vmem := (mem_pull Γ X g v).mpr m
    obtain ⟨f,fix,away⟩ := o.move _ hv
    have shifted : pull Γ X g = pull Γ X (g*f) := by
      apply (meetings Γ C h _ _).resolve_right
      exact fun a => disjoint_left.mp a vmem ((mem_pull _ _ _ _).mpr (by simpa [fix]))
    let D := spot Γ C X g
    have inD : v ∈ D := mem_filter.mpr ⟨hv,m⟩
    have sm : D ∪ (D.erase v).image f ⊆ pull Γ X g := by
      apply union_subset (fun x hx => (mem_pull Γ X g x).mpr (mem_filter.mp hx).2)
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      have z : u ∈ pull Γ X (g*f) := by
        rw [← shifted]
        exact (mem_pull _ _ _ _).mpr (mem_filter.mp (mem_of_mem_erase hu)).2
      exact (mem_pull _ _ _ _).mpr ((mem_pull Γ X (g*f) u).mp z)
    have dis : Disjoint D ((D.erase v).image f) := by
      apply disjoint_left.mpr
      intro x hx hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact away _ (mem_filter.mp (mem_of_mem_erase hu)).1 (ne_of_mem_erase hu) (mem_filter.mp hx).1
    have l := card_le_card sm
    rw [card_union_of_disjoint dis,card_image_of_injective _ f.injective,card_pull] at l
    have := card_erase_add_one inD
    change 2 * D.card ≤ _
    omega
  next p =>
    have e : spot Γ C X g = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v m
      exact p ⟨v,mem_filter.mp m⟩
    simp [e]

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) [Fintype (Γ ≃g Γ)]
variable (C : Finset V)

omit [Fintype (Γ ≃g Γ)] in
theorem crossing (conn : Γ.Connected) {X : Finset V} (hx : X.Nonempty) (ne : X ≠ univ) :
    ∃ x ∈ X, ∃ y ∉ X, Γ.Adj x y := by
  obtain ⟨x,hx'⟩ := hx
  obtain ⟨y,hy⟩ := not_forall.mp (mt eq_univ_of_forall ne)
  by_contra! h
  have stay {u v : V} (p : Γ.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | cons h' _ ih =>
      apply ih
      by_contra hn
      exact h _ hu _ hn h'
  exact hy (stay (conn.preconnected x y).some hx')

theorem broad (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    {X : Finset V} (h : Atom Γ C X) (ne : X ≠ univ) :
    2 * (Fintype.card (Γ ≃g Γ) * X.card) ≤ Fintype.card V * count Γ C X := by
  obtain ⟨x,hx,y,hy,a⟩ := crossing Γ conn h.ne ne
  obtain ⟨f,u,v⟩ := o.edges x y a
  have apart (g : Γ ≃g Γ) (p : g (f x) ∈ X) (q : g (f y) ∈ X) : False := by
    have r := (mem_pull Γ X (g*f) x).mpr p
    have s := (mem_pull Γ X (g*f) y).mpr q
    rcases blocks Γ C h (g*f) with e|d
    · exact hy (e.symm ▸ s)
    · exact disjoint_left.mp d hx r
  have le : freq Γ X (f x) + freq Γ X (f y) ≤ count Γ C X := by
    unfold freq count
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro g _
    unfold touches
    by_cases p : g (f x) ∈ X
    · rw [if_pos p,if_neg (apart g p),if_pos ⟨_,u,p⟩]
    rw [if_neg p,zero_add]
    by_cases q : g (f y) ∈ X
    · rw [if_pos q,if_pos ⟨_,v,q⟩]
    rw [if_neg q];exact Nat.zero_le _
  simpa only [mul_add,freq_card Γ vt,two_mul] using Nat.mul_le_mul_left (Fintype.card V) le

theorem narrow (o : Orbit Γ C) (vt : IsVertexTransitive Γ)
    {X : Finset V} (h : Atom Γ C X) (small : X.card ≤ C.card - 1) :
    Fintype.card (Γ ≃g Γ) * (X.card+(C.card-1)) ≤ Fintype.card V * count Γ C X := by
  have le := sum_le_sum (s := univ) (fun g _ => crowded Γ C o h g)
  rw [← mul_sum,← mul_sum] at le
  have bd : (X.card + 1) * (X.card + (C.card - 1)) ≤ 2 * (C.card * X.card) := by
    have pos := card_pos.mpr h.ne
    have e : C.card - 1 + 1 = C.card := by omega
    nlinarith only [Nat.mul_le_mul (show 1 ≤ X.card by omega) small,
      Nat.mul_le_mul_left (X.card-1) small,Nat.sub_add_cancel (show 1 ≤ X.card by omega),e,
      congrArg (· * X.card) e,congrArg (· * X.card) (Nat.sub_add_cancel (show 1 ≤ X.card by omega)),
      congrArg (· * (C.card - 1)) (Nat.sub_add_cancel (show 1 ≤ X.card by omega))]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card+1 by omega)
  calc
    _ = Fintype.card (Γ ≃g Γ) * ((X.card+1)*(X.card+(C.card-1))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bd
    _ = 2 * (C.card * (Fintype.card (Γ ≃g Γ) * X.card)) := by ring
    _ = Fintype.card V * (2 * ∑ g, (spot Γ C X g).card) := by rw [← total Γ C vt];ring
    _ ≤ _ := Nat.mul_le_mul_left _ le
    _ = _ := by unfold count;ring

theorem proper (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    {X : Finset V} (h : Atom Γ C X) (ne : X ≠ univ) :
    Fintype.card (Γ ≃g Γ) * (X.card+(C.card-1)) ≤ Fintype.card V * count Γ C X := by
  by_cases a : X.card ≤ C.card-1
  · exact narrow Γ C o vt h a
  apply le_trans _ (broad Γ C o conn vt h ne)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (by omega)

theorem bound (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (cn : C.Nonempty) {X : Finset V} (ne : X.Nonempty) :
    Fintype.card (Γ ≃g Γ) *
      (Fintype.card V * X.card + (C.card - 1) * Xᶜ.card) ≤ Fintype.card V ^ 2 * count Γ C X := by
  obtain ⟨v,hv⟩ := cn
  obtain ⟨B,h⟩ := atom Γ C v
  let n := Fintype.card V
  let d := Fintype.card (Γ ≃g Γ)
  let k := C.card - 1
  have nk : n - k + k = n := Nat.sub_add_cancel ((Nat.sub_le _ _).trans (card_le_univ C))
  have eq (Y : Finset V) : Yᶜ.card + Y.card = n := by
    rw [card_compl];exact Nat.sub_add_cancel (card_le_univ Y)
  have low : d * n^2 ≤ score Γ C B := by
    by_cases b : B = univ
    · have a : count Γ C univ = d := by
        have p (g : Γ ≃g Γ) : ∃ w ∈ C, g w ∈ (univ : Finset V) := ⟨v,hv,mem_univ _⟩
        simp only [count,touches,if_pos (p _),sum_const,card_univ,smul_eq_mul,mul_one,d]
      simp only [b,score,a,compl_univ,card_empty,mul_zero,add_zero]
      exact le_of_eq (mul_comm _ _)
    have l := Nat.mul_le_mul_left n (proper Γ C o conn vt h b)
    have u := Nat.mul_le_mul_left (d * k) (card_le_univ Bᶜ)
    change n * (d * (B.card+k)) ≤ n * (n * count Γ C B) at l
    change d*k*Bᶜ.card ≤ d*k*n at u
    change d * n^2 ≤ n^2 * count Γ C B + d * (n-k) * Bᶜ.card
    nlinarith only [l,u,congrArg (· * (d*Bᶜ.card)) nk,congrArg (· * (d*n)) (eq B)]
  have l := low.trans (h.best X ne)
  change d * n^2 ≤ n^2 * count Γ C X + d * (n-k) * Xᶜ.card at l
  change d * (n*X.card+k*Xᶜ.card) ≤ n^2 * count Γ C X
  nlinarith only [l,congrArg (· * (d*Xᶜ.card)) nk,congrArg (· * (d*n)) (eq X)]
end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General.Cut
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V I : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
variable (C : Finset V) [DecidableEq I] (B : Finset V) (f : V → I)

def level (i : I) := Bᶜ.filter (fun v => f v = i)

theorem mass : ∑ i ∈ Bᶜ.image f, (level B f i).card = Bᶜ.card := by
  have e := sum_fiberwise_of_maps_to (g := f) (s := Bᶜ) (t := Bᶜ.image f)
    (fun a ha => mem_image_of_mem _ ha) (fun _ => (1 : ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,level] using e

theorem single (o : Orbit Γ C) (same : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y)
    (g : Γ ≃g Γ) : ∑ i ∈ Bᶜ.image f, touches Γ C (level B f i) g ≤ 1 := by
  by_cases ne : ∃ v ∈ C, g v ∉ B
  · obtain ⟨v,hv,m⟩ := ne
    rw [sum_eq_single (f (g v))]
    · unfold touches
      split <;> omega
    · intro i _ h
      rw [touches,if_neg]
      rintro ⟨w,hw,q⟩
      obtain ⟨mem,lab⟩ := mem_filter.mp q
      apply h
      rw [← lab]
      by_cases a : w = v
      · rw [a]
      exact same _ (mem_compl.mp mem) _ m (g.map_adj_iff.mpr (o.complete _ hw _ hv a))
    · intro nh
      exact (nh (mem_image_of_mem f (mem_compl.mpr m))).elim
  have e : ∑ i ∈ Bᶜ.image f, touches Γ C (level B f i) g = 0 := by
    apply sum_eq_zero
    intro i _
    rw [touches,if_neg]
    rintro ⟨v,hv,m⟩
    exact ne ⟨v,hv,mem_compl.mp (mem_filter.mp m).1⟩
  omega

theorem cut (o : Orbit Γ C) (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (cn : C.Nonempty) (same : ∀ x ∉ B, ∀ y ∉ B, Γ.Adj x y → f x = f y) :
    (C.card-1) * (Bᶜ.image f).card ≤ B.card + (C.card-1) := by
  have : Finite (Γ ≃g Γ) := DFunLike.finite _
  let _ := Fintype.ofFinite (Γ ≃g Γ)
  let n := Fintype.card V
  let d := Fintype.card (Γ ≃g Γ)
  let k := C.card - 1
  let J := Bᶜ.image f
  have nk : n - k + k = n := Nat.sub_add_cancel ((Nat.sub_le _ _).trans (card_le_univ C))
  have eq (Y : Finset V) : Yᶜ.card + Y.card = n := by
    rw [card_compl];exact Nat.sub_add_cancel (card_le_univ Y)
  have l (i : I) (hi : i ∈ J) :
      d * ((n-k) * (level B f i).card + k*n) ≤ n^2 * count Γ C (level B f i) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    let T := level B f (f x)
    have ne : T.Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    refine le_trans (le_of_eq ?_) (bound Γ C o conn vt cn ne)
    change d * ((n-k)*T.card+k*n) = d * (n*T.card+k*Tᶜ.card)
    congr 1
    nlinarith only [congrArg (· * T.card) nk,congrArg (· * k) (eq T)]
  have sum : ∑ i ∈ J, count Γ C (level B f i) ≤ d := by
    unfold count
    rw [sum_comm]
    have z := sum_le_sum (s := univ) (fun g _ => single Γ C B f o same g)
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,J,d] using z
  have tot := sum_le_sum (s := J) l
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at tot
  have m : ∑ i ∈ J, (level B f i).card = Bᶜ.card := mass _ _
  rw [m] at tot
  have pd : 0 < d := Fintype.card_pos
  have pn : 0 < n := lt_of_lt_of_le (card_pos.mpr cn) (card_le_univ C)
  have e : (n-k)*Bᶜ.card + J.card*(k*n) ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ pd
    rw [mul_comm d (n^2)]
    exact tot.trans (Nat.mul_le_mul_left _ sum)
  change k * J.card ≤ B.card + k
  apply Nat.le_of_mul_le_mul_left _ pn
  have u := Nat.mul_le_mul_left k (card_le_univ Bᶜ)
  change k*Bᶜ.card ≤ k*n at u
  nlinarith only [e,u,congrArg (· * Bᶜ.card) nk,congrArg (· * n) (eq B)]

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Route Gillibert.Clique
open Gillibert.General.Pack Gillibert.Reach Module Finset
open scoped Classical
noncomputable section
namespace Gillibert.Confluence.Loft

variable {V A I : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    {size : V → ℕ} (b : V → A)
theorem groups (C : Finset V) (hc : Complete Γ C) (k : 45 ≤ C.card) :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (_ : DecidableEq A) (L : Finset V)
      (size : V → ℕ) (b : V → A), graded9 L size Γ ∧ Route.Rooms Γ L b ∧ full9 L size b := by
  obtain ⟨a,good,sparse⟩ := greedy Γ univ
  let size := fun x => (a x).card
  let L := univ.filter (fun x => size x < 9)
  let A := {D : Finset V // D ∈ Set.range a ∧ 9 ≤ D.card}
  have : Nonempty A := by
    by_contra hn
    have e : C.filter (fun v => (a v).card < 9) = C := by
      apply filter_true_of_mem
      intro v _
      by_contra! h
      exact hn ⟨⟨a v,⟨v,rfl⟩,h⟩⟩
    have l := sparse _ (subset_univ C) hc 9 (by decide)
    rw [e] at l
    omega
  have pick (x : V) : ∃ t : A, x ∉ L → t.val = a x := by
    by_cases h : x ∈ L
    · exact ⟨Classical.arbitrary A,fun e => (e h).elim⟩
    exact ⟨⟨a x,⟨x,rfl⟩,by simpa [L,size] using h⟩,fun _ => rfl⟩
  choose b hb using pick
  refine ⟨A,Fintype.ofFinite _,this,inferInstance,L,size,b,⟨?_,?_⟩,?_,?_⟩
  · exact fun U h p hp => sparse _ (subset_univ U) h p (by omega)
  · simp [L]
  · intro x hx y hy he ne
    have e := (hb x hx).symm.trans ((congrArg Subtype.val he).trans (hb y hy))
    exact (good x (mem_univ _)).2.2.1 _ (good x (mem_univ _)).1 _
      (by rw [e];exact (good y (mem_univ _)).1) ne
  intro i
  obtain ⟨D,⟨x,rfl⟩,l⟩ := i
  refine ⟨a x,l,?_⟩
  intro y hy
  have ey := (good x (mem_univ _)).2.2.2 y hy
  have o : y ∉ L := by simp [L,size,ey,l]
  exact ⟨o,Subtype.ext ((hb y o).trans ey),congrArg Finset.card ey⟩

theorem points (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 45 ≤ C.card) (sp : graded9 L size Γ) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) (p : ℕ) (hp : 9 ≤ p) :
    (45 - p) * M.card ≤ 8 * (tall size B p).card := by
  refine average Γ vt C (card_pos.mp (by omega)) M (tall size B p) _ _ ?_
  intro g
  let U := univ.filter (fun v => g v ∈ C)
  have complete : Complete Γ U := by
    intro x hx y hy ne
    exact g.map_adj_iff.mp (cl _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (g.injective.ne ne))
  have card : U.card = C.card := by
    apply card_bij (fun v _ => g v)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ he => g.injective he
    · intro w hw
      obtain ⟨v,rfl⟩ := g.surjective w
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  let X := M.filter (fun v => g v ∈ C)
  have cap : (U ∩ L).card ≤ 8 := by
    have e : U ∩ L = U.filter (fun x => size x < 9) := by
      ext x
      simp only [mem_inter,mem_filter,sp.2 x]
    rw [e]
    exact Nat.le_of_lt_succ (sp.1 _ complete 9 (by decide))
  have few : X.card ≤ 8 := by
    apply le_trans _ cap
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      sub (mem_filter.mp h).1⟩
  by_cases ne : X.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hu : z ∈ U := mem_filter.mpr ⟨mem_univ _,hc⟩
    let W := (U \ L) \ B
    have one : W.card ≤ 1 := by
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨h₅,h₆⟩ := mem_sdiff.mp hy
      obtain ⟨h₇,h₈⟩ := mem_sdiff.mp h₅
      exact failed z hm x h₄ h₂ y h₈ h₆
        (complete _ h₃ _ hu (fun e => h₄ (e.symm ▸ sub hm)))
        (complete _ hu _ h₇ (fun e => h₈ (e ▸ sub hm))) (complete _ h₃ _ h₇ ne)
    let D := U.filter (fun v => size v < p)
    have capD : D.card < p := sp.1 U complete p hp
    have incl : U ⊆ W ∪ D ∪ (tall size B p).filter (fun v => g v ∈ C) := by
      intro v hv
      by_cases vd : size v < p
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv,vd⟩))
      by_cases vb : v ∈ B
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨vb,le_of_not_gt vd⟩,(mem_filter.mp hv).2⟩)
      have out : v ∉ L := fun e => vd ((sp.2 _ |>.mp e).trans_le hp)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,out⟩,vb⟩))
    have capU := (card_le_card incl).trans (card_union_le _ _)
    have := card_union_le W D
    change (45 - p) * X.card ≤ _
    rw [mul_comm 8]
    exact Nat.mul_le_mul (by omega) few
  · change (45 - p) * X.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]


end Gillibert.Confluence.Loft
end
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}

def mid (e : Event Γ L) : Finset V := e.middle.toFinset

lemma mid_card (e : Event Γ L) : (mid e).card ≤ 2 :=
  (List.toFinset_card_le (l := e.middle)).trans e.short

lemma two (e : Event Γ L) : e.port.card = 2 := by simp [Event.port,e.distinct]

def delay (Γ : SimpleGraph V) (L B : Finset V) :=
  L.filter (fun z => ∀ x ∉ L, x ∉ B → ¬Γ.Adj x z)

lemma at_delay (z : V) {B : Finset V} :
    z ∈ delay Γ L B ↔ z ∈ L ∧ ∀ x ∉ L, x ∉ B → ¬Γ.Adj x z := by
  simp [delay]

def jammed (U : Mosaic.Space (Event Γ L)) (B : Finset V) : Prop :=
  ∀ e : Event Γ L, e.l ∉ B → e.r ∉ B → (∀ z ∈ e.middle, z ∉ B) → ¬Mosaic.lit U e

variable (b : V → A) (U : Mosaic.Space (Event Γ L)) (B : Finset V)

theorem short_join (ob : jammed U B)
    {x y : V} (xo : x ∉ L) (xf : x ∉ B) (yo : y ∉ L) (yf : y ∉ B)
    (m : List V) (size : m.length ≤ 2) (inside : ∀ z ∈ m, z ∈ L)
    (fresh : ∀ z ∈ m, z ∉ B) (clean : m.Nodup)
    (along : (x :: (m ++ [y])).IsChain Γ.Adj) :
    shade b U (b x) = shade b U (b y) := by
  apply zero x y m xo yo size inside clean along
  intro e l r eq
  apply ob
  · rw [l];exact xf
  · rw [r];exact yf
  rw [eq]
  exact fresh

theorem lifted (ob : jammed U B) :
    ∃ c : V → A, (∀ x ∉ L, c x = b x) ∧
      ∀ x ∉ B ∪ delay Γ L B, ∀ y ∉ B ∪ delay Γ L B,
        Γ.Adj x y → shade b U (c x) = shade b U (c y) := by
  have pick (x : V) : ∃ u, (x ∉ L → u = x) ∧
      (x ∈ L → x ∉ delay Γ L B → u ∉ L ∧ u ∉ B ∧ Γ.Adj u x) := by
    by_cases h : x ∈ L
    · by_cases s : x ∈ delay Γ L B
      · exact ⟨x,fun _ => rfl,fun _ k => (k s).elim⟩
      rw [at_delay] at s
      have := not_and.mp s h
      push Not at this
      obtain ⟨u,hu⟩ := this
      exact ⟨u,fun k => (k h).elim,fun _ _ => hu⟩
    exact ⟨x,fun _ => rfl,fun k => (h k).elim⟩
  choose u hu using pick
  refine ⟨b ∘ u,fun x hx => congrArg b ((hu x).1 hx),?_⟩
  intro x hx y hy adj
  rw [mem_union,not_or] at hx hy
  simp only [Function.comp_apply]
  by_cases a : x ∈ L
  · obtain ⟨xo,xf,xa⟩ := (hu x).2 a hx.2
    by_cases d : y ∈ L
    · obtain ⟨yo,yf,ya⟩ := (hu y).2 d hy.2
      exact short_join b U B ob xo xf yo yf [x,y] (by simp)
        (by simp [a,d]) (by simp [hx.1,hy.1]) (by simp [adj.ne])
        (by simp [xa,adj,ya.symm])
    rw [(hu y).1 d]
    exact short_join b U B ob xo xf d hy.1 [x] (by simp) (by simp [a])
      (by simp [hx.1]) (by simp) (by simp [xa,adj])
  rw [(hu x).1 a]
  by_cases d : y ∈ L
  · obtain ⟨yo,yf,ya⟩ := (hu y).2 d hy.2
    exact short_join b U B ob a hx.1 yo yf [y] (by simp) (by simp [d])
      (by simp [hy.1]) (by simp) (by simp [adj,ya.symm])
  rw [(hu y).1 d]
  exact short_join b U B ob a hx.1 d hy.1 [] (by simp) (by simp)
    (by simp) (by simp) (by simpa using adj)


end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
open Gillibert.General.Pack Gillibert.Reach
variable [Fintype V] {size : V → ℕ} {S Y B : Finset V}

def nearby (Γ : SimpleGraph V) (L : Finset V) (z : V) :=
  univ.filter (fun x => x ∉ L ∧ Γ.Adj x z)
lemma nearby_iff (z x : V) : x ∈ nearby Γ L z ↔ x ∉ L ∧ Γ.Adj x z := by
  simp [nearby]

theorem supply (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 45 ≤ C.card) (sp : graded9 L size Γ) :
    Many L (nearby Γ L) := by
  intro D hD
  let B := D.biUnion (nearby Γ L)
  have old := points vt C cl big sp D B hD
    (fun z hz x xo xb _ _ _ a _ _ => xb (mem_biUnion.mpr ⟨z,hz,(nearby_iff z x).mpr ⟨xo,a⟩⟩))
    9 (by decide)
  have cap : (tall size B 9).card ≤ B.card := card_filter_le _ _
  change 2 * D.card ≤ B.card
  omega

theorem locked (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 45 ≤ C.card) (sp : graded9 L size Γ)
    (sl : S ⊆ L) (byl : B \ L ⊆ Y)
    (low : ∀ z ∈ S, (nearby Γ L z \ Y).card ≤ 1) :
    78 * (S ∪ delay Γ L B).card ≤ totalRate size Y := by
  apply funding
  refine points vt C cl big sp _ _ (union_subset sl (fun _ hz => ((at_delay _).mp hz).1)) ?_
  intro z hz x xo xb y yo yb a b h
  rcases mem_union.mp hz with t|t
  · have mx : x ∈ nearby Γ L z \ Y := mem_sdiff.mpr ⟨(nearby_iff z x).mpr ⟨xo,a⟩,xb⟩
    have my : y ∈ nearby Γ L z \ Y := mem_sdiff.mpr ⟨(nearby_iff z y).mpr ⟨yo,b.symm⟩,yb⟩
    exact h.ne ((card_le_one.mp (low _ t)) _ mx _ my)
  exact ((at_delay _).mp t).2 x xo (fun g => xb (byl (mem_sdiff.mpr ⟨g,xo⟩))) a

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable [Fintype V] [Fintype (Event Γ L)]

def admissible (Γ : SimpleGraph V) (L : Finset V) :=
  Joint (rank L (nearby Γ L)) (Event.port (Γ:=Γ) (L:=L)) mid

theorem obstruction (en : Many L (nearby Γ L)) (U : Mosaic.Space (Event Γ L))
    (bad : ¬Mosaic.Eta (Mosaic.localFaces (admissible Γ L) U) (Mosaic.dim U)) :
    ∃ (S Y B : Finset V) (n : ℕ), n < Mosaic.dim U ∧
      S ⊆ L ∧ B \ L ⊆ Y ∧ B.card ≤ Y.card + 4*n ∧ Y.card ≤ 3*n + 2*S.card ∧
      (∀ z ∈ S, (nearby Γ L z \ Y).card ≤ 1) ∧ jammed U B := by
  let X := univ.filter (Mosaic.lit U)
  have reform : Mosaic.localFaces (admissible Γ L) U =
      fun s => admissible Γ L s ∧ s ⊆ X := by
    funext s
    simp [Mosaic.localFaces,Finset.subset_iff,X]
  rw [reform] at bad
  obtain ⟨J,K,n,lt,cp,cm,block⟩ := descent (laws en) (@port_card V _ Γ L) mid_card bad
  let A := J.biUnion Event.port
  let R := K.biUnion mid
  obtain ⟨S,Y,sl,_,_,cap,low,force⟩ := protect en A
  refine ⟨S,Y,Y ∪ R,n,lt,sl,?_,(card_union_le _ _).trans (Nat.add_le_add_left cm _),
    cap.trans (Nat.add_le_add_right cp _),low,?_⟩
  · intro x hx
    obtain ⟨u,o⟩ := mem_sdiff.mp hx
    apply (mem_union.mp u).resolve_right
    intro m
    obtain ⟨i,_,h⟩ := mem_biUnion.mp m
    exact o (i.inside x (List.mem_toFinset.mp h))
  intro e l r f lit
  refine block e (mem_filter.mpr ⟨mem_univ _,lit⟩) ?_ ?_
  · exact disjoint_left.mpr fun x hx hr =>
      f _ (List.mem_toFinset.mp hx) (mem_union_right _ hr)
  have dj : Disjoint e.port Y := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [Event.port,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact l (mem_union_left _ hy)
    exact r (mem_union_left _ hy)
  have mn := force e.port (port_card e) dj
  rw [two] at mn
  unfold level
  rw [biUnion_insert,union_comm]
  exact mn

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable [Fintype V] {F : Finset (Event Γ L)}

structure Standby (F : Finset (Event Γ L)) where
  use : V → Bool → V
  out : ∀ z ∈ L, ∀ i, use z i ∉ L
  adj : ∀ z ∈ L, ∀ i, Γ.Adj (use z i) z
  fresh : ∀ z ∈ L, ∀ i, use z i ∉ F.biUnion Event.port
  inj : ∀ z ∈ L, ∀ w ∈ L, ∀ i j, use z i = use w j → z = w ∧ i = j

theorem reserve (en : Many L (nearby Γ L)) (good : admissible Γ L F) :
    Nonempty (Standby F) := by
  let P := F.biUnion Event.port
  have cap := (laws en).le P
  have fixed : rank L (nearby Γ L) P = 2 * F.card := good.1
  have small : P.card ≤ 2 * F.card := sites port_card F
  have budget := (free en (U:=P)).mp (by unfold Free; omega)
  let R (p : ↥L × Bool) (x : V) := x ∉ L ∧ Γ.Adj x p.1 ∧ x ∉ P
  have hall : ∃ f, Function.Injective f ∧ ∀ i, R i (f i) := by
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
    intro D
    let T := D.image Prod.fst
    let S := T.image Subtype.val
    have sc : S.card = T.card := card_image_of_injective _ Subtype.val_injective
    have sl : S ⊆ L := by
      intro z hz
      obtain ⟨z,_,rfl⟩ := mem_image.mp hz
      exact z.property
    have low : D.card ≤ 2 * S.card := by
      have inc : D ⊆ T ×ˢ (univ : Finset Bool) :=
        fun z hz => mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
      simpa only [card_product,card_univ,Fintype.card_bool,sc,mul_comm] using card_le_card inc
    refine le_trans (low.trans (budget S sl)) (card_le_card ?_)
    intro x hx
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp h
    obtain ⟨z,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨k,a⟩ := (nearby_iff _ _).mp h
    exact mem_filter.mpr ⟨mem_univ _,p,hp,k,a,n⟩
  obtain ⟨f,inj,hf⟩ := hall
  let d := fun z i => if h : z ∈ L then f (⟨z,h⟩,i) else z
  have eq (z : V) (h : z ∈ L) (i : Bool) : d z i = f (⟨z,h⟩,i) := dif_pos h
  refine ⟨⟨d,fun z h i => ?_,fun z h i => ?_,fun z h i => ?_,?_⟩⟩
  · rw [eq z h];exact (hf _).1
  · rw [eq z h];exact (hf _).2.1
  · rw [eq z h];exact (hf _).2.2
  intro z hz w hw i j e
  rw [eq z hz,eq w hw] at e
  simpa only [Prod.mk.injEq,Subtype.mk.injEq] using inj e

theorem ports (en : Many L (nearby Γ L)) (good : admissible Γ L F) :
    separate Event.port F := by
  intro e he f hf ne
  have sub : ({e,f} : Finset _) ⊆ F := insert_subset he (singleton_subset_iff.mpr hf)
  have both := hereditary (laws en) port_card good.1 sub
  have c := both.ge.trans ((laws en).le _)
  rw [card_insert_of_notMem (by simpa using ne : e ∉ ({f} : Finset _)),card_singleton,
    biUnion_insert,singleton_biUnion] at c
  have a := card_union_add_card_inter e.port f.port
  rw [two,two] at a
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}

variable {P : Finset (Event Γ L)} {X : V → Prop} {Z : Finset V}

structure Fits (X : V → Prop) (Z : Finset V) (P : Finset (Event Γ L)) : Prop where
  sep : separate Event.support P
  incl : ∀ e ∈ P, ∀ x ∈ e.support, X x
  cover : ∀ x ∈ Z, ∃ e ∈ P, x ∈ e.support

def cost (P : Finset (Event Γ L)) (f : V → Bit) :=
  ∑ e ∈ P, (f e.l + f e.r)

def Switch (Γ : SimpleGraph V) (L : Finset V) (X : V → Prop) (Z : Finset V)
    (c : Bool) (u v : V) :=
  ∃ a b : V, (c = false → a = u ∧ b = v) ∧
    ∀ t : Bit, ∃ P : Finset (Event Γ L), Fits X Z P ∧
      ∀ f : V → Bit, cost P f = (f a + f b) + t * (if c then f u + f v else 0)

lemma Fits.one {e : Event Γ L} (inc : ∀ x ∈ e.support, X x) (cov : Z ⊆ e.support) :
    Fits X Z {e} := by
  refine ⟨by simp [separate],by simpa using inc,?_⟩
  exact fun _ h => ⟨e,mem_singleton_self _,cov h⟩

lemma Fits.pair {e d : Event Γ L} (safe : Safe e d)
    (inc : ∀ x ∈ e.support, X x) (inc' : ∀ x ∈ d.support, X x)
    (cov : Z ⊆ e.support ∪ d.support) : Fits X Z {e,d} := by
  refine ⟨?_,?_,?_⟩
  · intro i hi j hj ne
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact safe
    · exact Disjoint.symm safe
    contradiction
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact inc
    exact inc'
  intro x hx
  rcases mem_union.mp (cov hx) with m|m
  · exact ⟨e,by simp,m⟩
  exact ⟨d,by simp,m⟩

lemma red {e : Event Γ L} (inc : ∀ x ∈ e.support, X x) (cov : Z ⊆ e.support) :
    Switch Γ L X Z false e.l e.r := by
  exact ⟨_,_,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨_,Fits.one inc cov,fun _ => by simp [cost]⟩⟩

lemma loom [Fintype V] [Nonempty V] (b : V → A) (rooms : Rooms Γ L b)
    (sep : separate Event.support P) (cov : ∀ x ∈ L, ∃ e ∈ P, x ∈ e.support)
    (link : ∀ f : A → Bit, (∀ e ∈ P, f (b e.l) = f (b e.r)) → ∀ i j, f i = f j)
    (even : ∀ f : A → Bit, cost P (f ∘ b) = 0) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  let s := fun e : ↥P => e.val.l :: (e.val.middle ++ [e.val.r])
  have mem (e : ↥P) (x : V) : x ∈ s e ↔ x ∈ e.val.support := by
    simp [s,mem_support,or_comm]
  refine path_of_partial b (fun e : ↥P => e.val.l) (fun e => e.val.r) rooms
    (fun e => e.val.outL) (fun e => e.val.outR) ?_ ?_ s (fun _ => rfl) ?_
    (fun e => e.val.along) ?_ ?_ ?_
  · exact fun f h => link f (fun e he => h ⟨e,he⟩)
  · intro f
    specialize even f
    rw [cost,sum_subtype P (fun i => Iff.rfl)] at even
    exact even
  · intro e
    change ((e.val.l :: e.val.middle) ++ [e.val.r]).getLast? = _
    rw [List.getLast?_append];rfl
  · intro e
    have hl : e.val.l ∉ e.val.middle := fun h => e.val.outL (e.val.inside _ h)
    have hr : e.val.r ∉ e.val.middle := fun h => e.val.outR (e.val.inside _ h)
    simp [s,List.nodup_append,hl,e.val.distinct,e.val.clean]
    exact fun a ha he => hr (he ▸ ha)
  · intro e d x hx hy
    refine Subtype.ext (by_contra (fun ne => ?_))
    exact disjoint_left.mp (sep _ e.property _ d.property ne) ((mem _ _).mp hx) ((mem _ _).mp hy)
  intro x hx
  obtain ⟨e,he,g⟩ := cov _ hx
  exact ⟨⟨e,he⟩,(mem _ _).mpr g⟩

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable {F : Finset (Event Γ L)} (d : Standby F)

def area (D : Finset V) (x : V) :=
  x ∈ D ∨ ∃ z ∈ D, z ∈ L ∧ ∃ i, d.use z i = x

lemma spare {D : Finset V} (z : V) (hz : z ∈ L) (m : z ∈ D) (i : Bool) :
    area d D (d.use z i) := Or.inr ⟨z,m,hz,i,rfl⟩

lemma apart (D E : Finset V)
    (u : ∀ x ∈ D, x ∈ L ∨ x ∈ F.biUnion Event.port)
    (v : ∀ x ∈ E, x ∈ L ∨ x ∈ F.biUnion Event.port) (sep : Disjoint D E)
    (x : V) (h : area d D x) (g : area d E x) : False := by
  rcases h with m|⟨z,m,hz,i,rfl⟩
  · rcases g with n|⟨w,n,hw,j,rfl⟩
    · exact disjoint_left.mp sep m n
    exact (u _ m).elim (d.out _ hw _) (d.fresh _ hw _)
  rcases g with n|⟨w,n,hw,j,e⟩
  · exact (v _ n).elim (d.out _ hz _) (d.fresh _ hz _)
  obtain ⟨rfl,_⟩ := d.inj _ hw _ hz j i e
  exact disjoint_left.mp sep m n

lemma old_sep [Fintype V] (en : Many L (nearby Γ L)) (good : admissible Γ L F) :
    separate Event.support F := by
  intro e he f hf ne
  apply disjoint_left.mpr
  intro x hx hy
  by_cases h : x ∈ L
  · have inn (i : Event Γ L) (k : x ∈ i.support) : x ∈ mid i := by
      rcases (mem_support _ _).mp k with rfl|rfl|m
      · exact (i.outL h).elim
      · exact (i.outR h).elim
      exact List.mem_toFinset.mpr m
    exact disjoint_left.mp (good.2 e he f hf ne) (inn e hx) (inn f hy)
  exact disjoint_left.mp (ports en good e he f hf ne) (port_of_support hx h) (port_of_support hy h)

lemma distinct_l (e : Event Γ L) (he : e ∈ F) (z : V) (hz : z ∈ L) (i : Bool) :
    d.use z i ≠ e.l := by
  intro h
  exact d.fresh z hz i (mem_biUnion.mpr ⟨e,he,by simp [Event.port,h]⟩)

lemma distinct_r (e : Event Γ L) (he : e ∈ F) (z : V) (hz : z ∈ L) (i : Bool) :
    d.use z i ≠ e.r := by
  intro h
  exact d.fresh z hz i (mem_biUnion.mpr ⟨e,he,by simp [Event.port,h]⟩)

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable {F : Finset (Event Γ L)} (d : Standby F)

def via (x z y : V) (a : x ∉ L) (h : z ∈ L) (b : y ∉ L)
    (n : x ≠ y) (l : Γ.Adj x z) (r : Γ.Adj y z) : Event Γ L :=
  ⟨x,y,[z],false,none,a,b,by simp,by simp [h],n,by simp,by simp [l,r.symm],by simp⟩

lemma unused (z : V) (hz : z ∈ L) :
    Switch Γ L (area d {z}) {z} false (d.use z false) (d.use z true) := by
  let e := via _ z _ (d.out _ hz false) hz (d.out _ hz true)
    (fun q => Bool.false_ne_true (d.inj _ hz _ hz _ _ q).2) (d.adj _ hz _) (d.adj _ hz _)
  apply red (e:=e)
  · intro x hx
    rcases (mem_support e x).mp hx with rfl|rfl|m
    · exact spare d z hz (mem_singleton_self _) _
    · exact spare d z hz (mem_singleton_self _) _
    exact Or.inl (by simpa [e,via] using m)
  simp [e,via,mem_support]

lemma mid_in (e : Event Γ L) : mid e ⊆ e.support := by
  intro z hz
  exact (mem_support e z).mpr (.inr (.inr (List.mem_toFinset.mp hz)))

lemma plain (e : Event Γ L) (nil : e.middle = []) :
    Switch Γ L (area d e.support) (mid e) true e.l e.r := by
  refine ⟨e.l,e.l,by simp,?_⟩
  intro t
  by_cases zero : t = 0
  · exact ⟨∅,⟨by simp [separate],by simp,by simp [mid,nil]⟩,fun _ => by simp [cost,bit_add,zero]⟩
  exact ⟨{e},Fits.one (fun _ m => Or.inl m) (mid_in e),
    fun _ => by simp [cost,bit_add,bit_nonzero _ zero]⟩

lemma blue_one (e : Event Γ L) (he : e ∈ F) (z : V) (m : e.middle = [z]) :
    Switch Γ L (area d e.support) (mid e) true e.l e.r := by
  have hz : z ∈ L := e.inside z (by simp [m])
  have mz : z ∈ e.support := by simp [mem_support,m]
  have l : e.l ∈ e.support := by simp [mem_support]
  have r : e.r ∈ e.support := by simp [mem_support]
  have p := e.along
  simp only [m,List.cons_append,List.nil_append,List.isChain_cons_cons,
    List.isChain_singleton,and_true] at p
  let u := d.use z false
  let a := via u z e.l (d.out _ hz _) hz e.outL (distinct_l d e he z hz _) (d.adj _ hz _) p.1
  let b := via u z e.r (d.out _ hz _) hz e.outR (distinct_r d e he z hz _) (d.adj _ hz _) p.2.symm
  have ma : area d e.support u := spare d z hz mz _
  refine ⟨u,e.l,by simp,?_⟩
  intro t
  by_cases zero : t = 0
  · refine ⟨{a},Fits.one ?_ ?_,fun f => by simp [cost,zero,a,via]⟩
    · intro x hx
      simp only [mem_support,a,via,List.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact ma
      · exact Or.inl l
      exact Or.inl mz
    simp [mid,m,a,via,mem_support]
  refine ⟨{b},Fits.one ?_ ?_,?_⟩
  · intro x hx
    simp only [mem_support,b,via,List.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ma
    · exact Or.inl r
    exact Or.inl mz
  · simp [mid,m,b,via,mem_support]
  intro f
  simp [cost,bit_nonzero _ zero,b,via,add_assoc,← add_assoc (f e.l),bit_add]

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable {F : Finset (Event Γ L)} (d : Standby F)

lemma blue_two (e : Event Γ L) (he : e ∈ F) (z w : V) (m : e.middle = [z,w]) :
    Switch Γ L (area d e.support) (mid e) true e.l e.r := by
  have hz : z ∈ L := e.inside z (by simp [m])
  have hw : w ∈ L := e.inside w (by simp [m])
  have mz : z ∈ e.support := by simp [mem_support,m]
  have mw : w ∈ e.support := by simp [mem_support,m]
  have l : e.l ∈ e.support := by simp [mem_support]
  have r : e.r ∈ e.support := by simp [mem_support]
  have p := e.along
  simp only [m,List.cons_append,List.nil_append,List.isChain_cons_cons,
    List.isChain_singleton,and_true] at p
  let u := d.use z false
  let v := d.use w false
  have ne : z ≠ w := by simpa [m] using e.clean
  have uv : u ≠ v := fun q => ne (d.inj _ hz _ hw _ _ q).1
  let a := via u z e.l (d.out _ hz _) hz e.outL (distinct_l d e he z hz _) (d.adj _ hz _) p.1
  let b := via v w e.r (d.out _ hw _) hw e.outR (distinct_r d e he w hw _) (d.adj _ hw _) p.2.2.symm
  let c : Event Γ L := ⟨u,v,[z,w],false,none,d.out _ hz _,d.out _ hw _,by simp,
    by simp [hz,hw],uv,by simp [ne],by simp [u,v,d.adj _ hz _,p.2.1,(d.adj _ hw false).symm],by simp⟩
  have ma : area d e.support u := spare d z hz mz _
  have mb : area d e.support v := spare d w hw mw _
  refine ⟨u,v,by simp,?_⟩
  intro t
  by_cases zero : t = 0
  · refine ⟨{c},Fits.one ?_ ?_,fun f => by simp [cost,zero,c]⟩
    · intro x hx
      simp only [mem_support,c,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact ma
      · exact mb
      · exact Or.inl mz
      exact Or.inl mw
    simp [mid,m,c,mem_support,insert_subset_iff]
  have div : Safe a b := by
    apply disjoint_left.mpr
    intro x h g
    simp only [mem_support,a,b,via,List.mem_singleton] at h g
    have ur : u ≠ e.r := distinct_r d e he z hz _
    have vl : v ≠ e.l := distinct_l d e he w hw _
    have uw : u ≠ w := fun q => d.out _ hz false (by change u ∈ L; rwa [q])
    have vz : v ≠ z := fun q => d.out _ hw false (by change v ∈ L; rwa [q])
    have lw : e.l ≠ w := fun q => e.outL (q.symm ▸ hw)
    have rz : e.r ≠ z := fun q => e.outR (q.symm ▸ hz)
    have lr := e.distinct
    grind
  refine ⟨{a,b},Fits.pair div ?_ ?_ ?_,?_⟩
  · intro x hx
    simp only [mem_support,a,via,List.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ma
    · exact Or.inl l
    exact Or.inl mz
  · intro x hx
    simp only [mem_support,b,via,List.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact mb
    · exact Or.inl r
    exact Or.inl mw
  · simp [mid,m,a,b,via,mem_support,insert_subset_iff]
  intro f
  have ab : a ≠ b := fun q => uv (congrArg Event.l q)
  rw [cost,sum_insert (by simpa using ab : a ∉ ({b} : Finset _)),sum_singleton]
  simpa only [a,b,via,bit_nonzero _ zero,one_mul,if_true] using
    add_add_add_comm (f u) (f e.l) (f v) (f e.r)

lemma switch (e : Event Γ L) (he : e ∈ F) :
    Switch Γ L (area d e.support) (mid e) e.color e.l e.r := by
  cases h : e.color with
  | false => exact red (fun _ m => Or.inl m) (mid_in e)
  | true =>
    have short := e.short
    match m : e.middle with
    | [] => exact plain d e m
    | [z] => exact blue_one d e he z m
    | [z,w] => exact blue_two d e he z w m
    | _::_::_::_ => simp [m] at short



end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable [Fintype V] {size : V → ℕ} (b : V → A)

lemma uniform (conn : Γ.Connected) (en : Many L (nearby Γ L)) (large : full9 L size b)
    {g : Signals A} (dead : encode (Γ:=Γ) (L:=L) b g = 0) : ∀ i j, g i = g j := by
  let U : Mosaic.Space (Event Γ L) := ⊥
  have trivial : jammed U ∅ := by
    rintro e _ _ _ ⟨f,h,m⟩
    rw [show f = 0 from h] at m
    exact m rfl
  have nobody (x : V) : x ∉ (∅ : Finset V) ∪ delay Γ L ∅ := by
    rw [empty_union,at_delay]
    rintro ⟨hl,k⟩
    have cap := en {x} (singleton_subset_iff.mpr hl)
    rw [card_singleton,singleton_biUnion] at cap
    obtain ⟨y,h⟩ := card_pos.mp (by omega : 0 < (nearby Γ L x).card)
    obtain ⟨o,a⟩ := (nearby_iff x y).mp h
    exact k y o (notMem_empty _) a
  obtain ⟨c,s,t⟩ := lifted b U ∅ trivial
  have same (x y : V) (p : Γ.Walk x y) : g (c x) = g (c y) := by
    induction p with
    | nil => rfl
    | @cons x y z a _ ih =>
      exact (congrFun (t x (nobody x) y (nobody y) a) ⟨g,dead⟩).trans ih
  have sur (i : A) : ∃ x, c x = i := by
    obtain ⟨D,n,m⟩ := large i
    obtain ⟨x,h⟩ := card_pos.mp (by omega : 0 < D.card)
    obtain ⟨o,t,_⟩ := m _ h
    exact ⟨x,(s _ o).trans t⟩
  intro i j
  obtain ⟨x,rfl⟩ := sur i
  obtain ⟨y,rfl⟩ := sur j
  exact same x y (conn.preconnected _ _).some

theorem connects (conn : Γ.Connected) (en : Many L (nearby Γ L)) (large : full9 L size b)
    {F : Finset (Event Γ L)} (det : Mosaic.detects (encode b).range F)
    (i : Bool) : LinkedBy (fun e : ↥F => e.val.color)
      (fun e => b e.val.l) (fun e => b e.val.r) i := by
  intro f hf x y
  let g : Signals A := fun a j => if j = i then f a else 0
  have hg : encode (Γ:=Γ) (L:=L) b g = 0 := by
    apply det _ ⟨g,rfl⟩
    intro e he
    by_cases h : e.color = i
    · have eq : f (b e.l) = f (b e.r) := hf ⟨e,he⟩ h
      simp [encode,g,h,eq,bit_add]
    simp [encode,g,h]
  simpa [g] using congrFun (uniform b conn en large hg x y) i

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable [Fintype I]

lemma correction (c : I → Bool) (x y : I → A)
    (link : LinkedBy c x y true) (a b : I → A) :
    ∃ t : I → Bit, ∀ f : A → Bit,
      ∑ i, ((f (a i) + f (b i)) + t i * (if c i then f (x i) + f (y i) else 0)) = 0 := by
  let l := Sum.elim a x
  let r := Sum.elim b (fun i => if c i then y i else x i)
  let d : I ⊕ I → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have link' : LinkedBy d l r true := by
    intro f h
    apply link f
    intro i hi
    simpa [l,r,hi] using h (.inr i) rfl
  obtain ⟨t,h⟩ := parity_correction d l r link'
  refine ⟨fun i => t (.inr i),?_⟩
  intro f
  specialize h f
  rw [Fintype.sum_sum_type] at h
  simp only [l,r,d,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,if_true,
    mul_zero,add_zero,zero_add] at h
  rw [sum_add_distrib]
  refine Eq.trans (congrArg (fun z => (∑ i, (f (a i) + f (b i))) + z) ?_) h
  apply sum_congr rfl
  intro i _
  by_cases hi : c i = true <;> simp [hi,bit_add]

end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
variable [Fintype I]

lemma switch_path [Fintype V] [Nonempty V] (b : V → A) (rooms : Rooms Γ L b)
    (X : I → V → Prop) (Z : I → Finset V) (c : I → Bool) (x y : I → V)
    (disj : ∀ i j z, X i z → X j z → i = j)
    (cov : ∀ z ∈ L, ∃ i, z ∈ Z i)
    (link : ∀ k, LinkedBy c (b ∘ x) (b ∘ y) k)
    (ok : ∀ i, Switch Γ L (X i) (Z i) (c i) (x i) (y i)) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  unfold Switch at ok
  choose a d red play using ok
  obtain ⟨t,h⟩ := correction _ _ _ (link true) (b ∘ a) (b ∘ d)
  choose P good pay using fun i => play i (t i)
  let W := univ.biUnion P
  have inc (i) (e) (m : e ∈ P i) : e ∈ W := mem_biUnion.mpr ⟨i,mem_univ _,m⟩
  have sep : separate Event.support W := by
    intro e he f hf ne
    obtain ⟨i,_,mi⟩ := mem_biUnion.mp he
    obtain ⟨j,_,mj⟩ := mem_biUnion.mp hf
    apply disjoint_left.mpr
    intro z hz h
    obtain rfl := disj i j z ((good i).incl e mi z hz) ((good j).incl f mj z h)
    exact disjoint_left.mp ((good i).sep _ mi _ mj ne) hz h
  have all (z) (hz : z ∈ L) : ∃ e ∈ W, z ∈ e.support := by
    obtain ⟨i,g⟩ := cov z hz
    obtain ⟨e,m,s⟩ := (good i).cover _ g
    exact ⟨e,inc _ _ m,s⟩
  refine loom b rooms sep all ?_ ?_
  · intro f hf
    apply link false f
    intro i hi
    have eq := pay i (f ∘ b)
    have z : cost (P i) (f ∘ b) = 0 := by
      apply sum_eq_zero
      intro e he
      simp only [Function.comp_apply,hf e (inc _ _ he),bit_add]
    obtain ⟨ai,di⟩ := red i hi
    rw [z,hi,ai,di] at eq
    simp only [Bool.false_eq_true,if_false,mul_zero,add_zero,Function.comp_apply] at eq
    exact add_right_cancel (eq.symm.trans (bit_add _).symm)
  intro f
  have apart : (↑(univ : Finset I) : Set I).PairwiseDisjoint P := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e mi mj
    have n : e.l ∈ e.support := by simp [mem_support]
    exact ne (disj _ _ _ ((good i).incl _ mi _ n) ((good j).incl _ mj _ n))
  rw [cost,show W = univ.biUnion P from rfl,sum_biUnion apart]
  refine Eq.trans ?_ (h f)
  exact sum_congr rfl fun i _ => pay i (f ∘ b)



end
end Gillibert.Confluence.Loft
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
open Gillibert.Reach
variable [Fintype V] [Fintype A] [Nonempty A] {size : V → ℕ} (b : V → A)
    [Fintype (Event Γ L)]

theorem enough (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 45 ≤ C.card)
    (sp : graded9 L size Γ) (large : full9 L size b) :
    ∀ U ≤ (encode (Γ:=Γ) (L:=L) b).range, Mosaic.Eta (Mosaic.localFaces (admissible Γ L) U)
      (Mosaic.dim U) := by
  intro U sub
  by_contra no
  have en := supply vt C o.complete big sp
  obtain ⟨S,Y,B,n,lt,sl,byl,capB,capY,few,ob⟩ := obstruction en U no
  have pay := locked vt C o.complete big sp sl byl few
  obtain ⟨c,agrees,respect⟩ := lifted b U B ob
  let I := Set.range (shade b U)
  let σ : A → I := Set.rangeFactorization (shade b U)
  let _ : Fintype I := Fintype.ofFinite _
  have : Nonempty I := ⟨σ (Classical.arbitrary A)⟩
  have surj : Function.Surjective σ := Set.rangeFactorization_surjective
  have rank := budget (σ ∘ b) (colors sub σ surj (fun _ _ h => congrArg Subtype.val h))
  let T := B ∪ delay Γ L B
  let f := σ ∘ c
  have incl : T \ L ⊆ Y := by
    intro x hx
    obtain ⟨m,r⟩ := mem_sdiff.mp hx
    exact byl (mem_sdiff.mpr ⟨(mem_union.mp m).resolve_right (fun z => r ((at_delay _).mp z).1),r⟩)
  have gone := lost size _ large f σ surj (fun x hx => congrArg σ (agrees x hx)) T incl
  have live := cut Γ C T f o conn vt (card_pos.mp (by omega))
    (fun x hx y hy a => Subtype.ext (respect x hx y hy a))
  have cap : 44 * (Tᶜ.image f).card ≤ T.card + 44 := by
    by_cases ne : (Tᶜ.image f).card = 0
    · simp [ne]
    have l := Nat.mul_le_mul_right ((Tᶜ.image f).card-1) (show 44 ≤ C.card-1 by omega)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at l
    omega
  have := card_add_card_compl (Tᶜ.image f)
  have t : T.card ≤ B.card + (delay Γ L B).card := card_union_le _ _
  have u : S.card ≤ (S ∪ delay Γ L B).card := card_le_card subset_union_left
  have v : (delay Γ L B).card ≤ (S ∪ delay Γ L B).card := card_le_card subset_union_right
  omega

theorem select (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 45 ≤ C.card)
    (sp : graded9 L size Γ) (large : full9 L size b) :
    ∃ F, admissible Γ L F ∧ Mosaic.detects (encode b).range F := by
  have emp : admissible Γ L ∅ := by
    have en := supply vt C o.complete big sp
    exact ⟨by simp [full,level,(laws en).empty],by simp [separate]⟩
  obtain ⟨F,good,_,det⟩ := Mosaic.hall emp _ (enough b conn vt C o big sp large)
  exact ⟨F,good,det⟩



end
end Gillibert.Confluence.Loft
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Pack
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} {size : V → ℕ} {L : Finset V}

theorem credit (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) (p : ℕ) (hp : 10 ≤ p) :
    (81 - p) * M.card ≤ 9 * (tall size B p).card := by
  refine average Γ vt C (card_pos.mp (by omega)) M (tall size B p) _ _ ?_
  intro g
  let U := univ.filter (fun v => g v ∈ C)
  have complete : Complete Γ U := by
    intro x hx y hy ne
    exact g.map_adj_iff.mp (cl _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (g.injective.ne ne))
  have card : U.card = C.card := by
    apply card_bij (fun v _ => g v)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ he => g.injective he
    · intro w hw
      obtain ⟨v,rfl⟩ := g.surjective w
      exact ⟨v,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  let X := M.filter (fun v => g v ∈ C)
  have cap : (U ∩ L).card ≤ 9 := by
    have e : U ∩ L = U.filter (fun x => size x < 10) := by
      ext x
      simp only [mem_inter,mem_filter,sp.2 x]
    rw [e]
    exact Nat.le_of_lt_succ (sp.1 _ complete 10 (by decide))
  have few : X.card ≤ 9 := by
    apply le_trans _ cap
    apply card_le_card
    exact fun _ h => mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      sub (mem_filter.mp h).1⟩
  by_cases ne : X.Nonempty
  · obtain ⟨z,hz⟩ := ne
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hu : z ∈ U := mem_filter.mpr ⟨mem_univ _,hc⟩
    let W := (U \ L) \ B
    have one : W.card ≤ 1 := by
      by_contra! h
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp h
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
      obtain ⟨h₅,h₆⟩ := mem_sdiff.mp hy
      obtain ⟨h₇,h₈⟩ := mem_sdiff.mp h₅
      exact failed z hm x h₄ h₂ y h₈ h₆
        (complete _ h₃ _ hu (fun e => h₄ (e.symm ▸ sub hm)))
        (complete _ hu _ h₇ (fun e => h₈ (e ▸ sub hm))) (complete _ h₃ _ h₇ ne)
    let D := U.filter (fun v => size v < p)
    have capD : D.card < p := sp.1 U complete p hp
    have incl : U ⊆ W ∪ D ∪ (tall size B p).filter (fun v => g v ∈ C) := by
      intro v hv
      by_cases vd : size v < p
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv,vd⟩))
      by_cases vb : v ∈ B
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨vb,le_of_not_gt vd⟩,(mem_filter.mp hv).2⟩)
      have out : v ∉ L := fun e => vd ((sp.2 _ |>.mp e).trans_le hp)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,out⟩,vb⟩))
    have capU := (card_le_card incl).trans (card_union_le _ _)
    have := card_union_le W D
    change (81 - p) * X.card ≤ _
    rw [mul_comm 9]
    exact Nat.mul_le_mul (by omega) few
  · change (81 - p) * X.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp ne]

theorem paid (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) (M B : Finset V)
    (sub : M ⊆ L)
    (failed : ∀ z ∈ M, ∀ x ∉ L, x ∉ B → ∀ y ∉ L, y ∉ B →
      Γ.Adj x z → Γ.Adj z y → Γ.Adj x y → False) :
    410 * M.card ≤ totalCost size B := by
  rw [expand]
  have h := credit vt C cl big sp M B sub failed
  have := h 14 (by decide)
  have := h 18 (by decide)
  have := h 24 (by decide)
  have := h 33 (by decide)
  have := h 45 (by decide)
  have := h 62 (by decide)
  omega

end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General Gillibert.General.Route Gillibert.Clique
open Module Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {V A I : Type} [Fintype V] [DecidableEq V] {Γ : SimpleGraph V} {L : Finset V}
    {size : V → ℕ} (b : V → A) (W : Space (Tests A L)) (Y : Finset (Event Γ L))

theorem missed (ob : Obstruction b W Y)
    (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) :
    410 * (misses W).card ≤ totalCost size (blocked Y \ L) := by
  let M := (misses W).image Subtype.val
  have equal : M.card = (misses W).card := card_image_of_injective _ Subtype.val_injective
  have sub : M ⊆ L := by
    intro z hz
    obtain ⟨z,_,rfl⟩ := mem_image.mp hz
    exact z.property
  have fail : 410 * M.card ≤ totalCost size (blocked Y \ L) := by
    apply paid vt C cl big sp M _ sub
    intro z hz x xo xb y yo yb xz zy xy
    obtain ⟨z,hm,rfl⟩ := mem_image.mp hz
    obtain ⟨f,hf⟩ := (mem_misses W z).mp hm
    let e : Event Γ L := ⟨x,y,[],false,some z,xo,yo,by simp,by simp,
      xy.ne,by simp,by simpa using xy,by simp [xz,zy]⟩
    have xf : x ∉ blocked Y := fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)
    have yf : y ∉ blocked Y := fun h => yb (mem_sdiff.mpr ⟨h,yo⟩)
    exact hf ((ob e (clear Y e xf yf (by simp [e])) f.property).2 z rfl)
  omega

theorem stuck (vt : IsVertexTransitive Γ) (C : Finset V) (cl : Pack.Complete Γ C)
    (big : 81 ≤ C.card) (sp : Graded Γ L size) :
    410 * (stranded Y).card ≤ totalCost size (blocked Y \ L) := by
  have fail : 410 * (stranded Y).card ≤ totalCost size (blocked Y \ L) := by
    apply paid vt C cl big sp (stranded Y) _ (fun z hz => ((mem_stranded Y z).mp hz).1)
    intro z hz x xo xb y yo yb xz _ _
    exact ((mem_stranded Y z).mp hz).2 x xo (fun h => xb (mem_sdiff.mpr ⟨h,xo⟩)) xz
  omega


variable [Fintype A] [DecidableEq A]

theorem sufficient (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 81 ≤ C.card)
    (sp : Graded Γ L size) (large : Full L size b) :
    Conflict.Plenty (constraints (Γ := Γ) (L := L) b) Safe 2 := by
  intro W Y boundRank
  by_contra no
  have ob : Obstruction b W Y := by
    intro e ok
    by_contra bad
    exact no ⟨e,bad,ok⟩
  have pay := missed b W Y ob vt C o.complete big sp
  have low := stuck Y vt C o.complete big sp
  obtain ⟨c,agrees,respect⟩ := lifted b W Y ob
  let I := Set.range (profile W)
  let σ : A → I := Set.rangeFactorization (profile W)
  let _ : Fintype I := Fintype.ofFinite _
  have surj : Function.Surjective σ := Set.rangeFactorization_surjective
  have rank := dim W σ surj (fun _ _ h => congrArg Subtype.val h)
  let T := blocked Y ∪ stranded Y
  let f := σ ∘ c
  have incl : T \ L ⊆ blocked Y \ L := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp m).resolve_right (fun z => n ((mem_stranded _ _).mp z).1),n⟩
  have gone := dead size _ large f σ surj (fun x hx => congrArg σ (agrees x hx)) T incl
  have live := cut Γ C T f o conn vt (card_pos.mp (by omega))
    (fun x hx y hy a => Subtype.ext (respect x hx y hy a))
  have cap : 80 * (Tᶜ.image f).card ≤ T.card + 80 := by
    by_cases ne : (Tᶜ.image f).card = 0
    · simp [ne]
    have l := Nat.mul_le_mul_right ((Tᶜ.image f).card-1) (show 80 ≤ C.card-1 by omega)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at l
    omega
  have := card_add_card_compl (Tᶜ.image f)
  have := few Y
  have := small Y
  have t : T.card ≤ (blocked Y).card + (stranded Y).card := card_union_le _ _
  omega

theorem many (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 81 ≤ C.card) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have : Nonempty V := ⟨v⟩
  obtain ⟨A,ft,ne,de,L,s,b,sp,rooms,large⟩ := graded Γ C o.complete big
  exact Route.construct b rooms (sufficient b conn vt C o big sp large)


end
end Gillibert.Reach
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G}

/-- Subgroup contained in every vertex stabilizer. -/
def common (S : Set G) : Subgroup G := ⨅ s : S, Subgroup.zpowers (s : G)

theorem common_le (s : S) : common S ≤ Subgroup.zpowers (s : G) :=
  iInf_le (fun u : S => Subgroup.zpowers (u : G)) s

theorem common_central (hc : (gGraph G S).Connected) : common S ≤ Subgroup.center G := by
  intro k hk
  let C := Subgroup.centralizer ({k} : Set G)
  have incl : Subgroup.closure S ≤ C := by
    apply (Subgroup.closure_le C).mpr
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain rfl : y = k := hy
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (common_le (⟨x,hx⟩ : S) hk)
    change x ^ (i : ℤ) = y at hi
    rw [← hi]
    exact (Commute.refl x).zpow_left i
  rw [Core.generates hc] at incl
  exact Subgroup.mem_center_iff.mpr fun x =>
    (Subgroup.mem_centralizer_iff.mp (incl (show x ∈ (⊤ : Subgroup G) by trivial)) k rfl).symm

theorem common_normal (hc : (gGraph G S).Connected) : (common S).Normal := by
  constructor
  intro n hn g
  rw [Subgroup.mem_center_iff.mp (common_central hc hn) g, mul_inv_cancel_right]
  exact hn

variable {f : G →* H}

theorem image_zpowers (a x : G) (hk : f.ker ≤ Subgroup.zpowers a) :
    f x ∈ Subgroup.zpowers (f a) ↔ x ∈ Subgroup.zpowers a := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp hx
    have mem : x * (a^i)⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi, mul_inv_cancel]
    simpa using (Subgroup.zpowers a).mul_mem (hk mem)
      ((Subgroup.zpowers a).zpow_mem (Subgroup.mem_zpowers a) i)
  · intro hx
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, (map_zpow f _ _).symm⟩

theorem common_image_bot (surj : Function.Surjective f) (ker : f.ker = common S) :
    common (f '' S) = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨y,rfl⟩ := surj x
  apply MonoidHom.mem_ker.mp
  rw [ker]
  apply Subgroup.mem_iInf.mpr
  intro s
  apply (image_zpowers _ _ (ker.le.trans (common_le s))).mp
  exact common_le (⟨f s, Set.mem_image_of_mem f s.2⟩ : f '' S) hx

def tagMap (f : G →* H) (s : S) : f '' S := ⟨f s, Set.mem_image_of_mem f s.2⟩

noncomputable def vertexMap (f : G →* H) (v : Vertex G S) : Vertex H (f '' S) :=
  point (tagMap f v.1) (f (pt_covers v).choose)

theorem point_image_iff (ker : f.ker ≤ common S) (s : S) (x y : G) :
    point (tagMap f s) (f x) = point (tagMap f s) (f y) ↔ point s x = point s y := by
  rw [pt_eq, pt_eq, ← map_inv, ← map_mul]
  exact image_zpowers _ _ (ker.trans (common_le s))

theorem vertexMap_point (ker : f.ker ≤ common S) (s : S) (x : G) :
    vertexMap f (point s x) = point (tagMap f s) (f x) :=
  (point_image_iff ker _ _ _).mpr (pt_covers (point s x)).choose_spec

theorem vertex_as_point (v : Vertex G S) : ∃ s : S, ∃ x, point s x = v := ⟨v.1,pt_covers v⟩

theorem vertexMap_bijective (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) : Function.Bijective (vertexMap (S := S) f) := by
  constructor
  · intro v w h
    obtain ⟨s,x,rfl⟩ := vertex_as_point v
    obtain ⟨t,y,rfl⟩ := vertex_as_point w
    rw [vertexMap_point ker, vertexMap_point ker] at h
    have eq : s = t := Subtype.ext (inj s.2 t.2
      (congrArg (fun z : Vertex H (f '' S) => z.1.val) h))
    subst t
    exact (point_image_iff ker _ _ _).mp h
  · intro v
    obtain ⟨⟨_,u,hu,rfl⟩,x,rfl⟩ := vertex_as_point v
    obtain ⟨y,rfl⟩ := surj x
    exact ⟨point (⟨u,hu⟩ : S) y,vertexMap_point ker _ _⟩

theorem adj_iff_points (v w : Vertex G S) :
    (gGraph G S).Adj v w ↔
      v.1 ≠ w.1 ∧ ∃ x, point v.1 x = v ∧ point w.1 x = w := by
  change (_ ∧ ∃ _, _ ∧ _) ↔ _
  simp only [Core.pt_rep_iff]

theorem vertexMap_adj (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) (v w : Vertex G S) :
    (gGraph H (f '' S)).Adj (vertexMap f v) (vertexMap f w) ↔ (gGraph G S).Adj v w := by
  rw [adj_iff_points, adj_iff_points]
  change (tagMap f v.1 ≠ tagMap f w.1 ∧ ∃ x, point (tagMap f v.1) x = vertexMap f v ∧
    point (tagMap f w.1) x = vertexMap f w) ↔ _
  have b := vertexMap_bijective ker surj inj
  constructor
  · rintro ⟨hne,x,hv,hw⟩
    obtain ⟨y,rfl⟩ := surj x
    rw [← vertexMap_point ker] at hv hw
    exact ⟨fun h => hne (congrArg (tagMap f) h),y,b.1 hv,b.1 hw⟩
  · rintro ⟨hne,x,hv,hw⟩
    refine ⟨fun h => hne (Subtype.ext (inj v.1.2 w.1.2 (congrArg Subtype.val h))),f x,?_⟩
    rw [← vertexMap_point ker, ← vertexMap_point ker, hv, hw]
    simp

noncomputable def imageIso (ker : f.ker ≤ common S) (surj : Function.Surjective f)
    (inj : Set.InjOn f S) : gGraph G S ≃g gGraph H (f '' S) :=
  ⟨Equiv.ofBijective _ (vertexMap_bijective ker surj inj), fun {_ _} => vertexMap_adj ker surj inj _ _⟩

theorem vt_transport {V W : Type} {Γ : SimpleGraph V} {Δ : SimpleGraph W}
    (iso : Γ ≃g Δ) (vt : IsVertexTransitive Γ) : IsVertexTransitive Δ := by
  intro x y
  obtain ⟨φ,h⟩ := vt (iso.symm x) (iso.symm y)
  exact ⟨(iso.symm.trans φ).trans iso, by simpa using congrArg iso h⟩

theorem trace_transport {V W : Type} [DecidableEq V] [DecidableEq W]
    {Γ : SimpleGraph V} {Δ : SimpleGraph W} (iso : Γ ≃g Δ)
    (ht : ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ (u v : W) (p : Δ.Walk u v), p.IsHamiltonian := by
  obtain ⟨u,v,p,hp⟩ := ht
  exact ⟨iso u, iso v,p.map iso.toHom,hp.map _ iso.toEquiv.bijective⟩





end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G H : Type} [Group G] [Group H] {S : Set G} {f : G →* H}

theorem powers_eq_of_image_eq (ker : f.ker ≤ common S) (s t : S)
    (h : f s = f t) :
    Subgroup.zpowers (s : G) = Subgroup.zpowers (t : G) := by
  ext x
  rw [← image_zpowers _ _ (ker.trans (common_le s)),
    ← image_zpowers _ _ (ker.trans (common_le t)), h]

theorem injOn_tags (ker : f.ker ≤ common S)
    (distinct : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) : Set.InjOn f S := by
  intro a ha b hb h
  exact congrArg Subtype.val (distinct (powers_eq_of_image_eq ker ⟨a,ha⟩ ⟨b,hb⟩ h))

/-- Quotient transfer when tags stay distinct. The graph on their image has trivial common core. -/
theorem reduced_transfer (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (ker : f.ker = common S)
    (surj : Function.Surjective f) (inj : Set.InjOn f S)
    (solve : (gGraph H (f '' S)).Connected → IsVertexTransitive (gGraph H (f '' S)) →
      common (f '' S) = ⊥ →
      ∃ (u v : Vertex H (f '' S)) (p : (gGraph H (f '' S)).Walk u v), p.IsHamiltonian) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let e := imageIso ker.le surj inj
  exact trace_transport e.symm (solve (e.connected_iff.mp hc)
    (vt_transport e vt) (common_image_bot surj ker))

theorem common_two_eq (s t : S) (all : ∀ u : S, u = s ∨ u = t) :
    common S = Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) := by
  refine le_antisymm (le_inf (common_le s) (common_le t)) ?_
  apply le_iInf
  intro u
  rcases all u with h|h
  · rw [h]; exact inf_le_left
  · rw [h]; exact inf_le_right

/-- The non-complete two-tag case reduces to edge-regular cyclic stabilizers. -/
def DisjointPairs : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (S : Set G),
    (gGraph G S).Connected → IsVertexTransitive (gGraph G S) →
    ∀ s t : S, s ≠ t → (∀ u : S, u = s ∨ u = t) →
    Subgroup.zpowers (s : G) ⊓ Subgroup.zpowers (t : G) = ⊥ →
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian

theorem path_of_disjoint_pairs [Finite G] (solve : DisjointPairs)
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (s t : S) (hne : s ≠ t) (all : ∀ u : S, u = s ∨ u = t) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := common_normal hc
  let q := QuotientGroup.mk' (common S)
  have ker : q.ker = common S := QuotientGroup.ker_mk' _
  by_cases same : q s = q t
  · have eq := powers_eq_of_image_eq ker.le s t same
    exact Core.path_of_two_permuting hc vt s t hne all (by rw [eq])
  have inj : Set.InjOn q S := by
    intro x hx y hy h
    have hu := all (⟨x,hx⟩ : S)
    have hv := all (⟨y,hy⟩ : S)
    change q (⟨x,hx⟩ : S).val = q (⟨y,hy⟩ : S).val at h
    rcases hu with hs|hs <;> rcases hv with ht|ht <;> rw [hs,ht] at h
    · exact congrArg Subtype.val (hs.trans ht.symm)
    · exact (same h).elim
    · exact (same h.symm).elim
    · exact congrArg Subtype.val (hs.trans ht.symm)
  apply reduced_transfer hc vt ker (QuotientGroup.mk'_surjective _) inj
  intro hc' vt' bot
  let u := tagMap q s
  let v := tagMap q t
  have ne : u ≠ v := fun e => same (congrArg Subtype.val e)
  have all' : ∀ a : q '' S, a = u ∨ a = v := by
    rintro ⟨_,x,hx,rfl⟩
    rcases all ⟨x,hx⟩ with e|e
    · exact Or.inl (congrArg (tagMap q) e)
    · exact Or.inr (congrArg (tagMap q) e)
  rw [common_two_eq u v all'] at bot
  exact solve _ _ hc' vt' u v ne all' bot



end Gillibert.Two
end

section
/-! # The common core of a three-tag system

For three tags, regularity forces the orders of the pairwise intersections
to agree. Since each pair lies in a fixed cyclic subgroup, the intersections
themselves agree. Thus factoring out the common central subgroup makes
the underlying triple system linear. -/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def shell (a b : S) : Set (Vertex G S) :=
  Set.range fun x : Subgroup.zpowers (a : G) => point b x

theorem shell_size (a b : S) :
    Nat.card ↥(Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G)) * (shell a b).ncard =
      orderOf (a : G) := by
  let A := Subgroup.zpowers (a : G)
  let B := Subgroup.zpowers (b : G)
  let K := A ⊓ B
  let r (v : shell a b) : A := v.property.choose
  have rep (v : shell a b) : point b (r v) = v.val := v.property.choose_spec
  let f (z : K × shell a b) : A := ⟨z.1.val * (r z.2).val,A.mul_mem z.1.property.1 (r z.2).2⟩
  have tag (z : K × shell a b) : point b (f z) = z.2.val := by
    rw [← rep z.2,eq_comm,pt_eq]
    change z.1.val * (r z.2).val * (r z.2).val⁻¹ ∈ B
    rw [mul_inv_cancel_right]
    exact z.1.property.2
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,v⟩ ⟨y,w⟩ h
      have eq : v = w := Subtype.ext ((tag (x,v)).symm.trans
        ((congrArg (fun z : A => point b z.val) h).trans (tag (y,w))))
      subst w
      exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h))) rfl
    · intro x
      let v : shell a b := ⟨point b x,⟨x,rfl⟩⟩
      have hx : x.val * (r v).val⁻¹ ∈ K :=
        ⟨A.mul_mem x.property (A.inv_mem (r v).property),(pt_eq b _ _).mp (rep v)⟩
      exact ⟨(⟨_,hx⟩,v),Subtype.ext (inv_mul_cancel_right _ _)⟩
  have eq := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_prod] at eq
  exact eq.trans (Nat.card_zpowers _)

variable [Finite G]

theorem shell_swap (vt : IsVertexTransitive (gGraph G S)) (a b : S) :
    (shell a b).ncard = (shell b a).ncard := by
  have eq := shell_size b a
  rw [inf_comm] at eq
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos
    ((shell_size a b).trans ((equal_orders vt a b).trans eq.symm))

theorem shell_sum (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c) :
    ((gGraph G S).neighborSet (point a 1)).ncard = (shell a b).ncard + (shell a c).ncard := by
  have := finite_vertex (S := S)
  have incl (u : S) (hne : a ≠ u) : shell a u ⊆ (gGraph G S).neighborSet (point a 1) := by
    rintro _ ⟨x,rfl⟩
    have eq : point a 1 = point a x := (pt_eq _ _ _).mpr (by simp)
    rw [eq]
    exact adj_pt a u x hne
  have eq : (gGraph G S).neighborSet (point a 1) = shell a b ∪ shell a c := by
    refine Set.Subset.antisymm ?_ (Set.union_subset (incl b ab) (incl c ac))
    intro v hv
    obtain ⟨hne,x,hx,hv⟩ := (adj_iff_points _ _).mp hv
    have h : x ∈ Subgroup.zpowers (a : G) := by
      have h := (pt_eq a 1 x).mp hx.symm
      simpa using h
    rcases all v.1 with h'|h'|h'
    · exact (hne h'.symm).elim
    · exact Or.inl ⟨⟨x,h⟩,by rw [← h']; exact hv⟩
    · exact Or.inr ⟨⟨x,h⟩,by rw [← h']; exact hv⟩
  have dis : Disjoint (shell a b) (shell a c) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact bc (congrArg Sigma.fst h.symm)
  rw [eq,Set.ncard_union_eq dis]

theorem shell_same (vt : IsVertexTransitive (gGraph G S)) (a b c : S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (all : ∀ s : S, s = a ∨ s = b ∨ s = c) :
    (shell a b).ncard = (shell a c).ncard := by
  have e := shell_sum b a c ab.symm bc ac (by intro s; specialize all s; tauto)
  have f := shell_sum c a b ac.symm bc.symm ab (by intro s; specialize all s; tauto)
  rw [shell_swap vt b a] at e
  rw [shell_swap vt c a,shell_swap vt c b] at f
  obtain ⟨g,hg⟩ := vt (point b 1) (point c 1)
  have same := Nat.card_congr (g.mapNeighborSet (point b 1))
  rw [hg,Nat.card_coe_set_eq,Nat.card_coe_set_eq] at same
  omega

end
end Gillibert.General.Tri
end

section
/-! # Reduction of three tags to disjoint cyclic subgroups -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G}

theorem unique_subgroup {A H K : Subgroup G} [IsCyclic A]
    (ha : H ≤ A) (ka : K ≤ A) (size : Nat.card H = Nat.card K) : H = K := by
  let _ := Fintype.ofFinite A
  let R := Finset.univ.filter (fun x : A => x ^ Nat.card K = 1)
  have incl (Q : Subgroup G) (h : Q ≤ A) (e : Nat.card Q = Nat.card K)
      (x : Q) : (⟨x.val,h x.property⟩ : A) ∈ R := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext ?_⟩
    rw [← e]
    exact congrArg (fun q : Q => q.val) (pow_card_eq_one' (x := x))
  let f (z : K) : ↥R := ⟨_,incl K ka rfl z⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : ↥R => z.val.val) h)
  have le : Nat.card ↥R ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Nat.card_le_card_of_injective f inj) le⟩).2
  apply Subgroup.eq_of_le_of_card_ge _ size.ge
  intro x hx
  obtain ⟨y,hy⟩ := surj ⟨_,incl H ha size ⟨x,hx⟩⟩
  have eq : y.val = x := congrArg (fun z : ↥R => z.val.val) hy
  exact eq ▸ y.property

theorem third {T : Type} [Finite T] (three : Nat.card T = 3) (a b : T) (ab : a ≠ b) :
    ∃ c : T, a ≠ c ∧ b ≠ c ∧ ∀ s : T, s = a ∨ s = b ∨ s = c := by
  let _ := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card] at three
  have pair : ({a,b} : Finset T).card = 2 := by simp [ab]
  have h : ∃ c : T, c ∉ ({a,b} : Finset T) := by
    by_contra! h
    have := Finset.card_le_card (show Finset.univ ⊆ ({a,b} : Finset T) from fun i _ => h i)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨c,hc⟩ := h
  have all := Finset.eq_of_subset_of_card_le (Finset.subset_univ (insert c ({a,b} : Finset T)))
    (by rw [Finset.card_univ,Finset.card_insert_of_notMem hc,pair,three])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  refine ⟨c,Ne.symm hc.1,Ne.symm hc.2,?_⟩
  intro s
  have h := Finset.mem_univ s
  rw [← all] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  tauto

theorem intersection (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (a b : S) (ab : a ≠ b) :
    Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (b : G) = common S := by
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  have eq := shell_size a c
  rw [← shell_same vt a b c ab ac bc all] at eq
  have : Nonempty (shell a b) := ⟨⟨point b 1,⟨1,rfl⟩⟩⟩
  have h := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := ↥(shell a b)))
    ((shell_size a b).trans eq.symm)
  have same := unique_subgroup inf_le_left inf_le_left h
  refine le_antisymm (le_iInf ?_) (le_inf (common_le a) (common_le b))
  intro t
  rcases all t with rfl|rfl|rfl
  · exact inf_le_left
  · exact inf_le_right
  · rw [same]
    exact inf_le_right

theorem reduced (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (three : Nat.card S = 3) (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (T : Set H),
      Nat.card T = 3 ∧
      (∀ a b : T, a ≠ b → Subgroup.zpowers (a : H) ⊓ Subgroup.zpowers (b : H) = ⊥) ∧
      Nonempty (gGraph G S ≃g gGraph H T) := by
  have := common_normal hc
  let q := QuotientGroup.mk' (common S)
  have ker : q.ker = common S := QuotientGroup.ker_mk' _
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have qi := injOn_tags ker.le inj
  let e := imageIso ker.le surj qi
  have h : Nat.card (q '' S) = 3 := qi.ncard_image.trans three
  exact ⟨_,inferInstance,inferInstance,q '' S,h,
    fun a b ne => (intersection (vt_transport e vt) h a b ne).trans (common_image_bot surj ker),
    ⟨e⟩⟩


end
end Gillibert.General.Tri
end

section
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_coset [Fintype G] (s : S) (c : Cycles (s : G)) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) = c).card =
      orderOf (s : G) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Nat.card_zpowers]
  let A := Subgroup.zpowers (s : G)
  let _ := Fintype.ofFinite A
  change _ = Nat.card A
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have h (x : G) : (Quotient.mk _ x : Cycles (s:G)) = Quotient.mk _ z ↔ x*z⁻¹ ∈ A :=
    by rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]
  refine card_bij' (fun x hx => (⟨x*z⁻¹,(h x).mp (mem_filter.mp hx).2⟩ : A))
    (fun a _ => a.val*z) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by rw [mul_inv_cancel_right]; exact a.2)⟩
  · intro x _
    exact inv_mul_cancel_right _ _
  · intro a _
    exact Subtype.ext (mul_inv_cancel_right _ _)

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  let _ := Fintype.ofFinite (Cycles (s : G))
  let p := fun x : G => (Quotient.mk _ x : Cycles (s:G))
  rw [card_filter,← sum_fiberwise _ p]
  calc
    _ = ∑ c : Cycles (s : G), if c ∈ D then orderOf (s : G) else 0 := by
      apply sum_congr rfl
      intro c _
      have h : ∑ x ∈ univ.filter (fun x => p x = c), (if p x ∈ D then 1 else 0) =
          ∑ _x ∈ univ.filter (fun x => p x = c), (if c ∈ D then (1:ℕ) else 0) :=
        sum_congr rfl fun x hx => if_congr (by rw [(mem_filter.mp hx).2]) rfl rfl
      rw [h,sum_const,show (univ.filter fun x => p x = c).card = _ from count_coset s c]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) ≃ Cycles (t : G), ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  let R (c : Cycles (s:G)) (d : Cycles (t:G)) :=
    ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
  have pos := orderOf_pos (s : G)
  have hc : Nat.card (Cycles (s:G)) = Nat.card (Cycles (t:G)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [General.classes_mul_order,eq,General.classes_mul_order]
  suffices ∃ f, Function.Injective f ∧ ∀ x, R x (f x) by
    obtain ⟨f,inj,hf⟩ := this
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩),hf⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro D
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← count_layer s D,eq,← count_layer t]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

theorem layer_permutation [Finite G] (σ : Equiv.Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) (ne : ∀ s, σ s ≠ s) :
    ∃ f : Equiv.Perm (Vertex G S), ∀ v, (f v).1 = σ v.1 ∧ (gGraph G S).Adj v (f v) := by
  choose e he using fun s : S => layer_matching s (σ s) (ord s)
  refine ⟨Equiv.sigmaCongr σ e,?_⟩
  rintro ⟨s,c⟩
  exact ⟨rfl,(ne s).symm,he s c⟩


end Gillibert.Core
end

section
/- A directed version of the maximal-trail argument, allowing multiple edges and loops.
   Labels E have tails l, and the head map is a permutation of the tail map. -/
namespace Gillibert.Core.Directed
open scoped Classical
open Finset
variable {E A : Type} {l r : E → A} {x y z : A} {e : E} {s t : List E}

inductive Trail (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trail l r x x []
  | cons (e : E) {y : A} {s : List E} :
      Trail l r (r e) y s → Trail l r (l e) y (e :: s)

theorem Trail.append (p : Trail l r x y s) (q : Trail l r y z t) :
    Trail l r x z (s ++ t) := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Trail.split (p : Trail l r x y s) (h : e ∈ s) :
    ∃ a b, s = a ++ e::b ∧ Trail l r x (l e) a ∧ Trail l r (r e) y b := by
  induction p with
  | nil => simp at h
  | @cons i y s step ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨[],s,rfl,.nil _,step⟩
    · obtain ⟨a,b,eq,h₁,h₂⟩ := ih hs
      exact ⟨i::a,b,by rw [eq]; rfl,.cons _ h₁,h₂⟩

theorem Trail.boundary [DecidableEq E] (p : Trail l r x y s)
    (nd : s.Nodup) (f : A → ℤ) :
    ∑ e ∈ s.toFinset, (f (l e) - f (r e)) = f x - f y := by
  induction p with
  | nil => simp
  | @cons i y s _ ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),ih hs]
    abel

theorem Trail.first (h : Trail l r x y (e :: s)) : x = l e := by
  cases h
  rfl

theorem Trail.chain (p : Trail l r x y s) :
    s.IsChain (fun i j => r i = l j) := by
  induction p with
  | nil => simp
  | @cons i y s step ih =>
    cases s with
    | nil => simp
    | cons j u =>
      apply List.isChain_cons_cons.mpr
      exact ⟨step.first,ih⟩

theorem euler [Finite E] [Nonempty E] (l r : E → A)
    (balanced : ∃ f : Equiv.Perm E, ∀ e, l (f e) = r e)
    (linked : ∀ U : Set A, (∃ i, r i ∈ U) →
      (∀ i, r i ∈ U → l i ∈ U) → ∀ i, r i ∈ U) :
    ∃ s : List E, s.Nodup ∧ (∀ i, i ∈ s) ∧ s.IsChain (fun i j => r i = l j) := by
  let _ := Fintype.ofFinite E
  let T := {t : Finset E // ∃ x y s, Trail l r x y s ∧ s.Nodup ∧ s.toFinset = t}
  let i₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l i₀,l i₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨t,mt⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,tr,nd,eq⟩ := t.property
  have incoming : ∀ {a b u}, Trail l r a b u → s.Perm u →
      ∀ i, r i = a → i ∈ s := by
    intro a b u p perm i h
    subst a
    by_contra miss
    have nd' := List.nodup_cons.mpr ⟨show i ∉ u from fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩
    have le := mt ⟨_,_,_,_,.cons i p,nd',rfl⟩
    change (i::u).toFinset.card ≤ t.val.card at le
    rw [← eq,List.toFinset_card_of_nodup nd',List.toFinset_card_of_nodup nd,
        List.length_cons,perm.length_eq] at le
    omega
  have closes : x = y := by
    by_contra ne
    let f : A → ℤ := fun a => if a=x then 1 else 0
    have le : ∑ i ∈ s.toFinset, (f (l i) - f (r i)) ≤
        ∑ i, (f (l i) - f (r i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ h
      have hn : r i ≠ x := fun e => h (List.mem_toFinset.mpr (incoming tr (.refl _) i e))
      simp [f,hn]; split <;> decide
    obtain ⟨σ,hσ⟩ := balanced
    have same := Equiv.sum_comp σ (fun i => f (l i))
    simp only [hσ] at same
    rw [tr.boundary nd,Finset.sum_sub_distrib,same,sub_self] at le
    simp [f,Ne.symm ne] at le
  subst y
  let U := {a | ∃ u, Trail l r a a u ∧ s.Perm u}
  have back (i : E) (h : r i ∈ U) : i ∈ s := by
    obtain ⟨u,p,perm⟩ := h
    exact incoming p perm i rfl
  have stable (i : E) (h : r i ∈ U) : l i ∈ U := by
    obtain ⟨a,b,e,p,q⟩ := tr.split (back i h)
    exact ⟨(i::b) ++ a,(Trail.cons i q).append p,by rw [e]; exact List.perm_append_comm⟩
  have seed : ∃ i, r i ∈ U := by
    cases s with
    | nil =>
      have le := mt ⟨_,_,_,[i₀],.cons i₀ (.nil _),by simp,rfl⟩
      change [i₀].toFinset.card ≤ t.val.card at le
      simp [← eq] at le
    | cons i p =>
      obtain ⟨σ,hσ⟩ := balanced
      refine ⟨σ.symm i,?_⟩
      rw [← hσ, σ.apply_symm_apply]
      rw [← tr.first]
      exact ⟨_,tr,.refl _⟩
  exact ⟨s,nd,fun i => back i (linked U seed stable i),tr.chain⟩

end Gillibert.Core.Directed
end

section
/- An interchangeable class of departures forms a complete bipartite graph
with its set of matched arrivals. Collapse each such class to a node,
then use the vertices of the original graph as arcs of a directed tour. -/
open scoped Classical
namespace Gillibert.Core
variable {V : Type} [Finite V]

theorem stable_iff (f : Equiv.Perm V) (P : V → Prop)
    (step : ∀ v, P (f v) → P v) (v : V) : P v ↔ P (f v) := by
  refine ⟨fun h => ?_,step v⟩
  let g : Subtype P → Subtype P := fun u => ⟨f.symm u.1, step _ (by simpa using u.2)⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.symm.injective
    (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective inj ⟨v,h⟩
  have e : f.symm w = v := congrArg Subtype.val hw
  rw [← e,f.apply_symm_apply]
  exact w.property

theorem switch_path [DecidableEq V] {A : Type} [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let l := fun v => c (f.symm v)
  have link : ∀ U : Set A, (∃ i, c i ∈ U) →
      (∀ i, c i ∈ U → l i ∈ U) → ∀ i, c i ∈ U := by
    rintro U ⟨i,hi⟩ back j
    let P := fun k => c k ∈ U
    refine linked P (stable_iff f P ?_) (fun x y e => by simp [P,e]) i j hi
    intro k hk
    simpa [l] using back (f k) hk
  obtain ⟨s,nd,all,chain⟩ := Directed.euler l c ⟨f,fun v => by simp [l]⟩ link
  refine path_of_order s ?_ (chain.imp ?_) nd all
  · intro e
    simpa [e] using all (Classical.arbitrary V)
  · intro i j h
    simpa using edge i (f.symm j) h


end Gillibert.Core
end

section
/- A cyclic schedule of layers works if all transitions but possibly one
are unions of complete bipartite components. The final arbitrary matching
does not break connectivity. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem square_of_permute {v w u q : Vertex G S} (e : v.1 = u.1) (e' : w.1 = q.1)
    (perm : (Subgroup.zpowers (v.1 : G) : Set G) * (Subgroup.zpowers (w.1 : G) : Set G) =
      (Subgroup.zpowers (w.1 : G) : Set G) * (Subgroup.zpowers (v.1 : G) : Set G))
    (vw : (gGraph G S).Adj v w) (uw : (gGraph G S).Adj u w) (uq : (gGraph G S).Adj u q) :
    (gGraph G S).Adj v q := by
  obtain ⟨ne,x,hvx,hwx⟩ := vw
  obtain ⟨_,y,huy,hwy⟩ := uw
  obtain ⟨_,z,huz,hqz⟩ := uq
  have a : z*y⁻¹ ∈ Subgroup.zpowers (v.1:G) := by
    rw [e]
    exact (pt_eq _ _ _).mp (((pt_rep_iff u _).mpr huy).trans
      ((pt_rep_iff u _).mpr huz).symm)
  have b : y*x⁻¹ ∈ Subgroup.zpowers (w.1:G) := (pt_eq _ _ _).mp
    (((pt_rep_iff w _).mpr hwx).trans ((pt_rep_iff w _).mpr hwy).symm)
  have ab : z*x⁻¹ ∈ (Subgroup.zpowers (q.1:G) : Set G) * (Subgroup.zpowers (v.1:G) : Set G) := by
    rw [← e',← perm]
    exact ⟨_,a,_,b,by group⟩
  have h := (adj_product v.1 q.1 x z).mpr ⟨e' ▸ ne,ab⟩
  rwa [(pt_rep_iff v _).mpr hvx,(pt_rep_iff q _).mpr hqz] at h

theorem ignore_one {T : Type} [Finite T] {σ : Equiv.Perm T}
    (cyc : σ.IsCycleOn Set.univ) (b : T) (P : T → Prop)
    (step : ∀ t, t ≠ b → (P t ↔ P (σ t))) (s t : T) : P s ↔ P t := by
  have all (r : T) : P r ↔ P (σ r) := by
    by_cases h : P b
    · exact stable_iff σ P (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).mpr hx) r
    · apply not_iff_not.mp
      exact stable_iff σ (fun v => ¬P v) (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).not.mpr hx) r
  obtain ⟨n,rfl⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ s) (Set.mem_univ t)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (all _)

theorem at_witness (P : Vertex G S → Prop)
    (same : ∀ x : G, ∀ s t : S, P (point s x) ↔ P (point t x))
    (hc : (gGraph G S).Connected) (v w : Vertex G S) (hv : P v) : P w := by
  have h := hc.preconnected v w
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hv
  | @tail a b _ adj ih =>
    obtain ⟨_,x,ha,hb⟩ := adj
    have e := same x a.1 b.1
    rw [(pt_rep_iff a _).mpr ha,(pt_rep_iff b _).mpr hb] at e
    exact e.mp ih

theorem path_of_schedule [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) (b : S)
    (perm : ∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  obtain ⟨f,hf⟩ := layer_permutation σ (fun s => General.equal_orders vt s (σ s)) ne
  let c (v : Vertex G S) := {w | w.1 = σ v.1 ∧ (gGraph G S).Adj v w}
  have sub (v u w : Vertex G S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    intro q hq
    refine ⟨e.symm ▸ hq.1,square_of_permute e (h.1.trans (by rw [e]; exact hq.1.symm))
      ?_ h.2 k.2 hq.2⟩
    rw [h.1]
    exact perm _ good
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color
  refine at_witness P ?_ hc
  intro x
  apply ignore_one cyc b
  intro s good
  let v := point s x
  let w := point (σ s) x
  let u := f.symm w
  have hw : w ∈ c v := ⟨rfl,adj_pt s (σ s) x (ne s).symm⟩
  have hw' : w ∈ c u := by
    have hu : f u ∈ c u := hf _
    rwa [show f u = w from f.apply_symm_apply w] at hu
  have e : v.1 = u.1 := σ.injective (hw.1.symm.trans hw'.1)
  have eq := Set.Subset.antisymm (sub u v w e.symm (e ▸ good) hw' hw) (sub v u w e good hw hw')
  have := (color v u eq).trans (matchP u)
  rwa [show f u = w from f.apply_symm_apply w] at this

theorem path_of_permute [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (perm : ∀ s t : S, (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact path_of_schedule hc vt σ cyc (Classical.arbitrary _) fun s _ => perm s _

theorem path_of_comm [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (comm : ∀ x y : G, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_permute hc vt
  intro s t
  ext x
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,comm _ _⟩


end Gillibert.Core
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def shift (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
/-! # Right translations and the sizes of the two parts of a neighborhood -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def nbr (b : S) (x : Vertex G S) : Set (Vertex G S) :=
  {y | y.1 = b ∧ (gGraph G S).Adj x y}

def Permute (a b : S) : Prop :=
  (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (b : G) : Set G) =
  (Subgroup.zpowers (b : G) : Set G) * (Subgroup.zpowers (a : G) : Set G)

theorem Permute.symm {a b : S} (p : Permute a b) : Permute b a := Eq.symm p

theorem translate_point (g : G) (s : S) (x : G) :
    Clique.translate g (point s x) = point s (x*g) :=
  (Clique.translate_hit g (v := point s x) (x := x) rfl).symm

theorem translate_adj (g : G) (x y : Vertex G S) :
    (gGraph G S).Adj (Clique.translate g x) (Clique.translate g y) ↔ (gGraph G S).Adj x y := by
  obtain ⟨s,u,rfl⟩ := vertex_as_point x
  obtain ⟨t,v,rfl⟩ := vertex_as_point y
  rw [translate_point,translate_point,Core.adj_product,Core.adj_product]
  simp only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

def move (g : G) : gGraph G S ≃g gGraph G S where
  toFun := Clique.translate g
  invFun := Clique.translate g⁻¹
  left_inv := by
    intro x
    obtain ⟨s,u,rfl⟩ := vertex_as_point x
    rw [translate_point,translate_point,mul_inv_cancel_right]
  right_inv := by
    intro x
    obtain ⟨s,u,rfl⟩ := vertex_as_point x
    rw [translate_point,translate_point,inv_mul_cancel_right]
  map_rel_iff' := translate_adj g _ _

theorem move_point (g : G) (s : S) (x : G) :
    move g (point s x) = point s (x*g) := translate_point _ _ _

theorem move_tag (g : G) (x : Vertex G S) : (move g x).1 = x.1 := rfl

theorem move_to (x y : Vertex G S) (eq : x.1 = y.1) : ∃ g : G, move g x = y := by
  obtain ⟨u,hu⟩ := pt_covers x
  obtain ⟨v,hv⟩ := pt_covers y
  exact ⟨u⁻¹*v,by rw [← hu,move_point,mul_inv_cancel_left,eq,hv]⟩

theorem move_nbr (g : G) (x : Vertex G S) (b : S) :
    nbr b (move g x) = move g '' (nbr b x) := by
  ext y
  obtain ⟨v,rfl⟩ := (move g).surjective y
  simp only [Set.mem_image,(move g).injective.eq_iff,exists_eq_right]
  exact and_congr Iff.rfl (move g).map_adj_iff

theorem shell_eq (a b : S) (ab : a ≠ b) : shell a b = nbr b (point a 1) := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    have eq : point a 1 = point a x := (pt_eq _ _ _).mpr (by simp)
    exact ⟨rfl,eq.symm ▸ adj_pt a b x ab⟩
  · rintro ⟨tag,h⟩
    obtain ⟨_,x,hx,hv⟩ := (adj_iff_points _ _).mp h
    have h : x ∈ Subgroup.zpowers (a : G) := by simpa using (pt_eq a 1 x).mp hx.symm
    exact ⟨⟨x,h⟩,by rw [← tag]; exact hv⟩

structure Frame (a b c : S) (r : ℕ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  all : ∀ s : S, s = a ∨ s = b ∨ s = c
  size : ∀ (t : S) (v : Vertex G S), v.1 ≠ t → (nbr t v).ncard = r

variable [Finite G]

theorem frame (vt : IsVertexTransitive (gGraph G S)) (three : Nat.card S = 3)
    (a b : S) (ab : a ≠ b) : ∃ c r, Frame a b c r := by
  obtain ⟨c,ac,bc,all⟩ := third three a b ab
  refine ⟨c,(shell a b).ncard,ab,ac,bc,all,?_⟩
  intro t v ne
  obtain ⟨g,hg⟩ := move_to (point v.1 1) v rfl
  have eq : nbr t v = move g '' shell v.1 t := by rw [shell_eq _ _ ne,← move_nbr,hg]
  rw [eq,(move g).injective.injOn.ncard_image]
  have h := shell_size v.1 t
  have k := shell_size a b
  rw [intersection vt three v.1 t ne] at h
  rw [intersection vt three a b ab] at k
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans ((equal_orders vt v.1 a).trans k.symm))

theorem Frame.degree {a b c : S} {r : ℕ} (f : Frame a b c r) (v : Vertex G S) (tag : v.1 = c) :
    ((gGraph G S).neighborSet v).ncard = r + r := by
  have := finite_vertex (S := S)
  have eq : (gGraph G S).neighborSet v = nbr a v ∪ nbr b v := by
    ext w
    constructor
    · intro hw
      have adj : (gGraph G S).Adj v w := hw
      rcases f.all w.1 with h|h|h
      · exact .inl ⟨h,adj⟩
      · exact .inr ⟨h,adj⟩
      exact (adj.1 (tag.trans h.symm)).elim
    · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact h
  have dis : Disjoint (nbr a v) (nbr b v) := Set.disjoint_left.mpr
    fun _ h k => f.ab (h.1.symm.trans k.1)
  rw [eq,Set.ncard_union_eq dis,f.size a v (tag.symm ▸ f.ac.symm),f.size b v (tag.symm ▸ f.bc.symm)]

end
end Gillibert.General.Tri
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert.General
open Finset
open scoped Classical
namespace Gillibert.Reach
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} [Fintype S]

def anchor (G : Type) [Group G] (S : Set G) [Fintype S] :=
  univ.image (fun s : S => point s 1)

theorem circle (vt : IsVertexTransitive (gGraph G S))
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) :
    Orbit (gGraph G S) (anchor G S) := by
  constructor
  · intro v hv w hw ne
    obtain ⟨s,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hw
    exact adj_pt _ _ _ (fun he => ne (he ▸ rfl))
  · rintro ⟨s,a⟩ ⟨t,b⟩ ⟨_,x,hx,hy⟩
    change Quotient.mk _ x = a at hx
    change Quotient.mk _ x = b at hy
    subst a b
    change ∃ f : gGraph G S ≃g gGraph G S, f (point s x) ∈ _ ∧ f (point t x) ∈ _
    refine ⟨Tri.move x⁻¹,?_⟩
    rw [Tri.move_point,Tri.move_point,mul_inv_cancel]
    exact ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _)⟩
  intro v hv
  obtain ⟨s,_,rfl⟩ := mem_image.mp hv
  refine ⟨Tri.move (s:G),?_,?_⟩
  · rw [Tri.move_point,one_mul,pt_eq,one_mul]
    exact (Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)
  intro w hw ne hit
  obtain ⟨t,_,rfl⟩ := mem_image.mp hw
  obtain ⟨u,_,e⟩ := mem_image.mp hit
  rw [Tri.move_point,one_mul] at e
  have eq : u = t := congrArg Sigma.fst e
  subst u
  have m : (s:G) ∈ Subgroup.zpowers (t:G) := by
    simpa using (pt_eq t 1 (s:G)).mp e
  have h := inj (show Subgroup.zpowers (s:G) = Subgroup.zpowers (t:G) from
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr m)
      (by rw [Nat.card_zpowers,Nat.card_zpowers,equal_orders vt s t]))
  exact ne (h ▸ rfl)

theorem size_anchor (G : Type) [Group G] (S : Set G) [Fintype S] :
    (anchor G S).card = Nat.card S := by
  have inj : Function.Injective (fun s : S => point s 1) := fun _ _ he => congrArg Sigma.fst he
  rw [anchor,card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card]

omit [Fintype S] in
theorem spread (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) (k : 81 ≤ Nat.card S) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ : Fintype (Vertex G S) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  exact many conn vt _ (circle vt inj) (by rwa [size_anchor])


end
end Gillibert.Reach
end

section
namespace Gillibert.Confluence.Loft
open Finset
open scoped Classical
noncomputable section
open Gillibert.General.Route Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz

variable {V A I : Type} {Γ : SimpleGraph V} {L : Finset V}
open Gillibert.Reach
variable [Fintype V] {F : Finset (Event Γ L)}

lemma route [Nonempty V] (b : V → A) (rooms : Rooms Γ L b)
    (en : Many L (nearby Γ L)) (good : admissible Γ L F)
    (link : ∀ i, LinkedBy (fun e : ↥F => e.val.color)
      (fun e => b e.val.l) (fun e => b e.val.r) i) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨d⟩ := reserve en good
  let T := {z : V // z ∈ L ∧ ∀ e ∈ F, z ∉ e.support}
  let I := ↥F ⊕ T
  let D : I → Finset V := Sum.elim (fun e => e.val.support) (fun z => {z.val})
  let Z : I → Finset V := Sum.elim (fun e => mid e.val) (fun z => {z.val})
  let c : I → Bool := Sum.elim (fun e => e.val.color) (fun _ => false)
  let x : I → V := Sum.elim (fun e => e.val.l) (fun z => d.use z.val false)
  let y : I → V := Sum.elim (fun e => e.val.r) (fun z => d.use z.val true)
  have old (i : I) (z : V) (h : z ∈ D i) : z ∈ L ∨ z ∈ F.biUnion Event.port := by
    rcases i with e|w
    · by_cases a : z ∈ L
      · exact Or.inl a
      exact Or.inr (mem_biUnion.mpr ⟨e.val,e.property,port_of_support h a⟩)
    have t : z = w.val := mem_singleton.mp h
    exact Or.inl (t.symm ▸ w.property.1)
  have sep (i j : I) (ne : i ≠ j) : Disjoint (D i) (D j) := by
    rcases i with e|z <;> rcases j with f|w
    · exact old_sep en good _ e.property _ f.property
        (fun h => ne (congrArg Sum.inl (Subtype.ext h)))
    · exact disjoint_singleton_right.mpr (w.property.2 _ e.property)
    · exact disjoint_singleton_left.mpr (z.property.2 _ f.property)
    exact disjoint_singleton.mpr (fun h => ne (congrArg Sum.inr (Subtype.ext h)))
  refine switch_path b rooms (fun i => area d (D i)) Z c x y ?_ ?_ ?_ ?_
  · intro i j z h g
    by_contra n
    exact apart d _ _ (old i) (old j) (sep i j n) z h g
  · intro z hz
    by_cases h : ∃ e ∈ F, z ∈ e.support
    · obtain ⟨e,he,h⟩ := h
      refine ⟨.inl ⟨e,he⟩,List.mem_toFinset.mpr ?_⟩
      rcases (mem_support _ _).mp h with rfl|rfl|m
      · exact (e.outL hz).elim
      · exact (e.outR hz).elim
      exact m
    push Not at h
    exact ⟨.inr ⟨z,hz,h⟩,mem_singleton_self _⟩
  · intro k f hf
    apply link k f
    exact fun e h => hf (.inl e) h
  rintro (e|z)
  · exact switch d e.val e.property
  exact unused d _ z.property.1

theorem wide (conn : Γ.Connected) (vt : IsVertexTransitive Γ)
    (C : Finset V) (o : Orbit Γ C) (big : 45 ≤ C.card) :
    ∃ (x y : V) (p : Γ.Walk x y), p.IsHamiltonian := by
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < C.card by omega)
  have : Nonempty V := ⟨v⟩
  obtain ⟨A,ft,ne,de,L,s,b,sp,rooms,large⟩ := groups C o.complete big
  let _ : Fintype (Event Γ L) := Fintype.ofFinite _
  obtain ⟨F,good,det⟩ := select b conn vt C o big sp large
  have en := supply vt C o.complete big sp
  exact route b rooms en good (connects b conn en large det)

variable {G : Type} [Group G] [Finite G] {S : Set G}
theorem many_tags (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) (k : 45 ≤ Nat.card S) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  let _ : Fintype (Vertex G S) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  obtain ⟨x,y,p,h⟩ := wide conn vt _ (circle vt inj) (by rwa [size_anchor])
  refine ⟨x,y,p,?_⟩
  convert h using 1




end
end Gillibert.Confluence.Loft
end

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro G grp fin S hc vt inj many
  exact Confluence.Loft.many_tags hc vt inj many
