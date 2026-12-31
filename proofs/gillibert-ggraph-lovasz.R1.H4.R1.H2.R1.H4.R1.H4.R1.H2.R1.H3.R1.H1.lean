import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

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
/-! Average a set of independent columns under right translations. -/
namespace Gillibert.Mosaic
open Clique Finset Module
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A]

theorem detecting (U : Space A) : ∃ s, s.card ≤ dim U ∧ detects U s := by
  by_cases nil : U = ⊥
  · subst U
    exact ⟨∅,Nat.zero_le _,by simp [detects]⟩
  have pos : ∃ a, lit U a := by
    by_contra hn
    apply nil
    apply le_bot_iff.mp
    intro x hx
    change x = (0 : A → Bit)
    funext a
    exact by_contra (fun he => hn ⟨a,x,hx,he⟩)
  obtain ⟨a,ha⟩ := pos
  have d := (mem_down.mp (mem_down_dark ha)).2
  obtain ⟨s,hs,eq⟩ := detecting (dark U a)
  refine ⟨insert a s,(card_insert_le _ _).trans (by omega),?_⟩
  intro x hx le
  exact eq _ (mem_dark.mpr ⟨hx,le a (mem_insert_self _ _)⟩)
    (fun b hb => le _ (mem_insert_of_mem hb))
termination_by dim U
decreasing_by omega

theorem dim_card (U : Space A) : Fintype.card ↥U = 2 ^ dim U := by
  simpa only [show Fintype.card Bit = 2 by exact ZMod.card 2] using
    Module.card_eq_pow_finrank (K := Bit) (V := ↥U)

theorem dim_le_detects {U : Space A} {s : Finset A} (h : detects U s) : dim U ≤ s.card := by
  let f : U → (↥s → Bit) := fun x a => x.val a.val
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine h (x.val-y.val) (U.sub_mem x.property y.property) ?_
    exact fun a ha => sub_eq_zero.mpr (congrFun he ⟨a,ha⟩)
  have le := Fintype.card_le_of_injective f inj
  rw [dim_card,Fintype.card_fun,show Fintype.card Bit = 2 from ZMod.card 2,Fintype.card_coe] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

variable {G : Type} [Group G] [Fintype G]

theorem density_of_invariant (W : Space G)
    (action : ∀ x ∈ W, ∀ g : G, (fun a => x (a*g)) ∈ W)
    (small : 9*dim W ≤ 2*Fintype.card G) :
    ∀ U ≤ W, 9*dim U ≤ 2*(univ.filter (lit U)).card := by
  obtain ⟨s,hs,test⟩ := detecting W
  intro U sub
  let p := fun g a : G => lit U (a*g)
  have key (g : G) : dim U ≤ (s.filter (p g)).card := by
    rw [← card_map (Equiv.mulRight g).toEmbedding]
    apply dim_le_detects
    intro x hx zero
    have eq : (fun a => x (a*g)) = 0 := by
      refine test _ (action _ (sub hx) g) ?_
      intro a ha
      by_cases lit : p g a
      · exact zero _ (mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,lit⟩,rfl⟩)
      exact by_contra (fun he => lit ⟨x,hx,he⟩)
    funext a
    simpa using congrFun eq (a*g⁻¹)
  have count : Fintype.card G * dim U ≤ s.card * (univ.filter (lit U)).card := by
    calc
      _ = ∑ _ : G, dim U := by simp
      _ ≤ ∑ g : G, (s.filter (p g)).card := sum_le_sum (fun g _ => key g)
      _ = ∑ a ∈ s, (univ.filter (fun g => p g a)).card := by
        have eq (s : Finset G) (r : G → Prop) : (s.filter r).card = ∑ x ∈ s, if r x then 1 else 0 := by simp
        simp_rw [eq]
        rw [sum_comm]
      _ = ∑ _ ∈ s, (univ.filter (lit U)).card := by
        apply sum_congr rfl
        intro a _
        apply card_equiv (Equiv.mulLeft a)
        simp [p]
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  calc
    _ = 9*(Fintype.card G * dim U) := by ac_rfl
    _ ≤ 9*(s.card * (univ.filter (lit U)).card) := Nat.mul_le_mul_left _ count
    _ = (9*s.card) * (univ.filter (lit U)).card := by rw [mul_assoc]
    _ ≤ (2*Fintype.card G) * (univ.filter (lit U)).card :=
      Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ hs) small)
    _ = _ := by ac_rfl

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
/-! Reduction of a finite family of forbidden sets. Contractions cost one
less than the number of newly exposed vertices. Singleton bans are implicit.
The initial choice prioritizes a forbidden set of maximum cardinality. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

abbrev Edges (A : Type) := Finset (Finset A)

def restrictAway (C : Family A) (Q N : Finset A) : Family A :=
  fun s => Disjoint Q s ∧ Disjoint N s ∧ C (Q ∪ s)

def out (F : Edges A) (P : Finset A) (C : Family A) : Family A :=
  fun s => C s ∧ ∀ e ∈ F, ¬e ⊆ P ∪ s

def bans (F : Edges A) (P : Finset A) : Finset A :=
  (F.filter fun e => (e \ P).card = 1).biUnion (· \ P)

def inert (F : Edges A) (P : Finset A) : Prop :=
  ∀ e ∈ F, (e \ P).card ≤ 1

def priority (F : Edges A) (P e : Finset A) : Prop :=
  P = ∅ → ∀ g ∈ F, g.card ≤ e.card

inductive Trail (H : Edges A) (D : Finset A) : Edges A → Finset A → ℕ → Prop
  | start : Trail H D H D 0
  | drop {F P c e} : Trail H D F P c → e ∈ F → Trail H D (F.erase e) P c
  | boom {F P c e} : Trail H D F P c → e ∈ F → 2 ≤ (e \ P).card →
      priority F P e → Trail H D (F.erase e) (P ∪ e) (c+((e \ P).card-1))

theorem Hered.link {C : Family A} (h : Hered C) (Q : Finset A) : Hered (link C Q) :=
  fun s hs t le => ⟨Disjoint.mono_right le hs.1,h _ hs.2 _ (union_subset_union_right le)⟩

theorem Hered.restrictAway {C : Family A} (h : Hered C) (Q N : Finset A) :
    Hered (restrictAway C Q N) :=
  fun s hs t le => ⟨Disjoint.mono_right le hs.1,Disjoint.mono_right le hs.2.1,
    h _ hs.2.2 _ (union_subset_union_right le)⟩

theorem Hered.out {C : Family A} (h : Hered C) (F : Edges A) (P : Finset A) :
    Hered (out F P C) :=
  fun s hs t le => ⟨h _ hs.1 _ le,fun e he sub =>
    hs.2 e he (sub.trans (union_subset_union_right le))⟩

theorem Trail.mono {H F : Edges A} {D P : Finset A} {c : ℕ}
    (tr : Trail H D F P c) : F ⊆ H ∧ D ⊆ P := by
  induction tr with
  | start => exact ⟨Subset.rfl,Subset.rfl⟩
  | drop _ _ ih => exact ⟨(erase_subset _ _).trans ih.1,ih.2⟩
  | boom _ _ _ _ ih => exact ⟨(erase_subset _ _).trans ih.1,ih.2.trans subset_union_left⟩

theorem Trail.cover {H F : Edges A} {D P : Finset A} {c : ℕ} {B : Finset A}
    (tr : Trail H D F P c) (hb : ∀ e ∈ H, e ⊆ B) (hd : D ⊆ B) : P ⊆ B := by
  induction tr with
  | start => exact hd
  | drop _ _ ih => exact ih
  | boom tr he _ _ ih => exact union_subset ih (hb _ (tr.mono.1 he))

theorem mem_bans {F : Edges A} {P : Finset A} {x : A} :
    x ∈ bans F P ↔ x ∉ P ∧ ∃ e ∈ F, x ∈ e ∧ e ⊆ insert x P := by
  constructor
  · intro hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hf,ho⟩ := mem_filter.mp he
    obtain ⟨y,hy⟩ := card_eq_one.mp ho
    have eq := mem_singleton.mp (hy ▸ hx : x ∈ ({y} : Finset A))
    subst y
    refine ⟨(mem_sdiff.mp hx).2,e,hf,(mem_sdiff.mp hx).1,?_⟩
    intro z hz
    by_cases h : z ∈ P
    · exact mem_insert_of_mem h
    · exact mem_insert.mpr (.inl (mem_singleton.mp (hy ▸ (mem_sdiff.mpr ⟨hz,h⟩))))
  · rintro ⟨hn,e,he,hx,sub⟩
    have eq : e \ P = {x} := by
      ext y
      simp only [mem_sdiff,mem_singleton]
      constructor
      · exact fun ⟨hy,h⟩ => (mem_insert.mp (sub hy)).resolve_right h
      · rintro rfl
        exact ⟨hx,hn⟩
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,by rw [eq,card_singleton]⟩,mem_sdiff.mpr ⟨hx,hn⟩⟩

theorem bans_subset {F : Edges A} {P B : Finset A} (h : ∀ e ∈ F, e ⊆ B) :
    bans F P ⊆ B := by
  intro x hx
  obtain ⟨_,e,he,hx,_⟩ := mem_bans.mp hx
  exact h e he hx

theorem sdiff_sub_iff {e P s : Finset A} : e \ P ⊆ s ↔ e ⊆ P ∪ s := by
  constructor
  · intro h x hx
    by_cases he : x ∈ P
    · exact mem_union_left _ he
    · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hx,he⟩))
  · intro h x hx
    exact (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2

theorem out_erase {F : Edges A} {e : Finset A} (he : e ∈ F) (P : Finset A) (C : Family A) :
    out F P C = avoid (out (F.erase e) P C) (e \ P) := by
  funext s
  apply propext
  simp only [out,avoid,sdiff_sub_iff,mem_erase]
  constructor
  · exact fun ⟨hc,h⟩ => ⟨⟨hc,fun g hg => h _ hg.2⟩,h _ he⟩
  · rintro ⟨⟨hc,h⟩,no⟩
    refine ⟨hc,fun g hg => ?_⟩
    by_cases eq : g = e
    · exact eq ▸ no
    · exact h _ ⟨eq,hg⟩

theorem out_link (F : Edges A) (P e : Finset A) (C : Family A) :
    link (out F P C) (e \ P) = out F (P ∪ e) (link C (e \ P)) := by
  funext s
  apply propext
  have eq : P ∪ (e \ P ∪ s) = P ∪ e ∪ s := by ext; simp; tauto
  simp only [out,link,eq,and_assoc]

theorem links {Q T : Finset A} (d : Disjoint Q T) (C : Family A) :
    link (link C Q) T = link C (Q ∪ T) := by
  funext s
  apply propext
  simp only [link,disjoint_union_left,disjoint_union_right,d,true_and,union_assoc]
  tauto

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

theorem out_end {F : Edges A} {P Q : Finset A} {C : Family A}
    (hi : inert F P) (h : ∀ e ∈ F, ¬ e ⊆ P) :
    out F P (link C Q) = restrictAway C Q (bans F P) := by
  funext s
  apply propext
  constructor
  · rintro ⟨⟨d,hc⟩,free⟩
    refine ⟨d,disjoint_left.mpr ?_,hc⟩
    intro x hx hs
    obtain ⟨_,e,he,_,le⟩ := mem_bans.mp hx
    apply free _ he
    exact le.trans (insert_subset (mem_union_right _ hs) subset_union_left)
  · rintro ⟨d,dn,hc⟩
    refine ⟨⟨d,hc⟩,?_⟩
    intro e he sub
    have eq : (e \ P).card = 1 :=
      le_antisymm (hi e he) (Nat.succ_le_of_lt (card_pos.mpr
        (sdiff_nonempty.mpr (h e he))))
    obtain ⟨x,hx⟩ := (card_pos.mp (by omega : 0 < (e \ P).card))
    exact disjoint_left.mp dn (mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,eq⟩,hx⟩)
      (sdiff_sub_iff.mpr sub hx)

theorem Eta.empty {C : Family A} (empty : ∀ s, ¬ C s) (n : ℕ) : Eta C n := by
  intro k hk z hz _
  rw [hz.empty (fun s hs => empty s hs.1)]
  exact ⟨0,At.zero _,map_zero _⟩

theorem priority_exists {F : Edges A} {P : Finset A} (n : ¬inert F P) :
    ∃ e ∈ F, 2 ≤ (e \ P).card ∧ priority F P e := by
  let G := F.filter fun e => 2 ≤ (e \ P).card
  have pos : G.Nonempty := by
    unfold inert at n
    push Not at n
    obtain ⟨e,he,k⟩ := n
    exact ⟨e,mem_filter.mpr ⟨he,k⟩⟩
  obtain ⟨e,he,max⟩ := exists_max_image G card pos
  obtain ⟨hf,hs⟩ := mem_filter.mp he
  refine ⟨e,hf,hs,?_⟩
  rintro rfl g hg
  by_cases le : 2 ≤ g.card
  · exact max _ (mem_filter.mpr ⟨hg,by simpa using le⟩)
  · simp only [sdiff_empty] at hs
    omega

theorem failure {H F : Edges A} {D P : Finset A} {C : Family A} {c n : ℕ}
    (hc : Hered C) (tr : Trail H D F P c)
    (bad : ¬ Eta (out F P (link C (P \ D))) (n-c)) :
    ∃ G Q d, Trail H D G Q d ∧ d < n ∧
      ¬ Eta (restrictAway C (Q \ D) (bans G Q)) (n-d) := by
  by_cases hi : inert F P
  · have no : ∀ e ∈ F, ¬ e ⊆ P := by
      intro e he le
      exact bad (Eta.empty (fun s hs => hs.2 _ he (le.trans subset_union_left)) _)
    have lt : c < n := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h] at bad
      exact bad (Eta.zero _)
    rw [out_end hi no] at bad
    exact ⟨_,_,_,tr,lt,bad⟩
  obtain ⟨e,he,hs,hp⟩ := priority_exists hi
  rw [out_erase he] at bad
  by_cases rest : Eta (out (F.erase e) P (link C (P \ D))) (n-c)
  · have next : ¬Eta (link (out (F.erase e) P (link C (P \ D))) (e \ P))
        (n-c+1-(e \ P).card) := fun h =>
      bad (Eta.step ((hc.link _).out _ _) rest h)
    have dis : Disjoint (P \ D) (e \ P) := Disjoint.mono_left sdiff_subset disjoint_sdiff
    have eq : P \ D ∪ e \ P = (P ∪ e) \ D := by
      ext x
      have := @tr.mono.2 x
      simp only [mem_sdiff,mem_union]
      tauto
    rw [out_link,links dis,eq,show n-c+1-(e \ P).card =
      n-(c+((e \ P).card-1)) by omega] at next
    exact failure hc (tr.boom he hs hp) next
  exact failure hc (tr.drop he) rest
termination_by F.card
decreasing_by all_goals exact card_erase_lt_of_mem he

theorem failure_start {H : Edges A} {D : Finset A} {C : Family A} {n : ℕ}
    (hc : Hered C) (bad : ¬Eta (out H D C) n) :
    ∃ G Q d, Trail H D G Q d ∧ d < n ∧
      ¬ Eta (restrictAway C (Q \ D) (bans G Q)) (n-d) := by
  refine failure hc .start ?_
  simpa [show link C ∅ = C from by ext; simp [link]] using bad

end
end Gillibert.Mosaic
end

section
/-! Reduction inside pairwise disjoint blocks. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

structure Block (A : Type) where
  pts : Finset A
  edges : Edges A
  sub : ∀ e ∈ edges, e ⊆ pts

variable {A I : Type}

def panel (L : I → Block A) (J : Finset I) (P : Finset A) (C : Family A) : Family A :=
  fun s => C s ∧ ∀ i ∈ J, ∀ e ∈ (L i).edges, ¬ e ⊆ P ∪ s

def localBound (B : Block A) (D : Finset A) (a b : ℕ) :=
  ∀ F P c, Trail B.edges D F P c →
    a*(P \ D).card + 2*(bans F P).card ≤ b*D.card + 9*c

theorem Hered.panel {C : Family A} (hc : Hered C) (L : I → Block A) (J : Finset I) (P : Finset A) :
    Hered (panel L J P C) :=
  fun _ hs _ sub => ⟨hc _ hs.1 _ sub,fun i hi e he h =>
    hs.2 i hi e he (h.trans (union_subset_union_right sub))⟩

theorem panel_insert (L : I → Block A) (J : Finset I) (i : I) (P : Finset A) (C : Family A) :
    panel L (insert i J) P C = out (L i).edges (P ∩ (L i).pts) (panel L J P C) := by
  funext s
  apply propext
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨⟨h,fun j hj => hf j (mem_insert_of_mem hj)⟩,fun e he sub =>
      hf i (mem_insert_self _ _) _ he (sub.trans (union_subset_union_left inter_subset_left))⟩
  · rintro ⟨⟨h,hf⟩,g⟩
    refine ⟨h,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · intro e he sub
      apply g _ he
      intro x hx
      rcases mem_union.mp (sub hx) with hp|hs
      · exact mem_union_left _ (mem_inter.mpr ⟨hp,(L _).sub _ he hx⟩)
      · exact mem_union_right _ hs
    · exact hf j hj

theorem panel_restrict {L : I → Block A} {J : Finset I} {Q : Finset A}
    (h : ∀ j ∈ J, Disjoint Q (L j).pts)
    (P N : Finset A) (C : Family A) :
    restrictAway (panel L J P C) Q N = panel L J P (restrictAway C Q N) := by
  funext s
  apply propext
  constructor
  · rintro ⟨dq,dn,hc,free⟩
    exact ⟨⟨dq,dn,hc⟩,fun j hj e he le =>
      free _ hj _ he (le.trans (union_subset_union_right subset_union_right))⟩
  · rintro ⟨⟨dq,dn,hc⟩,free⟩
    refine ⟨dq,dn,hc,?_⟩
    intro j hj e he le
    apply free _ hj _ he
    intro x hx
    rcases mem_union.mp (le hx) with hp|ht
    · exact mem_union_left _ hp
    · exact mem_union_right _ ((mem_union.mp ht).resolve_left
        (disjoint_left.mp (h j hj).symm ((L j).sub _ he hx)))

theorem restrictAway_add {Q N Q' : Finset A} (d : Disjoint Q Q') (e : Disjoint N Q')
    (N' : Finset A) (C : Family A) :
    restrictAway (restrictAway C Q N) Q' N' = restrictAway C (Q ∪ Q') (N ∪ N') := by
  funext s
  apply propext
  simp only [restrictAway,disjoint_union_left,disjoint_union_right,d,e,true_and,union_assoc]
  tauto

theorem restrictAway_empty (C : Family A) : restrictAway C ∅ ∅ = C := by
  funext s
  simp [restrictAway]

theorem panel_empty (L : I → Block A) (P : Finset A) (C : Family A) :
    panel L ∅ P C = C := by
  funext s
  simp [panel]

theorem panel_fail {L : I → Block A} (sep : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    {P : Finset A} {a b : ℕ} (bound : ∀ i, localBound (L i) (P ∩ (L i).pts) a b)
    {J : Finset I} {C : Family A} (hc : Hered C) {n : ℕ} (bad : ¬Eta (panel L J P C) n) :
    ∃ Q N c, Q ⊆ J.biUnion (fun j => (L j).pts) ∧ N ⊆ J.biUnion (fun j => (L j).pts) ∧
      c < n ∧ a*Q.card + 2*N.card ≤ b*(∑ i ∈ J, (P ∩ (L i).pts).card) + 9*c ∧
      ¬ Eta (restrictAway C Q N) (n-c) := by
  induction J using Finset.induction_on generalizing C n with
  | empty =>
    rw [panel_empty] at bad
    have pos : 0 < n := by_contra (fun he => bad ((Nat.eq_zero_of_not_pos he).symm ▸ Eta.zero _))
    exact ⟨∅,∅,0,empty_subset _,empty_subset _,pos,by simp,by simpa [restrictAway_empty]⟩
  | @insert i J hi ih =>
    rw [panel_insert] at bad
    obtain ⟨F,V,c,tr,lt,fail⟩ := failure_start (hc.panel _ _ _) bad
    let Q := V \ (P ∩ (L i).pts)
    let N := bans F V
    have q : Q ⊆ (L i).pts := sdiff_subset.trans (tr.cover (L i).sub inter_subset_right)
    have z : N ⊆ (L i).pts := bans_subset (fun e he => (L i).sub e (tr.mono.1 he))
    have s : ∀ j ∈ J, Disjoint (L i).pts (L j).pts := fun j hj =>
      sep i j (fun h => hi (h ▸ hj))
    rw [panel_restrict (fun j hj => (s j hj).mono_left q)] at fail
    obtain ⟨Q',N',d,q',z',lt',pay',fail'⟩ := ih (hc.restrictAway Q N) fail
    have dj : Disjoint (L i).pts Q' := by
      refine disjoint_left.mpr ?_
      intro x hx hq
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (q' hq)
      exact disjoint_left.mp (s j hj) hx hxj
    rw [restrictAway_add (dj.mono_left q) (dj.mono_left z)] at fail'
    rw [biUnion_insert,sum_insert hi]
    refine ⟨Q ∪ Q',N ∪ N',c+d,union_subset_union q q',union_subset_union z z',by omega,?_,?_⟩
    · have pay : a*Q.card + 2*N.card ≤ b*(P ∩ (L i).pts).card + 9*c := bound i F V c tr
      have m := Nat.mul_le_mul_left a (card_union_le Q Q')
      have l := Nat.mul_le_mul_left 2 (card_union_le N N')
      rw [Nat.mul_add] at m l
      rw [Nat.mul_add]
      omega
    · rwa [← Nat.sub_sub]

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
/-! Global estimate for two systems of disjoint local restrictions. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A I J : Type} [Fintype I] [Fintype J]

def bounded (V : Finset A) : Family A := fun s => s ⊆ V

theorem bounded_hered (V : Finset A) : Hered (bounded V) :=
  fun _ hs _ sub => sub.trans hs

theorem panel_shift (L : I → Block A) (Q N : Finset A) (C : Family A) :
    restrictAway (panel L univ ∅ C) Q N = panel L univ Q (restrictAway C Q N) := by
  funext s
  apply propext
  simp only [restrictAway,panel,empty_union,and_assoc]

theorem sum_inter_le {L : I → Block A}
    (sep : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    (Q : Finset A) : ∑ i, (Q ∩ (L i).pts).card ≤ Q.card := by
  let f := fun i => Q ∩ (L i).pts
  have dj : (↑(univ : Finset I) : Set I).PairwiseDisjoint f :=
    fun i _ j _ ne => (sep _ _ ne).mono inter_subset_right inter_subset_right
  rw [← card_biUnion dj]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

theorem covered {V Q N R M : Finset A} {n : ℕ}
    (bad : ¬ Eta (restrictAway (restrictAway (bounded V) Q N) R M) n) :
    V ⊆ Q ∪ N ∪ R ∪ M := by
  intro x hx
  by_contra hn
  simp only [mem_union,not_or] at hn
  apply bad
  apply Eta.cone x
  rintro s ⟨dr,dm,dq,dn,sub⟩
  unfold restrictAway
  rw [union_insert]
  refine ⟨disjoint_insert_right.mpr ⟨hn.1.2,dr⟩,disjoint_insert_right.mpr ⟨hn.2,dm⟩,
    disjoint_insert_right.mpr ⟨hn.1.1.1,dq⟩,disjoint_insert_right.mpr ⟨hn.1.1.2,dn⟩,?_⟩
  rw [union_insert]
  exact insert_subset hx sub

def admixture (L : I → Block A) (R : J → Block A) : Family A :=
  fun s => (∀ i, ∀ e ∈ (L i).edges, ¬ e ⊆ s) ∧ (∀ j, ∀ e ∈ (R j).edges, ¬ e ⊆ s)

theorem bound_panels {L : I → Block A} {R : J → Block A}
    (sepL : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    (sepR : ∀ i j, i ≠ j → Disjoint (R i).pts (R j).pts)
    (bl : ∀ i, localBound (L i) ∅ 4 0)
    (br : ∀ j, ∀ P ⊆ (R j).pts, localBound (R j) P 2 2)
    (V : Finset A) {n : ℕ} (ge : 9*n ≤ 2*V.card) :
    Eta (panel L univ ∅ (panel R univ ∅ (bounded V))) n := by
  by_contra bad
  have b : ∀ i, localBound (L i) (∅ ∩ (L i).pts) 4 0 := by simpa using bl
  obtain ⟨Q,N,c,_,_,lt,pay,fail⟩ := panel_fail sepL b
    ((bounded_hered V).panel R univ ∅) bad
  rw [zero_mul,zero_add] at pay
  rw [panel_shift] at fail
  obtain ⟨S,T,d,_,_,ld,pay',fail'⟩ := panel_fail sepR
    (fun j => br j (Q ∩ (R j).pts) inter_subset_right) ((bounded_hered V).restrictAway Q N) fail
  have cover := card_le_card (covered fail')
  have := card_union_le (Q ∪ N ∪ S) T
  have := card_union_le (Q ∪ N) S
  have := card_union_le Q N
  have := sum_inter_le sepR Q
  omega

variable [Fintype A]

theorem hall_panels {L : I → Block A} {R : J → Block A}
    (empty : admixture L R ∅)
    (sepL : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    (sepR : ∀ i j, i ≠ j → Disjoint (R i).pts (R j).pts)
    (bl : ∀ i, localBound (L i) ∅ 4 0)
    (br : ∀ j, ∀ P ⊆ (R j).pts, localBound (R j) P 2 2)
    (W : Space A) (density : ∀ U ≤ W, 9*dim U ≤ 2*(univ.filter (lit U)).card) :
    ∃ s, admixture L R s ∧ s.card = dim W ∧ detects W s := by
  apply hall empty W
  intro U le
  have eq : localFaces (admixture L R) U =
      panel L univ ∅ (panel R univ ∅ (bounded (univ.filter (lit U)))) := by
    funext s
    apply propext
    simp only [localFaces,admixture,panel,bounded,empty_union,mem_univ,true_implies,
      subset_iff,mem_filter,true_and]
    tauto
  rw [eq]
  exact bound_panels sepL sepR bl br _ (density U le)

end
end Gillibert.Mosaic
end

section
/-! Local estimates for blocks with at most nine points. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

structure Regular (B : Block A) : Prop where
  size : B.pts.card ≤ 9
  triples : ∀ e ∈ B.edges, 3 ≤ e.card
  expand : ∀ P ⊆ B.pts, (bans B.edges P).card ≤ P.card
  cross : ∀ e ∈ B.edges, ∀ f ∈ B.edges, ∀ g ∈ B.edges,
    e.card = 3 → f.card = 3 → g.card = 3 → (f \ e).card = 2 →
    (g \ (e ∪ f)).card ≠ 1

theorem bans_mono {F G : Edges A} (le : F ⊆ G) (P : Finset A) :
    bans F P ⊆ bans G P := by
  intro x hx
  obtain ⟨no,e,he,hx,sub⟩ := mem_bans.mp hx
  exact mem_bans.mpr ⟨no,e,le he,hx,sub⟩

theorem card_un {P e : Finset A} : (P ∪ e).card = P.card + (e \ P).card := by
  have eq : P ∪ e = P ∪ (e \ P) := by ext; simp
  rw [eq,card_union_of_disjoint disjoint_sdiff]

theorem Trail.cost {H F : Edges A} {D P : Finset A} {c : ℕ} (tr : Trail H D F P c) :
    P.card ≤ D.card + 2*c := by
  induction tr with
  | start => simp
  | drop _ _ ih => exact ih
  | boom tr he hs hp ih =>
    rw [card_un]
    omega

theorem Regular.right {B : Block A} (reg : Regular B) :
    ∀ D ⊆ B.pts, localBound B D 2 2 := by
  intro D hd F P c tr
  have sz := tr.cost
  have n := (card_le_card (bans_mono tr.mono.1 P)).trans
    (reg.expand P (tr.cover B.sub hd))
  rw [card_sdiff_of_subset tr.mono.2]
  omega

theorem Regular.small {B : Block A} (reg : Regular B)
    {F : Edges A} {P : Finset A} {c : ℕ} (tr : Trail B.edges ∅ F P c) (low : c < 4) :
    (c = 0 ∧ P = ∅) ∨
    (c = 2 ∧ P ∈ B.edges ∧ P.card = 3 ∧ ∀ e ∈ F, e.card ≤ 3) ∨
    (c = 3 ∧ (P.card = 4 ∨ P.card = 5 ∧ (bans F P).card = 0)) := by
  induction tr with
  | start => exact .inl ⟨rfl,rfl⟩
  | drop tr he ih =>
    rcases ih low with z|⟨c,m,p,h⟩|⟨c,four|⟨p,h⟩⟩
    · exact .inl z
    · exact .inr (.inl ⟨c,m,p,fun e he => h e (mem_erase.mp he).2⟩)
    · exact .inr (.inr ⟨c,.inl four⟩)
    · exact .inr (.inr ⟨c,.inr ⟨p,Nat.eq_zero_of_le_zero
        ((card_le_card (bans_mono (erase_subset _ _) _)).trans h.le)⟩⟩)
  | @boom F P c f tr he hs hp ih =>
    have hf := tr.mono.1 he
    have big := reg.triples f hf
    rcases ih (by omega) with ⟨rfl,rfl⟩|⟨rfl,m,p,h⟩|⟨e,_⟩
    · simp only [sdiff_empty,empty_union,zero_add] at *
      by_cases three : f.card = 3
      · exact .inr (.inl ⟨by omega,hf,three,fun e he =>
          (hp rfl e (mem_erase.mp he).2).trans three.le⟩)
      exact .inr (.inr ⟨by omega,.inl (by omega)⟩)
    · have eq : (f \ P).card = 2 := by omega
      refine .inr (.inr ⟨by omega,.inr ⟨by rw [card_un,p,eq],?_⟩⟩)
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨g,hg,_⟩ := mem_biUnion.mp hx
      obtain ⟨hg,one⟩ := mem_filter.mp hg
      have gF := (mem_erase.mp hg).2
      have gB := tr.mono.1 gF
      exact reg.cross _ m _ hf _ gB p (le_antisymm (h _ he) big)
        (le_antisymm (h _ gF) (reg.triples _ gB)) eq one
    · omega

theorem Regular.left {B : Block A} (reg : Regular B) : localBound B ∅ 4 0 := by
  intro F P c tr
  simp only [sdiff_empty,card_empty,mul_zero,zero_add]
  have sub := tr.cover B.sub (empty_subset _)
  have no := (card_le_card (bans_mono tr.mono.1 P)).trans (reg.expand P sub)
  have all : P.card + (bans F P).card ≤ 9 := by
    have dj : Disjoint P (bans F P) :=
      disjoint_left.mpr fun _ hp hb => (mem_bans.mp hb).1 hp
    rw [← card_union_of_disjoint dj]
    exact (card_le_card (union_subset sub (bans_subset
      (fun e he => B.sub e (tr.mono.1 he))))).trans reg.size
  by_cases low : c < 4
  · rcases reg.small tr low with ⟨h,hp⟩|⟨h,_,p,_⟩|⟨h,four|⟨p,eq⟩⟩
    · subst P
      simp only [card_empty] at no ⊢
      omega
    · omega
    · omega
    · omega
  omega

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic


def finiteTest (a b c d e f g h i : Bool) : Bool :=
  ((a && b && c) ||
    (d && e && f) ||
    (g && h && i) ||
    (a && d && g) ||
    (b && e && h) ||
    (c && f && i) ||
    (e && f && h && i) ||
    (d && f && g && i) ||
    (d && e && g && h) ||
    (b && c && h && i) ||
    (a && c && g && i) ||
    (a && b && g && h) ||
    (b && c && e && f) ||
    (a && c && d && f) ||
    (a && b && d && e) ||
    (!a && !e && !i) ||
    (!a && !f && !h) ||
    (!b && !d && !i) ||
    (!b && !f && !g) ||
    (!c && !d && !h) ||
    (!c && !e && !g)) &&
    decide ((!a && ((b && c) || (d && g) || (c && g && i) || (b && g && h) || (c && d && f) || (b && d && e))).toNat +
    (!b && ((a && c) || (e && h) || (c && h && i) || (a && g && h) || (c && e && f) || (a && d && e))).toNat +
    (!c && ((a && b) || (f && i) || (b && h && i) || (a && g && i) || (b && e && f) || (a && d && f))).toNat +
    (!d && ((e && f) || (a && g) || (f && g && i) || (e && g && h) || (a && c && f) || (a && b && e))).toNat +
    (!e && ((d && f) || (b && h) || (f && h && i) || (d && g && h) || (b && c && f) || (a && b && d))).toNat +
    (!f && ((d && e) || (c && i) || (e && h && i) || (d && g && i) || (b && c && e) || (a && c && d))).toNat +
    (!g && ((h && i) || (a && d) || (d && f && i) || (d && e && h) || (a && c && i) || (a && b && h))).toNat +
    (!h && ((g && i) || (b && e) || (e && f && i) || (d && e && g) || (b && c && i) || (a && b && g))).toNat +
    (!i && ((g && h) || (c && f) || (e && f && h) || (d && f && g) || (b && c && h) || (a && c && g))).toNat ≤
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat + h.toNat + i.toNat)

set_option maxHeartbeats 500000 in
theorem finiteTest_ok : ∀ a b c d e f g h i : Bool, finiteTest a b c d e f g h i = true := by
  decide +kernel

end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open Finset
open scoped Classical
noncomputable section

abbrev Ix := Fin 3
abbrev Cell := Ix × Ix

def cuts : Edges Cell :=
  {{(0,0),(0,1),(0,2)}, {(1,0),(1,1),(1,2)}, {(2,0),(2,1),(2,2)},
   {(0,0),(1,0),(2,0)}, {(0,1),(1,1),(2,1)}, {(0,2),(1,2),(2,2)}}

def boxes : Edges Cell :=
  {{(1,1),(1,2),(2,1),(2,2)}, {(1,0),(1,2),(2,0),(2,2)}, {(1,0),(1,1),(2,0),(2,1)},
   {(0,1),(0,2),(2,1),(2,2)}, {(0,0),(0,2),(2,0),(2,2)}, {(0,0),(0,1),(2,0),(2,1)},
   {(0,1),(0,2),(1,1),(1,2)}, {(0,0),(0,2),(1,0),(1,2)}, {(0,0),(0,1),(1,0),(1,1)}}

def risks := cuts ∪ boxes

def mark (P : Finset Cell) (i j : Ix) := decide ((i,j) ∈ P)

theorem card_mark (P : Finset Cell) :
    P.card = (mark P 0 0).toNat + (mark P 0 1).toNat + (mark P 0 2).toNat +
      (mark P 1 0).toNat + (mark P 1 1).toNat + (mark P 1 2).toNat +
      (mark P 2 0).toNat + (mark P 2 1).toNat + (mark P 2 2).toNat := by
  have eq : P.card = ∑ x : Cell, (mark P x.1 x.2).toNat := by
    have aux (x : Cell) : (mark P x.1 x.2).toNat = if x ∈ P then 1 else 0 := by
      by_cases h : x ∈ P <;> simp [mark,h]
    simp [aux]
  rw [eq,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,add_assoc]

theorem risk_union (R : Finset Cell → Prop) : (∃ e ∈ risks, R e) ↔ (∃ e ∈ cuts, R e) ∨ ∃ e ∈ boxes, R e := by
  simp only [risks,mem_union,or_and_right,exists_or]

theorem ban00 (P : Finset Cell) :
    mark (bans risks P) 0 0 =
      (!(mark P 0 0) && (((mark P 0 1) && (mark P 0 2)) ||
        ((mark P 1 0) && (mark P 2 0)) ||
        ((mark P 0 2) && (mark P 2 0) && (mark P 2 2)) ||
        ((mark P 0 1) && (mark P 2 0) && (mark P 2 1)) ||
        ((mark P 0 2) && (mark P 1 0) && (mark P 1 2)) ||
        ((mark P 0 1) && (mark P 1 0) && (mark P 1 1)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open Finset
open scoped Classical
noncomputable section

theorem cuts_three : ∀ e ∈ cuts, e.card = 3 := by decide +kernel
theorem boxes_four : ∀ e ∈ boxes, e.card = 4 := by decide +kernel
theorem risk_three {e : Finset Cell} (he : e ∈ risks) : 3 ≤ e.card := by
  rcases mem_union.mp he with h|h
  · exact (cuts_three e h).ge
  rw [boxes_four _ h]
  decide

theorem risk_cut {e : Finset Cell} (he : e ∈ risks) (eq : e.card = 3) : e ∈ cuts := by
  rcases mem_union.mp he with h|h
  · exact h
  have := boxes_four _ h
  omega

theorem cuts_cross : ∀ e ∈ cuts, ∀ f ∈ cuts, ∀ g ∈ cuts,
    (f \ e).card = 2 → (g \ (e ∪ f)).card ≠ 1 := by
  let L : List (Finset Cell) :=
    [{(0,0),(0,1),(0,2)}, {(1,0),(1,1),(1,2)}, {(2,0),(2,1),(2,2)},
     {(0,0),(1,0),(2,0)}, {(0,1),(1,1),(2,1)}, {(0,2),(1,2),(2,2)}]
  have he : (L.all (fun e => L.all (fun f => L.all (fun g =>
      decide ((f \ e).card = 2 → (g \ (e ∪ f)).card ≠ 1))))) = true := by decide +kernel
  have iff_mem (e : Finset Cell) : e ∈ L ↔ e ∈ cuts := by simp [L,cuts]
  simpa only [List.all_eq_true,decide_eq_true_eq,iff_mem] using he

theorem trio (x y z : Ix) (dx : x ≠ y) (dy : x ≠ z) (dz : y ≠ z) :
    Function.Bijective (![x,y,z] : Ix → Ix) := by
  apply Finite.injective_iff_bijective.mp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dx,dy,dz,dx.symm,dy.symm,dz.symm]

def omission (P : Finset Cell) := ∃ μ : Equiv.Perm Ix, ∀ i, (i,μ i) ∉ P

theorem omit_three {P : Finset Cell} (x y z : Ix) (d : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (h : (0,x) ∉ P ∧ (1,y) ∉ P ∧ (2,z) ∉ P) : omission P := by
  refine ⟨Equiv.ofBijective _ (trio _ _ _ d.1 d.2.1 d.2.2),?_⟩
  intro i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open Finset
open scoped Classical
noncomputable section
theorem ban01 (P : Finset Cell) :
    mark (bans risks P) 0 1 =
      (!(mark P 0 1) && (((mark P 0 0) && (mark P 0 2)) || ((mark P 1 1) && (mark P 2 1)) || ((mark P 0 2) && (mark P 2 1) && (mark P 2 2)) || ((mark P 0 0) && (mark P 2 0) && (mark P 2 1)) || ((mark P 0 2) && (mark P 1 1) && (mark P 1 2)) || ((mark P 0 0) && (mark P 1 0) && (mark P 1 1)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban02 (P : Finset Cell) :
    mark (bans risks P) 0 2 =
      (!(mark P 0 2) && (((mark P 0 0) && (mark P 0 1)) || ((mark P 1 2) && (mark P 2 2)) || ((mark P 0 1) && (mark P 2 1) && (mark P 2 2)) || ((mark P 0 0) && (mark P 2 0) && (mark P 2 2)) || ((mark P 0 1) && (mark P 1 1) && (mark P 1 2)) || ((mark P 0 0) && (mark P 1 0) && (mark P 1 2)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban10 (P : Finset Cell) :
    mark (bans risks P) 1 0 =
      (!(mark P 1 0) && (((mark P 1 1) && (mark P 1 2)) || ((mark P 0 0) && (mark P 2 0)) || ((mark P 1 2) && (mark P 2 0) && (mark P 2 2)) || ((mark P 1 1) && (mark P 2 0) && (mark P 2 1)) || ((mark P 0 0) && (mark P 0 2) && (mark P 1 2)) || ((mark P 0 0) && (mark P 0 1) && (mark P 1 1)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban11 (P : Finset Cell) :
    mark (bans risks P) 1 1 =
      (!(mark P 1 1) && (((mark P 1 0) && (mark P 1 2)) || ((mark P 0 1) && (mark P 2 1)) || ((mark P 1 2) && (mark P 2 1) && (mark P 2 2)) || ((mark P 1 0) && (mark P 2 0) && (mark P 2 1)) || ((mark P 0 1) && (mark P 0 2) && (mark P 1 2)) || ((mark P 0 0) && (mark P 0 1) && (mark P 1 0)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban12 (P : Finset Cell) :
    mark (bans risks P) 1 2 =
      (!(mark P 1 2) && (((mark P 1 0) && (mark P 1 1)) || ((mark P 0 2) && (mark P 2 2)) || ((mark P 1 1) && (mark P 2 1) && (mark P 2 2)) || ((mark P 1 0) && (mark P 2 0) && (mark P 2 2)) || ((mark P 0 1) && (mark P 0 2) && (mark P 1 1)) || ((mark P 0 0) && (mark P 0 2) && (mark P 1 0)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban20 (P : Finset Cell) :
    mark (bans risks P) 2 0 =
      (!(mark P 2 0) && (((mark P 2 1) && (mark P 2 2)) || ((mark P 0 0) && (mark P 1 0)) || ((mark P 1 0) && (mark P 1 2) && (mark P 2 2)) || ((mark P 1 0) && (mark P 1 1) && (mark P 2 1)) || ((mark P 0 0) && (mark P 0 2) && (mark P 2 2)) || ((mark P 0 0) && (mark P 0 1) && (mark P 2 1)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban21 (P : Finset Cell) :
    mark (bans risks P) 2 1 =
      (!(mark P 2 1) && (((mark P 2 0) && (mark P 2 2)) || ((mark P 0 1) && (mark P 1 1)) || ((mark P 1 1) && (mark P 1 2) && (mark P 2 2)) || ((mark P 1 0) && (mark P 1 1) && (mark P 2 0)) || ((mark P 0 1) && (mark P 0 2) && (mark P 2 2)) || ((mark P 0 0) && (mark P 0 1) && (mark P 2 0)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

theorem ban22 (P : Finset Cell) :
    mark (bans risks P) 2 2 =
      (!(mark P 2 2) && (((mark P 2 0) && (mark P 2 1)) || ((mark P 0 2) && (mark P 1 2)) || ((mark P 1 1) && (mark P 1 2) && (mark P 2 1)) || ((mark P 1 0) && (mark P 1 2) && (mark P 2 0)) || ((mark P 0 1) && (mark P 0 2) && (mark P 2 1)) || ((mark P 0 0) && (mark P 0 2) && (mark P 2 0)))) := by
  apply Bool.eq_iff_iff.mpr
  simp +decide [mark,mem_bans,risk_union,cuts,boxes,insert_subset_iff,or_assoc,and_assoc]

def offered (P : Finset Cell) : Prop :=
  (∃ e ∈ risks, e ⊆ P) ∨
  ((0,0) ∉ P ∧ (1,1) ∉ P ∧ (2,2) ∉ P) ∨
  ((0,0) ∉ P ∧ (1,2) ∉ P ∧ (2,1) ∉ P) ∨
  ((0,1) ∉ P ∧ (1,0) ∉ P ∧ (2,2) ∉ P) ∨
  ((0,1) ∉ P ∧ (1,2) ∉ P ∧ (2,0) ∉ P) ∨
  ((0,2) ∉ P ∧ (1,0) ∉ P ∧ (2,1) ∉ P) ∨
  ((0,2) ∉ P ∧ (1,1) ∉ P ∧ (2,0) ∉ P)

theorem grid_check (P : Finset Cell) : offered P ∧ (bans risks P).card ≤ P.card := by
  have check := finiteTest_ok
    (mark P 0 0) (mark P 0 1) (mark P 0 2) (mark P 1 0) (mark P 1 1) (mark P 1 2) (mark P 2 0) (mark P 2 1) (mark P 2 2)
  unfold finiteTest at check
  rw [Bool.and_eq_true,decide_eq_true_eq] at check
  refine ⟨?_,?_⟩
  · simpa only [offered,risk_union,cuts,boxes,exists_mem_insert,mem_singleton,exists_eq_left,
      insert_subset_iff,singleton_subset_iff,mark,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq,decide_eq_false_iff_not,or_assoc,and_assoc] using check.1
  · rw [card_mark (bans _ _),card_mark P,ban00,ban01,ban02,ban10,ban11,ban12,ban20,ban21,ban22]
    exact check.2
end
end Gillibert.Mosaic
end

section
/-! Embeddings of a nine-point square. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

theorem feasible (P : Finset Cell) (no : ∀ e ∈ risks, ¬e ⊆ P) : omission P := by
  rcases (grid_check P).1 with ⟨e,he,le⟩|h|h|h|h|h|h
  · exact (no e he le).elim
  · exact omit_three 0 1 2 (by decide) h
  · exact omit_three 0 2 1 (by decide) h
  · exact omit_three 1 0 2 (by decide) h
  · exact omit_three 1 2 0 (by decide) h
  · exact omit_three 2 0 1 (by decide) h
  · exact omit_three 2 1 0 (by decide) h

variable {A : Type}

def grid (u : Cell ↪ A) : Block A where
  pts := univ.map u
  edges := risks.image (Finset.map u)
  sub := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact map_subset_map.mpr (subset_univ _)

theorem grid_mem {u : Cell ↪ A} {e : Finset A} :
    e ∈ (grid u).edges ↔ ∃ v ∈ risks, v.map u = e :=
  mem_image

theorem bans_image {B : Type} (u : B ↪ A) (F : Edges B) (P : Finset B) :
    bans (F.image (Finset.map u)) (P.map u) ⊆ (bans F P).map u := by
  intro x hx
  obtain ⟨no,e,he,hx,sub⟩ := mem_bans.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  rw [← map_insert,map_subset_map] at sub
  exact mem_map.mpr ⟨y,mem_bans.mpr ⟨fun h => no (mem_map.mpr ⟨y,h,rfl⟩),v,hv,hy,sub⟩,rfl⟩

theorem grid_regular (u : Cell ↪ A) : Regular (grid u) := by
  constructor
  · change (univ.map u).card ≤ 9
    rw [card_map]
    decide
  · intro e he
    obtain ⟨v,hv,rfl⟩ := grid_mem.mp he
    rw [card_map]
    exact risk_three hv
  · intro Q hQ
    obtain ⟨P,_,rfl⟩ := subset_map_iff.mp (show Q ⊆ univ.map u from hQ)
    have sub : bans (grid u).edges (P.map u) ⊆ (bans risks P).map u := bans_image u risks P
    exact (card_le_card sub).trans (by rw [card_map,card_map]; exact (grid_check P).2)
  · intro e he f hf g hg
    obtain ⟨x,hx,rfl⟩ := grid_mem.mp he
    obtain ⟨y,hy,rfl⟩ := grid_mem.mp hf
    obtain ⟨z,hz,rfl⟩ := grid_mem.mp hg
    simp only [←map_union,←Finset.map_sdiff,card_map]
    exact fun a b c => cuts_cross x (risk_cut hx a) y (risk_cut hy b) z (risk_cut hz c)

theorem avoids {u : Cell ↪ A} {s : Finset A}
    (no : ∀ e ∈ (grid u).edges, ¬e ⊆ s) :
    ∃ μ : Equiv.Perm Ix, ∀ i, u (i,μ i) ∉ s := by
  let P := univ.filter (fun v => u v ∈ s)
  have f : ∀ v ∈ risks, ¬v ⊆ P := by
    intro v hv le
    apply no (v.map u) (grid_mem.mpr ⟨v,hv,rfl⟩)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp (le hy)).2
  obtain ⟨μ,hμ⟩ := feasible _ f
  exact ⟨μ,fun i hi => hμ i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

theorem grid_empty (u : Cell ↪ A) : ∀ e ∈ (grid u).edges, ¬ e ⊆ ∅ := by
  intro e he le
  have := (grid_regular u).triples _ he
  have := card_le_card le
  rw [card_empty] at this
  omega

variable {I J : Type} [Fintype I] [Fintype J] [Fintype A]

theorem grid_selection (L : I → Cell ↪ A) (R : J → Cell ↪ A)
    (dl : ∀ i j x y, L i x = L j y → i = j)
    (dr : ∀ i j x y, R i x = R j y → i = j)
    (W : Space A) (density : ∀ U ≤ W, 9*dim U ≤ 2*(univ.filter (lit U)).card) :
    ∃ (s : Finset A) (μ : I → Equiv.Perm Ix) (ν : J → Equiv.Perm Ix), detects W s ∧
      (∀ i x, L i (x,μ i x) ∉ s) ∧ (∀ j x, R j (x,ν j x) ∉ s) := by
  have sep {D : Type} (f : D → Cell ↪ A)
      (dis : ∀ i j x y, f i x = f j y → i = j) :
      ∀ i j, i ≠ j → Disjoint (grid (f i)).pts (grid (f j)).pts := by
    intro i j ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,_,eq⟩ := mem_map.mp hx
    obtain ⟨l,_,eq'⟩ := mem_map.mp hy
    exact ne (dis i j k l (eq.trans eq'.symm))
  obtain ⟨s,⟨hs,ht⟩,_,d⟩ := hall_panels (L := fun i => grid (L i)) (R := fun j => grid (R j))
    ⟨fun i => grid_empty _,fun j => grid_empty _⟩ (sep _ dl) (sep _ dr)
    (fun i => (grid_regular _).left) (fun j => (grid_regular _).right) W density
  choose μ hμ using fun i => avoids (u := L i) (hs i)
  choose ν hν using fun j => avoids (u := R j) (ht j)
  exact ⟨s,μ,ν,d,hμ,hν⟩

end
end Gillibert.Mosaic
end

section
/-! Transitive nine-point partitions admit compatible local cycles. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G]
variable {I J : Type} [Fintype I] [Fintype J]

def joinsMap (l : G → I) (r : G → J) :
    ((I → Bit) × (J → Bit)) →ₗ[Bit] (G → Bit) where
  toFun f x := f.1 (l x) - f.2 (r x)
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [mul_sub]

theorem joinsMap_dim (l : G → I) (r : G → J) :
    dim (joinsMap l r).range ≤ Fintype.card I + Fintype.card J := by
  apply (LinearMap.finrank_range_le _).trans
  simp [Module.finrank_prod]

theorem joinsMap_eq {l : G → I} {r : G → J} {s : Finset G}
    (h : detects (joinsMap l r).range s) {B : Type} (f : I → B) (g : J → B)
    (eq : ∀ x ∈ s, f (l x) = g (r x)) : ∀ x, f (l x) = g (r x) := by
  intro x
  let k := fun z : B => if z = f (l x) then (1:Bit) else 0
  let t := (k ∘ f,k ∘ g)
  have he : joinsMap l r t = 0 := by
    refine h _ ⟨t,rfl⟩ ?_
    intro z hz
    change k (f (l z)) - k (g (r z)) = 0
    rw [eq z hz,sub_self]
  by_contra hn
  have contra : k (f (l x)) - k (g (r x)) = 0 := congrFun he x
  simp [k,Ne.symm hn] at contra

omit [Fintype I] in
theorem descends (l : G → I)
    (stable : ∀ x y, l x = l y → ∀ g, l (x*g) = l (y*g))
    (p : I → G) (hp : ∀ i, l (p i) = i) (f : I → Bit) (g : G) :
    ∃ h : I → Bit, ∀ x, h (l x) = f (l (x*g)) :=
  ⟨fun i => f (l (p i*g)),fun x => congrArg f (stable _ _ (hp _) _)⟩

theorem join_grids (L : I → Cell ↪ G) (R : J → Cell ↪ G)
    (l : G → I) (r : G → J)
    (li : ∀ i x, l (L i x) = i) (ri : ∀ j x, r (R j x) = j)
    (ls : ∀ x y, l x = l y → ∀ g, l (x*g) = l (y*g))
    (rs : ∀ x y, r x = r y → ∀ g, r (x*g) = r (y*g)) :
    ∃ (s : Finset G) (μ : I → Equiv.Perm Ix) (ν : J → Equiv.Perm Ix),
      detects (joinsMap l r).range s ∧
      (∀ i x, L i (x,μ i x) ∉ s) ∧ (∀ j x, R j (x,ν j x) ∉ s) := by
  have dl : ∀ i j x y, L i x = L j y → i = j :=
    fun i j x y h => (li _ _).symm.trans ((congrArg l h).trans (li _ _))
  have dr : ∀ i j x y, R i x = R j y → i = j :=
    fun i j x y h => (ri _ _).symm.trans ((congrArg r h).trans (ri _ _))
  apply grid_selection L R dl dr
  apply density_of_invariant
  · rintro x ⟨⟨f,h⟩,rfl⟩ g
    obtain ⟨a,ha⟩ := descends l ls (fun i => L i (0,0)) (fun i => li _ _) f g
    obtain ⟨b,hb⟩ := descends r rs (fun j => R j (0,0)) (fun j => ri _ _) h g
    refine ⟨(a,b),?_⟩
    funext z
    exact congrArg₂ (· - ·) (ha z) (hb z)
  · have card {D : Type} [Fintype D] (U : D → Cell ↪ G)
        (du : ∀ i j x y, U i x = U j y → i = j) :
        9*Fintype.card D ≤ Fintype.card G := by
      have inj : Function.Injective (fun w : Cell × D => U w.2 w.1) := by
        rintro ⟨x,i⟩ ⟨y,j⟩ (he : U i x = U j y)
        obtain rfl := du _ _ _ _ he
        rw [(U i).injective he]
      simpa [Cell,Ix] using Fintype.card_le_of_injective _ inj
    have := card L dl
    have := card R dr
    have := joinsMap_dim l r
    omega

end
end Gillibert.Mosaic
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
open scoped Classical
open Equiv Equiv.Perm
open OMA.S_gillibert_ggraph_lovasz Gillibert
namespace Gillibert.Two

variable {V : Type} {Γ : SimpleGraph V} {f : Perm V}

def AtMostTwoCycles (f : Perm V) : Prop :=
  ∃ a b, ∀ z, f.SameCycle a z ∨ f.SameCycle b z

theorem crossing (hc : Γ.Connected) {a b : V} (ne : ¬ f.SameCycle a b) :
    ∃ x y, Γ.Adj x y ∧ f.SameCycle a x ∧ ¬ f.SameCycle a y := by
  by_contra! no
  apply ne
  have h := hc.preconnected a b
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  clear ne
  induction h with
  | refl => exact .refl _ _
  | tail _ e ih => exact no _ _ e ih

variable [Finite V]

theorem cycle_order (arc : ∀ x, Γ.Adj x (f x)) (x : V) :
    ∃ l : List V, l.Nodup ∧ l.IsChain Γ.Adj ∧ l.head? = some x ∧
      ∀ v, v ∈ l ↔ f.SameCycle x v := by
  let C := {v // f.SameCycle x v}
  let e : ℕ → C := fun i => ⟨(f^i) x,sameCycle_pow_right.mpr (.refl _ _)⟩
  have sur : Function.Surjective e := by
    intro v
    obtain ⟨i,t⟩ := v.2.exists_nat_pow_eq
    exact ⟨i,Subtype.ext t⟩
  have step (i j k : ℕ) (t : e i = e j) : e (i+k) = e (j+k) := by
    apply Subtype.ext
    have q : (f^i) x = (f^j) x := congrArg Subtype.val t
    change (f^(i+k)) x = (f^(j+k)) x
    rw [add_comm i,add_comm j,pow_add,pow_add,Perm.mul_apply,Perm.mul_apply,q]
  let n := Nat.card C
  have bij := orbit_bijective e sur step rfl
  let z := fun i : ℕ => (f^i) x
  let l := (List.range n).map z
  refine ⟨l,?_,?_,?_,?_⟩
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj eq
    exact congrArg Fin.val (bij.1 (a₁ := ⟨i,List.mem_range.mp hi⟩)
      (a₂ := ⟨j,List.mem_range.mp hj⟩) (Subtype.ext eq))
  · unfold l
    rw [List.isChain_map]
    apply (List.isChain_range _ _).mpr
    intro i _
    change Γ.Adj ((f^i) x) ((f^(i+1)) x)
    rw [pow_succ',Perm.mul_apply]
    exact arc _
  · have : Nonempty C := ⟨⟨x,.refl _ _⟩⟩
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.card_pos.ne')
    unfold l
    rw [hm,List.range_succ_eq_map]
    rfl
  · intro v
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact (e i).2
    · intro h
      obtain ⟨i,t⟩ := bij.2 ⟨v,h⟩
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr i.isLt,congrArg Subtype.val t⟩

theorem path_of_two_cycles [DecidableEq V] (hc : Γ.Connected)
    (arc : ∀ x, Γ.Adj x (f x)) (few : AtMostTwoCycles f) :
    ∃ (u v : V) (q : Γ.Walk u v), q.IsHamiltonian := by
  obtain ⟨a,b,two⟩ := few
  by_cases eq : f.SameCycle a b
  · obtain ⟨l,nd,ch,_,mem⟩ := cycle_order arc a
    exact path_of_order l (List.ne_nil_of_mem ((mem a).mpr (.refl _ _))) ch nd
      (fun v => (mem v).mpr ((two v).elim id (fun e => eq.trans e)))
  obtain ⟨x,y,e,hx,hy⟩ := crossing hc eq
  have hb := (two y).resolve_left hy
  obtain ⟨l,ld,lc,lh,lm⟩ := cycle_order arc x
  obtain ⟨r,rd,rc,rh,rm⟩ := cycle_order arc y
  have span (v : V) : v ∈ l.reverse ++ r := by
    rw [List.mem_append,List.mem_reverse,lm,rm]
    exact (two v).imp hx.symm.trans hb.symm.trans
  refine path_of_order _ (List.ne_nil_of_mem (span x)) ?_ ?_ span
  · refine List.isChain_append.mpr ⟨List.isChain_reverse.mpr (lc.imp (fun {_ _} a => a.symm)),
      rc,?_⟩
    simpa [lh,rh] using e
  · refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr ld,rd,?_⟩
    intro u hu v hv eq
    subst v
    rw [List.mem_reverse,lm] at hu
    rw [rm] at hv
    exact hy ((hx.trans hu).trans hv.symm)


end Gillibert.Two
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}

def Invariant (f : Perm V) (P : V → Prop) := ∀ v, P v ↔ P (f v)
def Split (f : Perm V) (x y : V) := ∃ Q, Invariant f Q ∧ Q x ∧ ¬ Q y

theorem on_cycle (a : V) : Invariant f (f.SameCycle a) := by
  intro b
  rw [Perm.sameCycle_apply_right]

theorem split_iff : Split f x y ↔ ¬ f.SameCycle x y := by
  refine ⟨?_,fun h => ⟨_,on_cycle x,.refl _ _,h⟩⟩
  rintro ⟨Q,h,first,last⟩ ⟨i,rfl⟩
  apply last
  clear last
  induction i using Int.induction_on with
  | zero => simpa
  | succ i ih => rw [add_comm,zpow_add,zpow_one,Perm.mul_apply]; exact (h _).mp ih
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Perm.mul_apply,h]; simpa using ih

variable [Finite V]

theorem single_change {P Q : V → Prop} (hq : Invariant f Q) (hx : Q x)
    (hp : ∀ v, Q v → v ≠ x → (P v ↔ P (f v))) : P x ↔ P (f x) := by
  have one (T : V → Prop) (h : ∀ v, Q v → v ≠ x → (T v ↔ T (f v)))
      (m : T x) : T (f x) := by
    have help : ∀ v, (Q (f v) ∧ T (f v)) → (Q v ∧ T v) := by
      intro v pair
      have qv := (hq _).mpr pair.1
      refine ⟨qv,?_⟩
      by_cases e : v = x
      · exact e.symm ▸ m
      · exact (h v qv e).mpr pair.2
    exact ((Core.stable_iff f (fun u => Q u ∧ T u) help x).mp ⟨hx,m⟩).2
  exact ⟨one P hp,not_imp_not.mp (one (fun v => ¬P v)
    (fun v hv ne => not_congr (hp v hv ne)))⟩

theorem merge (sep : Split f x y) {P : V → Prop}
    (h : Invariant (f * swap x y) P) : Invariant f P ∧ (P x ↔ P y) := by
  obtain ⟨Q,hq,hx,hy⟩ := sep
  have keep (v : V) (vx : v ≠ x) (vy : v ≠ y) : P v ↔ P (f v) := by
    simpa only [Perm.mul_apply,swap_apply_of_ne_of_ne vx vy] using h v
  have px := single_change (P:=P) hq hx (fun v hv ne => keep v ne (by rintro rfl; contradiction))
  have py : P y ↔ P (f x) := by simpa using h y
  have p := px.trans py.symm
  refine ⟨fun v => ?_,p⟩
  by_cases a : v = x
  · exact a.symm ▸ px
  by_cases b : v = y
  · subst v
    exact p.symm.trans (by simpa using h x)
  exact keep v a b

def states (f : Perm V) := {P : V → Prop | Invariant f P}

theorem merge_strict (sep : Split f x y) :
    (states (f * swap x y)).ncard < (states f).ncard := by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _) 
  refine ⟨fun _ h => (merge sep h).1,?_⟩
  intro s
  obtain ⟨Q,hq,hx,hy⟩ := sep
  exact hy ((merge ⟨Q,hq,hx,hy⟩ (s hq)).2.mp hx)

end
end Gillibert.Stitch
end

section
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}

def Traceable (f : Perm V) (c : V → A) (P : V → Prop) : Prop :=
  Invariant f P ∧ ∀ i j, c i = c j → (P i ↔ P j)

def Coupled (f : Perm V) (c : V → A) :=
  ∃ x y, ∀ P, Traceable f c P → P x → P y → ∀ v, P v

def Allowed (Γ : SimpleGraph V) (f : Perm V) (c : V → A) (h : Perm V) :=
  ∀ v, Γ.Adj v (h v) ∧ c v = c (f.symm (h v))

theorem replace {h : Perm V} {c : V → A} (ok : Allowed Γ f c h)
    (compatible : ∀ i j, c i = c j → i ≠ f j → Γ.Adj i (f j))
    (sep : Split h x y) (eq : c x = c y) : Allowed Γ f c (h * swap x y) := by
  intro v
  have same : c v = c (swap x y v) := by
    by_cases vx : v=x
    · simpa [vx] using eq
    by_cases vy : v=y
    · simpa [vy] using eq.symm
    rw [swap_apply_of_ne_of_ne vx vy]
  have next := same.trans (ok _).2
  refine ⟨?_,next⟩
  have ne : v ≠ h (swap x y v) := by
    obtain ⟨P,hP,hx,hy⟩ := sep
    by_cases vx : v=x
    · rw [vx,swap_apply_left]
      exact fun he => hy ((hP _).mpr (he ▸ hx))
    by_cases vy : v=y
    · rw [vy,swap_apply_right]
      exact fun he => hy (he.symm ▸ (hP x).mp hx)
    rw [swap_apply_of_ne_of_ne vx vy]
    exact (ok v).1.ne
  simpa using compatible v _ next (by simpa using ne)

variable [Finite V]

theorem best {c : V → A} (arc : ∀ v, Γ.Adj v (f v))
    (compatible : ∀ i j, c i = c j → i ≠ f j → Γ.Adj i (f j)) :
    ∃ h : Perm V, Allowed Γ f c h ∧ ∀ P, Invariant h P ↔ Traceable f c P := by
  let T := {h : Perm V // Allowed Γ f c h}
  have : Nonempty T := ⟨f,fun v => ⟨arc v,by simp⟩⟩
  obtain ⟨⟨h,ok⟩,minimal⟩ := Finite.exists_min (fun p : T => (states p.val).ncard)
  refine ⟨h,ok,fun P => ⟨fun hp => ?_,fun tr v => ?_⟩⟩
  · have agree (i j : V) (e : c i = c j) (hi : P i) : P j := by
      by_contra no
      have sep : Split h i j := ⟨P,hp,hi,no⟩
      exact (merge_strict sep).not_ge (minimal ⟨_,replace ok compatible sep e⟩)
    have both (i j : V) (e : c i = c j) := Iff.intro (agree i j e) (agree j i e.symm)
    refine ⟨fun v => ?_,both⟩
    let j := h.symm (f v)
    have g : h j = f v := h.apply_symm_apply _
    exact (both v j (by simpa only [g,f.symm_apply_apply] using (ok j).2.symm)).trans
      (by rw [← g];exact hp _)
  · exact (tr.2 v _ (ok v).2).trans (by simpa using tr.1 (f.symm (h v)))

theorem path [DecidableEq V] {c : V → A}
    (hc : Γ.Connected) (arc : ∀ v, Γ.Adj v (f v))
    (compatible : ∀ i j, c i = c j → i ≠ f j → Γ.Adj i (f j)) (few : Coupled f c) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨h,ok,test⟩ := best arc compatible
  obtain ⟨i,j,hit⟩ := few
  apply Two.path_of_two_cycles (f:=h) hc (fun v => (ok v).1)
  exact ⟨i,j,hit (fun v => h.SameCycle i v ∨ h.SameCycle j v)
    ((test _).mp (fun v => or_congr (on_cycle i v) (on_cycle j v)))
    (.inl (.refl _ _)) (.inr (.refl _ _))⟩

end
end Gillibert.Stitch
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
open scoped Classical
namespace Gillibert.Stitch
open OMA.S_gillibert_ggraph_lovasz Equiv
noncomputable section
variable {V A : Type} {Γ : SimpleGraph V} {f : Perm V} {x y : V}

variable {G : Type} [Group G] {S : Set G} {σ : Perm S}

structure Schedule (σ : Perm S) (w : Vertex G S → G) : Prop where
  source : ∀ i, point i.1 (w i) = i
  target : Function.Bijective (fun i => point (σ i.1) (w i))

def Valid (σ : Perm S) (w : Vertex G S → G) {A : Type}
    (b : Vertex G S → A) : Prop :=
  (∀ i, b i = b (point (σ i.1) (w i))) ∧ (∀ i j, w i = w j → b i = b j)

variable {w : Vertex G S → G}

def Schedule.perm (p : Schedule σ w) : Perm (Vertex G S) :=
  Equiv.ofBijective _ p.target

theorem schedule [Finite G] (σ : Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) :
    ∃ w, Schedule σ w := by
  choose e he using fun s : S => Core.layer_matching s (σ s) (ord s)
  choose x h using fun i : Vertex G S => he i.1 i.2
  refine ⟨x,fun i => ?_,?_⟩
  · rw [point,(h i).1]
  · have eq : (fun i : Vertex G S => point (σ i.1) (x i)) = sigmaCongr σ e := by
      ext1 i
      rw [point,(h i).2]; rfl
    rw [eq]
    exact (sigmaCongr σ e : Perm (Vertex G S)).bijective

theorem Schedule.edges (p : Schedule σ w) :
    ∀ i j, w i = w j → i ≠ p.perm j → (gGraph G S).Adj i (p.perm j) := by
  intro i j e ne
  change i ≠ point (σ j.1) (w j) at ne
  have neq : i.1 ≠ σ j.1 := by
    intro same
    exact ne ((p.source i).symm.trans (by rw [same,e]))
  rw [← p.source i]
  change (gGraph G S).Adj (point i.1 (w i)) (point (σ j.1) (w j))
  rw [e]
  exact adj_pt _ _ _ neq

variable [Finite G]

theorem three_labels (hc : Γ.Connected) [Finite V] [DecidableEq V]
    {c : V → A} (arc : ∀ v, Γ.Adj v (f v))
    (ok : ∀ i j, c i = c j → i ≠ f j → Γ.Adj i (f j))
    (no : ¬∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ b : V → Fin 3, Function.Surjective b ∧ (∀ i, b i = b (f i)) ∧
      (∀ i j, c i = c j → b i = b j) := by
  obtain ⟨h,ad,eq⟩ := best arc ok
  have bad : ¬ Two.AtMostTwoCycles h :=
    fun e => no (Two.path_of_two_cycles (f:=h) hc (fun v => (ad v).1) e)
  unfold Two.AtMostTwoCycles at bad
  push Not at bad
  let a := hc.nonempty.some
  obtain ⟨u,au,_⟩ := bad a a
  obtain ⟨v,av,uv⟩ := bad a u
  let b := fun i => if h.SameCycle a i then (0 : Fin 3)
    else if h.SameCycle u i then 1 else 2
  have ha := (eq _).mp (on_cycle (f:=h) a)
  have hu := (eq _).mp (on_cycle (f:=h) u)
  refine ⟨b,?_,fun i => ?_,fun i j e => ?_⟩
  · intro j
    fin_cases j
    · exact ⟨a,if_pos (.refl _ _)⟩
    · exact ⟨u,by simp [b,au,Perm.SameCycle.refl]⟩
    · exact ⟨v,by simp [b,av,uv]⟩
  · simp only [b,ha.1 i,hu.1 i]
  · simp only [b,ha.2 _ _ e,hu.2 _ _ e]

theorem obstruction (hc : (gGraph G S).Connected)
    (der : ∀ s, σ s ≠ s)
    (no : ¬∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian)
    (p : Schedule σ w) :
    ∃ b : Vertex G S → Fin 3, Function.Surjective b ∧ Valid σ w b := by
  have : Finite (Vertex G S) := finite_vertex
  have arcs (i : Vertex G S) : (gGraph G S).Adj i (p.perm i) :=
    p.edges i i rfl (fun e => der i.1 (congrArg Sigma.fst e.symm))
  exact three_labels hc arcs p.edges no


end
end Gillibert.Stitch
end

section
/-! An ordered pair of directions whose shared incidence graph consists of
three-by-three squares. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Equiv
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {I : Type} {a b : S}

structure Band (a b : S) (I : Type) where
  addr : G → I
  cell : I → Cell ↪ G
  index : ∀ i x, addr (cell i x) = i
  all : ∀ p : G, ∃ x, cell (addr p) x = p
  stable : ∀ p q, addr p = addr q → ∀ g, addr (p*g) = addr (q*g)
  row : ∀ i j x y, point a (cell i x) = point a (cell j y) ↔ i = j ∧ x.1 = y.1
  col : ∀ i j x y, point b (cell i x) = point b (cell j y) ↔ i = j ∧ x.2 = y.2

structure Route (a b : S) (u : G → G) : Prop where
  own : ∀ p, point a (u p) = point a p
  well : ∀ p q, point a p = point a q → u p = u q
  cross : ∀ p q, point b (u p) = point b (u q) → point a p = point a q

namespace Band
variable (L : Band a b I) (μ : I → Perm Ix)

def coord (p : G) : Cell := (L.all p).choose

theorem coord_spec (p : G) : L.cell (L.addr p) (L.coord p) = p := (L.all p).choose_spec

theorem coord_cell (i : I) (x : Cell) : L.coord (L.cell i x) = x := by
  have eq := L.coord_spec (L.cell i x)
  rw [L.index] at eq
  exact (L.cell i).injective eq

def horizontal (p : G) : G :=
  let i := L.addr p
  let x := (L.coord p).1
  L.cell i (x,μ i (x+1))

def vertical (p : G) : G :=
  let i := L.addr p
  let y := (L.coord p).2
  L.cell i ((μ i).symm y+1,y)

theorem horizontal_cell (i : I) (x : Cell) :
    L.horizontal μ (L.cell i x) = L.cell i (x.1,μ i (x.1+1)) := by
  simp only [horizontal,L.index,L.coord_cell]

theorem vertical_cell (i : I) (x : Cell) :
    L.vertical μ (L.cell i x) = L.cell i ((μ i).symm x.2+1,x.2) := by
  simp only [vertical,L.index,L.coord_cell]

theorem horizontal_route : Route a b (L.horizontal μ) := by
  constructor
  · intro p
    obtain ⟨x,hx⟩ := L.all p
    rw [← hx,L.horizontal_cell]
    exact (L.row _ _ _ _).mpr ⟨rfl,rfl⟩
  · intro p q
    obtain ⟨x,hx⟩ := L.all p
    obtain ⟨y,hy⟩ := L.all q
    rw [← hx,← hy,L.row,L.horizontal_cell,L.horizontal_cell]
    rintro ⟨eq,eq'⟩
    rw [eq,eq']
  · intro p q
    obtain ⟨x,hx⟩ := L.all p
    obtain ⟨y,hy⟩ := L.all q
    rw [← hx,← hy,L.horizontal_cell,L.horizontal_cell,L.col,L.row]
    rintro ⟨eq,eq'⟩
    dsimp at eq'
    rw [eq] at eq'
    exact ⟨eq,add_right_cancel ((μ _).injective eq')⟩

theorem vertical_route : Route b a (L.vertical μ) := by
  constructor
  · intro p
    obtain ⟨x,hx⟩ := L.all p
    rw [← hx,L.vertical_cell]
    exact (L.col _ _ _ _).mpr ⟨rfl,rfl⟩
  · intro p q
    obtain ⟨x,hx⟩ := L.all p
    obtain ⟨y,hy⟩ := L.all q
    rw [← hx,← hy,L.col,L.vertical_cell,L.vertical_cell]
    rintro ⟨eq,eq'⟩
    rw [eq,eq']
  · intro p q
    obtain ⟨x,hx⟩ := L.all p
    obtain ⟨y,hy⟩ := L.all q
    rw [← hx,← hy,L.vertical_cell,L.vertical_cell,L.row,L.col]
    rintro ⟨eq,eq'⟩
    dsimp at eq'
    rw [eq] at eq'
    exact ⟨eq,(μ _).symm.injective (add_right_cancel eq')⟩

theorem touches {s : Finset G} (no : ∀ i x, L.cell i (x,μ i x) ∉ s) :
    ∀ p ∈ s, L.horizontal μ p = p ∨ L.vertical μ p = p := by
  intro p hp
  obtain ⟨⟨x,y⟩,hx⟩ := L.all p
  let i := L.addr p
  have neq : x ≠ (μ i).symm y := fun h =>
    no i x (by rw [h,apply_symm_apply,← h]; exact (show L.cell (L.addr p) (x,y) ∈ s by rw [hx]; exact hp))
  have opts : ∀ x y : Ix, x ≠ y → x+1 = y ∨ y+1 = x := by decide
  rw [← hx,L.horizontal_cell,L.vertical_cell]
  change L.cell i (x,μ i (x+1)) = L.cell i (x,y) ∨
    L.cell i ((μ i).symm y+1,y) = L.cell i (x,y)
  rcases opts x ((μ i).symm y) neq with h|h
  · exact .inl (by rw [h,apply_symm_apply])
  · exact .inr (by rw [h])

end Band
end
end Gillibert.Mosaic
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
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype A]

def shades (U : Space (Signals A)) (i : Bool) (x : A) : U → Bit :=
  fun f => f.val x i

def classes {D : Type} (p : A → D) := (univ.image p).card

theorem classes_pos [Nonempty A] {D : Type} (p : A → D) : 0 < classes p :=
  card_pos.mpr (univ_nonempty.image _)

theorem classes_le {D : Type} (p : A → D) : classes p ≤ Fintype.card A :=
  card_image_le.trans (le_of_eq card_univ)

def fullShade (U : Space (Signals A)) (x : A) : Bool → U → Bit :=
  fun i => shades U i x

theorem dim_estimate {B C : Type} (U : Space (Signals A)) (p : A → B) (q : A → C)
    (hp : ∀ x y, p x = p y → shades U false x = shades U false y)
    (hq : ∀ x y, q x = q y → shades U true x = shades U true y) :
    finrank Bit U ≤ classes p + classes q := by
  let X := (univ.image p)
  let Y := (univ.image q)
  have ex (i : X) : ∃ x, p x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  have ey (i : Y) : ∃ x, q x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  choose x hx using ex
  choose y hy using ey
  let T : U →ₗ[Bit] (↥X → Bit) × (↥Y → Bit) :=
    { toFun := fun f => (fun i => f.val (x i) false,fun i => f.val (y i) true)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective T := by
    intro f g h
    apply Subtype.ext
    funext a i
    cases i
    · let j : X := ⟨p a, mem_image_of_mem p (mem_univ _)⟩
      change shades U false a f = shades U false a g
      rw [← hp (x j) a (hx j)]
      exact congrFun (congrArg Prod.fst h) j
    · let j : Y := ⟨q a, mem_image_of_mem q (mem_univ _)⟩
      change shades U true a f = shades U true a g
      rw [← hq (y j) a (hy j)]
      exact congrFun (congrArg Prod.snd h) j
  have h := T.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe] at h

theorem full_dim (U : Space (Signals A)) : finrank Bit U ≤ 2 * classes (fullShade U) := by
  rw [two_mul]
  exact dim_estimate U _ _ (fun _ _ h => congrFun h false) (fun _ _ h => congrFun h true)

variable (l r : E → A)

def offer (F : E → Prop) (e : E) : Set (ChoiceEdge A) :=
  {u | u.2.1 = l e ∧ u.2.2 = r e ∧ (F e → u.1 = true)}

omit [Fintype A] in
theorem visible [Fintype E] {U : Space (Signals A)} {e : E} (F : E → Prop) (i : Bool)
    (hi : F e → i = true) (h : shades U i (l e) ≠ shades U i (r e)) :
    e ∈ seen kernels (offer l r F) U := by
  refine (mem_seen _ _).mpr ⟨(i,l e,r e),⟨rfl,rfl,hi⟩,?_⟩
  intro sub
  exact h (funext fun f => sub f.property)

theorem split_colors [Fintype E] [Nonempty A] (F : E → Prop)
    (bd : Bound kernels (offer l r F) 2) :
    ∃ c : E → Bool, (∀ e, F e → c e = true) ∧ ∀ i, LinkedBy c l r i := by
  obtain ⟨p,hp,hd⟩ := select _ _ bd (fun e => ⟨(true,l e,r e),rfl,rfl,fun _ => rfl⟩)
  refine ⟨fun e => (p e).1,fun e => (hp e).2.2,?_⟩
  have h := linked_of_dim p hd
  rw [show (fun e => (p e).2.1) = l from funext fun e => (hp e).1,
    show (fun e => (p e).2.2) = r from funext fun e => (hp e).2.1] at h
  exact h

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

def cross {B : Type} (p : A → B) : Finset E :=
  univ.filter (fun e => p (l e) ≠ p (r e))

def boundary (s : Finset A) : Finset E :=
  univ.filter (fun e => ¬(l e ∈ s ↔ r e ∈ s))

def sites (a : A) : Finset E := univ.filter (fun e => l e = a ∨ r e = a)

@[simp] theorem mem_cross {B : Type} {p : A → B} {e : E} :
    e ∈ cross l r p ↔ p (l e) ≠ p (r e) := by simp [cross]

@[simp] theorem mem_boundary {s : Finset A} {e : E} :
    e ∈ boundary l r s ↔ ¬ (l e ∈ s ↔ r e ∈ s) := by simp [boundary]

@[simp] theorem mem_sites {a : A} {e : E} :
    e ∈ sites l r a ↔ l e = a ∨ r e = a := by simp [sites]

variable [Fintype A]

def Proper (s : Finset A) := s.Nonempty ∧ sᶜ.Nonempty
def Tough (d : ℕ) := ∀ s : Finset A, Proper s → d ≤ (boundary l r s).card

theorem fiber_proper {B : Type} {p : A → B} (hp : 2 ≤ classes p) {b : B}
    (hb : b ∈ univ.image p) : Proper (univ.filter fun a => p a = b) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  refine ⟨⟨x,by simp⟩,?_⟩
  by_contra hn
  have t : univ.image p ⊆ {p x} := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    by_contra bad
    exact hn ⟨y,by simpa using bad⟩
  have := card_le_card t
  rw [card_singleton] at this
  unfold classes at hp
  omega

theorem total_cross {B : Type} (p : A → B) :
    ∑ i ∈ univ.image p, (boundary l r (univ.filter fun a => p a = i)).card =
    2 * (cross l r p).card := by
  let T := univ.image p
  let link (i : B) (e : E) := if ¬(p (l e) = i ↔ p (r e) = i) then 1 else 0
  have each (e : E) : ∑ i ∈ T, link i e =
      if p (l e) ≠ p (r e) then 2 else 0 := by
    by_cases h : p (l e) = p (r e)
    · simp [link,h]
    have hl := mem_image_of_mem p (mem_univ (l e))
    have hr := mem_image_of_mem p (mem_univ (r e))
    have hlink (i : B) : link i e =
        (if p (l e) = i then 1 else 0) + (if p (r e) = i then 1 else 0) := by
      unfold link
      split_ifs <;> grind
    simp_rw [hlink]
    simp [sum_add_distrib,T,h,hl,hr]
  calc
    _ = ∑ i ∈ T, ∑ e, link i e := by
      simp only [boundary,link,sum_boole,T,mem_filter,mem_univ,true_and,Nat.cast_id]
    _ = ∑ e, if p (l e) ≠ p (r e) then 2 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ => each e
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem cross_bound {d : ℕ} (ht : Tough l r d) {B : Type} (p : A → B)
    (hp : 2 ≤ classes p) : d * classes p ≤ 2 * (cross l r p).card := by
  rw [← total_cross]
  have h := sum_le_sum (s := univ.image p) (f := fun _ => d)
    (fun _ hi => ht _ (fiber_proper hp hi))
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

abbrev Four := Bool × Bool
abbrev Mask := Four → Bool

def socket (b : Bool) (x y : Bool) : Four := if b then (y,x) else (x,y)

def pairCost (p : Mask) (b x : Bool) : ℕ :=
  if p (socket b x false) = p (socket b x true) then 0 else 1

def bits (p : Mask) : ℕ :=
  (p (false,false)).toNat + (p (false,true)).toNat + (p (true,false)).toNat +
  (p (true,true)).toNat

def fee (b : Option Bool) (p : Mask) : ℕ :=
  match b with
  | none => min (bits p) (4 - bits p)
  | some i => pairCost p i false + pairCost p i true

def table (a b c d : Bool) : Mask := fun i =>
  if i.1 then (if i.2 then d else c) else (if i.2 then b else a)

theorem tabulate (p : Mask) : ∃ a b c d, p = table a b c d := by
  refine ⟨p (false,false),p (false,true),p (true,false),p (true,true),?_⟩
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> rfl

theorem fee_basic (p : Mask) (i : Bool) :
    (fee (some i) p = fee none p ∨ fee (some i) p + 2 = fee none p) ∧
    fee none p % 2 = bits p % 2 := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  revert a b c d i
  decide

theorem fee_sub (o : Option Bool) (p q : Mask) :
    fee o (fun i => p i && q i) + fee o (fun i => p i || q i) ≤ fee o p + fee o q := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  obtain ⟨e,f,g,h,rfl⟩ := tabulate q
  revert o a b c d e f g h
  decide

theorem fee_strict (p q : Mask)
    (hp : fee (some false) p + 2 = fee none p)
    (hq : fee (some true) q + 2 = fee none q) :
    fee none (fun i => p i && q i) + fee none (fun i => p i || q i) <
      fee none p + fee none q ∧
    0 < bits (fun i => p i && q i) ∧ bits (fun i => p i || q i) < 4 := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  obtain ⟨e,f,g,h,rfl⟩ := tabulate q
  revert a b c d e f g h
  decide

theorem bits_sum (p : Mask) : bits p = ∑ i, (p i).toNat := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,bits]
  omega

theorem fee_zero (p : Mask) : fee none p = 0 ↔ (∀ i, p i = p (false,false)) := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  revert a b c d
  decide

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D : Type} [Fintype Z] (d : Z → Four → D)

def mask (s : Finset D) (z : Z) : Mask := fun i => decide (d z i ∈ s)

def bill (o : Z → Option Bool) (s : Finset D) := ∑ z, fee (o z) (mask d s z)

omit [Fintype Z] in
theorem mask_and (s t : Finset D) (z : Z) :
    mask d (s ∩ t) z = fun i => mask d s z i && mask d t z i := by
  ext i; simp [mask]

omit [Fintype Z] in
theorem mask_or (s t : Finset D) (z : Z) :
    mask d (s ∪ t) z = fun i => mask d s z i || mask d t z i := by
  ext i; simp [mask]

theorem bill_sub (o : Z → Option Bool) (s t : Finset D) :
    bill d o (s ∩ t) + bill d o (s ∪ t) ≤ bill d o s + bill d o t := by
  unfold bill
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [mask_and, mask_or]
  exact fee_sub _ _ _

def assign (o : Z → Option Bool) (x : Z) (a : Bool) :=
  fun z => if z = x then some a else o z

theorem bill_change (o : Z → Option Bool) (x : Z) (hx : o x = none) (a : Bool) (s : Finset D) :
    bill d (assign o x a) s + fee none (mask d s x) =
    bill d o s + fee (some a) (mask d s x) := by
  let R := univ.erase x
  have he : ∑ z ∈ R, fee (assign o x a z) (mask d s z) =
      ∑ z ∈ R, fee (o z) (mask d s z) := by
    refine sum_congr rfl fun z hz => ?_
    simp [assign,(mem_erase.mp hz).1]
  unfold bill
  rw [← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ (fun z => fee (o z) (mask d s z)) (mem_univ x)]
  simp only [R] at he
  rw [he,hx,show assign o x a x = some a by simp [assign]]
  omega

variable [Fintype D]

def Sound (k : ℕ) (o : Z → Option Bool) :=
  ∀ s : Finset D, Proper s → k ≤ bill d o s ∧ Even (bill d o s)

theorem obstruction {k : ℕ} (even : Even k) {o : Z → Option Bool} (ok : Sound d k o)
    (x : Z) (hx : o x = none) (a : Bool) (bad : ¬Sound d k (assign o x a)) :
    ∃ s : Finset D, Proper s ∧ bill d o s = k ∧
      fee (some a) (mask d s x) + 2 = fee none (mask d s x) := by
  unfold Sound at bad
  push Not at bad
  obtain ⟨s,hs,n⟩ := bad
  have h := bill_change d o x hx a s
  obtain ⟨lower,par⟩ := ok s hs
  have hh := (fee_basic (mask d s x) a).1
  refine ⟨s,hs,?_⟩
  simp only [Nat.even_iff] at par even n
  omega

theorem one_split {k : ℕ} (even : Even k) {o : Z → Option Bool} (ok : Sound d k o)
    (x : Z) (hx : o x = none) : ∃ a : Bool, Sound d k (assign o x a) := by
  by_contra! h
  obtain ⟨s,hs,se,sf⟩ := obstruction d even ok x hx false (h false)
  obtain ⟨t,ht,te,tf⟩ := obstruction d even ok x hx true (h true)
  obtain ⟨strict,nem,prt⟩ := fee_strict _ _ sf tf
  rw [← mask_and] at nem
  rw [← mask_or] at prt
  have p : Proper (s ∩ t) := by
    refine ⟨?_,hs.2.mono (compl_le_compl inter_subset_left)⟩
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad] at nem
    simp [bits,mask] at nem
  have q : Proper (s ∪ t) := by
    refine ⟨hs.1.mono subset_union_left,?_⟩
    by_contra bad
    have hu : s ∪ t = univ := by
      ext w
      exact iff_of_true (by by_contra h; exact bad ⟨w,mem_compl.mpr h⟩) (mem_univ _)
    rw [hu] at prt
    simp [bits,mask] at prt
  have lt : bill d o (s ∩ t) + bill d o (s ∪ t) < bill d o s + bill d o t := by
    unfold bill
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro z _
      rw [mask_and,mask_or]
      exact fee_sub _ _ _
    · refine ⟨x,mem_univ _,?_⟩
      rw [mask_and,mask_or,hx]
      exact strict
  have := (ok _ p).1
  have := (ok _ q).1
  omega


theorem finish_split {k : ℕ} (even : Even k) (start : Sound d k (fun _ => none)) :
    ∃ b : Z → Bool, Sound d k (fun z => some (b z)) := by
  have step (S : Finset Z) : ∃ o : Z → Option Bool, Sound d k o ∧ ∀ z ∈ S, o z ≠ none := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,start,by simp⟩
    | @insert x S hx ih =>
      obtain ⟨o,good,h⟩ := ih
      by_cases h0 : o x = none
      · obtain ⟨a,hs⟩ := one_split d even good x h0
        refine ⟨_,hs,fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · simp [assign]
        · simp [assign,ne_of_mem_of_not_mem hz hx,h z hz]
      · refine ⟨o,good,fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · exact h0
        · exact h _ hz
  obtain ⟨o,ok,h⟩ := step univ
  have e : ∀ z, ∃ b, some b = o z := by
    intro z
    cases hz : o z with
    | none => exact (h z (mem_univ _) hz).elim
    | some b => exact ⟨_,rfl⟩
  choose b hb using e
  exact ⟨b,by rwa [show (fun z => some (b z)) = o from funext hb]⟩

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A : Type} [Fintype A]

def Wide (m : ℕ) (s : Finset A) := m ≤ s.card ∧ m ≤ sᶜ.card

theorem wide_one {s : Finset A} : Wide 1 s ↔ Proper s := by
  simp [Wide, Proper, ← card_pos]

structure CutRule (w : Finset A → ℕ) : Prop where
  sym : ∀ s, w sᶜ = w s
  sub : ∀ s t, w (s ∩ t) + w (s ∪ t) ≤ w s + w t

structure Minimal (w : Finset A → ℕ) (m : ℕ) (s : Finset A) : Prop where
  good : Wide m s
  cost : ∀ t, Wide m t → w s ≤ w t
  size : ∀ t, Wide m t → w t ≤ w s → s.card ≤ t.card

variable {m : ℕ} {w : Finset A → ℕ} {s t : Finset A}

theorem minimal_exists (w : Finset A → ℕ) (h : Wide m s) : ∃ t, Minimal w m t := by
  let T := univ.filter (Wide (A := A) m)
  have he : T.Nonempty := ⟨s,by simp [T,h]⟩
  obtain ⟨u,hu,low⟩ := T.exists_min_image w he
  let W := T.filter (fun t => w t ≤ w u)
  have hh : W.Nonempty := ⟨u,by simp [W,hu]⟩
  obtain ⟨v,hv,small⟩ := W.exists_min_image card hh
  obtain ⟨vt,vu⟩ := mem_filter.mp hv
  refine ⟨v,(mem_filter.mp vt).2,fun t ht => vu.trans (low t ?_),fun t ht hh' => small t ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,ht⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hh'.trans vu⟩

theorem Minimal.half (h : Minimal w m s) (c : CutRule w) : 2*s.card ≤ Fintype.card A := by
  have he := h.size sᶜ ⟨h.good.2,by simpa using h.good.1⟩ (c.sym _).le
  rw [card_compl] at he
  omega

theorem Minimal.disjoint (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (ht : t.card = s.card) (wt : w t = w s) (ne : s ≠ t) : Disjoint s t := by
  have half := h.half c
  have ci := card_union_add_card_inter s t
  by_cases hi : m ≤ (s ∩ t).card
  · exfalso
    have wi : Wide m (s ∩ t) := ⟨hi,h.good.2.trans (card_le_card (compl_le_compl inter_subset_left))⟩
    have wu : Wide m (s ∪ t) := by
      unfold Wide
      rw [card_compl]
      have := h.good.1
      have := card_le_card (show s ⊆ s ∪ t from subset_union_left)
      omega
    have su := c.sub s t
    have lo := h.cost _ wu
    have sm := h.size _ wi (by omega)
    have hl := eq_of_subset_of_card_le inter_subset_left sm
    have hr := eq_of_subset_of_card_le inter_subset_right (ht.le.trans sm)
    exact ne (hl.symm.trans hr)
  · have cl := card_sdiff_add_card_inter s t
    have cr := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at cr
    have wl : Wide m (s \ t) := by unfold Wide; rw [card_compl]; omega
    have wr : Wide m (t \ s) := by unfold Wide; rw [card_compl]; omega
    have su := c.sub s tᶜ
    have eq : (s ∪ tᶜ)ᶜ = t \ s := by ext a; simp [and_comm]
    rw [← sdiff_eq_inter_compl,← c.sym (s ∪ tᶜ),eq,c.sym t] at su
    have lo := h.cost _ wr
    have sm := h.size _ wl (by omega)
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))


def pieces (w : Finset A → ℕ) (s : Finset A) (P : Finset A → Prop) : Finset (Finset A) :=
  univ.filter (fun t => t.card = s.card ∧ w t = w s ∧ P t)

omit [Fintype A] in
theorem wide_of_image {A' : Type} [Fintype A'] (g : Equiv.Perm A') (s' : Finset A') :
    Wide m (s'.image g) ↔ Wide m s' := by
  simp [Wide,card_compl,card_image_of_injective _ g.injective]

theorem Minimal.copy (h : Minimal w m s) (ht : t.card = s.card) (wt : w t = w s) :
    Minimal w m t where
  good := by simpa [Wide,card_compl,ht] using h.good
  cost := fun u hu => wt.le.trans (h.cost u hu)
  size := fun u hu hh => ht.le.trans (h.size u hu (hh.trans wt.le))

variable {P : Finset A → Prop}

theorem mem_pieces : t ∈ pieces w s P ↔ t.card = s.card ∧ w t = w s ∧ P t := by simp [pieces]

theorem Minimal.partition (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (P : Finset A → Prop) :
    (↑(pieces w s P) : Set (Finset A)).PairwiseDisjoint id := by
  intro t ht u hu ne
  obtain ⟨ta,tb,_⟩ := mem_pieces.mp ht
  obtain ⟨ua,ub,_⟩ := mem_pieces.mp hu
  exact (h.copy ta tb).disjoint c (by omega) (ua.trans ta.symm) (ub.trans tb.symm) ne

theorem piece_count (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (cover : ∀ a, ∃ t ∈ pieces w s P, a ∈ t) :
    (pieces w s P).card * s.card = Fintype.card A := by
  have eq : (pieces w s P).biUnion id = univ := eq_univ_of_forall (fun a =>
    mem_biUnion.mpr (cover a))
  have e := card_biUnion (h.partition c big P)
  rw [eq,card_univ] at e
  have f : ∑ t ∈ pieces w s P, (id t).card = ∑ _t ∈ pieces w s P, s.card := by
    exact sum_congr rfl fun t ht => (mem_pieces.mp ht).1
  rw [f,sum_const,smul_eq_mul] at e
  exact e.symm

omit [Fintype A] in
theorem in_image (g : Equiv.Perm A) (s : Finset A) (a : A) :
    g a ∈ s.image g ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    exact g.injective e ▸ hb
  · exact mem_image_of_mem _


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D : Type} (d : Z → Four → D)

def Moves (g : Equiv.Perm D) (v : Equiv.Perm Z) : Prop :=
  ∀ z, ∃ i : Equiv.Perm Four, ∀ j, d (v z) (i j) = g (d z j)

structure SymmetricPorts : Prop where
  blocks : ∀ a b, ∃ g v, Moves d g v ∧ g a = b
  points : ∀ x y, ∃ g v, Moves d g v ∧ v x = y
  joins : ∀ f : D → Bit, (∀ z i j, f (d z i) = f (d z j)) → ∀ a b, f a = f b

def tally (s : Finset D) (z : Z) := bits (mask d s z)
def tax (s : Finset D) (z : Z) := fee none (mask d s z)

theorem tally_sum (s : Finset D) (z : Z) :
    tally d s z = ∑ i, if d z i ∈ s then 1 else 0 := by
  rw [tally,bits_sum]
  exact sum_congr rfl fun i _ => by by_cases h : d z i ∈ s <;> simp [mask,h]

theorem tally_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) (z : Z) : tally d (s.image g) (v z) = tally d s z := by
  obtain ⟨i,hi⟩ := h z
  rw [tally_sum,tally_sum,← Equiv.sum_comp i (fun j => if d (v z) j ∈ s.image g then 1 else (0 : ℕ))]
  exact sum_congr rfl fun j _ => by simp only [hi,in_image]

theorem tax_tally (s : Finset D) (z : Z) :
    tax d s z = min (tally d s z) (4 - tally d s z) := rfl

theorem tax_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) (z : Z) : tax d (s.image g) (v z) = tax d s z := by
  rw [tax_tally,tax_tally,tally_move d h]

theorem tax_pos {s : Finset D} {z : Z} {i j : Four}
    (hi : d z i ∈ s) (hj : d z j ∉ s) : 1 ≤ tax d s z := by
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  have e := (fee_zero (mask d s z)).mp h
  have hh := (e i).trans (e j).symm
  simp [mask,hi,hj] at hh

variable [Fintype Z]

def total (s : Finset D) := ∑ z, tax d s z

theorem total_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) : total d (s.image g) = total d s := by
  unfold total
  rw [← Equiv.sum_comp v (tax d (s.image g))]
  exact sum_congr rfl fun z _ => tax_move d h s z

theorem constant_single (h : SymmetricPorts d) (a b : D) : total d {a} = total d {b} := by
  obtain ⟨g,v,x,rfl⟩ := h.blocks a b
  simpa using (total_move d x {a}).symm

omit [Fintype Z] in
theorem tally_expand (s : Finset D) (z : Z) :
    tally d s z = ∑ a ∈ s, tally d {a} z := by
  simp_rw [tally_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

theorem total_even (even : ∀ a, Even (∑ z, tally d {a} z)) (s : Finset D) :
    Even (total d s) := by
  have he : Even (∑ z, tally d s z) := by
    simp_rw [tally_expand d s]
    rw [sum_comm]
    exact even_sum _ (fun a _ => even a)
  rw [Nat.even_iff] at he ⊢
  unfold total
  rw [← he,Finset.sum_nat_mod,Finset.sum_nat_mod univ 2 (fun z => tally d s z)]
  congr 1
  exact sum_congr rfl fun z _ => (fee_basic (mask d s z) false).2

variable [Fintype D]

theorem single_proper (n : 2 ≤ Fintype.card D) (x : D) : Proper ({x} : Finset D) := by
  rw [← wide_one]
  simp [Wide,card_compl]
  omega

theorem total_rule : CutRule (total d) := by
  refine ⟨fun s => ?_,bill_sub d (fun _ => none)⟩
  apply sum_congr rfl
  intro z _
  have f : tally d sᶜ z + tally d s z = 4 := by
    rw [tally_sum,tally_sum,← sum_add_distrib]
    apply Eq.trans (b := ∑ _ : Four, (1:ℕ))
    · exact sum_congr rfl fun i _ => by by_cases h : d z i ∈ s <;> simp [h]
    · simp [Four]
  rw [tax_tally,tax_tally]
  omega

theorem single_bound (h : SymmetricPorts d) (x : D) :
    Fintype.card D * total d {x} ≤ Fintype.card Z * 4 := by
  have eq : ∑ a : D, total d {a} = Fintype.card D * total d {x} := by
    simp_rw [fun a => constant_single d h a x]
    simp
  rw [← eq]
  unfold total
  rw [sum_comm,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  have he : ∑ a : D, tally d {a} z = 4 := by
    rw [← tally_expand,tally_sum]
    simp [Four]
  exact (sum_le_sum (s := univ) (fun a _ => min_le_left (tally d {a} z) _)).trans he.le



omit [Fintype Z] in
theorem crossing (h : SymmetricPorts d) {s : Finset D} (ok : Proper s) :
    ∃ z i j, d z i ∈ s ∧ d z j ∉ s := by
  by_contra! h0
  let f : D → Bit := fun a => if a ∈ s then 1 else 0
  have he (z : Z) (i j : Four) : f (d z i) = f (d z j) := by
    have e : d z i ∈ s ↔ d z j ∈ s := ⟨h0 z i j,h0 z j i⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.joins f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem atom_bound (h : SymmetricPorts d) {s : Finset D} (m : Minimal (total d) 1 s) :
    Fintype.card Z * 2 * s.card ≤ Fintype.card D * total d s := by
  let B := pieces (total d) s (fun _ => True)
  have ok := wide_one.mp m.good
  have big : 2*1 ≤ s.card+1 := Nat.succ_le_succ m.good.1
  have mem (g : Equiv.Perm D) (v : Equiv.Perm Z) (hg : Moves d g v) :
      s.image g ∈ B := mem_pieces.mpr ⟨card_image_of_injective _ g.injective,total_move d hg s,trivial⟩
  have cover (a : D) : ∃ t ∈ B, a ∈ t := by
    obtain ⟨x,hx⟩ := ok.1
    obtain ⟨g,v,hm,rfl⟩ := h.blocks x a
    exact ⟨_,mem g v hm,mem_image_of_mem _ hx⟩
  obtain ⟨z,i,j,hi,hj⟩ := crossing d h ok
  have two (y : Z) : 2 ≤ ∑ t ∈ B, tax d t y := by
    obtain ⟨g,v,hm,rfl⟩ := h.points z y
    obtain ⟨p,hp⟩ := hm z
    let t := s.image g
    have ti : d (v z) (p i) ∈ t := by rw [hp]; exact mem_image_of_mem _ hi
    have tj : d (v z) (p j) ∉ t := by rw [hp]; exact mt (in_image g s _).mp hj
    have ht : t ∈ B := mem g v hm
    obtain ⟨u,hu,uj⟩ := cover (d (v z) (p j))
    have nt : t ≠ u := fun e => tj (e.symm ▸ uj)
    have dis : Disjoint t u := m.partition (total_rule d) big (fun _ => True) ht hu nt
    have ui := Finset.disjoint_left.mp dis ti
    have sub : ({t,u} : Finset (Finset D)) ⊆ B := by
      intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact ht
      · exact (mem_singleton.mp e).symm ▸ hu
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [sum_pair nt]
    exact Nat.add_le_add (tax_pos d ti tj) (tax_pos d uj ui)
  have lo : Fintype.card Z * 2 ≤ B.card * total d s := by
    have e := sum_le_sum (s := univ) (fun z _ => two z)
    rw [sum_comm,sum_const,card_univ,smul_eq_mul] at e
    refine le_trans e ?_
    have eq : ∑ t ∈ B, total d t = ∑ _t ∈ B, total d s :=
      sum_congr rfl fun t ht => (mem_pieces.mp ht).2.1
    rw [sum_const,smul_eq_mul] at eq
    exact eq.le
  have hc : B.card * s.card = Fintype.card D := piece_count m (total_rule d) big cover
  rw [← hc,mul_right_comm B.card]
  exact Nat.mul_le_mul_right _ lo



theorem enough (large : ∀ a, 8 ≤ ∑ z, tally d {a} z) :
    2 * Fintype.card D ≤ Fintype.card Z := by
  have he (z : Z) : ∑ a : D, tally d {a} z = 4 := by
    rw [← tally_expand,tally_sum]
    simp [Four]
  have e := sum_le_sum (s := univ) (fun a _ => large a)
  rw [sum_comm] at e
  simp only [he,sum_const,card_univ,smul_eq_mul] at e
  omega

theorem single_minimum (h : SymmetricPorts d) (x : D) (n : 2 ≤ Fintype.card D)
    (large : ∀ a, 8 ≤ ∑ z, tally d {a} z) :
    4 ≤ total d {x} ∧ ∀ s, Proper s → total d {x} ≤ total d s := by
  have hx := wide_one.mpr (single_proper n x)
  obtain ⟨s,m⟩ := minimal_exists (total d) hx
  have lb := atom_bound d h m
  have hs := m.good.1
  have dn : 0 < Fintype.card D := by omega
  have compare : total d {x} ≤ total d s := by
    rcases Nat.eq_or_lt_of_le hs with e|e
    · obtain ⟨y,rfl⟩ := card_eq_one.mp e.symm
      exact (constant_single d h x y).le
    · apply le_of_mul_le_mul_left _ dn
      apply le_trans (single_bound d h x)
      apply le_trans _ lb
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,fun t ht => compare.trans (m.cost t (wide_one.mpr ht))⟩
  apply le_trans _ (m.cost _ hx)
  apply le_of_mul_le_mul_left _ dn
  apply le_trans _ lb
  have e := enough d large
  have := Nat.mul_le_mul_left (Fintype.card Z * 2) hs
  omega

theorem split_regular (h : SymmetricPorts d) (x : D) (n : 2 ≤ Fintype.card D)
    (large : ∀ a, 8 ≤ ∑ z, tally d {a} z)
    (even : ∀ a, Even (∑ z, tally d {a} z)) :
    ∃ (k : ℕ) (b : Z → Bool), 4 ≤ k ∧
      (∀ a, bill d (fun z => some (b z)) {a} = k) ∧
      ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s := by
  obtain ⟨ge,low⟩ := single_minimum d h x n large
  obtain ⟨b,hb⟩ := finish_split d (total_even d even {x})
    (fun s hs => ⟨low s hs,total_even d even s⟩)
  refine ⟨_,b,ge,fun a => le_antisymm ?_ (hb _ (single_proper n a)).1,fun s hs => (hb s hs).1⟩
  rw [constant_single d h x a]
  apply sum_le_sum
  intro z _
  have := (fee_basic (mask d {a} z) (b z)).1
  unfold tax
  dsimp only
  omega


end Gillibert.Relief
end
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
/- A dimension count for iterative rounding with degree constraints.
The upper bounds are strictly less than four, so the token count is strict. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem count_free (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ((active x).image (pattern ρ x)).card + U.card + (frozen x).card < Fintype.card E := by
  have pos : (0 : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    obtain ⟨i,hi,lt⟩ := frac
    exact sum_pos' (fun j _ => sub_nonneg.mpr (h.le_one r j)) ⟨i,hi,sub_pos.mpr lt⟩
  have div : (U.card : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    rcases U.eq_empty_or_nonempty with hu|hu
    · simpa [hu] using pos
    have low : ∀ v ∈ U, (2 : ℚ) < ∑ i ∈ active x ∩ D v, (1 - x i) := by
      intro v hv
      have l : (6 : ℚ) ≤ (active x ∩ D v).card := by exact_mod_cast large v hv
      have f := h.subset (A := active x ∩ D v) (B := D v) (by
        intro i hi
        rw [mem_inter,and_iff_right hi])
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,f]
      linarith [cap v hv]
    have lower := sum_lt_sum_of_nonempty hu low
    have high : ∑ v ∈ U, ∑ i ∈ active x ∩ D v, (1 - x i) ≤
        2 * ∑ i ∈ active x, (1 - x i) := by
      simp only [← filter_mem_eq_inter,sum_filter]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few i)
        (sub_nonneg.mpr (h.le_one r i))
    rw [sum_const,nsmul_eq_mul] at lower
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at div
  have t := classes_le_mass r h
  have l : (((active x).image (pattern ρ x)).card : ℚ) + U.card < (active x).card := by
    linarith
  have l' : ((active x).image (pattern ρ x)).card + U.card < (active x).card := by
    exact_mod_cast l
  have add : (active x).card + (frozen x).card = Fintype.card E := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun i => 0 < x i)
  omega

theorem vanish_on_exacts {d : E → ℚ}
    (hz : ∀ i ∈ frozen x, d i = 0)
    (hf : ∀ p ∈ (active x).image (pattern ρ x),
      ∑ i ∈ active x with pattern ρ x i = p, d i = 0) :
    ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  intro A hA
  have sub : ∑ i ∈ active x ∩ A, d i = ∑ i ∈ A, d i := by
    apply sum_subset inter_subset_right
    intro i hi hn
    exact hz i (mem_frozen.mpr (fun hp => hn (mem_inter.mpr ⟨mem_active.mpr hp,hi⟩)))
  rw [← sub]
  have maps : ∀ i ∈ active x ∩ A, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ (mem_inter.mp hi).1
  rw [← sum_fiberwise_of_maps_to maps d]
  apply sum_eq_zero
  intro p hp
  by_cases hm : A ∈ p
  · have eq : (active x ∩ A).filter (fun i => pattern ρ x i = p) =
        (active x).filter (fun i => pattern ρ x i = p) := by
      ext i
      by_cases hi : pattern ρ x i = p
      · have hai : i ∈ A := (mem_filter.mp (show A ∈ pattern ρ x i by rw [hi]; exact hm)).2
        simp only [mem_filter,mem_inter,hai,and_true]
      · simp only [mem_filter,hi,and_false]
    rw [eq]
    exact hf p hp
  · apply sum_eq_zero
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha : A ∈ pattern ρ x i := mem_filter.mpr ⟨hA,(mem_inter.mp hi).2⟩
    exact (hm (he ▸ ha)).elim

theorem direction (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ d : E → ℚ, (∃ i, d i < 0) ∧ (∀ i ∈ frozen x, d i = 0) ∧
      (∀ v ∈ U, ∑ i ∈ D v, d i = 0) ∧ ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  let K := (active x).image (pattern ρ x)
  let F : (E → ℚ) →ₗ[ℚ] ((↥K → ℚ) × (↥U → ℚ) × (↥(frozen x) → ℚ)) :=
    { toFun := fun d =>
        (fun p => ∑ i ∈ active x with pattern ρ x i = p.val, d i,
         fun v => ∑ i ∈ D v.val, d i, fun i => d i.val)
      map_add' := by intro a b; ext <;> simp [sum_add_distrib]
      map_smul' := by intro c a; ext <;> simp [mul_sum] }
  have ne : ¬Function.Injective F := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,K,← Nat.add_assoc] at le
    exact (not_le_of_gt (count_free r h frac few cap large)) le
  have diff : ∃ a b : E → ℚ, F a = F b ∧ ∃ i, a i < b i := by
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨a,b,he,hne⟩ := ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hlt|hlt
    · exact ⟨a,b,he,i,hlt⟩
    · exact ⟨b,a,he.symm,i,hlt⟩
  obtain ⟨a,b,he,i,lt⟩ := diff
  have zero : F (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hz : ∀ j ∈ frozen x, (a-b) j = 0 :=
    fun j hj => congrFun (congrArg (fun z => z.2.2) zero) ⟨j,hj⟩
  exact ⟨a-b,⟨i,sub_neg.mpr lt⟩,hz,
    fun v hv => congrFun (congrArg (fun z => z.2.1) zero) ⟨v,hv⟩,
    vanish_on_exacts hz (fun p hp => congrFun (congrArg Prod.fst zero) ⟨p,hp⟩)⟩

end
end Gillibert.Clique.Round
end

section
/- Degree-bounded rounding in the case of two incidences and a strict bound.
This uses the iterative relaxation argument of Király, Lau and Singh. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

theorem reach {I : Type} [Fintype I] (s d : I → ℚ) (pos : ∀ i, 0 ≤ s i)
    (fix : ∀ i, s i = 0 → d i = 0) (neg : ∃ i, d i < 0) :
    ∃ t : ℚ, (∀ i, 0 ≤ s i + t * d i) ∧ ∃ i, s i ≠ 0 ∧ s i + t * d i = 0 := by
  let A := univ.filter (fun i => d i < 0)
  obtain ⟨i,hi⟩ := neg
  obtain ⟨j,hj,hmin⟩ := A.exists_min_image (fun k => s k / -d k)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have dj := (mem_filter.mp hj).2
  have z : 0 < -d j := neg_pos.mpr dj
  refine ⟨s j / -d j,?_,j,fun e => (ne_of_lt dj) (fix j e),?_⟩
  · intro k
    by_cases hk : d k < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hk)).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩))
      linarith
    · exact add_nonneg (pos k) (mul_nonneg (div_nonneg (pos j) z.le) (le_of_not_gt hk))
  · have e := div_mul_cancel₀ (s j) z.ne'
    linarith

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem improve (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ y : E → ℚ, Base ρ y ∧ (∀ v ∈ U, ∑ i ∈ D v, y i < 4) ∧ active y ⊆ active x ∧
      (frozen x).card + (exacts ρ x).card < (frozen y).card + (exacts ρ y).card := by
  obtain ⟨d,⟨j,hj⟩,hz,hc,he⟩ := direction r h frac few cap large
  let s : E ⊕ Finset E → ℚ := Sum.elim x (fun A => ρ A - ∑ i ∈ A, x i)
  let a : E ⊕ Finset E → ℚ := Sum.elim d (fun A => - ∑ i ∈ A, d i)
  have ps : ∀ i, 0 ≤ s i := by
    rintro (i|A)
    · exact h.pos i
    · exact sub_nonneg.mpr (h.bound A)
  have fix : ∀ i, s i = 0 → a i = 0 := by
    rintro (i|A) hi
    · exact hz i (mem_frozen.mpr (not_lt.mpr (le_of_eq hi)))
    · have ha := he A (mem_exacts.mpr (sub_eq_zero.mp hi).symm)
      exact neg_eq_zero.mpr ha
  obtain ⟨t,hp,i,hi,ht⟩ := reach s a ps fix ⟨.inl j,hj⟩
  let y := fun j => x j + t * d j
  have eq : ∀ A : Finset E, ∑ j ∈ A, y j =
      (∑ j ∈ A, x j) + t * ∑ j ∈ A, d j := by
    intro A
    simp [y,sum_add_distrib,mul_sum]
  have sub : frozen x ⊆ frozen y := by
    intro j hj
    have := hz j hj
    simpa [y,this] using (mem_frozen.mp hj)
  have sub' : exacts ρ x ⊆ exacts ρ y := by
    intro A hA
    rw [mem_exacts,eq,he A hA,mul_zero,add_zero]
    exact mem_exacts.mp hA
  have base : Base ρ y := by
    refine ⟨fun j => hp (.inl j),?_,mem_exacts.mp (sub' (mem_exacts.mpr h.full))⟩
    intro A
    have hA := hp (.inr A)
    change 0 ≤ (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) at hA
    rw [eq]
    linarith
  refine ⟨y,base,?_,?_,?_⟩
  · intro v hv
    rw [eq,hc v hv,mul_zero,add_zero]
    exact cap v hv
  · intro j hj
    by_contra hn
    exact (mem_frozen.mp (sub (mem_frozen.mpr (fun k => hn (mem_active.mpr k))))) (mem_active.mp hj)
  · rcases i with i|A
    · have ne : i ∉ frozen x := by
        intro h'
        change x i ≠ 0 at hi
        exact hi (le_antisymm (le_of_not_gt (mem_frozen.mp h')) (h.pos i))
      have lt := card_lt_card (show frozen x ⊂ frozen y from
        ⟨sub,fun hn => ne (hn (mem_frozen.mpr (not_lt.mpr (le_of_eq ht))))⟩)
      exact Nat.add_lt_add_of_lt_of_le lt (card_le_card sub')
    · have ne : A ∉ exacts ρ x := fun h' => hi (sub_eq_zero.mpr (mem_exacts.mp h').symm)
      have done : A ∈ exacts ρ y := by
        change (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) = 0 at ht
        rw [mem_exacts,eq]
        linarith
      have lt := card_lt_card (show exacts ρ x ⊂ exacts ρ y from ⟨sub',fun hn => ne (hn done)⟩)
      exact Nat.add_lt_add_of_le_of_lt (card_le_card sub) lt

/-- Two occurrences per column, strict fractional degrees below four.
The selected columns span and have degree at most five. -/
theorem round [Fintype V] (r : Rank ρ) (h : Base ρ x)
    (few : ∀ i, (univ.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v, ∑ i ∈ D v, x i < 4) :
    ∃ S : Finset E, ρ univ ≤ ρ S ∧ ∀ v, (S ∩ D v).card ≤ 5 := by
  let ok (y : E → ℚ) := Base ρ y ∧ ∀ v, 5 < (active y ∩ D v).card → ∑ i ∈ D v, y i < 4
  let P := {p : Finset E × Finset (Finset E) // ∃ y, ok y ∧ frozen y = p.1 ∧ exacts ρ y = p.2}
  have : Nonempty P := ⟨⟨(frozen x, exacts ρ x),x,⟨h,fun v _ => cap v⟩,rfl,rfl⟩⟩
  obtain ⟨p,hmax⟩ := Finite.exists_max (fun p : P => p.val.1.card + p.val.2.card)
  obtain ⟨y,⟨base,hw⟩,hy,hz⟩ := p.property
  refine ⟨active y,?_,?_⟩
  · have e : ∑ i ∈ active y, y i = ∑ i, y i :=
      base.subset (fun i hi => iff_of_true hi (mem_univ _))
    have l := base.bound (active y)
    rw [e,base.full] at l
    exact_mod_cast l
  · by_contra hn
    push Not at hn
    obtain ⟨v,hv⟩ := hn
    let U := univ.filter (fun w => 5 < (active y ∩ D w).card)
    have bound : ∀ w ∈ U, ∑ i ∈ D w, y i < 4 := fun w h' => hw w (mem_filter.mp h').2
    have few' : ∀ i, (U.filter (fun w => i ∈ D w)).card ≤ 2 :=
      fun i => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (few i)
    have frac : ∃ i ∈ active y, y i < 1 := by
      by_contra ht
      push Not at ht
      have l : ((active y ∩ D v).card : ℚ) ≤ ∑ i ∈ D v, y i := by
        have eq := base.subset (A := active y ∩ D v) (B := D v) (by
          intro i hi
          rw [mem_inter,and_iff_right hi])
        rw [← eq]
        simpa using sum_le_sum (s := active y ∩ D v) (f := fun _ => (1 : ℚ))
          (g := y) (fun i hi => ht i (mem_inter.mp hi).1)
      have t : (5 : ℚ) < (active y ∩ D v).card := by exact_mod_cast hv
      linarith [hw v hv]
    obtain ⟨z,hz',cap',sub,lt⟩ := improve r base frac few' bound (fun _ hw => (mem_filter.mp hw).2)
    have ho : ok z := by
      refine ⟨hz',fun w lt => cap' w (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      exact lt_of_lt_of_le lt (card_le_card (inter_subset_inter sub (Subset.refl _)))
    rw [hy,hz] at lt
    exact (not_le_of_gt lt) (hmax ⟨(frozen z,exacts ρ z),z,ho,rfl,rfl⟩)


end
end Gillibert.Clique.Round
end

section
/- Rank of a family of permitted linear constraints. -/
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V] [Finite V]
  (κ : E → I → Space V) (P : E → Set I)

def score (S : Finset E) (U : Space V) :=
  finrank Bit V - finrank Bit U + (S ∩ seen κ P U).card

def capacity (S : Finset E) :=
  score κ P S (Finite.exists_min (score κ P S)).choose

theorem capacity_le (S : Finset E) (U : Space V) :
    capacity κ P S ≤ score κ P S U :=
  (Finite.exists_min (score κ P S)).choose_spec U

theorem capacity_realized (S : Finset E) :
    ∃ U, capacity κ P S = score κ P S U :=
  ⟨_,rfl⟩

theorem capacity_rank : Round.Rank (capacity κ P) := by
  have sm (S : Finset E) : capacity κ P S ≤ S.card := by
    refine (capacity_le κ P S ⊤).trans ?_
    simpa [score] using card_le_card (inter_subset_left (s₁ := S)
      (s₂ := seen κ P ⊤))
  refine ⟨Nat.eq_zero_of_le_zero (sm ∅),fun i => (sm {i}).trans (by simp),?_⟩
  intro A B
  obtain ⟨U,hu⟩ := capacity_realized κ P A
  obtain ⟨W,hw⟩ := capacity_realized κ P B
  rw [hu,hw]
  refine (Nat.add_le_add (capacity_le κ P _ (U ⊓ W))
    (capacity_le κ P _ (U ⊔ W))).trans ?_
  have hi : (A ∪ B) ∩ seen κ P (U ⊓ W) ⊆
      (A ∩ seen κ P U) ∪ (B ∩ seen κ P W) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,seen_mono κ P inf_le_left h'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,seen_mono κ P inf_le_right h'⟩)
  have both : (A ∪ B) ∩ seen κ P (U ⊓ W) ∩ (A ∩ B ∩ seen κ P (U ⊔ W)) ⊆
      (A ∩ seen κ P U) ∩ (B ∩ seen κ P W) := by
    intro e he
    have hu := (mem_inter.mp (mem_inter.mp he).1).2
    have hv := mem_inter.mp (mem_inter.mp (mem_inter.mp he).2).1
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hv.1,seen_mono κ P inf_le_left hu⟩,
      mem_inter.mpr ⟨hv.2,seen_mono κ P inf_le_right hu⟩⟩
  have hsup : A ∩ B ∩ seen κ P (U ⊔ W) ⊆ (A ∩ seen κ P U) ∪ (B ∩ seen κ P W) := by
    rw [seen_sup]
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    exact mem_union.mpr ((mem_union.mp h').imp (fun hu => mem_inter.mpr ⟨(mem_inter.mp h).1,hu⟩)
      (fun hw => mem_inter.mpr ⟨(mem_inter.mp h).2,hw⟩))
  have hle := Nat.add_le_add (card_le_card (union_subset hi hsup)) (card_le_card both)
  rw [card_union_add_card_inter, card_union_add_card_inter] at hle
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have := (U ⊔ W : Space V).finrank_le
  have := (U ⊓ W : Space V).finrank_le
  unfold score
  omega


theorem full_capacity (m : ℕ) (h : Bound κ P m) :
    finrank Bit V ≤ capacity κ P univ + m := by
  obtain ⟨U,hu⟩ := capacity_realized κ P univ
  rw [hu,score,univ_inter]
  have := h U
  omega

theorem upper_capacity (m : ℕ) (S : Finset E)
    (h : finrank Bit V ≤ capacity κ P S + m) :
    ∀ U : Space V, finrank Bit U ≤ (S ∩ seen κ P U).card + m := by
  intro U
  have hh := capacity_le κ P S U
  rw [score] at hh
  have := U.finrank_le
  omega

theorem on_subset (m : ℕ) (S : Finset E)
    (h : finrank Bit V ≤ capacity κ P S + m) :
    Bound (fun e : ↥S => κ e.val) (fun e => P e.val) m := by
  intro U
  have e : S ∩ seen κ P U =
      (seen (fun e : ↥S => κ e.val) (fun e => P e.val) U).image Subtype.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨⟨x,h1⟩,(mem_seen _ _).mpr ((mem_seen _ _).mp h2),rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨i.property,(mem_seen _ _).mpr ((mem_seen (fun e : ↥S => κ e.val) (fun e => P e.val)).mp hi)⟩
  have hh := upper_capacity κ P m S h U
  rw [e,card_image_of_injective _ Subtype.val_injective] at hh
  exact hh


theorem weighted_base (x : E → ℚ) (pos : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ 1) (m : ℕ)
    (equal : ∑ i, x i + m = (finrank Bit V : ℚ))
    (cost : ∀ U : Space V, (finrank Bit U : ℚ) ≤ ∑ i ∈ seen κ P U, x i + m)
    (kernel : ∃ U : Space V, finrank Bit U = m ∧ seen κ P U = ∅) :
    Round.Base (capacity κ P) x := by
  have bound (S : Finset E) : ∑ i ∈ S, x i ≤ (capacity κ P S : ℚ) := by
    obtain ⟨U,hu⟩ := capacity_realized κ P S
    rw [hu,score,Nat.cast_add,Nat.cast_sub U.finrank_le]
    have hl := sum_le_univ_sum_of_nonneg (s := S ∪ seen κ P U) (f := x) (fun _ => pos _)
    have ht : ∑ i ∈ S ∪ seen κ P U, x i + ∑ i ∈ S ∩ seen κ P U, x i =
        ∑ i ∈ S, x i + ∑ i ∈ seen κ P U, x i := sum_union_inter
    have hi : ∑ i ∈ S ∩ seen κ P U, x i ≤ ((S ∩ seen κ P U).card : ℚ) := by
      simpa using sum_le_sum (s := S ∩ seen κ P U) (f := x) (g := fun _ => (1 : ℚ))
        (fun i _ => le i)
    linarith [cost U]
  refine ⟨pos,bound,le_antisymm (bound _) ?_⟩
  obtain ⟨U,dim,none⟩ := kernel
  have hl := capacity_le κ P univ U
  rw [score,none,inter_empty,card_empty,add_zero] at hl
  have hl' : (capacity κ P univ : ℚ) ≤ ((finrank Bit V - finrank Bit U : ℕ) : ℚ) := by
    exact_mod_cast hl
  rw [Nat.cast_sub U.finrank_le,dim] at hl'
  linarith

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

theorem double_total {d : ℕ} (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) : Fintype.card A * d = 2 * Fintype.card E := by
  have h := total_cross l r (id : A → A)
  have he (a : A) : boundary l r (univ.filter fun x => id x = a) = sites l r a := by
    ext i
    simp only [mem_boundary,mem_filter,mem_univ,true_and,id,mem_sites]
    have := distinct i
    grind
  have all : cross l r (id : A → A) = univ := by ext i; simp [distinct i]
  simpa only [he,degree,image_id,sum_const,nsmul_eq_mul,card_univ,all,Nat.cast_id] using h

def quota (n d : ℕ) : ℚ := 4 * (n - (1:ℚ)) / ((n:ℚ) * d)

theorem numbers {n d m : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ d)
    (hm : n * d = 2 * m) :
    0 ≤ quota n d ∧ quota n d ≤ 1 ∧
    (m:ℚ) * quota n d + 2 = (n:ℚ) * 2 ∧
    (d:ℚ) * quota n d < 4 := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hd' : 4 ≤ (d:ℚ) := by exact_mod_cast hd
  have hm' : (n:ℚ) * d = 2 * m := by exact_mod_cast hm
  have hn0 : 0 < (n:ℚ) := by linarith
  have hd0 : 0 < (d:ℚ) := by linarith
  unfold quota
  refine ⟨div_nonneg (by linarith) (by positivity),?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc,← eq_sub_iff_add_eq,div_eq_iff (by positivity)]
    linear_combination (-2 * (n:ℚ) + 2) * hm'
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith

theorem quota_bound {n p d m : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ d)
    (hp : p ≤ n) (hle : d * p ≤ 2 * m) :
    2 * (p:ℚ) ≤ (m:ℚ) * quota n d + 2 := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hd' : 4 ≤ (d:ℚ) := by exact_mod_cast hd
  have hle' : (d:ℚ) * p ≤ 2 * m := by exact_mod_cast hle
  have hp' : (p:ℚ) ≤ n := by exact_mod_cast hp
  have hn0 : 0 < (n:ℚ) := by linarith
  have hd0 : 0 < (d:ℚ) := by linarith
  unfold quota
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have pos : 0 ≤ (n:ℚ)-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hle' pos, mul_le_mul_of_nonneg_left hp' hd0.le]

theorem price {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (U : Space (Signals A)) :
    (finrank Bit U : ℚ) ≤
      ∑ _ ∈ seen kernels (offer l r (fun _ => False)) U, quota (Fintype.card A) d + 2 := by
  let p := fullShade U
  have bound : (finrank Bit U : ℚ) ≤ 2 * (classes p : ℚ) := by
    exact_mod_cast full_dim U
  apply bound.trans
  rw [sum_const,nsmul_eq_mul]
  by_cases hp : 2 ≤ classes p
  · have sub : cross l r p ⊆ seen kernels (offer l r (fun _ => False)) U := by
      intro i hi
      have h := (mem_cross _ _).mp hi
      have ne : ∃ b, shades U b (l i) ≠ shades U b (r i) := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨b,hb⟩ := ne
      exact visible l r _ b (fun h => h.elim) hb
    exact quota_bound hn hd (classes_le p)
      ((cross_bound l r ht p hp).trans (Nat.mul_le_mul_left _ (card_le_card sub)))
  have nc : (classes p:ℚ) ≤ 1 := by exact_mod_cast (show classes p ≤ 1 by omega)
  have hn' : 2 ≤ (Fintype.card A:ℚ) := by exact_mod_cast hn
  have q : 0 ≤ quota (Fintype.card A) d := div_nonneg (by linarith) (by positivity)
  exact (show 2 * (classes p:ℚ) ≤ 2 by linarith).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) q))

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] [Nonempty A] (l r : E → A)

omit [Fintype A] in
theorem silent : ∃ U : Space (Signals A), finrank Bit U = 2 ∧
    seen kernels (offer l r (fun _ => False)) U = ∅ := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  refine ⟨k.range,?_,eq_empty_iff_forall_notMem.mpr ?_⟩
  · rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  intro i hi
  obtain ⟨x,_,hx⟩ := (mem_seen _ _).mp hi
  apply hx
  rintro f ⟨g,rfl⟩
  exact rfl

theorem rounded {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) :
    ∃ S : Finset E, (∀ a, (S ∩ sites l r a).card ≤ 5) ∧
      ∃ c : ↥S → Bool, ∀ b, LinkedBy c (fun e => l e.val) (fun e => r e.val) b := by
  have hm := double_total l r distinct degree
  let n := Fintype.card A
  let w := quota n d
  let P := offer l r (fun _ => False)
  have dim : finrank Bit (Signals A) = n * 2 := by simp [Signals,n,finrank_pi_fintype]
  obtain ⟨pos,le,hfull,hcap⟩ := numbers hn hd hm
  have total : ∑ _ : E, w + (2:ℕ) = (finrank Bit (Signals A) : ℚ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,dim,Nat.cast_mul]
    simpa only [Nat.cast_ofNat] using hfull
  have hbase := weighted_base kernels P (fun _ => w) (fun _ => pos) (fun _ => le)
    2 total (price l r hn hd ht) (silent l r)
  have few (i : E) : (univ.filter fun a => i ∈ sites l r a).card ≤ 2 := by
    have sub : (univ.filter fun a => i ∈ sites l r a) ⊆ {l i,r i} := by
      intro a ha
      simpa only [mem_insert,mem_singleton,eq_comm] using (mem_sites _ _).mp (mem_filter.mp ha).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have cap (a : A) : ∑ _ ∈ sites l r a, w < (4:ℚ) := by
    rw [sum_const,nsmul_eq_mul,degree]
    exact hcap
  obtain ⟨S,hS,lim⟩ := Round.round (capacity_rank kernels P) hbase few cap
  have full : capacity kernels P univ + 2 = finrank Bit (Signals A) := by
    rw [hbase.full] at total
    exact_mod_cast total
  have hb := on_subset kernels P 2 S (by omega)
  obtain ⟨c,_,hc⟩ := split_colors (fun e : ↥S => l e.val) (fun e => r e.val)
    (fun _ => False) hb
  exact ⟨S,lim,c,hc⟩


def BoundDegree (l r : E → A) (S : Finset E) (k : ℕ) :=
  ∀ a, (S ∩ sites l r a).card ≤ k

def ConnectedOn (l r : E → A) (S : Finset E) :=
  ∀ f : A → Bit, (∀ e ∈ S, f (l e) = f (r e)) → ∀ x y, f x = f y

def EvenOn (l r : E → A) (S : Finset E) :=
  ∀ f : A → Bit, ∑ e ∈ S, (f (l e) + f (r e)) = 0

omit [Fintype A] [Nonempty A] in
theorem even_degree {S : Finset E} (distinct : ∀ i, l i ≠ r i)
    (ev : EvenOn l r S) (a : A) : Even (S ∩ sites l r a).card := by
  let f := fun x => if x = a then (1:Bit) else 0
  have t := ev f
  have each (e : E) : f (l e) + f (r e) =
      if e ∈ sites l r a then 1 else 0 := by
    have := distinct e
    unfold f
    simp only [mem_sites]
    split_ifs <;> first | solve | simp | grind
  simp_rw [each] at t
  rw [sum_boole,filter_mem_eq_inter] at t
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp t)

theorem eulerian_subset {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) :
    ∃ S : Finset E, ConnectedOn l r S ∧ EvenOn l r S ∧ BoundDegree l r S 4 := by
  obtain ⟨T,small,c,hc⟩ := rounded l r hn hd ht distinct degree
  obtain ⟨w,link,bal,hs⟩ := corrected c _ _ (hc false) (hc true)
  let F : E → Prop := fun e => ∃ h : e ∈ T, w ⟨e,h⟩ = r e
  let S := T.filter F
  have fe (e : ↥T) : F e.val ↔ w e = r e.val := by
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · exact fun h => ⟨e.property,h⟩
  have ev : EvenOn l r S := by
    intro f
    rw [show S = T.filter F from rfl,sum_filter,sum_subtype T (fun i => Iff.rfl)]
    refine Eq.trans ?_ (bal f)
    apply sum_congr rfl
    intro i _
    by_cases h : F i.val
    · rw [if_pos h,(fe i).mp h]
    · have h' := (hs i).resolve_right (mt (fe i).mpr h)
      rw [if_neg h,h',bit_add]
  refine ⟨S,?_,ev,?_⟩
  · intro f hf
    apply link f
    intro e
    rcases hs e with h|h
    · rw [h]
    · rw [h]
      exact hf _ (mem_filter.mpr ⟨e.property,(fe e).mpr h⟩)
  · intro a
    obtain ⟨k,hk⟩ := even_degree l r distinct ev a
    have le := (card_le_card (inter_subset_inter (filter_subset F T) (Subset.refl _))).trans (small a)
    change (S ∩ sites l r a).card ≤ 5 at le
    omega



end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

def Room (F : Finset E) :=
  ∀ (B C : Type) (p : A → B) (q : A → C),
    classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2

theorem split_of_room [Nonempty A] {F : Finset E} (h : Room l r F) :
    ∃ c : E → Bool, (∀ e ∈ F, c e = true) ∧ ∀ i, LinkedBy c l r i := by
  apply split_colors l r (fun e => e ∈ F)
  intro U
  have b := h _ _ (shades U false) (shades U true)
  have d := dim_estimate U (shades U false) (shades U true)
    (fun _ _ h => h) (fun _ _ h => h)
  refine (d.trans b).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro e he
  rcases mem_union.mp he with he | he
  · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    exact visible l r _ false (fun hi => (h₂ hi).elim) ((mem_cross _ _).mp h₁)
  · exact visible l r _ true (fun _ => rfl) ((mem_cross _ _).mp he)

theorem room_of_packing {F : Finset E}
    (h : ∀ (B : Type) (p : A → B), 2 * classes p ≤ (cross l r p \ F).card + 2) :
    Room l r F := by
  intro B C p q
  have h₁ := (h B p).trans (Nat.add_le_add_right (card_le_card
    (subset_union_left (s₂ := cross l r q))) _)
  have h₂ := (h C q).trans (Nat.add_le_add_right (card_le_card
    (sdiff_subset.trans (subset_union_right (s₁ := cross l r p \ F)))) _)
  omega

theorem room_of_four {F : Finset E} (t : Tough l r 4) (hf : F.card ≤ 4)
    (keep : ∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F) :
    Room l r F := by
  intro B C p q
  let L := (cross l r p \ F) ∪ cross l r q
  have hq : 2 ≤ classes q → 2 * classes q ≤ L.card := by
    intro hq
    have := cross_bound l r t q hq
    exact (show 2 * classes q ≤ (cross l r q).card by omega).trans
      (card_le_card subset_union_right)
  have hp : 2 ≤ classes p → 2 * classes p ≤ L.card + 4 := by
    intro hp
    have := cross_bound l r t p hp
    have sz : (cross l r p \ F).card ≤ L.card := card_le_card subset_union_left
    have he := card_le_card (show cross l r p ⊆ (cross l r p \ F) ∪ F by
      intro i hi
      by_cases h : i ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
    have := he.trans (card_union_le _ _)
    omega
  have small : 2 ≤ classes p → 0 < L.card := by
    intro hp
    have pos : 0 < (univ.image p).card := (by change 0 < classes p; omega)
    obtain ⟨b,hb⟩ := card_pos.mp pos
    obtain ⟨i,hi,hf⟩ := not_subset.mp (keep _ (fiber_proper hp hb))
    refine card_pos.mpr ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨?_,hf⟩)⟩
    rw [mem_cross]
    intro eq
    exact (mem_boundary _ _).mp hi (by simp [eq])
  change classes p + classes q ≤ L.card + 2
  omega

end Gillibert.Relief
end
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
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

def Local (F : Finset E) (x y : E → A) : Prop :=
  (∀ i, Touch l r i (x i) ∧ Touch l r i (y i)) ∧
  (∀ i ∈ F, x i = y i) ∧
  (∀ f : A → Bit, ∑ i, (if i ∈ F then f (x i) else f (x i) + f (y i)) = 0) ∧
  (∀ f : A → Bit, (∀ i, f (x i) = f (y i)) → ∀ i j, f (x i) = f (x j))

theorem even_bit {m : ℕ} (hm : Even m) (b : Bit) : m • b = 0 := by
  obtain ⟨k,rfl⟩ := hm
  rw [add_smul,bit_add]

/-- Add the prescribed incidences as temporary edges to one common vertex.
Their number is even. Each of these labels can still choose its attachment. -/
theorem adjust [Nonempty A] {F : Finset E} (hf : Even F.card)
    (c : E → Bool) (hc : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ f : A → Bit,
      ∑ i, (((if c i then 0 else f (l i) + f (r i)) +
        a i * (if c i then f (l i) + f (r i) else 0)) +
        (if i ∈ F then f (l i) else 0)) = 0 := by
  let z := Classical.arbitrary A
  let u := Sum.elim l (fun i : ↥F => l i.val)
  let v := Sum.elim r (fun _ : ↥F => z)
  let t := Sum.elim c (fun _ : ↥F => false)
  have link : LinkedBy t u v true := by
    intro f h
    exact hc f fun e he => h (.inl e) he
  obtain ⟨a,ha⟩ := parity_correction t u v link
  refine ⟨fun i => a (.inl i),fun f => ?_⟩
  have hh := ha f
  rw [Fintype.sum_sum_type] at hh
  simp only [t,u,v,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,mul_zero,
    add_zero] at hh
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_subtype F (fun _ => Iff.rfl)]
  have he : ∑ i : ↥F, (f (l i.val) + f z) = ∑ i : ↥F, f (l i.val) := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,even_bit hf,add_zero]
  rwa [he] at hh

theorem local_of_room [Fintype A] [Nonempty A] (F : Finset E)
    (hf : Even F.card) (h : Room l r F) : ∃ x y, Local l r F x y := by
  obtain ⟨c,force,span⟩ := split_of_room l r h
  obtain ⟨a,adj⟩ := adjust l r hf c (span true)
  let x (i : E) := if i ∈ F ∧ a i ≠ 0 then r i else l i
  let y (i : E) := if i ∈ F then x i else if c i ∧ a i = 0 then l i else r i
  refine ⟨x,y,?_,?_,?_,?_⟩
  · intro i
    unfold Touch
    simp only [x,y]
    split_ifs <;> simp
  · intro i hi
    simp [y,hi]
  · intro f
    rw [← adj f]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ F
    · by_cases ha : a i = 0
      · simp [x,h,force i h,ha]
      · simp [x,h,force i h,bit_nonzero _ ha,add_comm]
        rw [← add_assoc,bit_add,zero_add]
    · by_cases hc : c i = true
      · by_cases ha : a i = 0
        · simp [x,y,h,hc,ha,bit_add]
        · simp [x,y,h,hc,bit_nonzero _ ha]
      · simp [x,y,h,hc]
  · intro f h
    have hh := span false f (by
      intro i hi
      have hn : i ∉ F := fun hf => by simpa [hi] using force i hf
      simpa [x,y,hi,hn] using h i)
    exact fun i j => hh _ _

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

def Super : Prop :=
  Tough l r 4 ∧ ∀ s : Finset A, 2 ≤ s.card → 2 ≤ sᶜ.card → 5 ≤ (boundary l r s).card

omit [Fintype A] in
theorem single_site (ne : ∀ i, l i ≠ r i) (x : A) :
    boundary l r {x} = sites l r x := by
  ext i
  simp only [mem_boundary,mem_singleton,mem_sites]
  have := ne i
  grind

theorem bad_site {F : Finset E} (s : Super l r)
    (ne : ∀ i, l i ≠ r i) (size : F.card ≤ 4)
    (bad : ¬∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F) :
    ∃ z, F = sites l r z := by
  push Not at bad
  obtain ⟨p,hp,sub⟩ := bad
  have large := s.1 p hp
  have small := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (size.trans large)
  rw [← eq]
  have hl := card_pos.mpr hp.1
  have hr := card_pos.mpr hp.2
  by_cases h : 2 ≤ p.card
  · have := s.2 p h
    obtain ⟨z,hz⟩ := card_eq_one.mp (show pᶜ.card = 1 by omega)
    have hc : boundary l r p = boundary l r pᶜ := by
      ext i
      simp only [mem_boundary,mem_compl]
      tauto
    exact ⟨z,hc.trans (hz ▸ single_site l r ne z)⟩
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show p.card = 1 by omega)
  exact ⟨z,single_site l r ne z⟩

theorem extension_classes {B : Type} (z : A) (p : {x : A // x ≠ z} → B)
    (q : A → Option B) (hoz : q z = none)
    (hq : ∀ x : {x : A // x ≠ z}, q x.val = some (p x)) :
    classes p + 1 ≤ classes q := by
  let : DecidableEq (Option B) := fun a b => Classical.propDecidable (a = b)
  let T := (univ.image p).image (some : B → Option B)
  have no : none ∉ T := by simp [T]
  have eq : T.card = classes p := card_image_of_injective _ (Option.some_injective _)
  have sub : insert none T ⊆ univ.image q := by
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact mem_image.mpr ⟨z,mem_univ _,hoz⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x.val,mem_univ _,hq x⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem no,eq] at h
  exact h

theorem trimmed (t : Tough l r 4) (F : Finset E) (small : F.card ≤ 4)
    (z : A) (L R : E → {x : A // x ≠ z})
    (reg : ∀ i ∉ F, (L i).val = l i ∧ (R i).val = r i) :
    Room L R F := by
  apply room_of_packing
  intro B p
  by_cases h : classes p = 0
  · omega
  let q : A → Option B := fun a => if ha : a ≠ z then some (p ⟨a,ha⟩) else none
  have hq (a : {x : A // x ≠ z}) : q a.val = some (p a) := by simp [q,a.property]
  have big := extension_classes z p q (by simp [q]) hq
  have h1 := cross_bound l r t q (by omega)
  have sub : cross l r q ⊆ (cross L R p \ F) ∪ F := by
    intro i hi
    by_cases h : i ∈ F
    · exact mem_union_right _ h
    obtain ⟨a,b⟩ := reg i h
    refine mem_union_left _ (mem_sdiff.mpr ⟨(mem_cross _ _).mpr ?_,h⟩)
    intro eq
    exact (mem_cross _ _).mp hi (by rw [← a,← b,hq,hq,eq])
  have := (card_le_card sub).trans (card_union_le _ _)
  omega


theorem local_of_super [Nonempty A] [Nonempty E]
    (s : Super l r) (ne : ∀ i, l i ≠ r i)
    (F : Finset E) (small : F.card ≤ 4) (hf : Even F.card) :
    ∃ x y, Local l r F x y := by
  by_cases h : ∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F
  · exact local_of_room l r F hf (room_of_four l r s.1 small h)
  obtain ⟨z,hz⟩ := bad_site l r s ne small h
  let L : E → {a : A // a ≠ z} := fun i =>
    if h : l i = z then ⟨r i,fun eq => ne i (h.trans eq.symm)⟩ else ⟨l i,h⟩
  let R : E → {a : A // a ≠ z} := fun i =>
    if h : r i = z then ⟨l i,fun eq => ne i (eq.trans h.symm)⟩ else ⟨r i,h⟩
  have reg (i : E) (hi : i ∉ F) : (L i).val = l i ∧ (R i).val = r i := by
    rw [hz,mem_sites,not_or] at hi
    simp [L,R,hi.1,hi.2]
  have sub (i : E) (a : {x : A // x ≠ z}) (ha : Touch L R i a) :
      Touch l r i a.val := by
    rcases ha with rfl|rfl
    · unfold Touch L
      split <;> simp
    · unfold Touch R
      split <;> simp
  have : Nonempty {a : A // a ≠ z} := ⟨L (Classical.arbitrary E)⟩
  obtain ⟨x,y,h,fx,bal,conn⟩ :=
    local_of_room L R F hf (trimmed l r s.1 F small z L R reg)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun a => f a.val),
    fun f => conn (fun a => f a.val)⟩



end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D E : Type}

structure Links (h : E → D) (w : E → Z) (F : Finset E) : Prop where
  few : ∀ a, (F.filter fun e => h e = a).card ≤ 4
  par : ∀ a, Even (F.filter fun e => h e = a).card
  bal : ∀ f : Z → Bit, ∑ e ∈ F, f (w e) = 0
  conn : ∀ g : D → Bit,
    (∀ i ∈ F, ∀ j ∈ F, w i = w j → g (h i) = g (h j)) → ∀ a b, g a = g b

def pin (b : Z → Bool) (x : Z × Bool) (j : Bool) : Z × Four :=
  (x.1,socket (b x.1) x.2 j)

theorem pin_inj (b : Z → Bool) {x y : Z × Bool} {i j : Bool}
    (eq : pin b x i = pin b y j) : x = y ∧ i = j := by
  rcases x with ⟨z,u⟩
  rcases y with ⟨t,v⟩
  obtain rfl : z = t := congrArg Prod.fst eq
  cases h : b z <;> simp [pin,socket,h,and_comm] at * <;> tauto

variable (d : Z → Four → D) (b : Z → Bool)

def way (x : Z × Bool) (i : Bool) := d (pin b x i).1 (pin b x i).2

abbrev Joining := {x : Z × Bool // way d b x false ≠ way d b x true}

def endAt (i : Bool) (x : Joining d b) := way d b x.val i

variable [Fintype Z]

theorem split_cut (s : Finset D) :
    (boundary (endAt d b false) (endAt d b true) s).card = bill d (fun z => some (b z)) s := by
  let C := fun x => ¬(way d b x false ∈ s ↔ way d b x true ∈ s)
  let P := fun x => way d b x false ≠ way d b x true
  let f := fun x => if C x then (1:ℕ) else 0
  have he : (boundary (endAt d b false) (endAt d b true) s).card = ∑ x : Joining d b, f x.val := by
    dsimp only [f]
    rw [sum_boole (R := ℕ) (fun x : Joining d b => C x.val),Nat.cast_id]
    congr 1
  have sub : ∑ x : Joining d b, f x.val = ∑ x, f x := by
    have e : ∑ x ∈ univ.filter P, f x = ∑ x : Joining d b, f x.val :=
      sum_subtype _ (fun x => by simp [P]) _
    rw [← e,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : P x
    · rw [if_pos h]
    · have eq : way d b x false = way d b x true := of_not_not h
      rw [if_neg h]
      simp [f,C,eq]
  have cost (z : Z) (i : Bool) :
      f (z,i) = pairCost (mask d s z) (b z) i := by
    simp [f,C,way,pin,pairCost,mask]
    grind
  rw [he,sub,Fintype.sum_prod_type]
  unfold bill
  apply sum_congr rfl
  intro z _
  simp only [Fintype.sum_bool,cost,fee]
  omega

variable [Fintype D] [Nonempty D]

theorem choose_joins {k : ℕ} (ge : 4 ≤ k) (n : 2 ≤ Fintype.card D)
    (deg : ∀ a, bill d (fun z => some (b z)) {a} = k)
    (ok : ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s) :
    ∃ S : Finset (Joining d b), ConnectedOn (endAt d b false) (endAt d b true) S ∧
      ∀ a, (S ∩ sites (endAt d b false) (endAt d b true) a).card ≤ 4 ∧
        Even (S ∩ sites (endAt d b false) (endAt d b true) a).card := by
  have ne (i : Joining d b) : endAt d b false i ≠ endAt d b true i := i.property
  have de (a : D) : (sites (endAt d b false) (endAt d b true) a).card = k := by
    rw [← single_site _ _ ne,split_cut,deg]
  have ht : Tough (endAt d b false) (endAt d b true) k := by
    intro s hs
    rw [split_cut]
    exact ok _ hs
  obtain ⟨S,hc,he,hl⟩ := eulerian_subset _ _ n ge ht ne de
  refine ⟨S,hc,fun a => ?_⟩
  have heq : S ∩ sites (endAt d b false) (endAt d b true) a =
      @Inter.inter (Finset (Joining d b)) (@Finset.instInter _ (fun x y => Classical.propDecidable (x = y)))
        S (sites (endAt d b false) (endAt d b true) a) := by
    congr 2
    exact Subsingleton.elim _ _
  rw [heq]
  exact ⟨hl a,even_degree _ _ ne he a⟩



theorem connected_pins (h : E → D) (w : E → Z) (p : Z × Four → E)
    (inj : Function.Injective p) (hz : ∀ z i, w (p (z,i)) = z) (hd : ∀ z i, h (p (z,i)) = d z i)
    {k : ℕ} (ge : 4 ≤ k) (n : 2 ≤ Fintype.card D)
    (deg : ∀ a, bill d (fun z => some (b z)) {a} = k)
    (ok : ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s) :
    ∃ F, Links h w F := by
  obtain ⟨S,hc,small⟩ := choose_joins d b ge n deg ok
  let L : Joining d b × Bool → E := fun x => p (pin b x.1.val x.2)
  have li : Function.Injective L := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    obtain ⟨a,rfl⟩ := pin_inj b (inj e)
    exact Prod.ext (Subtype.ext a) rfl
  have lp (x : Joining d b) (i : Bool) : w (L (x,i)) = x.val.1 :=
    hz x.val.1 (socket (b x.val.1) x.val.2 i)
  have le (x : Joining d b) (i : Bool) : h (L (x,i)) = endAt d b i x :=
    hd x.val.1 (socket (b x.val.1) x.val.2 i)
  let F := (S ×ˢ univ).image L
  have mem (x : Joining d b) (hx : x ∈ S) (i : Bool) : L (x,i) ∈ F :=
    mem_image_of_mem _ (mem_product.mpr ⟨hx,mem_univ i⟩)
  have cnt (a : D) : (F.filter fun e => h e = a).card =
      (S ∩ sites (endAt d b false) (endAt d b true) a).card := by
    let T := sites (endAt d b false) (endAt d b true) a
    have e (x : Joining d b) :
        (if h (L (x,true)) = a then 1 else (0:ℕ)) + (if h (L (x,false)) = a then 1 else 0)
          = if x ∈ T then 1 else 0 := by
      have ne : endAt d b false x ≠ endAt d b true x := x.property
      simp only [le,T,mem_sites]
      split_ifs <;> grind
    rw [← Nat.cast_id (F.filter fun i => h i = a).card,← sum_boole (R := ℕ) (fun i => h i = a)]
    unfold F
    rw [sum_image li.injOn,sum_product]
    simp only [Fintype.sum_bool,e]
    rw [sum_boole,filter_mem_eq_inter,Nat.cast_id]
  refine ⟨F,fun a => (cnt a).le.trans (small a).1,
    fun a => by rw [cnt]; exact (small a).2,?_,?_⟩
  · intro f
    unfold F
    rw [sum_image li.injOn,sum_product]
    simp only [Fintype.sum_bool,lp,bit_add,sum_const_zero]
  · intro g hg
    apply hc g
    intro x hx
    rw [← le,← le]
    exact hg _ (mem x hx false) _ (mem x hx true) (by rw [lp,lp])


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D E : Type} (h : E → D) (w : E → Z)

structure Motion (g : Equiv.Perm D) (v : Equiv.Perm Z) (u : Equiv.Perm E) : Prop where
  group : ∀ i, h (u i) = g (h i)
  point : ∀ i, w (u i) = v (w i)

structure Action : Prop where
  blocks : ∀ a b, ∃ g v u, Motion h w g v u ∧ g a = b
  points : ∀ x y, ∃ g v u, Motion h w g v u ∧ v x = y
  joins : ∀ f : D → Bit, (∀ i j, w i = w j → f (h i) = f (h j)) → ∀ a b, f a = f b

theorem relabel (p : Z × Four ≃ E) (hp : ∀ z i, w (p (z,i)) = z)
    (act : Action h w) :
    SymmetricPorts (fun z i => h (p (z,i))) := by
  let d := fun z i => h (p (z,i))
  have move (g : Equiv.Perm D) (v : Equiv.Perm Z) (u : Equiv.Perm E)
      (hm : Motion h w g v u) : Moves d g v := by
    intro z
    let m : Four → Four := fun i => (p.symm (u (p (z,i)))).2
    have e (i : Four) : p (v z,m i) = u (p (z,i)) := by
      have hv : w (u (p (z,i))) = v z := by rw [hm.point,hp]
      generalize hu : u (p (z,i)) = j at hv ⊢
      unfold m
      rw [hu,← hv]
      obtain ⟨⟨t,a⟩,rfl⟩ := p.surjective j
      simp [hp]
    have hi : Function.Injective m := by
      intro i j he
      have a : u (p (z,i)) = u (p (z,j)) := by rw [← e,← e,he]
      exact congrArg Prod.snd (p.injective (u.injective a))
    refine ⟨Equiv.ofBijective m (Finite.injective_iff_bijective.mp hi),fun i => ?_⟩
    change h (p (v z,m i)) = g (h (p (z,i)))
    rw [e,hm.group]
  constructor
  · intro a b
    obtain ⟨g,v,u,hm,he⟩ := act.blocks a b
    exact ⟨g,v,move g v u hm,he⟩
  · intro a b
    obtain ⟨g,v,u,hm,he⟩ := act.points a b
    exact ⟨g,v,move g v u hm,he⟩
  · intro f hf
    apply act.joins f
    intro i j he
    obtain ⟨⟨z,k⟩,rfl⟩ := p.surjective i
    obtain ⟨⟨y,l⟩,rfl⟩ := p.surjective j
    rw [hp,hp] at he
    subst y
    exact hf z k l

variable [Fintype E]

theorem number_ports (four : ∀ z, (univ.filter fun i => w i = z).card = 4) :
    ∃ p : Z × Four ≃ E, ∀ z i, w (p (z,i)) = z := by
  have eq (z : Z) : Fintype.card Four = Fintype.card {i // w i = z} := by
    rw [Fintype.card_subtype,four]
    simp [Four]
  let q := fun z => Fintype.equivOfCardEq (eq z)
  let p : Z × Four → E := fun x => (q x.1 x.2).val
  have hp (z i) : w (p (z,i)) = z := (q z i).property
  have hi : Function.Injective p := by
    rintro ⟨z,i⟩ ⟨y,j⟩ e
    have t : z = y := by rw [← hp z i,e,hp]
    subst y
    exact Prod.ext rfl ((q z).injective (Subtype.ext e))
  have hs : Function.Surjective p := by
    intro i
    obtain ⟨j,hj⟩ := (q (w i)).surjective ⟨i,rfl⟩
    exact ⟨(w i,j),congrArg Subtype.val hj⟩
  exact ⟨Equiv.ofBijective p ⟨hi,hs⟩,hp⟩

variable [Fintype Z] [Fintype D] [Nonempty D]

theorem external_ports (act : Action h w) (four : ∀ z, (univ.filter fun i => w i = z).card = 4)
    (cnt : ∀ a, 8 ≤ (univ.filter fun i => h i = a).card ∧ Even (univ.filter fun i => h i = a).card) :
    ∃ F, Links h w F := by
  by_cases n : 2 ≤ Fintype.card D
  · obtain ⟨p,hp⟩ := number_ports w four
    let d := fun z i => h (p (z,i))
    have act' : SymmetricPorts d := relabel h w p hp act
    have e (a : D) : ∑ z, tally d {a} z = (univ.filter fun i => h i = a).card := by
      have hh := Equiv.sum_comp p (fun i => if h i = a then 1 else (0 : ℕ))
      rw [Fintype.sum_prod_type,sum_boole,Nat.cast_id] at hh
      simp only [tally_sum,mem_singleton,d]
      exact hh
    obtain ⟨k,b,ge,deg,ok⟩ := split_regular d act' (Classical.arbitrary D) n
      (fun a => by rw [e]; exact (cnt a).1) (fun a => by rw [e]; exact (cnt a).2)
    exact connected_pins d b h w p p.injective hp (fun _ _ => rfl) ge n deg ok
  · have : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨∅,by simp,by simp,by simp,fun _ _ a b => by rw [Subsingleton.elim a b]⟩




end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

structure Respects (g : Equiv.Perm A) (u : Equiv.Perm E) : Prop where
  left : ∀ i, l (u i) = g (l i)
  right : ∀ i, r (u i) = g (r i)

structure Region : Prop where
  sep : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true)
  unique : ∀ i j, l i = l j → r i = r j → i = j
  deg : ∀ x, (sites l r x).card = 4
  con : ConnectedOn l r univ
  move : ∀ i x, ∃ g u, Respects l r g u ∧ (l (u i) = x ∨ r (u i) = x)

omit [Fintype E] in
theorem separated (c : A → Bool) (a : ∀ i, c (l i) = false) (b : ∀ i, c (r i) = true) :
    ∀ i, l i ≠ r i := by
  intro i e
  have := a i
  rw [e,b] at this
  contradiction

theorem Region.ne (h : Region l r) : ∀ i, l i ≠ r i := by
  obtain ⟨c,a,b⟩ := h.sep
  exact separated l r c a b

def cuts (s : Finset A) := (boundary l r s).card
def inside (s : Finset A) := univ.filter (fun i => l i ∈ s ∧ r i ∈ s)

theorem cuts_count (s : Finset A) :
    cuts l r s = ∑ i, if ¬(l i ∈ s ↔ r i ∈ s) then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  rfl

theorem cuts_move (s : Finset A) {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) :
    cuts l r (s.image g) = cuts l r s := by
  rw [cuts_count,cuts_count,← Equiv.sum_comp u (fun i => if ¬(l i ∈ s.image g ↔ r i ∈ s.image g)
    then 1 else (0 : ℕ))]
  exact sum_congr rfl fun i _ => by simp only [h.left,h.right,in_image]

theorem cut_volume (h : Region l r) (s : Finset A) :
    cuts l r s + 2 * (inside l r s).card = s.card * 4 := by
  have eq : ∑ x ∈ s, (sites l r x).card = s.card * 4 := by simp [h.deg]
  have se (x : A) : (sites l r x).card = ∑ i, if l i = x ∨ r i = x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have each (i : E) (x : A) :
      (if l i = x ∨ r i = x then 1 else (0:ℕ)) =
      (if l i = x then 1 else 0) + (if r i = x then 1 else 0) := by
    have := Region.ne l r h i
    split_ifs <;> grind
  have ie : (inside l r s).card = ∑ i, if l i ∈ s ∧ r i ∈ s then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [se] at eq
  rw [sum_comm] at eq
  rw [← eq,cuts_count,ie,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [each i]
  rw [sum_add_distrib]
  by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;> simp [a,b,eq_comm]

theorem small_inside (h : Region l r) (s : Finset A) :
    4 * (inside l r s).card ≤ s.card * s.card := by
  obtain ⟨c,cl,cr⟩ := h.sep
  let L := s.filter (fun x => c x = false)
  let R := s.filter (fun x => ¬c x = false)
  have size : L.card + R.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun x => c x = false)
  have ub : (inside l r s).card ≤ L.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun i => (l i,r i))
    · intro i hi
      obtain ⟨a,b⟩ := (mem_filter.mp hi).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,cl i⟩,mem_filter.mpr ⟨b,by simp [cr]⟩⟩
    · exact fun i _ j _ e => h.unique i j (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [← size]
  nlinarith [sq_nonneg ((L.card:ℤ)-R.card)]

theorem nonsmall (h : Region l r) {s : Finset A} (large : 2 ≤ s.card) (low : cuts l r s ≤ 4) :
    5 ≤ s.card := by
  have e := cut_volume l r h s
  have u := small_inside l r h s
  by_contra! h'
  interval_cases s.card <;> omega



variable [Fintype A]

theorem cut_rule : CutRule (cuts l r) := by
  constructor
  · intro s
    unfold cuts
    have e : boundary l r sᶜ = boundary l r s := by
      ext i
      simp only [mem_boundary,mem_compl]
      tauto
    rw [e]
  · intro s t
    simp_rw [cuts_count]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;>
      by_cases c : l i ∈ t <;> by_cases f : r i ∈ t <;> simp [a,b,c,f]

theorem positive_cut (h : Region l r) {s : Finset A} (ok : Proper s) :
    (boundary l r s).Nonempty := by
  by_contra bad
  let f : A → Bit := fun x => if x ∈ s then 1 else 0
  have he (i : E) (_ : i ∈ (univ : Finset E)) : f (l i) = f (r i) := by
    have e : l i ∈ s ↔ r i ∈ s := by
      by_contra n
      exact bad ⟨i,(mem_boundary _ _).mpr n⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.con f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem exit_everywhere (h : Region l r) {s : Finset A} (m : Minimal (cuts l r) 2 s)
    (big : 5 ≤ s.card) : s.card ≤ cuts l r s := by
  have ok : Proper s := wide_one.mp ⟨le_trans (by decide) m.good.1,le_trans (by decide) m.good.2⟩
  obtain ⟨i,hi⟩ := positive_cut l r h ok
  have edge := (mem_boundary l r).mp hi
  let pt := fun j => if l j ∈ s then l j else r j
  have cover : s ⊆ (boundary l r s).image pt := by
    intro x hx
    obtain ⟨g,u,hu,hit⟩ := h.move i x
    have dis : s = s.image g ∨ Disjoint s (s.image g) := by
      exact or_iff_not_imp_left.mpr (m.disjoint (cut_rule l r) (by omega)
        (card_image_of_injective _ g.injective) (cuts_move _ _ s hu))
    have no : ¬(l (u i) ∈ s ∧ r (u i) ∈ s) := by
      rintro ⟨a,b⟩
      rw [hu.left] at a
      rw [hu.right] at b
      rcases dis with e|e
      · rw [e,in_image] at a b
        exact edge (iff_of_true a b)
      · exact edge (iff_of_false (fun p => disjoint_left.mp e a (mem_image_of_mem _ p))
          (fun p => disjoint_left.mp e b (mem_image_of_mem _ p)))
    refine mem_image.mpr ⟨u i,(mem_boundary _ _).mpr ?_,?_⟩
    · grind
    · unfold pt
      split_ifs <;> grind
  exact (card_le_card cover).trans card_image_le

theorem strict_cut (h : Region l r) {t : Finset A} (ht : Wide 2 t) :
    5 ≤ cuts l r t := by
  obtain ⟨s,m⟩ := minimal_exists (cuts l r) ht
  apply le_trans _ (m.cost _ ht)
  by_contra! low
  have big := nonsmall l r h m.good.1 (by omega)
  exact (not_le_of_gt low) (big.trans (exit_everywhere l r h m big))

theorem super_of_region (h : Region l r) : Super l r := by
  refine ⟨fun s hs => ?_,fun _ a b => strict_cut _ _ h ⟨a,b⟩⟩
  have hl := (wide_one.mpr hs).1
  have hr := (wide_one.mpr hs).2
  rcases Nat.eq_or_lt_of_le hl with e|a
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e.symm
    rw [single_site _ _ (Region.ne _ _ h),h.deg]
  rcases Nat.eq_or_lt_of_le hr with e|b
  · obtain ⟨x,hx⟩ := card_eq_one.mp e.symm
    change 4 ≤ cuts l r s
    rw [← (cut_rule l r).sym s,hx,cuts,single_site _ _ (Region.ne _ _ h),h.deg]
  exact le_trans (by decide) (strict_cut _ _ h ⟨a,b⟩)




end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E D Z : Type} [Fintype E] [Nonempty E]

theorem supported_path [DecidableEq E] (l r : E → A) (b : Balanced l r)
    (link : ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → ∀ i j, f (l i) = f (l j))
    (Γ : SimpleGraph E) (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  let P := fun x => ∃ i, Touch l r i x
  let L : E → Subtype P := fun i => ⟨l i,i,.inl rfl⟩
  let R : E → Subtype P := fun i => ⟨r i,i,.inr rfl⟩
  have extend (f : Subtype P → Bit) : ∃ g : A → Bit, ∀ x : Subtype P, g x.val = f x :=
    ⟨Function.extend Subtype.val f (fun _ => 0),Subtype.val_injective.extend_apply _ _⟩
  have bal : Balanced L R := by
    intro f
    obtain ⟨g,hg⟩ := extend f
    have le (i : E) : f (L i) = g (l i) := (hg (L i)).symm
    have re (i : E) : f (R i) = g (r i) := (hg (R i)).symm
    simp_rw [le,re]
    exact b g
  have con : Linked L R := by
    intro f he
    obtain ⟨g,hg⟩ := extend f
    have e (i : E) : g (l i) = g (r i) := (hg (L i)).trans ((he i).trans (hg (R i)).symm)
    have rep (x : Subtype P) : ∃ i, f x = g (l i) := by
      obtain ⟨i,hi⟩ := x.property
      refine ⟨i,(hg x).symm.trans ?_⟩
      rcases hi with a|a
      · rw [← a]
      · rw [← a,e]
    intro x y
    obtain ⟨i,hi⟩ := rep x
    obtain ⟨j,hj⟩ := rep y
    exact hi.trans ((link g e i j).trans hj.symm)
  obtain ⟨x,s,hs,hn,hc⟩ := euler con bal
  have pt (i : E) (a : Subtype P) (h : Touch L R i a) : Touch l r i a.val := by
    rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  exact path_of_order s (List.ne_nil_of_mem (hc (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a.val i j (pt i a hi) (pt j a hj)) hn) hn hc

def triple (l r : E → A) (w : E → Z) (i : E) : A ⊕ Z → Prop :=
  Sum.elim (Touch l r i) (fun z => w i = z)

abbrev Fiber {X : Type} (q : X → D) (a : D) := {i : X // q i = a}
def restrictTo {X : Type} (h : E → D) (a : D) (f : E → X) : Fiber h a → X := fun i => f i.val

variable [Fintype D] (l r : E → A) (h : E → D) (w : E → Z)

theorem glue_path [DecidableEq E] {F : Finset E} (links : Links h w F)
    (surj : Function.Surjective h)
    (loc : ∀ a, ∃ x y, Local (restrictTo h a l) (restrictTo h a r)
      (F.subtype (fun i => h i = a)) x y)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  choose x y good using loc
  let X := fun i => x (h i) ⟨i,rfl⟩
  let Y := fun i => y (h i) ⟨i,rfl⟩
  have ex (a : D) (i : Fiber h a) : X i.val = x a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have ey (a : D) (i : Fiber h a) : Y i.val = y a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have hit (i : E) : Touch l r i (X i) ∧ Touch l r i (Y i) :=
    (good (h i)).1 ⟨i,rfl⟩
  have eq (i : E) (hi : i ∈ F) : X i = Y i :=
    (good (h i)).2.1 ⟨i,rfl⟩ (by simpa)
  let L : E → A ⊕ Z := fun i => .inl (X i)
  let R : E → A ⊕ Z := fun i => if i ∈ F then .inr (w i) else .inl (Y i)
  have bal : Balanced L R := by
    intro f
    let u := fun a => f (.inl a)
    let v := fun z => f (.inr z)
    let cost := fun i => if i ∈ F then u (X i) else u (X i) + u (Y i)
    have each (i) : f (L i) + f (R i) = cost i + (if i ∈ F then v (w i) else 0) := by
      by_cases hh : i ∈ F <;> simp [L,R,cost,u,v,hh]
    have zero (a : D) : ∑ i : Fiber h a, cost i.val = 0 := by
      simpa only [cost,ex,ey,mem_subtype] using (good a).2.2.1 u
    simp_rw [each]
    rw [sum_add_distrib,← Fintype.sum_fiberwise h cost,← sum_filter]
    simp only [zero,sum_const_zero,filter_mem_eq_inter,univ_inter,links.bal,add_zero]
  have con : ∀ f : A ⊕ Z → Bit, (∀ i, f (L i) = f (R i)) → ∀ i j, f (L i) = f (L j) := by
    intro f hf
    let u := fun a => f (.inl a)
    have e (i : E) : u (X i) = u (Y i) := by
      by_cases hi : i ∈ F
      · rw [eq i hi]
      · simpa only [L,R,if_neg hi] using hf i
    choose t ht using surj
    let g : D → Bit := fun a => f (L (t a))
    have same (i : E) : f (L i) = g (h i) := by
      have hh (a : D) (j : Fiber h a) : u (x a j) = u (y a j) := by rw [← ex,← ey,e]
      have he := (good (h i)).2.2.2 u (hh _) ⟨i,rfl⟩ ⟨t (h i),ht _⟩
      rw [← ex,← ex] at he
      exact he
    have gx (i : E) (hi : i ∈ F) : g (h i) = f (.inr (w i)) := by
      rw [← same,hf]
      simp only [R,if_pos hi]
    have a := links.conn g (fun i hi j hj hw => by rw [gx i hi,gx j hj,hw])
    exact fun i j => (same i).trans ((a _ _).trans (same j).symm)
  have touch (p : A ⊕ Z) (i : E) (ht : Touch L R i p) : triple l r w i p := by
    rcases ht with e|e
    · rw [← e]
      exact (hit _).1
    rw [← e]
    unfold R
    split
    · exact rfl
    · exact (hit _).2
  exact supported_path L R bal con Γ (fun p i j hi hj => adj p i j (touch _ _ hi) (touch _ _ hj))


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E Z : Type} (l r : E → A)

def coincide : Setoid A where
  r x y := ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → f x = f y
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h j f hf => (h f hf).trans (j f hf)⟩

abbrev Zone := Quotient (coincide l r)

local instance (priority := high) : DecidableEq (Zone l r) := fun _ _ => Classical.propDecidable _

def q : A → Zone l r := Quotient.mk _
def mark (i : E) := q l r (l i)

theorem q_eq {x y : A} :
    q l r x = q l r y ↔ ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → f x = f y :=
  Quotient.eq

theorem q_mark (i : E) : q l r (r i) = mark l r i :=
  (q_eq l r).mpr fun _ e => (e i).symm

theorem incident {i : E} {x : A} (h : Touch l r i x) : q l r x = mark l r i := by
  rcases h with rfl|rfl
  · rfl
  exact q_mark l r _

def induce {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) : Equiv.Perm (Zone l r) :=
  Quotient.congr g (by
    intro x y
    constructor
    · intro he f hf
      apply he (fun z => f (g z))
      intro i
      rw [← h.left,← h.right]
      exact hf _
    · intro he f hf
      have hh (i : E) : f (g.symm (l i)) = f (g.symm (r i)) := by
        obtain ⟨j,rfl⟩ := u.surjective i
        simp only [h.left,h.right,Equiv.symm_apply_apply,hf]
      have ht := he (fun z => f (g.symm z)) hh
      simpa using ht)

theorem mark_move {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) (i : E) :
    mark l r (u i) = induce l r h (mark l r i) := by
  unfold mark
  rw [h.left]
  rfl

variable (a : Zone l r)

abbrev members := Fiber (q l r) a
abbrev indices := Fiber (mark l r) a

def leftIn (i : indices l r a) : members l r a := ⟨l i.val,i.property⟩
def rightIn (i : indices l r a) : members l r a := ⟨r i.val,(q_mark _ _ _).trans i.property⟩

theorem inside_con (f : members l r a → Bit)
    (hf : ∀ i, f (leftIn l r a i) = f (rightIn l r a i)) :
    ∀ x y, f x = f y := by
  let g : A → Bit := fun x => if h : q l r x = a then f ⟨x,h⟩ else 0
  have e (i : E) : g (l i) = g (r i) := by
    by_cases h : mark l r i = a
    · have h1 : q l r (l i) = a := h
      have h2 := (q_mark l r i).trans h
      simp only [g,dif_pos h1,dif_pos h2]
      exact hf ⟨i,h⟩
    · have h1 : ¬q l r (l i) = a := h
      have h2 : ¬q l r (r i) = a := by rw [q_mark]; exact h
      simp only [g,dif_neg h1,dif_neg h2]
  intro x y
  have eq := (q_eq _ _).mp (x.property.trans y.property.symm) g e
  simpa only [g,dif_pos x.property,dif_pos y.property] using eq


theorem inside_move
    (move : ∀ i x, ∃ g u, Respects l r g u ∧ Touch l r (u i) x) (i : indices l r a) (x : members l r a) :
    ∃ g u, Respects (leftIn l r a) (rightIn l r a) g u ∧
      (leftIn l r a (u i) = x ∨ rightIn l r a (u i) = x) := by
  obtain ⟨g,u,hu,hit⟩ := move i.val x.val
  let v := induce l r hu
  have fixed : v a = a := by
    calc
      _ = v (mark l r i.val) := congrArg v i.property.symm
      _ = _ := ((mark_move l r hu _).symm.trans (incident _ _ hit).symm).trans x.property
  have fix (y) : y = a ↔ v y = a :=
    ⟨fun e => (congrArg v e).trans fixed,fun e => v.injective (e.trans fixed.symm)⟩
  have ga (x : A) : q l r x = a ↔ q l r (g x) = a := fix _
  have ua (j : E) : mark l r j = a ↔ mark l r (u j) = a := by
    rw [mark_move l r hu]
    exact fix _
  refine ⟨g.subtypeEquiv ga,u.subtypeEquiv ua,
    ⟨fun j => Subtype.ext (hu.left j.val),fun j => Subtype.ext (hu.right j.val)⟩,?_⟩
  exact hit.imp Subtype.ext Subtype.ext

variable [Fintype E]

theorem inside_deg (deg : ∀ x, (sites l r x).card = 4) (x : members l r a) :
    (sites (leftIn l r a) (rightIn l r a) x).card = 4 := by
  have he : sites (leftIn l r a) (rightIn l r a) x =
      (sites l r x.val).subtype (fun i => mark l r i = a) := by
    ext i
    simp only [mem_sites,mem_subtype,Subtype.ext_iff,leftIn,rightIn]
  rw [he,card_subtype,filter_eq_self.mpr,deg]
  exact fun i hi => (incident l r ((mem_sites l r).mp hi)).symm.trans x.property



variable (w : E → Z)

structure Layers : Prop where
  sep : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true)
  unique : ∀ i j, l i = l j → r i = r j → i = j
  deg : ∀ x, (sites l r x).card = 4
  four : ∀ z, (univ.filter fun i => w i = z).card = 4
  move : ∀ i x, ∃ g u, ∃ v : Equiv.Perm Z, Respects l r g u ∧ (∀ e, w (u e) = v (w e)) ∧ Touch l r (u i) x
  transit : ∀ x y, ∃ g u, ∃ v : Equiv.Perm Z, Respects l r g u ∧ (∀ e, w (u e) = v (w e)) ∧ v x = y
  con : ∀ f : E → Bit, (∀ i j p, triple l r w i p → triple l r w j p → f i = f j) →
    ∀ i j, f i = f j

theorem zone_region (lay : Layers l r w) :
    Region (leftIn l r a) (rightIn l r a) := by
  obtain ⟨c,cl,cr⟩ := lay.sep
  refine ⟨⟨fun x => c x.val,fun i => cl _,fun i => cr _⟩,?_,inside_deg l r a lay.deg,
    fun f hf => inside_con l r a f (fun i => hf i (mem_univ i)),?_⟩
  · intro i j e f
    exact Subtype.ext (lay.unique i.val j.val (congrArg Subtype.val e) (congrArg Subtype.val f))
  · apply inside_move l r a
    intro i x
    obtain ⟨g,u,v,hu,_,he⟩ := lay.move i x
    exact ⟨g,u,hu,he⟩

theorem mark_onto (deg : ∀ x, (sites l r x).card = 4) :
    Function.Surjective (mark l r) := by
  intro b
  obtain ⟨x,hx⟩ := Quotient.exists_rep b
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sites l r x).card by rw [deg]; decide)
  exact ⟨i,(incident l r ((mem_sites l r).mp hi)).symm.trans hx⟩

theorem zone_action (lay : Layers l r w) : Action (mark l r) w := by
  have surj := mark_onto l r lay.deg
  constructor
  · intro b c
    obtain ⟨i,rfl⟩ := surj b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep c
    obtain ⟨g,u,v,hu,hw,ht⟩ := lay.move i x
    exact ⟨_,v,u,⟨mark_move l r hu,hw⟩,(mark_move l r hu i).symm.trans (incident l r ht).symm⟩
  · intro x y
    obtain ⟨g,u,v,hu,hw,ht⟩ := lay.transit x y
    exact ⟨_,v,u,⟨mark_move l r hu,hw⟩,ht⟩
  · intro f he b c
    obtain ⟨i,rfl⟩ := surj b
    obtain ⟨j,rfl⟩ := surj c
    refine lay.con (fun u => f (mark l r u)) ?_ i j
    rintro u v (x|z) hu hv
    · exact congrArg f ((incident l r hu).symm.trans (incident l r hv))
    · exact he _ _ (Eq.trans hu (Eq.symm hv))



theorem enough_indices [Fintype A] [Nonempty A] (h : Region l r) :
    8 ≤ Fintype.card E ∧ Even (Fintype.card E) := by
  have eq := double_total l r (Region.ne l r h) h.deg
  have ub := small_inside l r h univ
  have all : inside l r univ = univ := by ext; simp [inside]
  rw [all,card_univ,card_univ] at ub
  have pos := Fintype.card_pos (α := A)
  have size : 8 ≤ Fintype.card A := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_comm]
    omega
  exact ⟨by omega,Fintype.card A,by omega⟩

theorem zone_count [Fintype A] (lay : Layers l r w) :
    8 ≤ (univ.filter fun i => mark l r i = a).card ∧ Even (univ.filter fun i => mark l r i = a).card := by
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  have e := enough_indices _ _ (zone_region l r a w lay)
  rw [Fintype.card_subtype] at e
  exact e

theorem zone_pick [Fintype A] (lay : Layers l r w) {F : Finset E} (links : Links (mark l r) w F) :
    ∃ x y, Local (restrictTo (mark l r) a l) (restrictTo (mark l r) a r)
      (F.subtype (fun i => mark l r i = a)) x y := by
  have reg := zone_region l r a w lay
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  have : Nonempty (indices l r a) := nonempty_subtype.mpr (mark_onto l r lay.deg a)
  let T := F.subtype fun i => mark l r i = a
  obtain ⟨x,y,h,fx,bal,conn⟩ := local_of_super _ _ (super_of_region _ _ reg) (Region.ne _ _ reg) T
    (by unfold T; rw [card_subtype]; exact links.few a)
    (by unfold T; rw [card_subtype]; exact links.par a)
  have sub (i : indices l r a) (z : members l r a)
      (hz : Touch (leftIn l r a) (rightIn l r a) i z) :
      Touch (restrictTo (mark l r) a l) (restrictTo (mark l r) a r) i z.val :=
    hz.imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun z => f z.val),
    fun f => conn (fun z => f z.val)⟩

theorem three_layers [Fintype A] [Fintype Z] [Nonempty E] [DecidableEq E] (lay : Layers l r w)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ : Fintype (Zone l r) := Fintype.ofFinite _
  have : Nonempty (Zone l r) := ⟨mark l r (Classical.arbitrary E)⟩
  obtain ⟨F,links⟩ := external_ports _ _ (zone_action l r w lay) lay.four (fun a => zone_count l r a w lay)
  exact glue_path l r _ w links (mark_onto _ _ lay.deg) (fun a => zone_pick l r a w lay links) Γ adj




end Gillibert.Relief
end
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
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_pt _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := pt_covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

open OMA.S_gillibert_ggraph_lovasz Gillibert.Core
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

variable (tr : Transversal S K)

include tr in
theorem any_layer (x : G) (v : Vertex G S) :
    ∃! k : K, hit v (x*k) := by
  obtain ⟨h,hh,y,hy,hx⟩ := transversal_mul tr v.1 x
  obtain ⟨a,ha⟩ := pt_covers v
  obtain ⟨b,hb,eq⟩ := tr.cover v.1 a
  have rel (k : K) : point v.1 (y*k) = point v.1 (x*k) := by
    rw [pt_eq,← hx,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]
    exact hh
  refine ⟨⟨y⁻¹*b,K.mul_mem (K.inv_mem hy) hb⟩,?_,?_⟩
  · unfold hit
    dsimp only
    have r' := rel ⟨y⁻¹*b,K.mul_mem (K.inv_mem hy) hb⟩
    dsimp only at r'
    rw [← r',mul_inv_cancel_left,eq,ha]
  · intro j hj
    have e : y*j = b := tr.unique v.1 (K.mul_mem hy j.property) hb
      ((rel j).trans (Eq.trans hj (eq.trans ha).symm))
    exact Subtype.ext (show (j : G) = y⁻¹*b by rw [← e,inv_mul_cancel_left])

def slot (tr : Transversal S K) (x : G) (v : Vertex G S) : K := (any_layer tr x v).choose

theorem slot_hit (x : G) (v : Vertex G S) : hit v (x * slot tr x v) :=
  (any_layer tr x v).choose_spec.1

theorem slot_eq (x : G) (v : Vertex G S) (k : K) :
    slot tr x v = k ↔ hit v (x*k) := by
  constructor
  · rintro rfl
    exact slot_hit tr _ _
  · exact fun h => ((any_layer tr x v).choose_spec.2 k h).symm

theorem slot_translate (x : G) (v : Vertex G S) (j : K) :
    slot tr x (translate j v) = slot tr x v * j := by
  rw [slot_eq,Subgroup.coe_mul,← mul_assoc]
  exact translate_hit _ (slot_hit tr x v)

theorem slot_degree [Finite G] [Fintype (Vertex G S)] (count : Nat.card S = 4) (x : G) (k : K) :
    (univ.filter fun i => slot tr x i = k).card = 4 := by
  let _ := Fintype.ofFinite S
  let f : S → Vertex G S := fun s => point s (x*k)
  have hi : Function.Injective f := fun _ _ e => congrArg Sigma.fst e
  have e : (univ.filter fun i => slot tr x i = k) = univ.image f := by
    ext v
    rw [mem_filter,mem_image,slot_eq]
    constructor
    · exact fun h => ⟨v.1,mem_univ _,h.2⟩
    · rintro ⟨s,_,rfl⟩
      exact ⟨mem_univ _,rfl⟩
  rw [e,card_image_of_injective _ hi,card_univ,← Nat.card_eq_fintype_card,count]



theorem three_disjoint [Finite G] (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) (s t : S) (ne : s ≠ t)
    {g : G} (hs : g ∈ Subgroup.zpowers (s:G)) (ht : g ∈ Subgroup.zpowers (t:G)) : g = 1 := by
  by_contra ng
  have gen (a : S) (ha : g ∈ Subgroup.zpowers (a:G)) :
      Subgroup.zpowers g = Subgroup.zpowers (a:G) := by
    have ne1 : orderOf g ≠ 1 := fun e => ng (orderOf_eq_one_iff.mp e)
    have div : orderOf g ∣ 3 := (ord a) ▸ orderOf_dvd_of_mem_zpowers ha
    have o := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp div).resolve_left ne1
    exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha)
      (by rw [Nat.card_zpowers,Nat.card_zpowers,o,ord])
  exact ne (inj ((gen s hs).symm.trans (gen t ht)))

theorem hit_twice [Finite G] (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G)))
    {i j : Vertex G S} {x y : G} (ne : x ≠ y) (a : hit i x) (b : hit j x)
    (c : hit i y) (d : hit j y) : i = j := by
  by_cases h : i.1 = j.1
  · exact Eq.trans (Eq.symm a) ((congrArg (fun s : S => point s x) h).trans b)
  have he := three_disjoint ord inj _ _ h ((pt_eq _ _ _).mp (Eq.trans a (Eq.symm c)))
    ((pt_eq _ _ _).mp (Eq.trans b (Eq.symm d)))
  exact (ne (mul_inv_eq_one.mp he).symm).elim



include tr in
theorem layers_exist (s : S) (ord : orderOf (s : G) = 3) :
    (∀ k j : K, (1:G)*k ≠ (s:G)*j) ∧
    ∀ g : G, ∃ k : K, g = (1:G)*k ∨ g = (s:G)*k ∨ g = (s:G)⁻¹*k := by
  constructor
  · intro k j eq
    rw [one_mul] at eq
    have e : point s (j : G) = point s (k : G) := by
      rw [pt_eq,eq,mul_inv_cancel_right]
      exact Subgroup.mem_zpowers _
    have same := tr.unique _ j.property k.property e
    rw [same] at eq
    have : (1:G) = (s:G) := mul_right_cancel ((one_mul _).trans eq)
    have no : (s:G) ≠ 1 := fun h => by rw [h,orderOf_one] at ord; omega
    exact no this.symm
  · intro g
    obtain ⟨h,hh,k,hk,e⟩ := transversal_mul tr s g
    refine ⟨⟨k,hk⟩,?_⟩
    have pow : (s:G)^3 = 1 := by rw [← ord]; exact pow_orderOf_eq_one _
    rcases Two.mem_three pow hh with rfl|rfl|rfl
    · exact .inl e.symm
    · exact .inr (.inl e.symm)
    · exact .inr (.inr e.symm)


end Gillibert.Relief
end
end

section
/-! Product blocks of two permuting cyclic subgroups. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Equiv
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b : S}
abbrev Zs (a : S) := Subgroup.zpowers (a : G)
def Permute (a b : S) := (Zs a : Set G) * (Zs b : Set G) = (Zs b : Set G) * (Zs a : Set G)

def Permute.product (h : Permute a b) : Subgroup G where
  carrier := (Zs a : Set G) * (Zs b : Set G)
  one_mem' := ⟨1,(Zs a).one_mem,1,(Zs b).one_mem,one_mul _⟩
  mul_mem' := by
    rintro _ _ ⟨p,hp,q,hq,rfl⟩ ⟨r,hr,s,hs,rfl⟩
    have mem : q*r ∈ (Zs a : Set G) * (Zs b : Set G) := by
      rw [show (Zs a : Set G) * (Zs b : Set G) = _ from h]
      exact ⟨q,hq,r,hr,rfl⟩
    obtain ⟨x,hx,y,hy,eq⟩ := mem
    refine ⟨p*x,(Zs a).mul_mem hp hx,y*s,(Zs b).mul_mem hy hs,?_⟩
    change p*x*(y*s) = p*q*(r*s)
    change x*y = q*r at eq
    rw [mul_assoc,← mul_assoc x y s,eq,mul_assoc q r s,mul_assoc]
  inv_mem' := by
    rintro _ ⟨p,hp,q,hq,rfl⟩
    change (p*q)⁻¹ ∈ (Zs a : Set G) * (Zs b : Set G)
    rw [show (Zs a : Set G) * (Zs b : Set G) = _ from h]
    exact ⟨q⁻¹,(Zs b).inv_mem hq,p⁻¹,(Zs a).inv_mem hp,(mul_inv_rev _ _).symm⟩

abbrev Patch (K : Subgroup G) := Quotient (QuotientGroup.rightRel K)
def tile (K : Subgroup G) (p : G) : Patch K := Quotient.mk _ p

theorem tile_eq (K : Subgroup G) (p q : G) : tile K p = tile K q ↔ q*p⁻¹ ∈ K :=
  Quotient.eq.trans QuotientGroup.rightRel_apply

theorem tile_move (K : Subgroup G) (p q : G) (eq : tile K p = tile K q) (g : G) :
    tile K (p*g) = tile K (q*g) := by
  rw [tile_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  exact (tile_eq _ _ _).mp eq

theorem tile_base {K : Subgroup G} (i : Patch K) : tile K i.out = i := Quotient.out_eq _

theorem tile_shift {K : Subgroup G} (i : Patch K) {x : G} (hx : x ∈ K) :
    tile K (x*i.out) = i := by
  apply Eq.trans _ (tile_base i)
  apply Eq.symm
  rw [tile_eq,mul_inv_cancel_right]
  exact hx

theorem tile_point {K : Subgroup G} (le : Zs a ≤ K) {p q : G}
    (eq : point a p = point a q) : tile K p = tile K q :=
  (tile_eq _ _ _).mpr (le ((pt_eq _ _ _).mp eq))

theorem tile_factor {K : Subgroup G} (hk : (K : Set G) = (Zs a : Set G)*(Zs b : Set G))
    (v : Ix ≃ Zs b) (p : G) : ∃ t, point a p = point a ((v t : G)*(tile K p).out) := by
  let i := tile K p
  have hh : p*i.out⁻¹ ∈ (K : Set G) := (tile_eq _ _ _).mp (tile_base i)
  rw [hk] at hh
  obtain ⟨x,hx,y,hy,eq⟩ := hh
  obtain ⟨t,he⟩ := v.surjective ⟨y,hy⟩
  refine ⟨t,Eq.symm ?_⟩
  rw [pt_eq,he,mul_inv_rev,← mul_assoc,← eq,mul_inv_cancel_right]
  exact hx

theorem product_left {K : Subgroup G} (hk : (K : Set G) = (Zs a : Set G)*(Zs b : Set G)) :
    Zs a ≤ K := by
  intro x hx
  change x ∈ (K : Set G)
  rw [hk]
  exact ⟨x,hx,1,(Zs b).one_mem,mul_one _⟩

variable [Finite G]
theorem axis (ord : ∀ s : S, orderOf (s:G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    {K : Subgroup G} (la : Zs a ≤ K) (lb : Zs b ≤ K) (v : Ix ≃ Zs b)
    (i j : Patch K) (x y : Ix) :
    point a ((v x : G)*i.out) = point a ((v y : G)*j.out) ↔ i = j ∧ x = y := by
  constructor
  · intro eq
    have same := tile_point la eq
    rw [tile_shift i (lb (v x).property),tile_shift j (lb (v y).property)] at same
    subst j
    rw [pt_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at eq
    have hb := (Zs b).mul_mem (v y).property ((Zs b).inv_mem (v x).property)
    have one := Relief.three_disjoint ord inj a b ab eq hb
    exact ⟨rfl,v.injective (Subtype.ext (mul_inv_eq_one.mp one).symm)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end
end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Equiv
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {I : Type} {a b : S}

theorem Band.collapse (L : Band a b I) (μ : I → Perm Ix)
    {B : Type} (f : Vertex G S → B)
    (h : ∀ p, f (point a p) = f (point b (L.horizontal μ p)))
    (v : ∀ p, f (point b p) = f (point a (L.vertical μ p))) :
    ∃ k : I → B, ∀ p, f (point a p) = k (L.addr p) ∧ f (point b p) = k (L.addr p) := by
  let r := fun i x => f (point a (L.cell i (x,μ i x)))
  let t := fun i y => f (point b (L.cell i (y,μ i y)))
  have eq (i x) : r i x = t i (x+1) := by
    unfold r t
    rw [h,L.horizontal_cell]
    exact congrArg f ((L.col _ _ _ _).mpr ⟨rfl,rfl⟩)
  have eg (i y) : t i y = r i (y+1) := by
    unfold r t
    rw [v,L.vertical_cell]
    simp only [symm_apply_apply]
    exact congrArg f ((L.row _ _ _ _).mpr ⟨rfl,rfl⟩)
  have same (i x) : r i x = r i 0 := by
    have e (y : Ix) : r i y = r i (y+1+1) := (eq i y).trans (eg _ _)
    fin_cases x
    · rfl
    · exact e 1
    · exact (e 0).symm
  refine ⟨fun i => r i 0,?_⟩
  intro p
  obtain ⟨⟨x,y⟩,hp⟩ := L.all p
  rw [← hp,L.index]
  constructor
  · refine Eq.trans ?_ (same (L.addr p) x)
    exact congrArg f ((L.row _ _ _ _).mpr ⟨rfl,rfl⟩)
  · let z := (μ (L.addr p)).symm y
    have ht : f (point b (L.cell (L.addr p) (x,y))) = t (L.addr p) z :=
      congrArg f ((L.col _ _ _ _).mpr ⟨rfl,(apply_symm_apply _ _).symm⟩)
    exact ht.trans ((eg _ _).trans (same _ _))

theorem routes_witness [Finite G] (σ : Perm S) (f : S → G → G)
    (ok : ∀ t, Route t (σ t) (f t)) :
    ∃ w, Stitch.Schedule σ w ∧ ∀ t p, w (point t p) = f t p := by
  have : Finite (Vertex G S) := finite_vertex
  choose x hx using fun v : Vertex G S =>
    show ∃ p, point v.1 p = v from by
      obtain ⟨p,hp⟩ := Quotient.exists_rep v.2
      exact ⟨p,(Core.pt_rep_iff _ _).mpr hp⟩
  let w := fun v : Vertex G S => f v.1 (x v)
  have hit (v : Vertex G S) : point v.1 (w v) = v := ((ok _).own _).trans (hx v)
  refine ⟨w,⟨hit,Finite.injective_iff_bijective.mp ?_⟩,?_⟩
  · intro i j eq
    have tag : i.1 = j.1 := σ.injective (congrArg Sigma.fst eq)
    change point (σ i.1) (f i.1 (x i)) = point (σ j.1) (f j.1 (x j)) at eq
    rw [tag] at eq
    have he := (ok _).cross _ _ eq
    exact (hx i).symm.trans ((by rw [tag]; exact he : point i.1 (x i) = point j.1 (x j)).trans (hx j))
  · exact fun t p => (ok t).well _ _ (hx (point t p))

end
end Gillibert.Mosaic
end

section
/-! Compatible grid cycles give the required Hamilton path. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Equiv
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {I J : Type} {a b c d : S}

theorem point_constant {B : Type} (hc : (gGraph G S).Connected)
    (f : Vertex G S → B) (h : ∀ p : G, ∀ s t : S, f (point s p) = f (point t p)) :
    ∀ i j, f i = f j := by
  intro i j
  have conn := hc.preconnected i j
  rw [SimpleGraph.reachable_eq_reflTransGen] at conn
  induction conn with
  | refl => rfl
  | @tail i j _ edge ih =>
    obtain ⟨_,p,hp,hq⟩ := edge
    apply ih.trans
    exact (congrArg f ((Core.pt_rep_iff i p).mpr hp).symm).trans
      ((h _ _ _).trans (congrArg f ((Core.pt_rep_iff j p).mpr hq)))

theorem band_constant (L : Band a b I) (μ : I → Perm Ix)
    {s : Finset G} (no : ∀ i x, L.cell i (x,μ i x) ∉ s)
    (σ : Perm S) (sa : σ a = b) (sb : σ b = a)
    (w : Vertex G S → G)
    (wa : ∀ p, w (point a p) = L.horizontal μ p) (wb : ∀ p, w (point b p) = L.vertical μ p)
    {B : Type} (f : Vertex G S → B) (valid : Stitch.Valid σ w f) :
    ∃ k : I → B, (∀ p, f (point a p) = k (L.addr p) ∧ f (point b p) = k (L.addr p)) ∧
      ∀ p ∈ s, ∃ i, w i = p ∧ f i = k (L.addr p) := by
  obtain ⟨k,hk⟩ := L.collapse μ f
    (fun p => by rw [← wa,← sa]; exact valid.1 (point a p))
    (fun p => by rw [← wb,← sb]; exact valid.1 (point b p))
  refine ⟨k,hk,?_⟩
  intro p hp
  rcases L.touches μ no p hp with h|h
  · exact ⟨point a p,(wa p).trans h,(hk p).1⟩
  · exact ⟨point b p,(wb p).trans h,(hk p).2⟩

theorem path_of_bands [Fintype G] [Fintype I] [Fintype J]
    (hc : (gGraph G S).Connected)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (cover : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (L : Band a b I) (R : Band c d J) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨s,μ,ν,test,noL,noR⟩ := join_grids L.cell R.cell L.addr R.addr
    L.index R.index L.stable R.stable
  let σ : Perm S := (swap a b).trans (swap c d)
  have sa : σ a = b := by simp [σ,swap_apply_of_ne_of_ne bc bd]
  have sb : σ b = a := by simp [σ,swap_apply_of_ne_of_ne ac ad]
  have sc : σ c = d := by simp [σ,swap_apply_of_ne_of_ne ac.symm bc.symm]
  have sd : σ d = c := by simp [σ,swap_apply_of_ne_of_ne ad.symm bd.symm]
  let g : S → G → G := fun t => if t = a then L.horizontal μ else if t = b then L.vertical μ
      else if t = c then R.horizontal ν else R.vertical ν
  have ga : g a = L.horizontal μ := if_pos rfl
  have gb : g b = L.vertical μ := by simp [g,ab.symm]
  have gc : g c = R.horizontal ν := by simp [g,ac.symm,bc.symm]
  have gd : g d = R.vertical ν := by simp [g,ad.symm,bd.symm,cd.symm]
  have ok : ∀ t, Route t (σ t) (g t) := by
    intro t
    rcases cover t with rfl|rfl|rfl|rfl
    · rw [sa,ga]; exact L.horizontal_route _
    · rw [sb,gb]; exact L.vertical_route _
    · rw [sc,gc]; exact R.horizontal_route _
    · rw [sd,gd]; exact R.vertical_route _
  obtain ⟨w,sch,hw⟩ := routes_witness σ g ok
  have der : ∀ t, σ t ≠ t := by
    intro t
    rcases cover t with rfl|rfl|rfl|rfl
    · rw [sa]; exact ab.symm
    · rw [sb]; exact ab
    · rw [sc]; exact cd.symm
    · rw [sd]; exact cd
  by_contra no
  obtain ⟨f,surj,hf⟩ := Stitch.obstruction hc der no sch
  obtain ⟨l,hl,le⟩ := band_constant L μ noL σ sa sb w (by rw [←ga]; exact hw a)
    (by rw [←gb]; exact hw b) f hf
  obtain ⟨r,hr,re⟩ := band_constant R ν noR σ sc sd w (by rw [←gc]; exact hw c)
    (by rw [←gd]; exact hw d) f hf
  have eq : ∀ p, l (L.addr p) = r (R.addr p) := by
    apply joinsMap_eq test
    intro p hp
    obtain ⟨i,hi,fi⟩ := le p hp
    obtain ⟨j,hj,fj⟩ := re p hp
    exact fi.symm.trans ((hf.2 _ _ (hi.trans hj.symm)).trans fj)
  have hit (p : G) (t : S) : f (point t p) = l (L.addr p) := by
    rcases cover t with rfl|rfl|rfl|rfl
    · exact (hl _).1
    · exact (hl _).2
    · exact (hr _).1.trans (eq p).symm
    · exact (hr _).2.trans (eq p).symm
  obtain ⟨i,hi⟩ := surj 0
  obtain ⟨j,hj⟩ := surj 1
  have same := point_constant hc f (fun p u v => (hit p u).trans (hit p v).symm) i j
  rw [hi,hj] at same
  exact zero_ne_one same

end
end Gillibert.Mosaic
end

section
/-! Four order-three tags admitting two disjoint permuting pairs. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Equiv
open scoped Classical Pointwise
noncomputable section

variable {G : Type} [Group G] [Finite G] {S : Set G} {a b c d : S}

theorem band_of_permute (ord : ∀ s : S, orderOf (s:G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    (h : Permute a b) : Nonempty (Band a b (Patch h.product)) := by
  let K := h.product
  have abp : (K : Set G) = (Zs a : Set G)*(Zs b : Set G) := rfl
  have bap : (K : Set G) = (Zs b : Set G)*(Zs a : Set G) := h
  have la := product_left abp
  have lb := product_left bap
  let u : Ix ≃ Zs a := (Finite.equivFinOfCardEq (by rw [Nat.card_zpowers,ord])).symm
  let v : Ix ≃ Zs b := (Finite.equivFinOfCardEq (by rw [Nat.card_zpowers,ord])).symm
  have exists_cell (i : Patch K) (z : Cell) :
      ∃ p, point a p = point a ((v z.1:G)*i.out) ∧ point b p = point b ((u z.2:G)*i.out) := by
    have mem : (u z.2:G)*(v z.1:G)⁻¹ ∈ (Zs b : Set G)*(Zs a : Set G) := by
      rw [← bap,abp]
      exact ⟨_,(u z.2).property,_,(Zs b).inv_mem (v z.1).property,rfl⟩
    have edge := (Core.adj_product a b ((v z.1:G)*i.out) ((u z.2:G)*i.out)).mpr
      ⟨ab,by rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]; exact mem⟩
    obtain ⟨_,p,hp,hq⟩ := edge
    exact ⟨p,(Core.pt_rep_iff _ _).mpr hp,(Core.pt_rep_iff _ _).mpr hq⟩
  choose z hz using exists_cell
  have hor (i j : Patch K) (x y : Cell) :
      point a (z i x) = point a (z j y) ↔ i = j ∧ x.1 = y.1 := by
    rw [(hz _ _).1,(hz _ _).1,axis ord inj ab la lb v]
  have ver (i j : Patch K) (x y : Cell) :
      point b (z i x) = point b (z j y) ↔ i = j ∧ x.2 = y.2 := by
    rw [(hz _ _).2,(hz _ _).2,axis ord inj ab.symm lb la u]
  have embed (i : Patch K) : Function.Injective (z i) := by
    intro x y he
    exact Prod.ext ((hor i i _ _).mp (congrArg (point a) he)).2
      ((ver i i _ _).mp (congrArg (point b) he)).2
  refine ⟨tile K,fun i => ⟨z i,embed i⟩,?_,?_,tile_move K,hor,ver⟩
  · intro i x
    exact (tile_point la (hz i x).1).trans (tile_shift i (lb (v x.1).property))
  · intro p
    obtain ⟨x,hx⟩ := tile_factor abp v p
    obtain ⟨y,hy⟩ := tile_factor bap u p
    refine ⟨(x,y),?_⟩
    by_contra hn
    have ha := (hz (tile K p) (x,y)).1.trans hx.symm
    have hb := (hz (tile K p) (x,y)).2.trans hy.symm
    have eq : point a p = point b p := Relief.hit_twice ord inj hn ha hb rfl rfl
    exact ab (congrArg Sigma.fst eq)

/-- No subgroup transversal, nilpotence or transitivity hypothesis is
needed for the two permuting pairs case. -/
theorem two_pairs
    (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s:G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G)))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (cover : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (p : Permute a b) (q : Permute c d) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Patch p.product)
  let _ := Fintype.ofFinite (Patch q.product)
  obtain ⟨L⟩ := band_of_permute ord inj ab p
  obtain ⟨R⟩ := band_of_permute ord inj cd q
  exact path_of_bands hc ab ac ad bc bd cd cover L R


end
end Gillibert.Mosaic
end

section
/-! In the deletion–explosion game no originally forbidden singleton
need ever be contracted. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

def Keeps (F : Edges A) (D P : Finset A) :=
  ∀ e ∈ F, (e \ D).card ≤ 1 → ¬ e ⊆ P

def Sealed (H F : Edges A) (D : Finset A) :=
  ∀ e ∈ H, (e \ D).card ≤ 1 → e ∈ F

theorem Sealed.keep {H F : Edges A} {D P e : Finset A}
    (h : Sealed H F D) (sub : D ⊆ P) (hs : 2 ≤ (e \ P).card) :
    Sealed H (F.erase e) D := by
  intro f hf low
  refine mem_erase.mpr ⟨?_,h f hf low⟩
  rintro rfl
  have := card_le_card (sdiff_subset_sdiff (Subset.refl f) sub)
  omega

def Short (H : Edges A) (D : Finset A) (F : Edges A) (P : Finset A) (c : ℕ) :=
  (c = 0 → P = D) ∧ (c = 1 → ∃ e ∈ H, (e \ D).card = 2 ∧ P = D ∪ e ∧
    ∀ g ∈ F, (g \ D).card ≤ 2)

theorem Short.drop {H F : Edges A} {D P e : Finset A} {c : ℕ} (h : Short H D F P c) :
    Short H D (F.erase e) P c := by
  refine ⟨h.1,fun hc => ?_⟩
  obtain ⟨f,hf,sz,eq,max⟩ := h.2 hc
  exact ⟨f,hf,sz,eq,fun g hg => max _ (mem_erase.mp hg).2⟩

theorem Short.boom {H F : Edges A} {D P e : Finset A} {c : ℕ} (h : Short H D F P c)
    (he : e ∈ H) (hs : 2 ≤ (e \ P).card)
    (peak : ∀ g ∈ F, (g \ P).card ≤ (e \ P).card) :
    Short H D (F.erase e) (P ∪ e) (c+((e \ P).card-1)) := by
  refine ⟨by omega,fun hc => ?_⟩
  have hp := h.1 (by omega)
  subst P
  have eq : (e \ D).card = 2 := by omega
  exact ⟨e,he,eq,rfl,fun _ hg => (peak _ (mem_erase.mp hg).2).trans eq.le⟩

theorem peak_exists {F : Edges A} {P : Finset A} (h : ¬inert F P) :
    ∃ e ∈ F, 2 ≤ (e \ P).card ∧ priority F P e ∧
      ∀ g ∈ F, (g \ P).card ≤ (e \ P).card := by
  obtain ⟨f,hf,size,_⟩ := priority_exists h
  obtain ⟨e,he,peak⟩ := exists_max_image F (fun a => (a \ P).card) ⟨f,hf⟩
  refine ⟨e,he,size.trans (peak _ hf),?_,peak⟩
  rintro rfl g hg
  simpa using peak _ hg

theorem guard_fail {H F : Edges A} {D P : Finset A} {C : Family A} {c n : ℕ}
    (hc : Hered C) (tr : Trail H D F P c) (safe : Sealed H F D) (short : Short H D F P c)
    (bad : ¬ Eta (out F P (link C (P \ D))) (n-c)) :
    ∃ G Q d, Trail H D G Q d ∧ Keeps H D Q ∧ Short H D G Q d ∧ d < n ∧
      ¬ Eta (restrictAway C (Q \ D) (bans G Q)) (n-d) := by
  by_cases hi : inert F P
  · have no : ∀ e ∈ F, ¬ e ⊆ P := by
      intro e he le
      exact bad (Eta.empty (fun s hs => hs.2 _ he (le.trans subset_union_left)) _)
    have lt : c < n := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h] at bad
      exact bad (Eta.zero _)
    rw [out_end hi no] at bad
    exact ⟨_,_,_,tr,fun e he size => no _ (safe e he size),short,lt,bad⟩
  obtain ⟨e,he,hs,hp,peak⟩ := peak_exists hi
  rw [out_erase he] at bad
  by_cases rest : Eta (out (F.erase e) P (link C (P \ D))) (n-c)
  · have next : ¬Eta (link (out (F.erase e) P (link C (P \ D))) (e \ P))
        (n-c+1-(e \ P).card) := fun h =>
      bad (Eta.step ((hc.link _).out _ _) rest h)
    have dis : Disjoint (P \ D) (e \ P) := Disjoint.mono_left sdiff_subset disjoint_sdiff
    have eq : P \ D ∪ e \ P = (P ∪ e) \ D := by
      ext x
      have := @tr.mono.2 x
      simp only [mem_sdiff,mem_union]
      tauto
    rw [out_link,links dis,eq,show n-c+1-(e \ P).card =
      n-(c+((e \ P).card-1)) by omega] at next
    exact guard_fail hc (tr.boom he hs hp) (safe.keep tr.mono.2 hs)
      (short.boom (tr.mono.1 he) hs peak) next
  exact guard_fail hc (tr.drop he) (safe.keep tr.mono.2 hs) short.drop rest
termination_by F.card
decreasing_by all_goals exact card_erase_lt_of_mem he

theorem guard_start {H : Edges A} {D : Finset A} {C : Family A} {n : ℕ}
    (hc : Hered C) (bad : ¬Eta (out H D C) n) :
    ∃ G Q d, Trail H D G Q d ∧ Keeps H D Q ∧ Short H D G Q d ∧ d < n ∧
      ¬ Eta (restrictAway C (Q \ D) (bans G Q)) (n-d) := by
  refine guard_fail hc .start (fun _ h _ => h) ⟨fun _ => rfl,by omega⟩ ?_
  simpa [show link C ∅ = C from by ext; simp [link]] using bad

end
end Gillibert.Mosaic
end

section
/-! Global estimate for two systems of disjoint local restrictions of
size w. Use a larger budget for passive contacts when w is large. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A I J : Type}

def Cost (B : Block A) (D : Finset A) (a b w : ℕ) :=
  ∀ F P c, Trail B.edges D F P c → Keeps B.edges D P → Short B.edges D F P c →
    a*(P \ D).card + 8*(bans F P).card ≤ b*D.card + 4*w*c

theorem panel_guard {L : I → Block A} (sep : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    {P : Finset A} {a b w : ℕ} (bound : ∀ i, Cost (L i) (P ∩ (L i).pts) a b w)
    {J : Finset I} {C : Family A} (hc : Hered C) {n : ℕ} (bad : ¬Eta (panel L J P C) n) :
    ∃ Q N c, Q ⊆ J.biUnion (fun j => (L j).pts) ∧ N ⊆ J.biUnion (fun j => (L j).pts) ∧
      c < n ∧ a*Q.card + 8*N.card ≤ b*(∑ i ∈ J, (P ∩ (L i).pts).card) + 4*w*c ∧
      ¬ Eta (restrictAway C Q N) (n-c) := by
  induction J using Finset.induction_on generalizing C n with
  | empty =>
    rw [panel_empty] at bad
    have pos : 0 < n := by_contra (fun he => bad ((Nat.eq_zero_of_not_pos he).symm ▸ Eta.zero _))
    exact ⟨∅,∅,0,empty_subset _,empty_subset _,pos,by simp,by simpa [restrictAway_empty]⟩
  | @insert i J hi ih =>
    rw [panel_insert] at bad
    obtain ⟨F,V,c,tr,ok,short,lt,fail⟩ := guard_start (hc.panel _ _ _) bad
    let Q := V \ (P ∩ (L i).pts)
    let N := bans F V
    have q : Q ⊆ (L i).pts := sdiff_subset.trans (tr.cover (L i).sub inter_subset_right)
    have z : N ⊆ (L i).pts := bans_subset (fun e he => (L i).sub e (tr.mono.1 he))
    have s : ∀ j ∈ J, Disjoint (L i).pts (L j).pts := fun j hj =>
      sep i j (fun h => hi (h ▸ hj))
    rw [panel_restrict (fun j hj => (s j hj).mono_left q)] at fail
    obtain ⟨Q',N',d,q',z',lt',pay',fail'⟩ := ih (hc.restrictAway Q N) fail
    have dj : Disjoint (L i).pts Q' := by
      refine disjoint_left.mpr ?_
      intro x hx hq
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (q' hq)
      exact disjoint_left.mp (s j hj) hx hxj
    rw [restrictAway_add (dj.mono_left q) (dj.mono_left z)] at fail'
    rw [biUnion_insert,sum_insert hi]
    refine ⟨Q ∪ Q',N ∪ N',c+d,union_subset_union q q',union_subset_union z z',by omega,?_,?_⟩
    · have pay : a*Q.card + 8*N.card ≤ b*(P ∩ (L i).pts).card + 4*w*c := bound i F V c tr ok short
      have m := Nat.mul_le_mul_left a (card_union_le Q Q')
      have l := Nat.mul_le_mul_left 8 (card_union_le N N')
      rw [Nat.mul_add] at m l
      rw [Nat.mul_add,Nat.mul_add]
      omega
    · rwa [← Nat.sub_sub]

variable [Fintype I] [Fintype J]

theorem cost_panels {w : ℕ} {L : I → Block A} {R : J → Block A}
    (sepL : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    (sepR : ∀ i j, i ≠ j → Disjoint (R i).pts (R j).pts)
    (bl : ∀ i, Cost (L i) ∅ (w+8) 0 w)
    (br : ∀ j, ∀ P ⊆ (R j).pts, Cost (R j) P 8 w w)
    (V : Finset A) (pos : 0 < w) {n : ℕ} (ge : w*n ≤ 2*V.card) :
    Eta (panel L univ ∅ (panel R univ ∅ (bounded V))) n := by
  by_contra bad
  have b : ∀ i, Cost (L i) (∅ ∩ (L i).pts) (w+8) 0 w := by simpa using bl
  obtain ⟨Q,N,c,_,_,lt,pay,fail⟩ := panel_guard sepL b
    ((bounded_hered V).panel R univ ∅) bad
  rw [zero_mul,zero_add] at pay
  rw [panel_shift] at fail
  obtain ⟨S,T,d,_,_,ld,pay',fail'⟩ := panel_guard sepR
    (fun j => br j (Q ∩ (R j).pts) inter_subset_right) ((bounded_hered V).restrictAway Q N) fail
  have cover := card_le_card (covered fail')
  have := card_union_le (Q ∪ N ∪ S) T
  have := card_union_le (Q ∪ N) S
  have := card_union_le Q N
  have := sum_inter_le sepR Q
  have sw := Nat.mul_le_mul_left w (sum_inter_le sepR Q)
  have sw' := Nat.mul_lt_mul_of_pos_left (show c+d < n by omega) (show 0 < w from pos)
  rw [Nat.mul_add] at sw'
  rw [Nat.add_mul] at pay
  rw [Nat.mul_assoc] at pay
  rw [Nat.mul_assoc] at pay'
  omega

variable [Fintype A]

theorem large_hall {w : ℕ} {L : I → Block A} {R : J → Block A}
    (empty : admixture L R ∅)
    (sepL : ∀ i j, i ≠ j → Disjoint (L i).pts (L j).pts)
    (sepR : ∀ i j, i ≠ j → Disjoint (R i).pts (R j).pts)
    (bl : ∀ i, Cost (L i) ∅ (w+8) 0 w)
    (br : ∀ j, ∀ P ⊆ (R j).pts, Cost (R j) P 8 w w)
    (pos : 0 < w) (W : Space A) (density : ∀ U ≤ W, w*dim U ≤ 2*(univ.filter (lit U)).card) :
    ∃ s, admixture L R s ∧ s.card = dim W ∧ detects W s := by
  apply hall empty W
  intro U le
  have eq : localFaces (admixture L R) U =
      panel L univ ∅ (panel R univ ∅ (bounded (univ.filter (lit U)))) := by
    funext s
    apply propext
    simp only [localFaces,admixture,panel,bounded,empty_union,mem_univ,true_implies,
      subset_iff,mem_filter,true_and]
    tauto
  rw [eq]
  exact cost_panels sepL sepR bl br _ pos (density U le)

end
end Gillibert.Mosaic
end

section
/-! Local estimates for blocks with at least twelve points. A feasible
selection always extends to at least two thirds of the block. The
forbidden triples behave like stars of a cubic bipartite graph. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

def Clean (F : Edges A) (D : Finset A) := ∀ e ∈ F, ¬e ⊆ D

structure GroupBlock (B : Block A) (w : ℕ) : Prop where
  size : B.pts.card ≤ w
  triples : ∀ e ∈ B.edges, 3 ≤ e.card
  expand : ∀ D ⊆ B.pts, Clean B.edges D →
    3*(bans B.edges D).card ≤ w
  one : ∀ e ∈ B.edges, e.card = 3 → bans B.edges e = ∅
  cross : ∀ e ∈ B.edges, ∀ f ∈ B.edges, ∀ g ∈ B.edges,
    e.card = 3 → f.card = 3 → g.card = 3 → (f \ e).card = 2 →
    (g \ (e ∪ f)).card ≠ 1

theorem GroupBlock.small {B : Block A} {w : ℕ} (reg : GroupBlock B w)
    {F : Edges A} {P : Finset A} {c : ℕ} (tr : Trail B.edges ∅ F P c) (low : c < 4) :
    (c = 0 ∧ P = ∅) ∨
    (c = 2 ∧ P ∈ B.edges ∧ P.card = 3 ∧ ∀ e ∈ F, e.card ≤ 3) ∨
    (c = 3 ∧ (P.card = 4 ∨ P.card = 5 ∧ (bans F P).card = 0)) := by
  induction tr with
  | start => exact .inl ⟨rfl,rfl⟩
  | drop tr he ih =>
    rcases ih low with z|⟨c,m,p,h⟩|⟨c,four|⟨p,h⟩⟩
    · exact .inl z
    · exact .inr (.inl ⟨c,m,p,fun e he => h e (mem_erase.mp he).2⟩)
    · exact .inr (.inr ⟨c,.inl four⟩)
    · exact .inr (.inr ⟨c,.inr ⟨p,Nat.eq_zero_of_le_zero
        ((card_le_card (bans_mono (erase_subset _ _) _)).trans h.le)⟩⟩)
  | @boom F P c f tr he hs hp ih =>
    have hf := tr.mono.1 he
    have big := reg.triples f hf
    rcases ih (by omega) with ⟨rfl,rfl⟩|⟨rfl,m,p,h⟩|⟨e,_⟩
    · simp only [sdiff_empty,empty_union,zero_add] at *
      by_cases three : f.card = 3
      · exact .inr (.inl ⟨by omega,hf,three,fun e he =>
          (hp rfl e (mem_erase.mp he).2).trans three.le⟩)
      exact .inr (.inr ⟨by omega,.inl (by omega)⟩)
    · have eq : (f \ P).card = 2 := by omega
      refine .inr (.inr ⟨by omega,.inr ⟨by rw [card_un,p,eq],?_⟩⟩)
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨g,hg,_⟩ := mem_biUnion.mp hx
      obtain ⟨hg,one⟩ := mem_filter.mp hg
      have gF := (mem_erase.mp hg).2
      have gB := tr.mono.1 gF
      exact reg.cross _ m _ hf _ gB p (le_antisymm (h _ he) big)
        (le_antisymm (h _ gF) (reg.triples _ gB)) eq one
    · omega


variable {B : Block A} {w : ℕ}

theorem GroupBlock.empty (h : GroupBlock B w) : Clean B.edges ∅ := by
  intro e he sub
  have := h.triples e he
  have le := card_le_card sub
  rw [card_empty] at le
  omega

theorem GroupBlock.all {D P : Finset A} {F : Edges A} {c : ℕ}
    (h : GroupBlock B w) (hd : D ⊆ B.pts) (tr : Trail B.edges D F P c) :
    P.card + (bans F P).card ≤ w := by
  have dj : Disjoint P (bans F P) :=
    disjoint_left.mpr fun _ hp hb => (mem_bans.mp hb).1 hp
  rw [← card_union_of_disjoint dj]
  exact (card_le_card (union_subset (tr.cover B.sub hd) (bans_subset
    (fun e he => B.sub e (tr.mono.1 he))))).trans h.size

theorem GroupBlock.none {P : Finset A} (h : GroupBlock B w) (hp : P.card ≤ 1) :
    bans B.edges P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨_,e,he,_,le⟩ := mem_bans.mp hx
  have := h.triples _ he
  have := (card_le_card le).trans (card_insert_le x P)
  omega

theorem GroupBlock.left (h : GroupBlock B w) (s : 12 ≤ w) :
    Cost B ∅ (w+8) 0 w := by
  intro F P c tr _ _
  rw [sdiff_empty,zero_mul,zero_add,Nat.add_mul,Nat.mul_assoc]
  have sub := tr.mono.1
  have all := h.all (empty_subset _) tr
  by_cases low : c < 4
  · rcases h.small tr low with ⟨rfl,rfl⟩|⟨rfl,m,p,_⟩|⟨rfl,four|⟨p,eq⟩⟩
    · have nb := card_le_card (bans_mono sub ∅)
      rw [h.none (by simp),card_empty] at nb
      simp [show (bans F ∅).card = 0 by omega]
    · have nb := card_le_card (bans_mono sub P)
      rw [h.one _ m p,card_empty] at nb
      rw [p]
      omega
    · rw [four]
      omega
    · rw [p]
      omega
  have cp := tr.cost
  rw [card_empty] at cp
  have le := Nat.mul_le_mul_left w (show 8+P.card ≤ 4*c by omega)
  rw [Nat.mul_add,Nat.mul_comm w 8,Nat.mul_left_comm w 4] at le
  omega

end
end Gillibert.Mosaic
end

section
/-! The second shore of the block game starts with the points already
exposed on the first shore. At cost one there is a single pair
explosion and the surviving bans come from at most two prior faces. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type} {B : Block A} {w : ℕ} {D P : Finset A} {H F : Edges A}

theorem Keeps.clean (h : Keeps H D P) (sub : D ⊆ P) : Clean H D := by
  intro e he le
  exact h e he (by simp [sdiff_eq_empty_iff_subset.mpr le]) (le.trans sub)

theorem Keeps.extra (h : Keeps H D P) (sub : D ⊆ P) {x : A} (hx : x ∈ P) :
    Clean H (insert x D) := by
  intro e he le
  have inc : e \ D ⊆ {x} := fun y hy => mem_singleton.mpr
    ((mem_insert.mp (le (mem_sdiff.mp hy).1)).resolve_right (mem_sdiff.mp hy).2)
  exact h e he ((card_le_card inc).trans (by simp)) (le.trans (insert_subset hx sub))

theorem GroupBlock.ban_pair (h : GroupBlock B w) (two : D.card = 2) :
    (bans B.edges D).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨nx,e,he,_,le⟩ := mem_bans.mp hx
  obtain ⟨ny,f,hf,yf,lf⟩ := mem_bans.mp hy
  have ce : (insert x D).card = 3 := by rw [card_insert_of_notMem nx,two]
  have eq : e = insert x D := eq_of_subset_of_card_le le (ce.le.trans (h.triples _ he))
  by_contra n
  have bn : y ∈ bans B.edges e := by
    refine mem_bans.mpr ⟨by simp [eq,Ne.symm n,ny],f,hf,yf,?_⟩
    rw [eq]
    exact lf.trans (insert_subset_insert _ (subset_insert _ _))
  simp [h.one _ he (eq ▸ ce : e.card = 3)] at bn

theorem pair_cover (sub : F ⊆ H) {e : Finset A} (he : e ∈ H)
    (peak : ∀ g ∈ F, (g \ D).card ≤ 2)
    {x y : A} (ne : x ≠ y) (pair : e \ D = {x,y}) (eq : P = D ∪ e) :
    P \ D ∪ bans F P ⊆ bans H (insert x D) ∪ bans H (insert y D) := by
  have p : P = insert x (insert y D) := by
    have e' : D ∪ e = D ∪ (e \ D) := by ext; simp
    rw [eq,e',pair]
    ext; simp
  have nx := (mem_sdiff.mp (show x ∈ e \ D by simp [pair]))
  have ny := (mem_sdiff.mp (show y ∈ e \ D by simp [pair]))
  have ep : e ⊆ insert x (insert y D) := by rw [← p,eq]; exact subset_union_right
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · have zz := mem_sdiff.mp hz
    rw [p] at zz
    simp [zz.2] at zz
    rcases zz with rfl|rfl
    · exact mem_union_right _ (mem_bans.mpr ⟨by simp [ne,nx.2],e,he,nx.1,ep⟩)
    · exact mem_union_left _ (mem_bans.mpr
        ⟨by simp [ne.symm,ny.2],e,he,ny.1,by rw [insert_comm]; exact ep⟩)
  obtain ⟨nz,g,hg,zg,lg⟩ := mem_bans.mp hz
  rw [p] at lg nz
  simp only [mem_insert,not_or] at nz
  by_cases gx : x ∈ g
  · have gy : y ∉ g := by
      intro hy
      have inc : ({x,y,z} : Finset A) ⊆ g \ D := by
        simp [insert_subset_iff,mem_sdiff,gx,hy,zg,nx.2,ny.2,nz.2.2]
      have high := (card_le_card inc).trans (peak g hg)
      simp [ne,Ne.symm nz.1,Ne.symm nz.2.1] at high
    apply mem_union_left
    refine mem_bans.mpr ⟨by simp [nz],g,sub hg,zg,?_⟩
    intro a ha
    have le := lg ha
    simp only [mem_insert] at le ⊢
    grind
  apply mem_union_right
  refine mem_bans.mpr ⟨by simp [nz],g,sub hg,zg,?_⟩
  intro a ha
  have le := lg ha
  simp only [mem_insert] at le ⊢
  grind

theorem GroupBlock.cost_one (h : GroupBlock B w) (s : 12 ≤ w) (hd : D ⊆ B.pts)
    (tr : Trail B.edges D F P 1) (ok : Keeps B.edges D P) (short : Short B.edges D F P 1) :
    8*(P \ D).card + 8*(bans F P).card ≤ w*D.card + 4*w*1 := by
  obtain ⟨e,he,eq,pe,peak⟩ := short.2 rfl
  have cp : P.card = D.card + 2 := by rw [pe,card_un,eq]
  have ce := h.triples e he
  have ep : e ⊆ P := pe ▸ subset_union_right
  have le := card_le_card ep
  by_cases sm : D.card ≤ 1
  · have d : P = e := (eq_of_subset_of_card_le ep (by omega)).symm
    rw [d] at cp ⊢
    have no := card_le_card (bans_mono tr.mono.1 e)
    rw [h.one _ he (by omega),card_empty] at no
    have sub := card_le_card (show e \ D ⊆ e from sdiff_subset)
    omega
  obtain ⟨x,y,n,pair⟩ := card_eq_two.mp eq
  have hx : x ∈ P := ep (mem_sdiff.mp (show x ∈ e \ D by simp [pair])).1
  have hy : y ∈ P := ep (mem_sdiff.mp (show y ∈ e \ D by simp [pair])).1
  have cov := card_le_card (pair_cover tr.mono.1 he peak n pair pe)
  rw [card_union_of_disjoint (show Disjoint (P \ D) (bans F P) from
    disjoint_left.mpr fun _ hp hb => (mem_bans.mp hb).1 (mem_sdiff.mp hp).1)] at cov
  have bound := cov.trans (card_union_le _ _)
  have a := h.expand _ (insert_subset (tr.cover B.sub hd hx) hd) (ok.extra tr.mono.2 hx)
  have b := h.expand _ (insert_subset (tr.cover B.sub hd hy) hd) (ok.extra tr.mono.2 hy)
  have := Nat.mul_le_mul_left w (show 2 ≤ D.card by omega)
  omega

theorem GroupBlock.right (h : GroupBlock B w) (s : 12 ≤ w) (hd : D ⊆ B.pts) :
    Cost B D 8 w w := by
  intro F P c tr ok short
  by_cases high : 2 ≤ c
  · have all := h.all hd tr
    have := card_le_card (show P \ D ⊆ P from sdiff_subset)
    have := Nat.mul_le_mul_left (4*w) high
    omega
  by_cases z : c = 1
  · subst c
    exact h.cost_one s hd tr ok short
  have cz : c = 0 := by omega
  have eq := short.1 cz
  subst P
  rw [card_sdiff_of_subset (Subset.refl D),Nat.sub_self,cz,mul_zero,zero_add,mul_zero,add_zero]
  have le := card_le_card (bans_mono tr.mono.1 D)
  by_cases small : D.card ≤ 1
  · rw [h.none small,card_empty] at le
    omega
  by_cases pair : D.card = 2
  · have := h.ban_pair pair
    rw [pair]
    omega
  have := h.expand D hd (ok.clean tr.mono.2)
  have := Nat.mul_le_mul_left w (show 3 ≤ D.card by omega)
  omega

end
end Gillibert.Mosaic
end

section
/-! Reduction from long cycles extending every nonstar triple to the
large-block estimates. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A : Type}

structure Rings (A : Type) where
  pts : Finset A
  rounds : Finset A → Prop

namespace Rings

variable (R : Rings A)

def fits (S : Finset A) := ∃ T, R.rounds T ∧ S ⊆ T

def bad : Edges A :=
  R.pts.powerset.filter fun S => ¬ R.fits S ∧ ∀ T, T ⊂ S → R.fits T

def block : Block A where
  pts := R.pts
  edges := R.bad
  sub := fun _ h => mem_powerset.mp (mem_filter.mp h).1

theorem mem_bad {S : Finset A} :
    S ∈ R.bad ↔ S ⊆ R.pts ∧ ¬ R.fits S ∧ ∀ T, T ⊂ S → R.fits T := by
  simp [bad]

theorem fit_clean {S : Finset A} (sub : S ⊆ R.pts) :
    R.fits S ↔ Clean R.bad S := by
  constructor
  · rintro ⟨T,ok,le⟩ e he h
    exact (R.mem_bad.mp he).2.1 ⟨T,ok,h.trans le⟩
  intro clean
  by_contra nf
  let F := S.powerset.filter fun T => ¬ R.fits T
  have ne : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,nf⟩⟩
  obtain ⟨e,he,low⟩ := exists_min_image F card ne
  obtain ⟨hs,hn⟩ := mem_filter.mp he
  have es := mem_powerset.mp hs
  refine clean e (R.mem_bad.mpr ⟨es.trans sub,hn,?_⟩) es
  intro t lt
  by_contra nt
  exact (card_lt_card lt).not_ge (low _ (mem_filter.mpr
    ⟨mem_powerset.mpr (lt.1.trans es),nt⟩))

theorem fresh {S : Finset A} (sub : S ⊆ R.pts) (h : Clean R.bad S)
    {w : ℕ} (long : ∀ T, R.rounds T → 3 * (R.pts \ T).card ≤ w) :
    3*(bans R.bad S).card ≤ w := by
  obtain ⟨T,ok,le⟩ := (R.fit_clean sub).mpr h
  have inc : bans R.bad S ⊆ R.pts \ T := by
    intro x hx
    obtain ⟨_,e,he,xe,ex⟩ := mem_bans.mp hx
    obtain ⟨se,nf,_⟩ := R.mem_bad.mp he
    exact mem_sdiff.mpr ⟨se xe,fun xt => nf ⟨T,ok,ex.trans (insert_subset xt le)⟩⟩
  exact (Nat.mul_le_mul_left _ (card_le_card inc)).trans (long _ ok)

def star {I : Type} (f : A → I) (S : Finset A) :=
  ∃ i, S = R.pts.filter (fun x => f x = i)

def touch (S T : Finset A) := S ≠ T ∧ (S ∩ T).Nonempty

theorem apart {I : Type} {f : A → I} {S T : Finset A}
    (h : R.star f S) (k : R.star f T) : ¬ touch S T := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  rintro ⟨ne,x,hx⟩
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact ne (by rw [show i = j from (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2])

theorem star_inter {I J : Type} {f : A → I} {g : A → J} {S T : Finset A}
    (line : ∀ x ∈ R.pts, ∀ y ∈ R.pts, f x = f y → g x = g y → x = y)
    (h : R.star f S) (k : R.star g T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  apply card_le_one.mpr
  intro x hx y hy
  simp only [mem_inter,mem_filter] at hx hy
  exact line x hx.1.1 y hy.1.1 (hx.1.2.trans hy.1.2.symm) (hx.2.2.trans hy.2.2.symm)

structure Valid (w : ℕ) {I J : Type} (f : A → I) (g : A → J) : Prop where
  size : R.pts.card ≤ w
  long : ∀ T, R.rounds T → 3 * (R.pts \ T).card ≤ w
  linear : ∀ x ∈ R.pts, ∀ y ∈ R.pts, f x = f y → g x = g y → x = y
  extend : ∀ S ⊆ R.pts, S.card ≤ 3 → ¬ R.fits S →
      S.card = 3 ∧ (R.star f S ∨ R.star g S)

variable {I J : Type} {f : A → I} {g : A → J} {w : ℕ} {R}

theorem Valid.small (h : R.Valid w f g) {e : Finset A} (he : e ∈ R.bad)
    (le : e.card ≤ 3) : e.card = 3 ∧ (R.star f e ∨ R.star g e) :=
  h.extend _ (R.mem_bad.mp he).1 le (R.mem_bad.mp he).2.1

theorem Valid.only (h : R.Valid w f g) {e k : Finset A}
    (he : e ∈ R.bad) (hk : k ∈ R.bad) (a : e.card ≤ 3) (b : k.card ≤ 3)
    (big : 2 ≤ (e ∩ k).card) : e = k := by
  have both : (e ∩ k).Nonempty := card_pos.mp (by omega)
  rcases (h.small he a).2 with x|x <;> rcases (h.small hk b).2 with y|y
  · exact by_contra (fun ne => R.apart x y ⟨ne,both⟩)
  · have := R.star_inter h.linear x y
    omega
  · have t := R.star_inter h.linear y x
    rw [inter_comm] at t
    omega
  · exact by_contra (fun ne => R.apart x y ⟨ne,both⟩)

theorem Valid.one (h : R.Valid w f g) {e : Finset A} (he : e ∈ R.bad)
    (a : e.card = 3) : bans R.bad e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨nx,k,hk,xk,le⟩ := mem_bans.mp hx
  have small : k.card ≤ 3 := by
    by_contra! hi
    have eq := eq_of_subset_of_card_le le
      (show (insert x e).card ≤ k.card by rw [card_insert_of_notMem nx]; omega)
    rw [eq] at hk
    exact (R.mem_bad.mp he).2.1 ((R.mem_bad.mp hk).2.2 e
      (ssubset_insert nx))
  have big := (h.small hk small).1
  have size := card_union_add_card_inter e k
  have all := card_le_card (union_subset (subset_insert x e) le)
  rw [card_insert_of_notMem nx] at all
  exact nx ((h.only he hk a.le small (by omega)).symm ▸ xk)

theorem Valid.cross (h : R.Valid w f g) {e k l : Finset A}
    (he : e ∈ R.bad) (hk : k ∈ R.bad) (hl : l ∈ R.bad)
    (a : e.card = 3) (b : k.card = 3) (c : l.card = 3)
    (eq : (k \ e).card = 2) (one : (l \ (e ∪ k)).card = 1) : False := by
  have ke : touch k e := by
    have := card_sdiff_add_card_inter k e
    exact ⟨fun z => by subst k; simp at eq,card_pos.mp (by omega)⟩
  have out := sdiff_nonempty.mp (card_pos.mp (by omega : 0 < (l \ (e ∪ k)).card))
  have lk : l ≠ k := fun z => out (z ▸ subset_union_right)
  have le : l ≠ e := fun z => out (z ▸ subset_union_left)
  have small : (l ∩ e).card ≤ 1 := by_contra fun ng =>
    le (h.only hl he c.le a.le (by omega))
  have small' : (l ∩ k).card ≤ 1 := by_contra fun ng =>
    lk (h.only hl hk c.le b.le (by omega))
  have sz := card_sdiff_add_card_inter l (e ∪ k)
  rw [inter_union_distrib_left] at sz
  have := card_union_le (l ∩ e) (l ∩ k)
  have tk : touch l k := ⟨lk,card_pos.mp (by omega)⟩
  have te : touch l e := ⟨le,card_pos.mp (by omega)⟩
  rcases (h.small he a.le).2 with x|x <;> rcases (h.small hk b.le).2 with y|y
  · exact R.apart y x ke
  · rcases (h.small hl c.le).2 with z|z
    · exact R.apart z x te
    · exact R.apart z y tk
  · rcases (h.small hl c.le).2 with z|z
    · exact R.apart z y tk
    · exact R.apart z x te
  · exact R.apart y x ke

theorem Valid.frame (h : R.Valid w f g) : GroupBlock R.block w where
  size := h.size
  triples := fun _ he => by_contra fun n => n (h.small he (by omega)).1.ge
  expand := fun _ sub hc => R.fresh sub hc h.long
  one := fun _ he a => h.one he a
  cross := fun _ he _ hk _ hl a b c e => h.cross he hk hl a b c e

end Rings
end
end Gillibert.Mosaic
end

section
/-! Transferring local cycle certificates along embeddings. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {A B I J U V : Type} {w : ℕ}

namespace Rings

variable (R : Rings A) (e : A ↪ B)

def image : Rings B where
  pts := R.pts.map e
  rounds T := ∃ S, R.rounds S ∧ T = S.map e

theorem image_card : (R.image e).pts.card = R.pts.card := card_map _

theorem image_star {f : A → I} {F : B → U}
    (copy : ∀ x y, F (e x) = F (e y) ↔ f x = f y)
    {s : Finset A} (non : s.Nonempty) (h : R.star f s) :
    (R.image e).star F (s.map e) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨p,hp⟩ := non
  refine ⟨F (e p),?_⟩
  ext q
  simp only [image,mem_filter,mem_map]
  constructor
  · rintro ⟨x,⟨hx,eq⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(copy _ _).mpr (eq.trans (mem_filter.mp hp).2.symm)⟩
  rintro ⟨⟨x,hx,rfl⟩,eq⟩
  exact ⟨x,⟨hx,((copy _ _).mp eq).trans (mem_filter.mp hp).2⟩,rfl⟩

theorem image_valid {f : A → I} {g : A → J} {F : B → U} {L : B → V}
    (h : R.Valid w f g)
    (left : ∀ x y, F (e x) = F (e y) ↔ f x = f y)
    (right : ∀ x y, L (e x) = L (e y) ↔ g x = g y) :
    (R.image e).Valid w F L where
  size := (R.image_card e).le.trans h.size
  long := by
    rintro _ ⟨s,hs,rfl⟩
    change 3 * (R.pts.map e \ s.map e).card ≤ w
    rw [← Finset.map_sdiff,card_map]
    exact h.long _ hs
  linear := by
    intro x hx y hy a b
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    exact congrArg e (h.linear p hp q hq ((left _ _).mp a) ((right _ _).mp b))
  extend := by
    intro s sub small no
    let t := R.pts.filter (fun x => e x ∈ s)
    have eq : t.map e = s := by
      ext q
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hx).2
      intro hq
      obtain ⟨p,hp,rfl⟩ := mem_map.mp (sub hq)
      exact mem_map.mpr ⟨p,mem_filter.mpr ⟨hp,hq⟩,rfl⟩
    rw [← eq] at no small ⊢
    rw [card_map] at small ⊢
    have nf : ¬ R.fits t := by
      rintro ⟨u,ok,tu⟩
      exact no ⟨u.map e,⟨u,ok,rfl⟩,map_subset_map.mpr tu⟩
    obtain ⟨size,bad⟩ := h.extend t (filter_subset _ _) small nf
    have ne : t.Nonempty := card_pos.mp (by omega)
    exact ⟨size,bad.imp (R.image_star e left ne) (R.image_star e right ne)⟩

end Rings
end
end Gillibert.Mosaic
end

section
/-! Local connected two-factors and the three-edge extension property. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {P A B : Type} {f : P → A} {g : P → B}

structure Circuit (s : Finset P) (f : P → A) (g : P → B) (t : Finset P) : Prop where
  left : ∀ p ∈ s, (t.filter (fun q => f q = f p)).card = 2
  right : ∀ p ∈ s, (t.filter (fun q => g q = g p)).card = 2
  conn : ∀ φ : P → Bit, (∀ p ∈ t, ∀ q ∈ t, f p = f q ∨ g p = g q → φ p = φ q) →
    ∀ p ∈ t, ∀ q ∈ t, φ p = φ q

theorem Circuit.copy {R U V : Type} {s t : Finset P}
    (h : Circuit s f g t) (e : P ↪ R) {F : R → U} {L : R → V}
    (left : ∀ x y, F (e x) = F (e y) ↔ f x = f y)
    (right : ∀ x y, L (e x) = L (e y) ↔ g x = g y) :
    Circuit (s.map e) F L (t.map e) where
  left := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    simp only [filter_map,Function.comp_def,left,card_map]
    exact h.left _ hp
  right := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    simp only [filter_map,Function.comp_def,right,card_map]
    exact h.right _ hp
  conn := by
    intro φ eq x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    exact h.conn (φ ∘ e) (fun u hu v hv z =>
      eq _ (mem_map.mpr ⟨u,hu,rfl⟩) _ (mem_map.mpr ⟨v,hv,rfl⟩)
        (z.imp (left _ _).mpr (right _ _).mpr)) _ hp _ hq

variable [Fintype P]
def cycles (f : P → A) (g : P → B) : Rings P where
  pts := univ
  rounds T := Circuit univ f g T ∧ 2*Fintype.card P ≤ 3*T.card

def Flexible (f : P → A) (g : P → B) : Prop :=
  (cycles f g).Valid (Fintype.card P) f g

def IsStar (f : P → A) (s : Finset P) := ∃ i, s = univ.filter (fun x => f x = i)

theorem flexible_of_triples
    (line : ∀ p q, f p = f q → g p = g q → p = q)
    (extend : ∀ s : Finset P, s.card ≤ 3 →
      (s.card = 3 → ¬ IsStar f s ∧ ¬ IsStar g s) →
      ∃ t, Circuit univ f g t ∧ 2*Fintype.card P ≤ 3*t.card ∧ s ⊆ t) :
    Flexible f g where
  size := card_univ.le
  long := by
    rintro t ⟨_,many⟩
    change 3 * (univ \ t).card ≤ Fintype.card P
    have := card_sdiff_add_card_eq_card (subset_univ t)
    rw [card_univ] at this
    omega
  linear := fun x _ y _ => line x y
  extend := by
    intro s _ small bad
    by_contra nf
    obtain ⟨t,c,long,sub⟩ := extend s small (fun eq =>
      ⟨fun h => nf ⟨eq,.inl h⟩,fun h => nf ⟨eq,.inr h⟩⟩)
    exact bad ⟨t,⟨c,long⟩,sub⟩

end
end Gillibert.Mosaic
end

section
/-! Compact finite certificates for a flexible design. -/
namespace Gillibert.Mosaic
open Clique Finset

variable {P A B : Type} {f : P → A} {g : P → B}
variable [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]

def Flare (f : P → A) (g : P → B) (x y z : P) :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (f x = f y ∧ f x = f z ∨ g x = g y ∧ g x = g z)

instance (f : P → A) (g : P → B) (x y z : P) : Decidable (Flare f g x y z) := by
  unfold Flare
  infer_instance

theorem flare_star {x y z : P} (d : ∀ p : P, (univ.filter (fun q => f q = f p)).card ≤ 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (eq : f x = f y ∧ f x = f z) :
    IsStar f {x,y,z} := by
  refine ⟨f x,eq_of_subset_of_card_le ?_ ?_⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp [eq.1.symm,eq.2.symm]
  · have n : ({x,y,z} : Finset P).card = 3 := by simp [xy,xz,yz]
    rw [n]
    convert d x using 3

theorem allowed_triple [Nonempty P]
    (df : ∀ p : P, (univ.filter (fun q => f q = f p)).card ≤ 3)
    (dg : ∀ p : P, (univ.filter (fun q => g q = g p)).card ≤ 3)
    {s : Finset P} (small : s.card ≤ 3)
    (ok : s.card = 3 → ¬ IsStar f s ∧ ¬ IsStar g s) :
    ∃ x y z, s ⊆ {x,y,z} ∧ ¬ Flare f g x y z := by
  rcases Nat.eq_zero_or_pos s.card with eq|pos
  · obtain ⟨x⟩ := ‹Nonempty P›
    exact ⟨x,x,x,(card_eq_zero.mp eq).symm ▸ empty_subset _,fun h => h.1 rfl⟩
  by_cases one : s.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    exact ⟨x,x,x,by simp,fun h => h.1 rfl⟩
  by_cases two : s.card = 2
  · obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp two
    exact ⟨x,y,y,by simp,fun h => h.2.2.1 rfl⟩
  have three : s.card = 3 := by omega
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp three
  refine ⟨x,y,z,Subset.rfl,?_⟩
  rintro ⟨_,_,_,h|h⟩
  · exact (ok three).1 (flare_star df xy xz yz h)
  · exact (ok three).2 (flare_star dg xy xz yz h)

def edgesOf {n : ℕ} (u : Fin (n+1) → P) := univ.image u

theorem circuit_of_walk {n : ℕ} (u : Fin (n+1) → P)
    (left : ∀ p : P, ((edgesOf u).filter (fun q => f q = f p)).card = 2)
    (right : ∀ p : P, ((edgesOf u).filter (fun q => g q = g p)).card = 2)
    (step : ∀ i : Fin n,
      f (u i.castSucc) = f (u i.succ) ∨ g (u i.castSucc) = g (u i.succ)) :
    Circuit univ f g (edgesOf u) := by
  refine ⟨fun p _ => ?_,fun p _ => ?_,?_⟩
  · convert left p using 3
  · convert right p using 3
  intro φ same x hx y hy
  have mem (i) : u i ∈ edgesOf u := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have eq (i : Fin (n+1)) : φ (u 0) = φ (u i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (same _ (mem _) _ (mem _) (step i))
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact (eq i).symm.trans (eq j)

theorem flexible_of_walks [Nonempty P] {n : ℕ} {D : Type}
    (walk : D → Fin (n+1) → P)
    (line : ∀ p q, f p = f q → g p = g q → p = q)
    (df : ∀ p : P, (univ.filter (fun q => f q = f p)).card ≤ 3)
    (dg : ∀ p : P, (univ.filter (fun q => g q = g p)).card ≤ 3)
    (left : ∀ i p, ((edgesOf (walk i)).filter (fun q => f q = f p)).card = 2)
    (right : ∀ i p, ((edgesOf (walk i)).filter (fun q => g q = g p)).card = 2)
    (step : ∀ j (i : Fin n),
      f (walk j i.castSucc) = f (walk j i.succ) ∨ g (walk j i.castSucc) = g (walk j i.succ))
    (long : ∀ i, 2 * Fintype.card P ≤ 3 * (edgesOf (walk i)).card)
    (all : ∀ x y z, Flare f g x y z ∨
      ∃ i, x ∈ edgesOf (walk i) ∧ y ∈ edgesOf (walk i) ∧ z ∈ edgesOf (walk i)) :
    Flexible f g := by
  apply flexible_of_triples line
  intro s small ok
  obtain ⟨x,y,z,sub,no⟩ := allowed_triple df dg small ok
  obtain ⟨i,hx,hy,hz⟩ := (all x y z).resolve_left no
  exact ⟨_,circuit_of_walk _ (left i) (right i) (step i),long i,
    sub.trans (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))⟩

end Gillibert.Mosaic
end

section
namespace Gillibert.Mosaic.Cube
open Finset

abbrev P := Fin 12
abbrev A := Fin 4
abbrev D := Fin 6

def row : P → A := ![0,0,0,1,1,1,2,2,2,3,3,3]
def col : P → A := ![1,2,3,2,3,0,3,0,1,0,1,2]

def walk : D → Fin 8 → P := ![
  ![1,11,10,8,7,5,4,2],
  ![1,3,5,9,10,8,6,2],
  ![0,10,11,3,5,7,6,2],
  ![0,8,7,9,11,3,4,2],
  ![0,8,6,4,5,9,11,1],
  ![0,10,9,7,6,4,3,1]]

set_option maxHeartbeats 1500000 in
theorem flexible : Flexible row col := by
  apply flexible_of_walks (n := 7) walk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


end Gillibert.Mosaic.Cube
end

section
/-! Opening two circuits at an edge of the ambient connected graph. -/
namespace Gillibert.Mosaic
open scoped Classical
open Clique Finset
noncomputable section

variable {E A : Type} {l r : E → A} {Γ : SimpleGraph E}

/-- Split a trail at the specified label. -/
theorem first_edge {x y : A} {s : List E} (h : Trace l r x y s) (e : E) (he : e ∈ s) :
    ∃ (a b : List E) (u v : A), s = a ++ e :: b ∧ Trace l r x u a ∧
      Step l r e u v ∧ Trace l r v y b := by
  induction h with
  | nil => simp at he
  | @cons x y z i s hi h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · exact ⟨[],s,x,y,rfl,.nil _,hi,h⟩
    obtain ⟨a,b,u,v,rfl,ha,st,hb⟩ := ih hs
    exact ⟨i::a,b,u,v,rfl,.cons hi ha,st,hb⟩

def Supported (l r : E → A) :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ i j, f (l i) = f (l j)

variable [Fintype E]

theorem pinned_order (b : Balanced l r) (s : Supported l r)
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j)
    (e : E) : ∃ t : List E, t.Nodup ∧ t.IsChain Γ.Adj ∧ t.head? = some e ∧ ∀ i, i ∈ t := by
  let P := fun x => ∃ i, Touch l r i x
  let L : E → Subtype P := fun i => ⟨l i,i,.inl rfl⟩
  let R : E → Subtype P := fun i => ⟨r i,i,.inr rfl⟩
  have extend (f : Subtype P → Bit) : ∃ g : A → Bit, ∀ x : Subtype P, g x.val = f x :=
    ⟨Function.extend Subtype.val f (fun _ => 0),Subtype.val_injective.extend_apply _ _⟩
  have bal : Balanced L R := by
    intro f
    obtain ⟨g,hg⟩ := extend f
    have le (i : E) : f (L i) = g (l i) := (hg (L i)).symm
    have re (i : E) : f (R i) = g (r i) := (hg (R i)).symm
    simp_rw [le,re]
    exact b g
  have con : Linked L R := by
    intro f he
    obtain ⟨g,hg⟩ := extend f
    have eq (i : E) : g (l i) = g (r i) := (hg (L i)).trans ((he i).trans (hg (R i)).symm)
    have rep (x : Subtype P) : ∃ i, f x = g (l i) := by
      obtain ⟨i,hi⟩ := x.property
      refine ⟨i,(hg x).symm.trans ?_⟩
      rcases hi with a|a
      · rw [← a]
      · rw [← a,eq]
    intro x y
    obtain ⟨i,hi⟩ := rep x
    obtain ⟨j,hj⟩ := rep y
    exact hi.trans ((s g eq i j).trans hj.symm)
  have : Nonempty E := ⟨e⟩
  obtain ⟨x,t,ht,hn,hc⟩ := euler con bal
  have pt (i : E) (a : Subtype P) (h : Touch L R i a) : Touch l r i a.val := by
    rcases h with q|q
    · exact .inl (congrArg Subtype.val q)
    · exact .inr (congrArg Subtype.val q)
  obtain ⟨a,c,u,v,rfl,ha,st,hb⟩ := first_edge ht e (hc e)
  have perm : (a ++ e :: c).Perm (e :: (c ++ a)) := List.perm_append_comm
  have nd := perm.nodup_iff.mp hn
  have tr : Trace L R u u (e :: (c ++ a)) := .cons st (hb.append ha)
  exact ⟨_,nd,tr.chain (fun a i j hi hj => adj a.val i j (pt i a hi) (pt j a hj)) nd,
    rfl,fun i => perm.mem_iff.mp (hc i)⟩

def Restricted (l r : E → A) (Q : A → Prop) :=
  ∀ f : A → Bit, (∀ e, Q (l e) → f (l e) = f (r e)) →
    ∀ i, Q (l i) → ∀ j, Q (l j) → f (l i) = f (l j)

theorem part_order (b : Balanced l r)
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j)
    (Q : A → Prop) (same : ∀ i, Q (l i) ↔ Q (r i)) (s : Restricted l r Q)
    (e : E) (he : Q (l e)) :
    ∃ t : List E, t.Nodup ∧ t.IsChain Γ.Adj ∧ t.head? = some e ∧ ∀ i, i ∈ t ↔ Q (l i) := by
  let q := fun i => Q (l i)
  let L := fun i : Subtype q => l i.val
  let R := fun i : Subtype q => r i.val
  have bal : Balanced L R := by
    intro f
    have h := b (fun x => if Q x then f x else 0)
    have eq (i : E) : (if Q (l i) then f (l i) else 0) +
        (if Q (r i) then f (r i) else 0) = if q i then f (l i) + f (r i) else 0 := by
      by_cases a : Q (l i)
      · simp [q,a,(same i).mp a]
      · simp [q,a,mt (same i).mpr a]
    simp_rw [eq] at h
    rw [← Fintype.sum_subtype_add_sum_subtype q] at h
    have one (i : Subtype q) : q i := i.property
    have two (i : {i // ¬ q i}) : ¬q i := i.property
    simp only [one,two,if_true,if_false,sum_const_zero,add_zero] at h
    exact h
  have con : Supported L R := by
    intro f hf i j
    exact s f (fun e h => hf ⟨e,h⟩) i i.property j j.property
  obtain ⟨w,nd,ch,hd,all⟩ := pinned_order (Γ:=Γ.induce ({i | q i})) bal con
    (fun p i j hi hj ne => adj p i j hi hj (mt Subtype.ext ne)) ⟨e,he⟩
  refine ⟨w.map Subtype.val,nd.map Subtype.val_injective,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact ch
  · rw [List.head?_map,hd]
    rfl
  · intro i
    exact ⟨fun h => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact j.property,
      fun h => List.mem_map.mpr ⟨⟨i,h⟩,all _,rfl⟩⟩

end
end Gillibert.Mosaic
end

section
/-! A selection of point incidences on a pair of tags. Every label gets
two points, and the same points are used by both tags. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G] {S : Set G} {I J : Type} {a b c d : S}

structure Track (a b : S) (l : G → I) (X : G → Prop) : Prop where
  owns : ∀ t, t = a ∨ t = b → ∀ p q, point t p = point t q → l p = l q
  two : ∀ t, t = a ∨ t = b → ∀ p, (univ.filter (fun q => point t q = point t p ∧ X q)).card = 2
  firm : ∀ f : G → Bit, (∀ t, t = a ∨ t = b → ∀ p q, X p → X q →
    point t p = point t q → f p = f q) → ∃ k : I → Bit, ∀ p, X p → f p = k (l p)

def picked (M : S → G → Prop) (i : Vertex G S) (p : G) := point i.1 p = i ∧ M i.1 p

def GoodPicks (M : S → G → Prop) := ∀ t p, (univ.filter (fun q =>
  point t q = point t p ∧ M t q)).card = 2

def points_of (M : S → G → Prop) (i : Vertex G S) := univ.filter (picked M i)

theorem endpoints {M : S → G → Prop} (h : GoodPicks M) :
    ∃ l r : Vertex G S → G, ∀ i, l i ≠ r i ∧ points_of M i = {l i,r i} := by
  have two (i : Vertex G S) : (points_of M i).card = 2 := by
    obtain ⟨p,hp⟩ := Quotient.exists_rep i.2
    have e := (Core.pt_rep_iff i p).mpr hp
    have eq : points_of M i =
        univ.filter (fun q => point i.1 q = point i.1 p ∧ M i.1 q) := by
      ext q
      simp only [points_of,picked,mem_filter,e]
    rw [eq]
    exact h _ _
  choose l r hr using fun i => card_eq_two.mp (two i)
  exact ⟨l,r,hr⟩

theorem mem_points {M : S → G → Prop} {p : G} {i : Vertex G S} :
    p ∈ points_of M i ↔ picked M i p :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem mem_point_at {M : S → G → Prop} {p q : G} {t : S} :
    q ∈ points_of M (point t p) ↔ point t q = point t p ∧ M t q :=
  mem_points

variable [Fintype (Vertex G S)] {l r : Vertex G S → G} {M : S → G → Prop}

theorem point_balance (ep : ∀ i, l i ≠ r i ∧ points_of M i = {l i,r i})
    (four : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ma : M a = M b) (mc : M c = M d) : Balanced l r := by
  intro f
  have swap (i : Vertex G S) : f (l i) + f (r i) =
      ∑ p : G, if p ∈ points_of M i then f p else 0 := by
    rw [← sum_filter]
    have same : univ.filter (fun p => p ∈ points_of M i) = points_of M i := by ext; simp
    rw [same,(ep i).2]
    simp [(ep i).1]
  simp_rw [swap]
  rw [sum_comm]
  apply sum_eq_zero
  intro p _
  let F (t : S) := if M t p then f p else 0
  let k (i : Vertex G S) (t : S) := if i = point t p then F t else 0
  have eq (i : Vertex G S) : (if p ∈ points_of M i then f p else 0) =
      k i a + k i b + (k i c + k i d) := by
    have tag (t : S) (n : i.1 ≠ t) : k i t = 0 := if_neg fun e => n (congrArg Sigma.fst e)
    have val : (if p ∈ points_of M i then f p else 0) = k i i.1 := by
      simp only [mem_points,picked,k,F,(eq_comm : point i.1 p = i ↔ i = point i.1 p),ite_and]
    rw [val]
    rcases four i.1 with h|h|h|h
    · simp [tag b (h.symm ▸ ab),tag c (h.symm ▸ ac),tag d (h.symm ▸ ad),h]
    · simp [tag a (h.symm ▸ ab.symm),tag c (h.symm ▸ bc),tag d (h.symm ▸ bd),h]
    · simp [tag a (h.symm ▸ ac.symm),tag b (h.symm ▸ bc.symm),tag d (h.symm ▸ cd),h]
    · simp [tag a (h.symm ▸ ad.symm),tag b (h.symm ▸ bd.symm),tag c (h.symm ▸ cd.symm),h]
  simp_rw [eq]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp [k,F,ma,mc,bit_add]

omit [Fintype (Vertex G S)] in
theorem Track.uniform {u : G → I} {X : G → Prop} (h : Track a b u X)
    (same : ∀ t, t = a ∨ t = b → M t = X)
    (ep : ∀ i, l i ≠ r i ∧ points_of M i = {l i,r i})
    {f : G → Bit} (eq : ∀ i, f (l i) = f (r i)) :
    ∃ k : I → Bit, (∀ p, X p → f p = k (u p)) ∧
      ∀ p t, t = a ∨ t = b → f (l (point t p)) = k (u p) := by
  have value (t : S) (ht : t = a ∨ t = b) (p q : G) (hp : point t q = point t p) (x : X q) :
      f q = f (l (point t p)) := by
    have e : q ∈ points_of M (point t p) :=
      mem_point_at.mpr ⟨hp,(same _ ht).symm ▸ x⟩
    rw [(ep _).2,mem_insert,mem_singleton] at e
    exact e.elim (congrArg f) fun r => (congrArg f r).trans (eq _).symm
  obtain ⟨k,hk⟩ := h.firm f (fun t ht p q a b e =>
    (value t ht q p e a).trans (value t ht q q rfl b).symm)
  refine ⟨k,hk,fun p t ht => ?_⟩
  have hy : l (point t p) ∈ points_of M (point t p) := by rw [(ep _).2]; simp
  obtain ⟨he,hx⟩ := mem_point_at.mp hy
  rw [same t ht] at hx
  exact (hk _ hx).trans (congrArg k (h.owns _ ht _ _ he))

end
end Gillibert.Mosaic
end

section
/-! Transitive simultaneous selection from two systems of large blocks. -/
namespace Gillibert.Mosaic
open Clique Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G]

theorem density_general {w : ℕ} (W : Space G)
    (action : ∀ x ∈ W, ∀ g : G, (fun a => x (a*g)) ∈ W)
    (small : w*dim W ≤ 2*Fintype.card G) :
    ∀ U ≤ W, w*dim U ≤ 2*(univ.filter (lit U)).card := by
  obtain ⟨s,hs,test⟩ := detecting W
  intro U sub
  let p := fun g a : G => lit U (a*g)
  have key (g : G) : dim U ≤ (s.filter (p g)).card := by
    rw [← card_map (Equiv.mulRight g).toEmbedding]
    apply dim_le_detects
    intro x hx zero
    have eq : (fun a => x (a*g)) = 0 := by
      refine test _ (action _ (sub hx) g) ?_
      intro a ha
      by_cases lit : p g a
      · exact zero _ (mem_map.mpr ⟨a,mem_filter.mpr ⟨ha,lit⟩,rfl⟩)
      exact by_contra (fun he => lit ⟨x,hx,he⟩)
    funext a
    simpa using congrFun eq (a*g⁻¹)
  have count : Fintype.card G * dim U ≤ s.card * (univ.filter (lit U)).card := by
    calc
      _ = ∑ _ : G, dim U := by simp
      _ ≤ ∑ g : G, (s.filter (p g)).card := sum_le_sum (fun g _ => key g)
      _ = ∑ a ∈ s, (univ.filter (fun g => p g a)).card := by
        have eq (s : Finset G) (r : G → Prop) : (s.filter r).card = ∑ x ∈ s, if r x then 1 else 0 := by simp
        simp_rw [eq]
        rw [sum_comm]
      _ = ∑ _ ∈ s, (univ.filter (lit U)).card := by
        apply sum_congr rfl
        intro a _
        apply card_equiv (Equiv.mulLeft a)
        simp [p]
      _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  calc
    _ = w*(Fintype.card G * dim U) := by ac_rfl
    _ ≤ w*(s.card * (univ.filter (lit U)).card) := Nat.mul_le_mul_left _ count
    _ = (w*s.card) * (univ.filter (lit U)).card := by rw [mul_assoc]
    _ ≤ (2*Fintype.card G) * (univ.filter (lit U)).card :=
      Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ hs) small)
    _ = _ := by ac_rfl

structure Slices (G I : Type) [Group G] (w : ℕ) where
  addr : G → I
  stable : ∀ p q, addr p = addr q → ∀ g, addr (p*g) = addr (q*g)
  rings : I → Rings G
  own : ∀ i p, p ∈ (rings i).pts ↔ addr p = i
  size : ∀ i, (rings i).pts.card = w
  regular : ∀ i, GroupBlock (rings i).block w

variable {I J : Type} {w : ℕ}

namespace Slices

variable (L : Slices G I w)

omit [Fintype G] in
theorem sep (i j) (ne : i ≠ j) :
    Disjoint (L.rings i).block.pts (L.rings j).block.pts := by
  apply disjoint_left.mpr
  intro p hi hj
  exact ne (((L.own i p).mp hi).symm.trans ((L.own j p).mp hj))

omit [Fintype G] in
theorem reps (pos : 0 < w) : ∃ f : I → G, ∀ i, L.addr (f i) = i := by
  have ne (i) : (L.rings i).pts.Nonempty := card_pos.mp ((L.size i).symm ▸ pos)
  choose f hf using ne
  exact ⟨f,fun i => (L.own _ _).mp (hf i)⟩

include L in
theorem cost [Fintype I] : w*Fintype.card I ≤ Fintype.card G := by
  have dj : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => (L.rings i).pts) :=
    fun i _ j _ => L.sep i j
  have h := card_le_univ (univ.biUnion (fun i : I => (L.rings i).pts))
  rw [card_biUnion dj] at h
  simpa [L.size,mul_comm] using h

theorem pick [Fintype I] [Fintype J] (R : Slices G J w) (big : 12 ≤ w) :
    ∃ (s : Finset G) (X : I → Finset G) (Y : J → Finset G),
      detects (joinsMap L.addr R.addr).range s ∧
      (∀ i, (L.rings i).rounds (X i)) ∧ (∀ j, (R.rings j).rounds (Y j)) ∧
      ∀ p ∈ s, p ∈ X (L.addr p) ∧ p ∈ Y (R.addr p) := by
  have pos : 0 < w := by omega
  have density : ∀ U ≤ (joinsMap L.addr R.addr).range,
      w*dim U ≤ 2*(univ.filter (lit U)).card := by
    apply density_general
    · obtain ⟨u,hu⟩ := L.reps pos
      obtain ⟨v,hv⟩ := R.reps pos
      rintro x ⟨⟨f,h⟩,rfl⟩ g
      obtain ⟨a,ha⟩ := descends L.addr L.stable u hu f g
      obtain ⟨b,hb⟩ := descends R.addr R.stable v hv h g
      exact ⟨(a,b),funext fun z => congrArg₂ (· - ·) (ha z) (hb z)⟩
    · have le := Nat.mul_le_mul_left w (joinsMap_dim L.addr R.addr)
      rw [Nat.mul_add] at le
      have := L.cost
      have := R.cost
      omega
  obtain ⟨s,ok,_,test⟩ := large_hall
    ⟨fun i => (L.regular i).empty,fun j => (R.regular j).empty⟩
    L.sep R.sep (fun i => (L.regular i).left big)
    (fun j _ hd => (R.regular j).right big hd) pos _ density
  have realize {K : Type} (D : Slices G K w)
      (clean : ∀ i, Clean (D.rings i).bad s) :
      ∃ U : K → Finset G, (∀ i, (D.rings i).rounds (U i)) ∧ ∀ p ∈ s, p ∈ U (D.addr p) := by
    have find (i) : (D.rings i).fits (s ∩ (D.rings i).pts) :=
      ((D.rings i).fit_clean inter_subset_right).mpr
        (fun _ he sub => clean i _ he (sub.trans inter_subset_left))
    choose U ok sub using find
    exact ⟨U,ok,fun p hp => sub _ (mem_inter.mpr ⟨hp,(D.own _ _).mpr rfl⟩)⟩
  obtain ⟨X,hx,xs⟩ := realize L ok.1
  obtain ⟨Y,hy,ys⟩ := realize R ok.2
  exact ⟨s,X,Y,test,hx,hy,fun p hp => ⟨xs _ hp,ys _ hp⟩⟩

end Slices
end
end Gillibert.Mosaic
end

section
/-! A common detecting set of contacts connects all the selected tours. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] [Fintype G] {S : Set G} {I J : Type} {a b c d : S}

theorem path_of_tracks [Fintype I] [Fintype J] (hc : (gGraph G S).Connected)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (four : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    {u : G → I} {v : G → J} {X Y : G → Prop}
    (L : Track a b u X) (R : Track c d v Y)
    {s : Finset G} (test : detects (joinsMap u v).range s) (both : ∀ p ∈ s, X p ∧ Y p) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  let M := fun t : S => if t = a ∨ t = b then X else Y
  have left (t : S) (ht : t = a ∨ t = b) : M t = X := if_pos ht
  have right (t : S) (ht : t = c ∨ t = d) : M t = Y := by
    rcases ht with rfl|rfl
    · simp [M,ac.symm,bc.symm]
    · simp [M,ad.symm,bd.symm]
  have sides (t : S) : (t = a ∨ t = b) ∨ (t = c ∨ t = d) := by
    rw [or_assoc]
    exact four _
  have ok : GoodPicks M := by
    intro t p
    rcases sides t with ht|ht
    · rw [left t ht]
      exact L.two t ht p
    · rw [right t ht]
      exact R.two t ht p
  obtain ⟨l,r,ep⟩ := endpoints ok
  have even := point_balance ep four ab ac ad bc bd cd
    ((left a (.inl rfl)).trans (left b (.inr rfl)).symm)
    ((right c (.inl rfl)).trans (right d (.inr rfl)).symm)
  have sup : Supported l r := by
    intro f eq
    obtain ⟨k,hk,lk⟩ := L.uniform left ep eq
    obtain ⟨h,hh,rh⟩ := R.uniform right ep eq
    have common := joinsMap_eq test k h (fun p hp =>
      (hk p (both p hp).1).symm.trans (hh p (both p hp).2))
    have same (p : G) (t : S) : f (l (point t p)) = k (u p) := by
      rcases sides t with ht|ht
      · exact lk p _ ht
      · exact (rh p _ ht).trans (common p).symm
    exact point_constant hc (fun i => f (l i))
      (fun p i j => (same p i).trans (same p j).symm)
  have valid (p : G) (i : Vertex G S) (t : Touch l r i p) : hit i p := by
    have inc : p ∈ points_of M i := by
      rw [(ep i).2,mem_insert,mem_singleton]
      exact t.imp Eq.symm Eq.symm
    exact (mem_points.mp inc).1
  obtain ⟨e⟩ := hc.nonempty
  obtain ⟨xs,nd,ch,_,all⟩ := pinned_order even sup
    (fun p i j h g => hit_adj p i j (valid p i h) (valid p j g)) e
  exact path_of_order xs (List.ne_nil_of_mem (all e)) ch nd all

end
end Gillibert.Mosaic
end

section
/-! Local two-factor choices induce global tracks. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {I J : Type} {a b c d : S} {w : ℕ}

structure Subtour (a b : S) (I : Type) (w : ℕ) extends Slices G I w where
  held : ∀ t, t = a ∨ t = b → ∀ p q, point t p = point t q → addr p = addr q
  circuit : ∀ i T, (rings i).rounds T →
    T ⊆ (rings i).pts ∧ Circuit (rings i).pts (point a) (point b) T

variable [Fintype G]

theorem Subtour.link (L : Subtour a b I w) (T : I → Finset G)
    (ok : ∀ i, (L.rings i).rounds (T i)) :
    Track a b L.addr (fun p => p ∈ T (L.addr p)) where
  owns := L.held
  two := by
    intro t ht p
    have eq : univ.filter (fun q => point t q = point t p ∧ q ∈ T (L.addr q)) =
        (T (L.addr p)).filter (fun q => point t q = point t p) := by
      ext q
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨e,h⟩
        rw [L.held _ ht _ _ e] at h
        exact ⟨h,e⟩
      rintro ⟨h,e⟩
      exact ⟨e,(L.held _ ht _ _ e).symm ▸ h⟩
    refine Eq.trans (congrArg card (Eq.trans ?_ eq)) ?_
    · congr 1
    have c := (L.circuit _ _ (ok (L.addr p))).2
    rcases ht with rfl|rfl
    · convert c.left _ ((L.own _ _).mpr rfl) using 3
    · convert c.right _ ((L.own _ _).mpr rfl) using 3
  firm := by
    intro f same
    have at_i (i : I) (p : G) (hp : p ∈ T i) : p ∈ T (L.addr p) := by
      rw [(L.own _ _).mp ((L.circuit _ _ (ok i)).1 hp)]
      exact hp
    have key (i : I) : ∃ k : Bit, ∀ p ∈ T i, f p = k := by
      by_cases ne : (T i).Nonempty
      · obtain ⟨p,hp⟩ := ne
        refine ⟨f p,fun q hq => (L.circuit _ _ (ok i)).2.conn f ?_ _ hq _ hp⟩
        intro u hu v hv e
        rcases e with eq|eq
        · exact same a (.inl rfl) _ _ (at_i _ _ hu) (at_i _ _ hv) eq
        · exact same b (.inr rfl) _ _ (at_i _ _ hu) (at_i _ _ hv) eq
      exact ⟨0,fun p hp => (ne ⟨p,hp⟩).elim⟩
    choose k hk using key
    exact ⟨k,fun p hp => hk _ _ hp⟩

theorem path_of_subtours [Fintype I] [Fintype J] (hc : (gGraph G S).Connected)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (four : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (L : Subtour a b I w) (R : Subtour c d J w) (big : 12 ≤ w) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  obtain ⟨s,X,Y,test,hx,hy,key⟩ := L.pick R.toSlices big
  exact path_of_tracks hc ab ac ad bc bd cd four (L.link X hx) (R.link Y hy) test key

end
end Gillibert.Mosaic
end

section
/-! A flexible two-factor template on one subgroup gives all subtours. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c d : S} {w : ℕ}

def HasBlocks (a b : S) (w : ℕ) :=
  ∃ K : Subgroup G, Nonempty (Subtour a b (Patch K) w)

theorem blocks_of_template {P A B : Type} [Fintype P]
    {f : P → A} {g : P → B}
    (h : Flexible f g) (size : Fintype.card P = w)
    (K : Subgroup G) (la : Zs a ≤ K) (lb : Zs b ≤ K) (u : P ≃ K)
    (row : ∀ p q, point a (u p : G) = point a (u q : G) ↔ f p = f q)
    (col : ∀ p q, point b (u p : G) = point b (u q : G) ↔ g p = g q) :
    HasBlocks a b w := by
  subst w
  let e (i : Patch K) : P ↪ G :=
    ⟨fun p => (u p : G) * i.out,fun _ _ eq => u.injective (Subtype.ext (mul_right_cancel eq))⟩
  have move (t : S) (i : Patch K) (p q : P) :
      point t (e i p) = point t (e i q) ↔ point t (u p : G) = point t (u q : G) := by
    change point t ((u p : G)*i.out) = point t ((u q : G)*i.out) ↔ _
    rw [pt_eq,pt_eq,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
  have left (i p q) := (move a i p q).trans (row p q)
  have right (i p q) := (move b i p q).trans (col p q)
  let R := cycles f g
  refine ⟨K,⟨⟨⟨tile K,tile_move K,fun i => R.image (e i),?_,?_,?_⟩,?_,?_⟩⟩⟩
  · intro i p
    constructor
    · intro hp
      obtain ⟨q,_,rfl⟩ := mem_map.mp hp
      exact tile_shift i (u q).property
    intro eq
    have mem : p*i.out⁻¹ ∈ K := (tile_eq _ _ _).mp ((tile_base i).trans eq.symm)
    obtain ⟨q,hq⟩ := u.surjective ⟨_,mem⟩
    refine mem_map.mpr ⟨q,mem_univ _,?_⟩
    change (u q : G)*i.out = p
    rw [hq]
    exact inv_mul_cancel_right _ _
  · intro i
    rw [R.image_card]
    exact card_univ
  · intro i
    exact (R.image_valid (e i) h (left i) (right i)).frame
  · intro t ht p q eq
    rcases ht with rfl|rfl
    · exact tile_point la eq
    · exact tile_point lb eq
  · rintro i _ ⟨T,⟨c,_⟩,rfl⟩
    exact ⟨map_subset_map.mpr (subset_univ _),c.copy _ (left i) (right i)⟩

theorem path_of_blocks [Finite G] (hc : (gGraph G S).Connected)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (four : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (L : HasBlocks a b w) (R : HasBlocks c d w) (big : 12 ≤ w) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian := by
  obtain ⟨K,⟨L⟩⟩ := L
  obtain ⟨H,⟨R⟩⟩ := R
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Patch K)
  let _ := Fintype.ofFinite (Patch H)
  exact path_of_subtours hc ab ac ad bc bd cd four L R big

theorem blocks_of_flexible (K : Subgroup G) [Fintype K]
    (la : Zs a ≤ K) (lb : Zs b ≤ K) (size : Fintype.card K = w)
    (h : Flexible (fun p : K => point a (p : G)) (fun p : K => point b (p : G))) :
    HasBlocks a b w :=
  blocks_of_template h size K la lb (Equiv.refl _) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)



end
end Gillibert.Mosaic
end

section
/-! Label coordinates for a pair of order-three directions. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

variable {P A : Type} [Fintype P]

theorem number_labels [DecidableEq A] {n : ℕ} (size : Fintype.card P = 3*n)
    (f : P → A) (degree : ∀ p : P, (univ.filter (fun q => f q = f p)).card = 3) :
    ∃ r : P → Fin n, (∀ p q, f p = f q ↔ r p = r q) ∧
      ∀ i, (univ.filter (fun q => r q = i)).card = 3 := by
  let T := Set.range f
  let g : P → T := Set.rangeFactorization f
  have eq (p q) : g p = g q ↔ f p = f q := Subtype.ext_iff
  have deg (i) : (univ.filter (fun q => g q = i)).card = 3 := by
    obtain ⟨p,rfl⟩ := Set.rangeFactorization_surjective i
    convert degree p using 2
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact eq x p
  let _ := Fintype.ofFinite T
  have card : Fintype.card T = n := by
    have h := sum_card_fiberwise_eq_card_filter univ univ g
    simp only [deg,mem_univ,filter_true,sum_const,card_univ,smul_eq_mul] at h
    omega
  let u := Fintype.equivFinOfCardEq card
  refine ⟨fun p => u (g p),fun p q => (eq p q).symm.trans u.injective.eq_iff.symm,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := u.surjective i
  convert deg j using 2
  ext x
  simp

variable {G : Type} [Group G] [Finite G] {S : Set G} {a b : S} {K : Subgroup G}

def onPatch (K : Subgroup G) (a : S) (x : K) := point a (x : G)

theorem patch_degree [Fintype K] (ord : orderOf (a : G) = 3)
    (la : Zs a ≤ K) (p : K) :
    (univ.filter (fun q => onPatch K a q = onPatch K a p)).card = 3 := by
  let e : Zs a ↪ K := ⟨fun x => ⟨(x:G)*p,K.mul_mem (la x.property) p.property⟩,
    fun x y h => Subtype.ext (mul_right_cancel (congrArg Subtype.val h))⟩
  let _ := Fintype.ofFinite (Zs a)
  have eq : univ.filter (fun q => onPatch K a q = onPatch K a p) = univ.map e := by
    ext q
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro h
      have hh := (pt_eq _ _ _).mp (Eq.symm h)
      exact ⟨⟨_,hh⟩,Subtype.ext (inv_mul_cancel_right _ _)⟩
    rintro ⟨x,rfl⟩
    apply Eq.symm
    rw [onPatch,onPatch,pt_eq]
    change (x : G) * p * (p : G)⁻¹ ∈ Zs a
    rw [mul_inv_cancel_right]
    exact x.property
  rw [eq,card_map,card_univ,← Nat.card_eq_fintype_card,Nat.card_zpowers,ord]

theorem patch_line (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    (p q : K) (e : onPatch K a p = onPatch K a q) (h : onPatch K b p = onPatch K b q) :
    p = q := by
  have one := Relief.three_disjoint ord inj a b ab
    ((pt_eq _ _ _).mp e) ((pt_eq _ _ _).mp h)
  exact Subtype.ext (mul_inv_eq_one.mp one).symm

end
end Gillibert.Mosaic
end

section
/-! Pair components with twelve points are always flexible. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

namespace Cube

variable {X : Type} [Fintype X]

theorem omitted (f g : X → A) (d : ∀ i, (univ.filter (fun q => f q = i)).card = 3)
    (line : ∀ p q, f p = f q → g p = g q → p = q) (i : A) :
    ∃! j, ∀ p, f p = i → g p ≠ j := by
  let s := univ.filter (fun p => f p = i)
  have inj : Set.InjOn g s := by
    intro x hx y hy
    exact line x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have size : (univ \ s.image g).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injOn inj,card_univ]
    change Fintype.card A - (univ.filter _).card = 1
    rw [d]
    decide
  obtain ⟨j,hj⟩ := card_eq_one.mp size
  refine ⟨j,?_,?_⟩
  · intro p hp eq
    have mem : j ∈ univ \ s.image g := by simp [hj]
    exact (mem_sdiff.mp mem).2 (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,eq⟩)
  intro k hk
  suffices k ∈ univ \ s.image g by simpa [hj] using this
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro mem
  obtain ⟨p,hp,eq⟩ := mem_image.mp mem
  exact hk _ (mem_filter.mp hp).2 eq

theorem select (f g : X → A) (d : ∀ i, (univ.filter (fun q => f q = i)).card = 3)
    (e : ∀ i, (univ.filter (fun q => g q = i)).card = 3)
    (line : ∀ p q, f p = f q → g p = g q → p = q) (size : Fintype.card X = 12) :
    ∃ u : P ≃ X, (∀ p q, f (u p) = f (u q) ↔ row p = row q) ∧
        ∀ p q, g (u p) = g (u q) ↔ col p = col q := by
  choose h good using fun i => (omitted g f e (fun x y b a => line x y a b) i).exists
  have inj : Function.Injective h := by
    intro i j eq
    apply (omitted f g d line (h i)).unique
    · intro p hp he
      exact good i p he hp
    · intro p hp he
      exact good j p he (hp.trans eq)
  have realize : ∀ i j : A, i ≠ j → ∃ p : P, row p = i ∧ col p = j := by decide +kernel
  choose v rv cv using fun x => realize (f x) (h (g x)) (good _ _ rfl)
  have bij : Function.Bijective v := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,size.trans (by decide)⟩
    intro x y he
    apply line x y
    · rw [← rv x,← rv y,he]
    · apply inj
      rw [← cv x,← cv y,he]
  let u := Equiv.ofBijective v bij
  have eu (p : P) : v (u.symm p) = p := u.apply_symm_apply _
  refine ⟨u.symm,fun p q => ?_,fun p q => ?_⟩
  · rw [← rv,← rv,eu,eu]
  rw [← inj.eq_iff,← cv,← cv,eu,eu]

end Cube

variable {G : Type} [Group G] [Finite G] {S : Set G} {a b c d : S}

theorem blocks_twelve (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    {K : Subgroup G} (la : Zs a ≤ K) (lb : Zs b ≤ K) (size : Nat.card K = 12) :
    HasBlocks a b 12 := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨f,fe,df⟩ := number_labels (n := 4) size (onPatch K a) (patch_degree (ord a) la)
  obtain ⟨g,ge,dg⟩ := number_labels (n := 4) size (onPatch K b) (patch_degree (ord b) lb)
  obtain ⟨u,row,col⟩ := Cube.select f g df dg (fun p q x y =>
    patch_line ord inj ab _ _ ((fe _ _).mpr x) ((ge _ _).mpr y)) size
  exact blocks_of_template Cube.flexible (by decide) K la lb u
    (fun p q => (fe _ _).trans (row p q)) (fun p q => (ge _ _).trans (col p q))

theorem twelve_pairs (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (four : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (L : Nat.card (Zs a ⊔ Zs b : Subgroup G) = 12)
    (R : Nat.card (Zs c ⊔ Zs d : Subgroup G) = 12) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian :=
  path_of_blocks hc ab ac ad bc bd cd four
    (blocks_twelve ord inj ab le_sup_left le_sup_right L)
    (blocks_twelve ord inj cd le_sup_left le_sup_right R) le_rfl


end
end Gillibert.Mosaic
end

section
/-! An element of order seven indexes both label classes of a component
of order 21. There are exactly three possible cyclic shifts. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical
noncomputable section

namespace Seven
abbrev A := Fin 7
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G} {a b : S}

def number (a : S) (x : G) (i : A) := point a (x^i.val)

theorem number_inj (ord : orderOf (a : G) = 3) {x : G} (sev : orderOf x = 7) :
    Function.Injective (number a x) := by
  intro i j eq
  have ha := orderOf_dvd_of_mem_zpowers ((pt_eq _ _ _).mp eq)
  have mem : x^j.val * (x^i.val)⁻¹ ∈ Subgroup.zpowers x :=
    (Subgroup.zpowers x).mul_mem
      (Subgroup.npow_mem_zpowers _ _) ((Subgroup.zpowers x).inv_mem (Subgroup.npow_mem_zpowers _ _))
  have hb := orderOf_dvd_of_mem_zpowers mem
  rw [ord] at ha
  rw [sev] at hb
  have dvd := Nat.dvd_gcd ha hb
  have one := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one dvd)
  have pow := mul_inv_eq_one.mp one
  exact Fin.ext ((pow_injOn_Iio_orderOf (x := x)) (by simp [sev])
    (by simp [sev]) pow.symm)

theorem number_add {x : G} (sev : orderOf x = 7) (i j : A) :
    x^(i+j).val = x^i.val * x^j.val := by
  rw [Fin.val_add,← pow_add]
  simpa only [sev] using pow_mod_orderOf x (i.val+j.val)

variable [Finite G]

theorem number_cover (ord : orderOf (a : G) = 3) (le : Zs a ≤ K)
    (size : Nat.card K = 21) {x : G} (mem : x ∈ K) (sev : orderOf x = 7)
    (p : G) (hp : p ∈ K) : ∃ i, point a p = number a x i := by
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨f,eq,_⟩ := number_labels (n := 7) size (onPatch K a) (patch_degree ord le)
  let y (i : A) : K := ⟨x^i.val,K.pow_mem mem _⟩
  let h (i : A) : A := f (y i)
  have inj : Function.Injective h := fun _ _ e =>
    number_inj ord sev ((eq _ _).mpr e)
  obtain ⟨i,hi⟩ := (Finite.surjective_of_injective inj) (f ⟨p,hp⟩)
  exact ⟨i,(eq _ _).mpr hi.symm⟩

theorem shifts (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    (la : Zs a ≤ K) (lb : Zs b ≤ K) (size : Nat.card K = 21)
    {x : G} (mem : x ∈ K) (sev : orderOf x = 7) :
    ∃ v : Fin 3 → A, Function.Injective v ∧
      ∀ t i, ∃ p : K, point a (p:G) = number a x i ∧ point b (p:G) = number b x (v t + i) := by
  let u : Fin 3 ≃ Zs a :=
    (Finite.equivFinOfCardEq (by rw [Nat.card_zpowers,ord])).symm
  choose v hv using fun t => number_cover (ord b) lb size mem sev (u t : G) (la (u t).property)
  refine ⟨v,?_,?_⟩
  · intro i j e
    have eq : point b (u i : G) = point b (u j : G) := by rw [hv,hv,e]
    have one := Relief.three_disjoint ord inj a b ab
      ((Zs a).mul_mem (u j).property ((Zs a).inv_mem (u i).property)) ((pt_eq _ _ _).mp eq)
    exact u.injective (Subtype.ext (mul_inv_eq_one.mp one).symm)
  intro t i
  refine ⟨⟨(u t : G) * x^i.val,K.mul_mem (la (u t).property) (K.pow_mem mem _)⟩,?_,?_⟩
  · change point a ((u t : G)*x^i.val) = point a (x^i.val)
    symm
    rw [pt_eq,mul_inv_cancel_right]
    exact (u t).property
  · change point b ((u t : G)*x^i.val) = point b (x^(v t + i).val)
    rw [number_add sev]
    exact point_translate _ (hv t)

theorem of_order (size : Nat.card K = 21) : ∃ x ∈ K, orderOf x = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 7 (by rw [size]; decide)
  refine ⟨(x:G),x.property,?_⟩
  rw [← hx]
  exact orderOf_injective K.subtype Subtype.val_injective x

end Seven
end
end Gillibert.Mosaic
end

section
/-! Classify the cyclic three-shift designs on seven rows by affine
relabeling. The two forms are shifts 0,1,2 and shifts 0,1,3. -/
namespace Gillibert.Mosaic.Seven
open OMA.S_gillibert_ggraph_lovasz Clique Finset

def Pattern (x y z : A) :=
  x ≠ y ∧ (z = x+(y-x)*2 ∨ z = x+(y-x)*3)

instance (x y z : A) : Decidable (Pattern x y z) := by
  unfold Pattern
  infer_instance

theorem patterns : ∀ x y z : A, x ≠ y → x ≠ z → y ≠ z →
    Pattern x y z ∨ Pattern x z y ∨ Pattern y x z ∨ Pattern y z x ∨
    Pattern z x y ∨ Pattern z y x := by decide +kernel

theorem arrange (v : Fin 3 → A) (inj : Function.Injective v) :
    ∃ b m d : A, m ≠ 0 ∧ (d = 2 ∨ d = 3) ∧
      (∃ i, v i = b) ∧ (∃ i, v i = b + m) ∧ ∃ i, v i = b + m*d := by
  obtain ⟨i,j,k,h⟩ : ∃ i j k, Pattern (v i) (v j) (v k) := by
    rcases patterns (v 0) (v 1) (v 2) (inj.ne (by decide)) (inj.ne (by decide))
      (inj.ne (by decide)) with h|h|h|h|h|h
    · exact ⟨0,1,2,h⟩
    · exact ⟨0,2,1,h⟩
    · exact ⟨1,0,2,h⟩
    · exact ⟨1,2,0,h⟩
    · exact ⟨2,0,1,h⟩
    · exact ⟨2,1,0,h⟩
  have sub : ∀ x y : A, x ≠ y → y-x ≠ 0 ∧ y = x+(y-x) := by decide +kernel
  obtain ⟨n,e⟩ := sub _ _ h.1
  rcases h.2 with z|z
  · exact ⟨v i,v j - v i,2,n,.inl rfl,⟨i,rfl⟩,⟨j,e⟩,⟨k,z⟩⟩
  exact ⟨v i,v j - v i,3,n,.inr rfl,⟨i,rfl⟩,⟨j,e⟩,⟨k,z⟩⟩

theorem affine (v : Fin 3 → A) (inj : Function.Injective v) :
    ∃ (d : A) (r s : A → A), (d = 2 ∨ d = 3) ∧ Function.Injective r ∧ Function.Injective s ∧
      ∀ i j : A, j = i ∨ j = i+1 ∨ j = i+d → ∃ t, s j = v t + r i := by
  obtain ⟨b,m,d,n,h,⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := arrange v inj
  have cancel : ∀ k : A, k ≠ 0 → ∀ i j : A, k*i = k*j → i = j := by decide +kernel
  have shift : ∀ x i j : A, x+i = x+j → i = j := by decide +kernel
  have dist : ∀ x i j : A, x*(i+j) = x*j + x*i := by decide +kernel
  have assoc : ∀ x i j : A, x+(i+j) = x+i+j := by decide +kernel
  have one : ∀ x : A, x*1 = x := by decide +kernel
  refine ⟨d,fun i => m*i,fun j => b+(m*j),h,cancel _ n,fun _ _ e =>
    cancel _ n _ _ (shift _ _ _ e),?_⟩
  rintro i _ (rfl|rfl|rfl)
  · exact ⟨x,by rw [hx]⟩
  · exact ⟨y,by dsimp only; rw [dist,one,assoc,hy]⟩
  exact ⟨z,by dsimp only; rw [dist,assoc,hz]⟩

variable {G : Type} [Group G] [Finite G] {S : Set G} {K : Subgroup G} {a b : S}

theorem chart (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    (la : Zs a ≤ K) (lb : Zs b ≤ K) (size : Nat.card K = 21) :
    ∃ (d : A) (r s : A → Vertex G S),
      (d = 2 ∨ d = 3) ∧ Function.Injective r ∧ Function.Injective s ∧
      ∀ i j : A, j = i ∨ j = i+1 ∨ j = i+d →
        ∃ p : K, point a (p:G) = r i ∧ point b (p:G) = s j := by
  obtain ⟨x,mem,sev⟩ := of_order size
  obtain ⟨v,vi,reach⟩ := shifts ord inj ab la lb size mem sev
  obtain ⟨d,r,s,hd,ri,si,all⟩ := affine v vi
  refine ⟨d,number a x ∘ r,number b x ∘ s,hd,(number_inj (ord a) sev).comp ri,
    (number_inj (ord b) sev).comp si,?_⟩
  intro i j h
  obtain ⟨t,ht⟩ := all i j h
  simp only [Function.comp_apply,ht]
  exact reach t (r i)

theorem blocks_of_chart (la : Zs a ≤ K) (lb : Zs b ≤ K) (size : Nat.card K = 21)
    {r s : A → Vertex G S} (ri : Function.Injective r) (si : Function.Injective s)
    {f g : Fin 21 → A} (h : Flexible f g) {d : A}
    (real : ∀ i j : A, j = i ∨ j = i+1 ∨ j = i+d →
        ∃ p : K, point a (p:G) = r i ∧ point b (p:G) = s j)
    (fit : ∀ p : Fin 21, g p = f p ∨ g p = f p+1 ∨ g p = f p+d) :
    HasBlocks a b 21 := by
  let _ := Fintype.ofFinite K
  choose v hv kv using fun p => real _ _ (fit p)
  have left (i j) : point a (v i : G) = point a (v j : G) ↔ f i = f j := by
    rw [hv,hv,ri.eq_iff]
  have right (i j) : point b (v i : G) = point b (v j : G) ↔ g i = g j := by
    rw [kv,kv,si.eq_iff]
  have bij : Function.Bijective v := by
    rw [Nat.card_eq_fintype_card] at size
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by rw [size,Fintype.card_fin]⟩
    intro i j e
    have line := Rings.Valid.linear h
    exact line i (mem_univ _) j (mem_univ _) ((left _ _).mp (by rw [e]))
      ((right _ _).mp (by rw [e]))
  exact blocks_of_template h (by decide) K la lb (Equiv.ofBijective v bij) left right

end Gillibert.Mosaic.Seven
end

section
namespace Gillibert.Mosaic
open Finset
variable {P A B : Type} [DecidableEq P]
theorem mask_test {d n : ℕ} (walk : Fin d → Fin (n+1) → P) (bits : P → ℕ)
    (bound : ∀ p, bits p < 2^d)
    (ok : ∀ i p, (bits p).testBit i.val = true ↔ p ∈ edgesOf (walk i))
    {f : P → A} {g : P → B}
    (pass : ∀ x y z, Flare f g x y z ∨ (bits x &&& bits y &&& bits z) ≠ 0) :
    ∀ x y z, Flare f g x y z ∨
      ∃ i, x ∈ edgesOf (walk i) ∧ y ∈ edgesOf (walk i) ∧ z ∈ edgesOf (walk i) := by
  intro x y z
  rcases pass x y z with h|h
  · exact .inl h
  right
  by_contra nf
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land,Nat.zero_testBit]
  by_cases lt : i < d
  · by_contra! diff
    have e : (bits x).testBit i = true ∧ (bits y).testBit i = true ∧
        (bits z).testBit i = true := by
      simpa [and_assoc] using Bool.eq_true_of_not_eq_false diff
    exact nf ⟨⟨i,lt⟩,(ok _ _).mp e.1,(ok _ _).mp e.2.1,(ok _ _).mp e.2.2⟩
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt lt)
  rw [Nat.testBit_lt_two_pow ((bound x).trans_le large)]
  simp
end Gillibert.Mosaic
end

section
/-! Explicit Hamiltonian witnesses in a seven-row cyclic incidence design. -/
namespace Gillibert.Mosaic.Fano
open Finset

abbrev P := Fin 21
abbrev A := Fin 7
abbrev D := Fin 24

def row : P → A := ![0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6]
def col : P → A := ![0,1,3,1,2,4,2,3,5,3,4,6,4,5,0,5,6,1,6,0,2]

def walk : D → Fin 14 → P := ![
  ![1,17,16,11,10,5,4,20,19,14,13,8,7,2],
  ![1,17,15,8,6,4,5,12,14,19,18,11,9,2],
  ![1,17,16,18,19,14,13,8,6,4,5,10,9,2],
  ![1,17,15,13,14,19,18,11,10,5,4,6,7,2],
  ![1,3,5,12,14,19,20,6,8,15,16,11,9,2],
  ![1,3,5,10,11,16,15,13,14,19,20,6,7,2],
  ![1,3,4,20,19,14,12,10,11,16,15,8,7,2],
  ![1,3,4,6,8,15,16,18,19,14,12,10,9,2],
  ![0,14,12,5,3,17,15,8,6,20,18,11,9,2],
  ![0,19,20,6,8,13,12,5,3,17,16,11,9,2],
  ![0,14,13,8,6,20,18,16,17,3,5,10,9,2],
  ![0,14,13,15,17,3,5,10,11,18,20,6,7,2],
  ![0,14,12,10,11,18,20,4,3,17,15,8,7,2],
  ![0,19,20,4,3,17,16,11,10,12,13,8,7,2],
  ![0,19,18,16,17,3,4,6,8,13,12,10,9,2],
  ![0,19,18,11,10,12,13,15,17,3,4,6,7,2],
  ![0,14,12,5,4,20,18,11,9,7,8,15,17,1],
  ![0,19,20,4,5,12,13,8,7,9,11,16,17,1],
  ![0,14,13,8,7,9,10,5,4,20,18,16,17,1],
  ![0,19,18,11,9,7,6,4,5,12,13,15,17,1],
  ![0,19,20,6,7,9,11,16,15,13,12,5,3,1],
  ![0,14,13,15,16,18,20,6,7,9,10,5,3,1],
  ![0,14,12,10,9,7,8,15,16,18,20,4,3,1],
  ![0,19,18,16,15,13,12,10,9,7,6,4,3,1]]

def bits : P → ℕ := ![16776960,16711935,65535,15794160,13627599,4132671,12111806,16758889,4683735,16730006,15006957,1817467,14414802,12512813,6626815,16357882,16148213,1048335,15588750,10150655,7815025]

def BitRow (i : D) : Prop := ∀ p, (bits p).testBit i.val = true ↔ p ∈ edgesOf (walk i)
instance  (i : D) : Decidable (BitRow i) := by unfold BitRow; infer_instance
theorem BitRow0 : BitRow 0 := by decide +kernel
theorem BitRow1 : BitRow 1 := by decide +kernel
theorem BitRow2 : BitRow 2 := by decide +kernel
theorem BitRow3 : BitRow 3 := by decide +kernel
theorem BitRow4 : BitRow 4 := by decide +kernel
theorem BitRow5 : BitRow 5 := by decide +kernel
theorem BitRow6 : BitRow 6 := by decide +kernel
theorem BitRow7 : BitRow 7 := by decide +kernel
theorem BitRow8 : BitRow 8 := by decide +kernel
theorem BitRow9 : BitRow 9 := by decide +kernel
theorem BitRow10 : BitRow 10 := by decide +kernel
theorem BitRow11 : BitRow 11 := by decide +kernel
theorem BitRow12 : BitRow 12 := by decide +kernel
theorem BitRow13 : BitRow 13 := by decide +kernel
theorem BitRow14 : BitRow 14 := by decide +kernel
theorem BitRow15 : BitRow 15 := by decide +kernel
theorem BitRow16 : BitRow 16 := by decide +kernel
theorem BitRow17 : BitRow 17 := by decide +kernel
theorem BitRow18 : BitRow 18 := by decide +kernel
theorem BitRow19 : BitRow 19 := by decide +kernel
theorem BitRow20 : BitRow 20 := by decide +kernel
theorem BitRow21 : BitRow 21 := by decide +kernel
theorem BitRow22 : BitRow 22 := by decide +kernel
theorem BitRow23 : BitRow 23 := by decide +kernel
theorem BitRow_all : ∀ i, BitRow i := by
  intro i
  fin_cases i
  · exact BitRow0
  · exact BitRow1
  · exact BitRow2
  · exact BitRow3
  · exact BitRow4
  · exact BitRow5
  · exact BitRow6
  · exact BitRow7
  · exact BitRow8
  · exact BitRow9
  · exact BitRow10
  · exact BitRow11
  · exact BitRow12
  · exact BitRow13
  · exact BitRow14
  · exact BitRow15
  · exact BitRow16
  · exact BitRow17
  · exact BitRow18
  · exact BitRow19
  · exact BitRow20
  · exact BitRow21
  · exact BitRow22
  · exact BitRow23

def BitPass (i : P) : Prop := ∀ y z, Flare row col i y z ∨ (bits i &&& bits y &&& bits z) ≠ 0
instance  (i : P) : Decidable (BitPass i) := by unfold BitPass; infer_instance
theorem BitPass0 : BitPass 0 := by decide +kernel
theorem BitPass1 : BitPass 1 := by decide +kernel
theorem BitPass2 : BitPass 2 := by decide +kernel
theorem BitPass3 : BitPass 3 := by decide +kernel
theorem BitPass4 : BitPass 4 := by decide +kernel
theorem BitPass5 : BitPass 5 := by decide +kernel
theorem BitPass6 : BitPass 6 := by decide +kernel
theorem BitPass7 : BitPass 7 := by decide +kernel
theorem BitPass8 : BitPass 8 := by decide +kernel
theorem BitPass9 : BitPass 9 := by decide +kernel
theorem BitPass10 : BitPass 10 := by decide +kernel
theorem BitPass11 : BitPass 11 := by decide +kernel
theorem BitPass12 : BitPass 12 := by decide +kernel
theorem BitPass13 : BitPass 13 := by decide +kernel
theorem BitPass14 : BitPass 14 := by decide +kernel
theorem BitPass15 : BitPass 15 := by decide +kernel
theorem BitPass16 : BitPass 16 := by decide +kernel
theorem BitPass17 : BitPass 17 := by decide +kernel
theorem BitPass18 : BitPass 18 := by decide +kernel
theorem BitPass19 : BitPass 19 := by decide +kernel
theorem BitPass20 : BitPass 20 := by decide +kernel
theorem BitPass_all : ∀ i, BitPass i := by
  intro i
  fin_cases i
  · exact BitPass0
  · exact BitPass1
  · exact BitPass2
  · exact BitPass3
  · exact BitPass4
  · exact BitPass5
  · exact BitPass6
  · exact BitPass7
  · exact BitPass8
  · exact BitPass9
  · exact BitPass10
  · exact BitPass11
  · exact BitPass12
  · exact BitPass13
  · exact BitPass14
  · exact BitPass15
  · exact BitPass16
  · exact BitPass17
  · exact BitPass18
  · exact BitPass19
  · exact BitPass20


theorem cover : ∀ i j : A, j=i ∨ j=i+1 ∨ j=i+3 → ∃ p, row p = i ∧ col p = j := by
  decide +kernel

theorem eq (i : D) : edgesOf (walk i) = univ.filter (fun p => (bits p).testBit i.val) := by
  ext p
  simp [(BitRow_all i p).symm]

theorem left : ∀ (i : D) j, (univ.filter (fun p => (bits p).testBit i.val ∧ row p = j)).card = 2 := by
  decide +kernel

theorem right : ∀ (i : D) j, (univ.filter (fun p => (bits p).testBit i.val ∧ col p = j)).card = 2 := by
  decide +kernel

theorem flexible : Flexible row col := by
  apply flexible_of_walks (n := 13) walk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i p
    rw [eq,filter_filter]
    exact left _ _
  · intro i p
    rw [eq,filter_filter]
    exact right _ _
  · decide +kernel
  · simp_rw [eq]
    decide +kernel
  · exact mask_test walk bits (by decide +kernel) BitRow_all BitPass_all


end Gillibert.Mosaic.Fano
end

section
/-! Explicit Hamiltonian witnesses in a seven-row cyclic incidence design. -/
namespace Gillibert.Mosaic.Strip
open Finset

abbrev P := Fin 21
abbrev A := Fin 7
abbrev D := Fin 10

def row : P → A := ![0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,5,6,6,6]
def col : P → A := ![0,1,2,1,2,3,2,3,4,3,4,5,4,5,6,5,6,0,6,0,1]

def walk : D → Fin 14 → P := ![
  ![1,20,19,17,16,14,13,11,10,8,7,5,4,2],
  ![1,3,5,9,11,15,17,19,18,14,12,8,6,2],
  ![0,17,15,11,9,5,3,20,18,14,12,8,6,2],
  ![0,19,20,3,5,9,11,15,16,14,12,8,6,2],
  ![0,17,16,18,20,3,5,9,11,13,12,8,6,2],
  ![0,17,15,13,14,18,20,3,5,9,10,8,6,2],
  ![0,17,15,11,10,12,14,18,20,3,5,7,6,2],
  ![0,17,15,11,9,7,8,12,14,18,20,3,4,2],
  ![0,17,15,11,9,5,4,6,8,12,14,18,20,1],
  ![0,19,18,16,15,13,12,10,9,7,6,4,3,1]]

def bits : P → ℕ := ![1020,771,255,766,897,383,894,705,447,958,609,479,990,561,495,1006,537,503,1014,523,509]

def BitRow (i : D) : Prop := ∀ p, (bits p).testBit i.val = true ↔ p ∈ edgesOf (walk i)
instance  (i : D) : Decidable (BitRow i) := by unfold BitRow; infer_instance
theorem BitRow0 : BitRow 0 := by decide +kernel
theorem BitRow1 : BitRow 1 := by decide +kernel
theorem BitRow2 : BitRow 2 := by decide +kernel
theorem BitRow3 : BitRow 3 := by decide +kernel
theorem BitRow4 : BitRow 4 := by decide +kernel
theorem BitRow5 : BitRow 5 := by decide +kernel
theorem BitRow6 : BitRow 6 := by decide +kernel
theorem BitRow7 : BitRow 7 := by decide +kernel
theorem BitRow8 : BitRow 8 := by decide +kernel
theorem BitRow9 : BitRow 9 := by decide +kernel
theorem BitRow_all : ∀ i, BitRow i := by
  intro i
  fin_cases i
  · exact BitRow0
  · exact BitRow1
  · exact BitRow2
  · exact BitRow3
  · exact BitRow4
  · exact BitRow5
  · exact BitRow6
  · exact BitRow7
  · exact BitRow8
  · exact BitRow9

def BitPass (i : P) : Prop := ∀ y z, Flare row col i y z ∨ (bits i &&& bits y &&& bits z) ≠ 0
instance  (i : P) : Decidable (BitPass i) := by unfold BitPass; infer_instance
theorem BitPass0 : BitPass 0 := by decide +kernel
theorem BitPass1 : BitPass 1 := by decide +kernel
theorem BitPass2 : BitPass 2 := by decide +kernel
theorem BitPass3 : BitPass 3 := by decide +kernel
theorem BitPass4 : BitPass 4 := by decide +kernel
theorem BitPass5 : BitPass 5 := by decide +kernel
theorem BitPass6 : BitPass 6 := by decide +kernel
theorem BitPass7 : BitPass 7 := by decide +kernel
theorem BitPass8 : BitPass 8 := by decide +kernel
theorem BitPass9 : BitPass 9 := by decide +kernel
theorem BitPass10 : BitPass 10 := by decide +kernel
theorem BitPass11 : BitPass 11 := by decide +kernel
theorem BitPass12 : BitPass 12 := by decide +kernel
theorem BitPass13 : BitPass 13 := by decide +kernel
theorem BitPass14 : BitPass 14 := by decide +kernel
theorem BitPass15 : BitPass 15 := by decide +kernel
theorem BitPass16 : BitPass 16 := by decide +kernel
theorem BitPass17 : BitPass 17 := by decide +kernel
theorem BitPass18 : BitPass 18 := by decide +kernel
theorem BitPass19 : BitPass 19 := by decide +kernel
theorem BitPass20 : BitPass 20 := by decide +kernel
theorem BitPass_all : ∀ i, BitPass i := by
  intro i
  fin_cases i
  · exact BitPass0
  · exact BitPass1
  · exact BitPass2
  · exact BitPass3
  · exact BitPass4
  · exact BitPass5
  · exact BitPass6
  · exact BitPass7
  · exact BitPass8
  · exact BitPass9
  · exact BitPass10
  · exact BitPass11
  · exact BitPass12
  · exact BitPass13
  · exact BitPass14
  · exact BitPass15
  · exact BitPass16
  · exact BitPass17
  · exact BitPass18
  · exact BitPass19
  · exact BitPass20


theorem cover : ∀ i j : A, j=i ∨ j=i+1 ∨ j=i+2 → ∃ p, row p = i ∧ col p = j := by
  decide +kernel

theorem eq (i : D) : edgesOf (walk i) = univ.filter (fun p => (bits p).testBit i.val) := by
  ext p
  simp [(BitRow_all i p).symm]

theorem left : ∀ (i : D) j, (univ.filter (fun p => (bits p).testBit i.val ∧ row p = j)).card = 2 := by
  decide +kernel

theorem right : ∀ (i : D) j, (univ.filter (fun p => (bits p).testBit i.val ∧ col p = j)).card = 2 := by
  decide +kernel

theorem flexible : Flexible row col := by
  apply flexible_of_walks (n := 13) walk
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i p
    rw [eq,filter_filter]
    exact left _ _
  · intro i p
    rw [eq,filter_filter]
    exact right _ _
  · decide +kernel
  · simp_rw [eq]
    decide +kernel
  · exact mask_test walk bits (by decide +kernel) BitRow_all BitPass_all


end Gillibert.Mosaic.Strip
end

section
/-! Pair components on twenty-one points. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Clique Finset
open scoped Classical

variable {G : Type} [Group G] [Finite G] {S : Set G} {a b c d : S}

theorem blocks_twentyone (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s)) (ab : a ≠ b)
    {K : Subgroup G} (la : Zs a ≤ K) (lb : Zs b ≤ K) (size : Nat.card K = 21) :
    HasBlocks a b 21 := by
  obtain ⟨k,r,s,h,ri,si,real⟩ := Seven.chart ord inj ab la lb size
  rcases h with rfl|rfl
  · exact Seven.blocks_of_chart la lb size ri si Strip.flexible real (by decide +kernel)
  exact Seven.blocks_of_chart la lb size ri si Fano.flexible real (by decide +kernel)

theorem twentyone_pairs (hc : (gGraph G S).Connected)
    (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Zs s))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (four : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (L : Nat.card (Zs a ⊔ Zs b : Subgroup G) = 21)
    (R : Nat.card (Zs c ⊔ Zs d : Subgroup G) = 21) :
    ∃ (x y : Vertex G S) (p : (gGraph G S).Walk x y), p.IsHamiltonian :=
  path_of_blocks hc ab ac ad bc bd cd four
    (blocks_twentyone ord inj ab le_sup_left le_sup_right L)
    (blocks_twentyone ord inj cd le_sup_left le_sup_right R) (by decide)


end Gillibert.Mosaic
end

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

open Gillibert.Mosaic

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro G grp fin S
  dsimp only
  rintro hc ord inj ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd,all⟩,data⟩
  rcases data with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact two_pairs hc ord inj ab ac ad bc bd cd all l r
  · exact twelve_pairs hc ord inj ab ac ad bc bd cd all l r
  exact twentyone_pairs hc ord inj ab ac ad bc bd cd all l r
