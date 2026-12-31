import OMAStatements.S_mo_189196_c2
import Mathlib

/-! Proof of mo-189196-c2. The poset `Pt` has exactly the two Priestley topologies `T u` and
`T v`: in any Priestley topology `L i → l`, `R i → r`, and `X i`, `Y i` tend to one common point
of `{u, v}`, so the topology equals `T w` by compactness of `T w` and Hausdorffness. The swap of
`u` and `v` is an order automorphism carrying `T u` to `T v`. -/

namespace OMA.P_mo_189196_c2
open OMA.S_mo_189196_c2 Filter Topology

inductive Pt : Type
  | L (i : ℕ) | R (i : ℕ) | X (i : ℕ) | Y (i : ℕ) | l | r | u | v | A | B
  deriving DecidableEq

open Pt

/-- The order. Bottom part `L_i, l, A`, middle `u, v, X_i, Y_i`, top `R_i, r, B`. -/
def rel : Pt → Pt → Prop
  | L i, L j => i ≤ j
  | L j, X i => j ≤ i
  | L j, Y i => j ≤ i + 1
  | X i, X j | Y i, Y j => i = j
  | X k, Y i => k = i ∨ k = i + 1
  | X i, R j | Y i, R j | R i, R j => j ≤ i
  | L _, l | L _, u | L _, v | L _, R _ | L _, r | L _, B | l, l | l, u | l, v | l, R _ | l, r | l, B
  | A, A | A, X _ | A, Y _ | A, u | A, v | A, R _ | A, r | A, B | u, u | u, R _ | u, r | u, B
  | v, v | v, R _ | v, r | v, B | X _, B | Y _, B | r, r | r, R _ | B, B => True
  | _, _ => False

instance : PartialOrder Pt where
  le := rel
  le_refl a := by cases a <;> simp [rel]
  le_trans a b c := by
    cases a <;> cases b <;> cases c <;> simp [rel] <;> omega
  le_antisymm a b := by
    cases a <;> cases b <;> simp [rel] <;> omega

lemma le_def {a b : Pt} : a ≤ b ↔ rel a b := Iff.rfl

def idx : Pt → ℕ
  | L i | R i | X i | Y i => i
  | _ => 0

/-- The topology in which `L i → l`, `R i → r`, `X i → w`, `Y i → w`, all else isolated. -/
abbrev T (w : Pt) : TopologicalSpace Pt :=
  nhdsAdjoint l (map L atTop) ⊔ nhdsAdjoint r (map R atTop) ⊔
    nhdsAdjoint w (map X atTop ⊔ map Y atTop)

lemma le_T {w : Pt} {t : TopologicalSpace Pt} : T w ≤ t ↔
    (Tendsto L atTop (@nhds _ t l) ∧ Tendsto R atTop (@nhds _ t r)) ∧
    Tendsto X atTop (@nhds _ t w) ∧ Tendsto Y atTop (@nhds _ t w) := by
  simp only [T, sup_le_iff, (gc_nhds _).le_iff_le, Tendsto]

lemma T_compact (w : Pt) : @CompactSpace Pt (T w) := by
  let _ := T w
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := le_T.1 (le_refl (T w))
  refine ⟨(((h1.isCompact_insert_range.union h2.isCompact_insert_range).union
    (h3.isCompact_insert_range.union h4.isCompact_insert_range)).union
    (Set.toFinite {u, v, A, B}).isCompact).of_isClosed_subset isClosed_univ fun p _ => ?_⟩
  cases p <;> simp

lemma op (w : Pt) (D : Set Pt) (h : ∀ᶠ i in atTop, (L i ∈ D ↔ l ∈ D) ∧ (R i ∈ D ↔ r ∈ D) ∧
    (X i ∈ D ↔ w ∈ D) ∧ (Y i ∈ D ↔ w ∈ D)) : IsOpen[T w] D :=
  ⟨⟨fun a => h.mono fun _ x => x.1.2 a, fun a => h.mono fun _ x => x.2.1.2 a⟩,
    fun a => ⟨h.mono fun _ x => x.2.2.1.2 a, h.mono fun _ x => x.2.2.2.2 a⟩⟩

lemma T_priestley (w : Pt) (hw : w = u ∨ w = v) : IsPriestley (T w) := by
  refine ⟨(T_compact w).1, fun a b hab => ?_⟩
  suffices ∃ D : Set Pt, (∀ᶠ i in atTop, (L i ∈ D ↔ l ∈ D) ∧ (R i ∈ D ↔ r ∈ D) ∧
      (X i ∈ D ↔ w ∈ D) ∧ (Y i ∈ D ↔ w ∈ D)) ∧ IsUpperSet D ∧ a ∈ D ∧ b ∉ D by
    obtain ⟨D, h, hD⟩ := this
    exact ⟨D, op w D h, op w _ (h.mono fun _ x => ⟨x.1.not, x.2.1.not, x.2.2.1.not, x.2.2.2.not⟩), hD⟩
  by_cases h1 : a = l
  · subst h1
    refine ⟨Set.Ici (L (idx b + 2)), (eventually_ge_atTop (idx b + 2)).mono fun i hi => ?_,
      isUpperSet_Ici _, trivial, fun h => ?_⟩
    · rcases hw with rfl | rfl <;> simp [le_def, rel] <;> omega
    · cases b <;> simp [le_def, rel, idx] at hab h
  by_cases h2 : a = w
  · subst h2
    refine ⟨Set.Ici a ∪ ⋃ j ≥ idx b + 2, Set.Ici (X j),
      (eventually_ge_atTop (idx b + 2)).mono fun i hi => ?_,
      (isUpperSet_Ici a).union (isUpperSet_iUnion₂ fun _ _ => isUpperSet_Ici _), .inl (le_refl a), ?_⟩
    · rcases hw with rfl | rfl <;> simp [le_def, rel, and_or_left, exists_or, hi]
    · rintro (h | h)
      · exact hab h
      obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 h
      rcases hw with rfl | rfl <;> cases b <;> simp [le_def, rel, idx] at hab hj h <;> omega
  refine ⟨Set.Ici a, (eventually_gt_atTop (idx a)).mono fun i hi => ?_, isUpperSet_Ici a, le_refl a, hab⟩
  cases a <;> rcases hw with rfl | rfl <;> simp [le_def, rel, idx] at * <;> omega

lemma ev [TopologicalSpace Pt] {s : ℕ → Pt} {F : Filter ℕ} {w : Pt} {U : Set Pt}
    (hs : Tendsto s F (𝓝 w)) (hU : IsOpen U) (hUc : IsOpen Uᶜ) : ∀ᶠ i in F, (s i ∈ U ↔ w ∈ U) :=
  hs.eventually (p := fun x => x ∈ U ↔ w ∈ U) <| by
    by_cases hw : w ∈ U <;> simp [hw]
    exacts [hU.mem_nhds hw, hUc.mem_nhds hw]

section Any

variable [t : TopologicalSpace Pt] (h : IsPriestley t)
include h

lemma ocl : OrderClosedTopology Pt :=
  ⟨isOpen_compl_iff.1 <| isOpen_prod_iff.2 fun a b hab => by
    obtain ⟨U, hU, hUc, hUup, haU, hbU⟩ := h.2 a b hab
    exact ⟨U, Uᶜ, hU, hUc, haU, hbU, fun p hp hle => hp.2 (hUup hle hp.1)⟩⟩

lemma exLim (s : ℕ → Pt) (F : Ultrafilter ℕ) : ∃ z, Tendsto s F (𝓝 z) :=
  (h.1.ultrafilter_le_nhds (F.map s) (by simp)).imp fun _ => And.right

lemma tendsto_L : Tendsto L atTop (𝓝 l) := (tendsto_iff_ultrafilter _ _ _).2 fun F hF => by
  have := ocl h
  obtain ⟨z, hz⟩ := exLim h L F
  have h1 : L (idx z + 1) ≤ z := ge_of_tendsto hz (hF (eventually_ge_atTop (idx z + 1)))
  have h2 : z ≤ l := le_of_tendsto' hz fun _ => trivial
  have : z = l := by cases z <;> simp [le_def, rel, idx] at h1 h2 ⊢
  rwa [this] at hz

lemma tendsto_R : Tendsto R atTop (𝓝 r) := (tendsto_iff_ultrafilter _ _ _).2 fun F hF => by
  have := ocl h
  obtain ⟨z, hz⟩ := exLim h R F
  have h1 : z ≤ R (idx z + 1) := le_of_tendsto hz (hF (eventually_ge_atTop (idx z + 1)))
  have h2 : r ≤ z := ge_of_tendsto' hz fun _ => trivial
  have : z = r := by cases z <;> simp [le_def, rel, idx] at h1 h2 ⊢
  rwa [this] at hz

lemma limY (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) : ∃ w, (w = u ∨ w = v) ∧ Tendsto Y F (𝓝 w) := by
  have := ocl h
  obtain ⟨z, hz⟩ := exLim h Y F
  have h1 : L (idx z + 2) ≤ z := ge_of_tendsto hz
    (hF ((eventually_ge_atTop (idx z + 2)).mono fun _ => Nat.le_succ_of_le))
  have h2 : z ≤ R 0 := le_of_tendsto' hz fun i => Nat.zero_le i
  have h3 : A ≤ z := ge_of_tendsto' hz fun _ => trivial
  have h4 : z ≤ B := le_of_tendsto' hz fun _ => trivial
  exact ⟨z, by cases z <;> simp [le_def, rel, idx] at h1 h2 h3 h4 ⊢, hz⟩

lemma below {F : Filter ℕ} {w} (hw : w = u ∨ w = v) (hY : Tendsto Y F (𝓝 w)) (f : ℕ → ℕ)
    (hs : ∀ i, X (f i) ≤ Y i) : Tendsto (fun i => X (f i)) F (𝓝 w) :=
  (tendsto_iff_ultrafilter _ _ _).2 fun G hG => by
    have := ocl h
    obtain ⟨z, hz⟩ := exLim h (fun i => X (f i)) G
    have h1 := le_of_tendsto_of_tendsto' hz (hY.mono_left hG) hs
    have h2 : L 0 ≤ z := ge_of_tendsto' hz fun _ => Nat.zero_le _
    have h3 : A ≤ z := ge_of_tendsto' hz fun _ => trivial
    have : z = w := by rcases hw with rfl | rfl <;> cases z <;> simp [le_def, rel] at h1 h2 h3 ⊢
    rwa [this] at hz

lemma forced : ∃ w, (w = u ∨ w = v) ∧ Tendsto X atTop (𝓝 w) ∧ Tendsto Y atTop (𝓝 w) := by
  obtain ⟨U, hU, hUc, -, huU, hvU⟩ := h.2 u v (by simp [le_def, rel])
  have e : ∀ᶠ i in atTop, (Y i ∈ U ↔ X i ∈ U) ∧ (Y i ∈ U ↔ X (i + 1) ∈ U) :=
    mem_iff_ultrafilter.2 fun F hF => by
      obtain ⟨w, hw, hY⟩ := limY h F hF
      filter_upwards [ev hY hU hUc, ev (below h hw hY id fun _ => .inl rfl) hU hUc,
        ev (below h hw hY Nat.succ fun _ => .inr rfl) hU hUc] with i a b c
        using ⟨a.trans b.symm, a.trans c.symm⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 e
  have hc : ∀ i, N ≤ i → (X N ∈ U ↔ X i ∈ U) :=
    Nat.le_induction .rfl fun k hk ih => ih.trans ((hN k hk).1.symm.trans (hN k hk).2)
  obtain ⟨w, hw, hwU⟩ : ∃ w, (w = u ∨ w = v) ∧ (X N ∈ U ↔ w ∈ U) := by
    by_cases hX : X N ∈ U
    exacts [⟨u, .inl rfl, iff_of_true hX huU⟩, ⟨v, .inr rfl, iff_of_false hX hvU⟩]
  have hY : Tendsto Y atTop (𝓝 w) := (tendsto_iff_ultrafilter _ _ _).2 fun F hF => by
    obtain ⟨z, hz, hY⟩ := limY h F hF
    obtain ⟨i, a, b⟩ := ((ev hY hU hUc).and ((eventually_ge_atTop N).filter_mono hF)).exists
    have c : z ∈ U ↔ w ∈ U := a.symm.trans ((hN i b).1.trans ((hc i b).symm.trans hwU))
    have : z = w := by rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
    rwa [this] at hY
  exact ⟨w, hw, below h hw hY id fun _ => .inl rfl, hY⟩

end Any

lemma classify (t : TopologicalSpace Pt) (h : IsPriestley t) : t = T u ∨ t = T v := by
  obtain ⟨w, hw, hX, hY⟩ := @forced t h
  have := @ocl t h
  have hle : T w ≤ t := le_T.2 ⟨⟨@tendsto_L t h, @tendsto_R t h⟩, hX, hY⟩
  have : t = T w := le_antisymm (continuous_id_iff_le.1
    (@Continuous.continuous_symm_of_equiv_compact_to_t2 _ _ (T w) t (T_compact w) _ (Equiv.refl _)
      (continuous_id_iff_le.2 hle))) hle
  rcases hw with rfl | rfl <;> simp [this]

lemma T_ne : T u ≠ T v := fun e => by
  have : IsOpen[T u] {u} := e ▸ op v {u} (.of_forall fun _ => by simp)
  obtain ⟨_, ⟨⟩⟩ := nonempty_of_mem (mem_map.1 (this.2 rfl).1)

def swIso : Pt ≃o Pt :=
  ⟨Equiv.swap u v, fun {a b} => by cases a <;> cases b <;> simp [Equiv.swap_apply_def, le_def, rel]⟩

lemma sw_cont (w : Pt) : Continuous[T w, T (swIso w)] swIso :=
  continuous_def.2 fun _ h => h

lemma iso_refl (t : TopologicalSpace Pt) : IsoPriestley t t :=
  ⟨.refl _, @continuous_id _ t, @continuous_id _ t⟩

end OMA.P_mo_189196_c2

theorem OMA.solution : type_of% @OMA.S_mo_189196_c2.main :=
  by
  refine ⟨OMA.P_mo_189196_c2.Pt, inferInstance, ⟨_, _, OMA.P_mo_189196_c2.T_priestley .u (.inl rfl),
    OMA.P_mo_189196_c2.T_priestley .v (.inr rfl), OMA.P_mo_189196_c2.T_ne⟩, fun t s ht hs => ?_⟩
  rcases OMA.P_mo_189196_c2.classify t ht with rfl | rfl <;>
    rcases OMA.P_mo_189196_c2.classify s hs with rfl | rfl
  exacts [OMA.P_mo_189196_c2.iso_refl _,
    ⟨OMA.P_mo_189196_c2.swIso, OMA.P_mo_189196_c2.sw_cont .u, OMA.P_mo_189196_c2.sw_cont .v⟩,
    ⟨OMA.P_mo_189196_c2.swIso, OMA.P_mo_189196_c2.sw_cont .v, OMA.P_mo_189196_c2.sw_cont .u⟩,
    OMA.P_mo_189196_c2.iso_refl _]
