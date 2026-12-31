import OMAStatements.S_mo_302929

-- Credit: @evstki
-- Statement credit: @saphitv
-- Source: https://mathoverflow.net/questions/302929
-- Source: https://www.math.lviv.ua/szkocka/images/1/image88.jpg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f92b19a7ac77136f1604dbafca5be7ac37629161/proofs/mo-302929.lean

namespace MO302929

open OMA.S_mo_302929

/-- Two flat three-element orders, with a common top above their product. -/
inductive L where
  | point (x y : Fin 3)
  | top
  deriving DecidableEq, Fintype

instance : Nonempty L := ⟨.top⟩

def below : L → L → Bool
  | _, .top => true
  | .top, .point _ _ => false
  | .point x y, .point u v => (x == 0 || x == u) && (y == 0 || y == v)

def join : L → L → L
  | .point x y, .point u v =>
    if (x = 0 ∨ u = 0 ∨ x = u) ∧ (y = 0 ∨ v = 0 ∨ y = v) then
      .point (max x u) (max y v)
    else .top
  | _, _ => .top

def meet : L → L → L
  | .top, b => b
  | a, .top => a
  | .point x y, .point u v => .point (if x = u then x else 0) (if y = v then y else 0)

instance : Lattice L where
  le := fun a b => below a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := join
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := meet
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance (a b : L) : Decidable (a ≤ b) := inferInstanceAs (Decidable (below a b = true))

instance (a : L) : Decidable (SupIrred a) := by
  unfold SupIrred IsMin
  infer_instance

instance (a : L) : Decidable (InfIrred a) := by
  unfold InfIrred IsMax
  infer_instance

def atoms : Finset L := {.point 1 0, .point 2 0, .point 0 1, .point 0 2}

lemma supIrred_iff : ∀ a : L, SupIrred a ↔ a ∈ atoms := by decide

lemma counts : JoinCount L = 4 ∧ MeetCount L = 4 := by
  simp only [JoinCount, MeetCount, Nat.card_eq_fintype_card]
  decide

/-- Only sixteen subsets of the atoms need to be considered. Every set of
at least three contains a same-axis pair, whose join forces the whole set. -/
lemma vc : VCAtMost L 2 := by
  intro s hs
  have hs' : s ∈ atoms.powerset :=
    Finset.mem_powerset.mpr fun j hj => (supIrred_iff j).mp (hs.1 j hj)
  have conflict : ∀ t ∈ atoms.powerset, 2 < t.card →
      ∃ p ∈ t, ∃ q ∈ t, p ⊔ q = L.top := by decide +kernel
  by_contra! h
  obtain ⟨p,hp,q,hq,hpq⟩ := conflict s hs' h
  obtain ⟨x,hx⟩ := hs.2 {p,q} (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
  have htop : L.top ≤ x := hpq ▸ sup_le ((hx p hp).2 (by simp)) ((hx q hq).2 (by simp))
  have sub : s ⊆ {p,q} := fun j hj =>
    (hx j hj).1 (le_trans (show j ≤ L.top by cases j <;> rfl) htop)
  exact h.not_ge ((Finset.card_le_card sub).trans Finset.card_le_two)

end MO302929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) := by
  intro h
  obtain ⟨hj, hm⟩ := MO302929.counts
  have bound := (h 2 2 (by decide) (by decide)).2 MO302929.L
    ⟨MO302929.vc, hj.le, hm.le⟩
  have larger : Nat.card (OMA.S_mo_302929.Grid 2 2) < Nat.card MO302929.L := by
    simp only [Nat.card_eq_fintype_card]
    decide
  exact larger.not_ge bound
