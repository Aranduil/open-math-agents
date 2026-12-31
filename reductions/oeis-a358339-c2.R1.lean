import OMAStatements.S_oeis_a358339_c2
import Mathlib

-- Reduction oeis-a358339-c2.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A358339
/-!
Separate exact mate distance under symmetry from the growth of the
labelled layers. A sufficient margin is the entire old fixed point
correction. This avoids matching orbits between different boards.
Thanks to @doncan-orozco for prior computational work on this question.
-/

namespace OMA.R_oeis_a358339_c2_R1
open OMA.S_oeis_a358339_c2

/-- The eight transformations preserve legal positions and exact DTM. -/
def H1 : Prop := ∀ (n k : ℕ) (p : Pos), HasDTM n k p →
  ∀ i : Fin 8, HasDTM n k (mapPos n i p)

/-- Composing with a fixed symmetry permutes the list of symmetries. -/
def H2 : Prop := ∀ i : Fin 8, ∃ e : Equiv.Perm (Fin 8),
  ∀ (j : Fin 8) (n : ℕ) (p : Pos), mapPos n j (mapPos n i p) = mapPos n (e j) p

/-- The increase in labelled positions beats the old nonidentity fixed counts. -/
def H3 : Prop := ∀ n k : ℕ, 3 ≤ n → (∃ p, HasDTM (n+1) k p) →
  (∑ i ∈ (Finset.univ : Finset (Fin 8)).erase 0,
    {p : Pos | HasDTM n k p ∧ mapPos n i p = p}.ncard) +
      {p : Pos | HasDTM n k p}.ncard < {p : Pos | HasDTM (n+1) k p}.ncard

lemma finite_layer (n k : ℕ) : Set.Finite {p : Pos | HasDTM n k p} := by
  let S := Set.Ico (0 : ℤ) (n : ℤ)
  have h : S.Finite := Set.finite_Ico _ _
  have sq := h.prod h
  have pairs := (sq.prod sq).prod (sq.prod (Set.finite_univ (α := Bool)))
  refine (pairs.image (fun x => Pos.mk x.1.1 x.1.2 x.2.1 x.2.2)).subset ?_
  intro p hp
  have l := hp.1
  have on (x : ℤ × ℤ) (hx : OnBoard n x) : x ∈ S ×ˢ S :=
    ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  exact ⟨((p.wk, p.wr), p.bk, p.wtm),
    ⟨⟨on _ l.1, on _ l.2.1⟩, on _ l.2.2.1, Set.mem_univ _⟩, rfl⟩

lemma burnside (h₁ : H1) (h₂ : H2) (n k : ℕ) (F : Finset Pos)
    (hf : ∀ p, p ∈ F ↔ HasDTM n k p) :
    (∑ i : Fin 8, {p : Pos | HasDTM n k p ∧ mapPos n i p = p}.ncard) = 8 * A n k := by
  classical
  let O := F.image (orbit n)
  let w := fun p : Pos => ∑ i : Fin 8, if mapPos n i p = p then 1 else (0 : ℕ)
  have index (p : Pos) (hp : p ∈ F) : orbit n p ∈ O := Finset.mem_image_of_mem _ hp
  have size : O.card = A n k := by
    have eq : {o : Set Pos | ∃ p, HasDTM n k p ∧ o = orbit n p} = (O : Set (Set Pos)) := by
      ext o
      simp only [O, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, hf]
      exact ⟨fun ⟨p,h,e⟩ => ⟨p,h,e.symm⟩, fun ⟨p,h,e⟩ => ⟨p,h,e.symm⟩⟩
    rw [A, eq, Set.ncard_coe_finset]
  have fixed (i : Fin 8) : {p : Pos | HasDTM n k p ∧ mapPos n i p = p}.ncard =
      ∑ p ∈ F, if mapPos n i p = p then 1 else (0 : ℕ) := by
    have eq : {p : Pos | HasDTM n k p ∧ mapPos n i p = p} =
        (F.filter (fun p => mapPos n i p = p) : Set Pos) := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hf]
    rw [eq, Set.ncard_coe_finset, ← Finset.sum_filter]
    simp
  have same (p : Pos) (i : Fin 8) : orbit n (mapPos n i p) = orbit n p := by
    obtain ⟨e, act⟩ := h₂ i
    ext q
    change (∃ j, mapPos n j (mapPos n i p) = q) ↔ ∃ j, mapPos n j p = q
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨e j, (act j n p).symm.trans hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨e.symm j, by rw [act, e.apply_symm_apply, hj]⟩
  -- For an orbit represented by p, the stabilizer size at q is exactly
  -- the number of symmetry indices sending p to q, by reindexing with e.
  have per (o : Set Pos) (ho : o ∈ O) :
      ∑ q ∈ F.filter (fun q => orbit n q = o), w q = 8 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho
    let B := F.filter fun q => orbit n q = orbit n p
    have maps : (↑(Finset.univ : Finset (Fin 8)) : Set (Fin 8)).MapsTo
        (fun i => mapPos n i p) (B : Set Pos) := by
      intro i _
      exact Finset.mem_filter.mpr ⟨(hf _).mpr (h₁ n k p ((hf p).mp hp) i), same p i⟩
    calc
      _ = ∑ q ∈ B, ((Finset.univ : Finset (Fin 8)).filter
          (fun j => mapPos n j p = q)).card := by
        apply Finset.sum_congr rfl
        intro q hq
        have self : q ∈ orbit n q := ⟨0, rfl⟩
        rw [(Finset.mem_filter.mp hq).2] at self
        obtain ⟨i, hi⟩ := self
        obtain ⟨e, act⟩ := h₂ i
        calc
          w q = ∑ j : Fin 8, if mapPos n (e j) p = q then 1 else (0 : ℕ) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← act j n p, hi]
          _ = ∑ j : Fin 8, if mapPos n j p = q then 1 else (0 : ℕ) :=
            Equiv.sum_comp e (fun j => if mapPos n j p = q then 1 else (0 : ℕ))
          _ = _ := by rw [← Finset.sum_filter]; simp
      _ = (Finset.univ : Finset (Fin 8)).card := (Finset.card_eq_sum_card_fiberwise maps).symm
      _ = 8 := by simp
  calc
    _ = ∑ i : Fin 8, ∑ p ∈ F, if mapPos n i p = p then 1 else (0 : ℕ) :=
      Finset.sum_congr rfl fun i _ => fixed i
    _ = ∑ p ∈ F, w p := Finset.sum_comm
    _ = ∑ o ∈ O, ∑ q ∈ F.filter (fun q => orbit n q = o), w q :=
      (Finset.sum_fiberwise_of_maps_to index w).symm
    _ = ∑ _o ∈ O, (8 : ℕ) := Finset.sum_congr rfl per
    _ = 8 * A n k := by rw [Finset.sum_const, smul_eq_mul, size, mul_comm]

lemma count_layer (h₁ : H1) (h₂ : H2) (n k : ℕ) :
    (∑ i ∈ (Finset.univ : Finset (Fin 8)).erase 0,
      {p : Pos | HasDTM n k p ∧ mapPos n i p = p}.ncard) +
        {p : Pos | HasDTM n k p}.ncard = 8 * A n k := by
  classical
  have eq := burnside h₁ h₂ n k (finite_layer n k).toFinset
    (fun _ => Set.Finite.mem_toFinset _)
  let f := fun i : Fin 8 => {p : Pos | HasDTM n k p ∧ mapPos n i p = p}.ncard
  have id : f 0 = {p : Pos | HasDTM n k p}.ncard := by
    have act (p : Pos) : mapPos n 0 p = p := rfl
    simp [f, act]
  rw [← eq, ← id]
  exact Finset.sum_erase_add _ f (Finset.mem_univ _)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a358339_c2.main := by
  intro h₁ h₂ h₃ n k hn hpos
  have live : ∃ p, HasDTM (n+1) k p := by
    by_contra h
    have empty : {o : Set Pos | ∃ p, HasDTM (n+1) k p ∧ o = orbit (n+1) p} = ∅ := by
      exact Set.eq_empty_of_forall_notMem (fun _ ⟨p,hp,_⟩ => h ⟨p,hp⟩)
    exact hpos (by rw [A, empty, Set.ncard_empty])
  have gain := h₃ n k hn live
  rw [count_layer h₁ h₂ n k] at gain
  have next := count_layer h₁ h₂ (n+1) k
  omega

end OMA.R_oeis_a358339_c2_R1
