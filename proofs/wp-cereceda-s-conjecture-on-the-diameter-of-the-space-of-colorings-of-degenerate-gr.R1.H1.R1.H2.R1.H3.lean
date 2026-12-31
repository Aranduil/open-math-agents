import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-!
A two-colour exchange can be implemented without changing any vertex
outside its support. Buffer one moving colour class in the unused fourth
colour, recolour the other moving class, then empty the buffer. Either
class can be buffered.
-/
namespace OMA.CerecedaExchange
open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

private lemma at_most_one {n : ℕ} {G : SimpleGraph (Fin n)} (x y : G.Coloring (Fin 4))
    (v : Fin n) (out : ∀ w ≠ v, x w = y w) : (recoloringGraph G 4).edist x y ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  by_cases h : x=y
  · exact Or.inr h
  · refine Or.inl ⟨h,Or.inl ⟨v,?_,out⟩⟩
    intro hv
    apply h
    apply RelHom.ext
    intro w
    by_cases hw : w=v
    · simpa [hw] using hv
    · exact out w hw

/-- When old colours at one end and new colours at the other end are compatible,
every mixture is proper and the Hamming bound is attained. -/
private lemma mix {n : ℕ} {G : SimpleGraph (Fin n)} (x y : G.Coloring (Fin 4))
    (cross : ∀ ⦃i j⦄, G.Adj i j → x i ≠ y j) :
    (recoloringGraph G 4).edist x y ≤ ((Finset.univ.filter (fun w => x w ≠ y w)).card : ℕ) := by
  classical
  let c (s : Finset (Fin n)) : G.Coloring (Fin 4) :=
    SimpleGraph.Coloring.mk (fun w => if w ∈ s then y w else x w) (by
      intro i j h
      split <;> split
      · exact y.valid h
      · exact (cross h.symm).symm
      · exact cross h
      · exact x.valid h)
  let R := recoloringGraph G 4
  have bound (s : Finset (Fin n)) : R.edist (c ∅) (c s) ≤ (s.card : ℕ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih =>
      have step := at_most_one (c s) (c (insert v s)) v (fun w hw => by
        change (if w ∈ s then _ else _) = (if w ∈ insert v s then _ else _)
        simp [hw])
      apply (R.edist_triangle (v := c s)).trans
      simpa [Finset.card_insert_of_notMem hv] using add_le_add ih step
  let s := Finset.univ.filter (fun w => x w ≠ y w)
  have h0 : c ∅=x := by
    apply RelHom.ext; intro w
    change (if w ∈ (∅ : Finset (Fin n)) then y w else x w)=x w; simp
  have hs : c s=y := by
    apply RelHom.ext; intro w
    change (if w ∈ s then y w else x w)=y w
    by_cases h : x w=y w <;> simp [s,h]
  simpa only [h0,hs] using bound s

private def buffer {n : ℕ} {G : SimpleGraph (Fin n)} (x : G.Coloring (Fin 4))
    (s : Finset (Fin n)) (ind : ∀ i ∈ s, ∀ j ∈ s, ¬G.Adj i j) (free : ∀ w, x w ≠ 3) :
    G.Coloring (Fin 4) :=
  SimpleGraph.Coloring.mk (fun w => if w ∈ s then 3 else x w) (by
    intro i j adj
    split <;> rename_i hi <;> split <;> rename_i hj
    · exact (ind i hi j hj adj).elim
    · exact (free j).symm
    · exact free i
    · exact x.valid adj)

private lemma oriented {n : ℕ} {G : SimpleGraph (Fin n)} (x y : G.Coloring (Fin 4))
    (u v : Fin 4) (uv : u ≠ v) (fx : ∀ w, x w ≠ 3) (fy : ∀ w, y w ≠ 3)
    (move : ∀ w, x w ≠ y w → (x w=u ∧ y w=v) ∨ (x w=v ∧ y w=u)) :
    let s := Finset.univ.filter (fun w => x w ≠ y w)
    (recoloringGraph G 4).edist x y ≤ (s.card+(s.filter (fun w => x w=u)).card : ℕ) := by
  let s := Finset.univ.filter (fun w => x w ≠ y w)
  let U := s.filter (fun w => x w=u)
  let V := s.filter (fun w => x w≠u)
  have mem (w : Fin n) : w ∈ U ↔ x w ≠ y w ∧ x w=u := by simp [U,s]
  have ind : ∀ i ∈ U, ∀ j ∈ U, ¬G.Adj i j := by
    intro i hi j hj adj
    exact x.valid adj (((mem i).mp hi).2.trans ((mem j).mp hj).2.symm)
  let X := buffer x U ind fx
  let Y := buffer y U ind fy
  have xx (w) : X w=(if w ∈ U then 3 else x w) := rfl
  have yy (w) : Y w=(if w ∈ U then 3 else y w) := rfl
  let R := recoloringGraph G 4
  have side (z : G.Coloring (Fin 4)) (fz : ∀ w, z w ≠ 3) :
      R.edist z (buffer z U ind fz) ≤ (U.card : ℕ) := by
    apply (mix z _ (fun {i j} adj => by
      change z i ≠ (if j ∈ U then 3 else z j)
      split
      · exact fz i
      · exact z.valid adj)).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w hw
    by_contra h
    have neq := (Finset.mem_filter.mp hw).2
    exact neq (by change z w=(if w ∈ U then 3 else z w); simp [h])
  have other {w} (ho : w ∉ U) (hd : x w ≠ y w) : x w=v ∧ y w=u := by
    rcases move w hd with ⟨hu,_⟩|h
    · exact (ho ((mem w).mpr ⟨hd,hu⟩)).elim
    · exact h
  have compatible : ∀ ⦃i j⦄, G.Adj i j → X i ≠ Y j := by
    intro i j adj
    rw [xx,yy]
    split <;> rename_i hi <;> split <;> rename_i hj
    · exact (ind i hi j hj adj).elim
    · exact (fy j).symm
    · exact fx i
    · intro bad
      have di : x i ≠ y i := fun h => y.valid adj (h.symm.trans bad)
      have dj : x j ≠ y j := fun h => x.valid adj (bad.trans h.symm)
      exact uv ((other hj dj).2.symm.trans (bad.symm.trans (other hi di).1))
  have middle : R.edist X Y ≤ (V.card : ℕ) := by
    apply (mix X Y compatible).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w hw
    have diff := (Finset.mem_filter.mp hw).2
    rw [xx,yy] at diff
    by_cases hu : w ∈ U
    · simp [hu] at diff
    · simp only [if_neg hu] at diff
      simp only [V,s,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨diff,fun h => hu ((mem w).mpr ⟨diff,h⟩)⟩
  have last : R.edist Y y ≤ (U.card : ℕ) := by
    rw [SimpleGraph.edist_comm]; exact side y fy
  have total : U.card+V.card=s.card := Finset.card_filter_add_card_filter_not _
  apply (R.edist_triangle (v := X)).trans
  apply (add_le_add (side x fx) ((R.edist_triangle (v := Y)).trans (add_le_add middle last))).trans
  change (U.card : ℕ∞)+((V.card : ℕ∞)+(U.card : ℕ∞)) ≤ ((s.card+U.card : ℕ) : ℕ∞)
  exact_mod_cast (show U.card+(V.card+U.card) ≤ s.card+U.card by omega)

theorem exchange : OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1_H2_R1.H3 := by
  intro n G x y u v uv _ _ fx fy move
  have h₁ := oriented x y u v uv fx fy move
  have h₂ := oriented x y v u uv.symm fx fy (fun w h => (move w h).symm)
  dsimp only at h₁ h₂ ⊢
  rcases le_total ((Finset.univ.filter (fun w => x w ≠ y w)).filter (fun w => x w=u)).card
      ((Finset.univ.filter (fun w => x w ≠ y w)).filter (fun w => x w=v)).card with h|h
  · simpa only [min_eq_left h] using h₁
  · simpa only [min_eq_right h] using h₂

end OMA.CerecedaExchange

theorem OMA.solution : OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1_H2_R1.H3 := OMA.CerecedaExchange.exchange
