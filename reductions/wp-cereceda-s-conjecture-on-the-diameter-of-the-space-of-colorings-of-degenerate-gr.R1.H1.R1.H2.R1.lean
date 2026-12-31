import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1

/-!
Separate the cost of eliminating a colour from the cost of moving between
three-colourings. Two-colour exchanges are charged only for vertices that
change. An unused fourth colour simulates one exchange by buffering the
smaller of the two moving colour classes.
-/
namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1_H2_R1
open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

/-- Reach some colouring that omits the fourth colour. -/
def H1 : Prop := ∃ A : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G 2 →
  ¬ G.Colorable 2 → ∀ a : G.Coloring (Fin 4), ∃ x : G.Coloring (Fin 4),
    (∀ w, x w ≠ 3) ∧ (recoloringGraph G 4).edist a x ≤ (A*n^2 : ℕ)

/-- Between three-colourings, bound the total number of vertices moved by two-colour exchanges.
Each exchange may swap several bichromatic components simultaneously. -/
def H2 : Prop := ∃ B : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G 2 →
  ¬ G.Colorable 2 → ∀ x y : G.Coloring (Fin 4), (∀ w, x w ≠ 3) → (∀ w, y w ≠ 3) →
    ∃ (t : ℕ) (c : ℕ → G.Coloring (Fin 4)), c 0=x ∧ c t=y ∧
      (∀ i ≤ t, ∀ w, c i w ≠ 3) ∧
      (∀ i < t, ∃ u v : Fin 4, u ≠ v ∧ u ≠ 3 ∧ v ≠ 3 ∧
        ∀ w, c i w ≠ c (i+1) w →
          (c i w=u ∧ c (i+1) w=v) ∨ (c i w=v ∧ c (i+1) w=u)) ∧
      ∑ i ∈ Finset.range t, (Finset.univ.filter (fun w => c i w ≠ c (i+1) w)).card ≤ B*n^2

/-- Simulating an exchange costs one move per changed vertex and one additional move
for each vertex in the smaller moving colour class. This holds without degeneracy assumptions. -/
def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x y : G.Coloring (Fin 4))
  (u v : Fin 4), u ≠ v → u ≠ 3 → v ≠ 3 → (∀ w, x w ≠ 3) → (∀ w, y w ≠ 3) →
  (∀ w, x w ≠ y w → (x w=u ∧ y w=v) ∨ (x w=v ∧ y w=u)) →
  let s := Finset.univ.filter (fun w => x w ≠ y w)
  (recoloringGraph G 4).edist x y ≤
    (s.card + min (s.filter (fun w => x w=u)).card (s.filter (fun w => x w=v)).card : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1.H2 := by
  rintro ⟨A,reach⟩ ⟨B,exchanges⟩ simulate
  refine ⟨2*A+2*B+1,by omega,?_⟩
  intro n G deg nonbip a b
  obtain ⟨x,hx,ax⟩ := reach n G deg nonbip a
  obtain ⟨y,hy,by'⟩ := reach n G deg nonbip b
  obtain ⟨t,c,c₀,ct,free,swap,cost⟩ := exchanges n G deg nonbip x y hx hy
  let R := recoloringGraph G 4
  let s (i : ℕ) := Finset.univ.filter (fun w => c i w ≠ c (i+1) w)
  have step (i : ℕ) (hi : i<t) : R.edist (c i) (c (i+1)) ≤ (2*(s i).card : ℕ) := by
    obtain ⟨u,v,uv,u3,v3,move⟩ := swap i hi
    apply (simulate n G _ _ u v uv u3 v3 (free i hi.le) (free (i+1) hi) move).trans
    apply Nat.cast_le.mpr
    change (s i).card + min ((s i).filter (fun w => c i w=u)).card ((s i).filter (fun w => c i w=v)).card ≤ 2*(s i).card
    have hb := Finset.card_filter_le (s i) (fun w => c i w=u)
    omega
  have chain : ∀ j ≤ t, R.edist (c 0) (c j) ≤ (2*∑ i ∈ Finset.range j, (s i).card : ℕ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply (R.edist_triangle (v := c j)).trans
      have add := add_le_add (ih (by omega)) (step j hj)
      simpa only [Finset.sum_range_succ,Nat.mul_add,Nat.cast_add] using add
  have xy := chain t le_rfl
  rw [c₀,ct] at xy
  change ∑ i ∈ Finset.range t, (s i).card ≤ B*n^2 at cost
  have mid : R.edist x y ≤ (2*(B*n^2) : ℕ) := xy.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 cost))
  have yb : R.edist y b ≤ (A*n^2 : ℕ) := by rw [SimpleGraph.edist_comm]; exact by'
  apply (R.edist_triangle (v := x)).trans
  apply (add_le_add ax ((R.edist_triangle (v := y)).trans (add_le_add mid yb))).trans
  push_cast
  exact_mod_cast (show A*n^2+(2*(B*n^2)+A*n^2) ≤ (2*A+2*B+1)*n^2 by nlinarith)

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1_H2_R1
